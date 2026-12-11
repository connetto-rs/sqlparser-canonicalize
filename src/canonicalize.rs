use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::cell::{RefCell, RefMut};
use core::hash::{Hash, Hasher};
use sqlparser_expr_eval::CallResolution;
use sqlparser_expr_eval::{
    CastDescription, CastFunctionArity, ChainReadings, Coercion, CoercionStep, CommonTypeKind,
    Evaluation, EvaluationSettings, Guarantees, MembershipCoercions, MembershipElement,
    OccurrenceFacts, OperatorCoercions, Outcomes, PatternCoercions, PostgreSqlOptions,
    QuantifiedCoercions, QuantifiedElements, Type, Volatility, coerce, evaluate_with_facts,
    syntax::unnest,
};

use seahash::SeaHasher;
use sql_values::postgres::{BuiltinType, ConstExpr, PgValue, ShowType};
use sqlparser::ast::{
    AccessExpr, Array, ArrayElemTypeDef, BinaryOperator, CastKind, CeilFloorKind, DataType,
    DateTimeField, Distinct, Expr, ExtractSyntax, Function, FunctionArg, FunctionArgExpr,
    FunctionArgOperator, FunctionArguments, GroupByExpr, Ident, InTarget, Interval, LimitClause,
    ObjectName, ObjectNamePart, Query, Select, SelectItem, SelectModifiers, SetExpr, Statement,
    Subscript, TableAlias, TableFactor, TableInheritance, TimezoneInfo, UnaryOperator, Value,
};
use sqlparser::dialect::{AnsiDialect, Dialect, MySqlDialect, PostgreSqlDialect, SQLiteDialect};
use sqlparser::keywords::ALL_KEYWORDS;
use sqlparser::parser::Parser;
use sqlparser::tokenizer::Token;

use crate::{CanonicalExpression, CanonicalizeError, SemanticContext, Site, semantic::SchemaFree};

const MAX_EXPR_DEPTH: usize = 128;
const MAX_SQL_LEN: usize = 8192;

macro_rules! spelled {
    ($expression:expr) => {
        match $expression? {
            Some(value) => value,
            None => return Ok(None),
        }
    };
}

enum Rendering<'a, C: SemanticContext> {
    SchemaFree,
    Replay,
    Semantic {
        evidence: &'a RefCell<&'a mut C>,
        facts: Option<&'a OccurrenceFacts<'a, C::Type, C::Cast>>,
    },
}

impl<C: SemanticContext> Copy for Rendering<'_, C> {}

impl<C: SemanticContext> Clone for Rendering<'_, C> {
    fn clone(&self) -> Self {
        *self
    }
}

struct SemanticFacts<'a, C: SemanticContext> {
    facts: &'a OccurrenceFacts<'a, C::Type, C::Cast>,
    evidence: &'a RefCell<&'a mut C>,
}

struct RenderContext<'a, C: SemanticContext> {
    canonicalizer: &'a Canonicalizer<'a>,
    rendering: Rendering<'a, C>,
    site: Site,
    /// Whether the expression sits in a subquery's projection, the one place a call may take the
    /// `*` argument of an aggregate such as `count(*)`.
    in_projection: bool,
}

impl<'a, C: SemanticContext> RenderContext<'a, C> {
    const fn is_semantic(&self) -> bool {
        !matches!(self.rendering, Rendering::SchemaFree)
    }

    fn evidence(&self) -> Option<RefMut<'_, &'a mut C>> {
        match self.rendering {
            Rendering::Semantic { evidence, .. } => Some(evidence.borrow_mut()),
            Rendering::SchemaFree | Rendering::Replay => None,
        }
    }

    fn semantic_facts(&self) -> Option<SemanticFacts<'a, C>> {
        match self.rendering {
            Rendering::Semantic {
                evidence,
                facts: Some(facts),
            } => Some(SemanticFacts { facts, evidence }),
            _ => None,
        }
    }

    fn facts(&self) -> Option<&'a OccurrenceFacts<'a, C::Type, C::Cast>> {
        self.semantic_facts().map(|semantic| semantic.facts)
    }
}

impl<'a> Canonicalizer<'a> {
    /// Parses one `SELECT` and returns canonical text for its `WHERE` clause.
    ///
    /// The canonical text is verified to survive being read back as itself, so a predicate
    /// whose canonical form would read as something else is rejected instead of hashed.
    pub fn normalize_sql(&self, sql: &str) -> Result<String, CanonicalizeError> {
        let context = RenderContext::<SchemaFree> {
            canonicalizer: self,
            rendering: Rendering::SchemaFree,
            in_projection: false,
            site: Site::Filter,
        };
        let canonical = normalize_sql_inner(sql, &context)?;
        confirm_reads_back_as_itself(canonical, &context)
    }

    /// Canonicalizes a parsed `WHERE` clause in O(n log n) time for boolean chains and O(n)
    /// otherwise.
    ///
    /// `where_expr` MUST have been parsed with this canonicalizer's dialect, which decides
    /// how names fold and which reads the canonical text back to check it.
    pub fn normalize_where_clause(
        &self,
        where_expr: Option<&Expr>,
    ) -> Result<String, CanonicalizeError> {
        let context = RenderContext::<SchemaFree> {
            canonicalizer: self,
            rendering: Rendering::SchemaFree,
            in_projection: false,
            site: Site::Filter,
        };
        let canonical = normalize_where_clause_inner(where_expr, &context)?;
        confirm_reads_back_as_itself(canonical, &context)
    }

    /// Renders an expression using authorized original-occurrence rewrites without reordering
    /// operations other than a proved `IN` list resolution.
    ///
    /// The expression must use this canonicalizer's dialect and execute in the provider's proved scope.
    /// Constants use `DateStyle` `ISO`, `TimeZone` `UTC` and `IntervalStyle` `postgres`.
    ///
    /// # Errors
    /// Returns provider errors or refuses unsupported or non-round-trippable syntax.
    pub fn normalize_with_context<C: SemanticContext>(
        &self,
        expression: &Expr,
        evidence: &mut C,
        site: Site,
    ) -> Result<CanonicalExpression, CanonicalizeError> {
        let collected = if matches!(
            expression,
            Expr::BinaryOp {
                op: BinaryOperator::And | BinaryOperator::Or,
                ..
            }
        ) {
            if self.type_keywords_are_synonyms {
                ChainReadings::collect(
                    expression,
                    &PostgreSqlDialect {},
                    &PostgreSqlOptions::default(),
                    evidence,
                    &Guarantees::new(),
                    semantic_settings(),
                )?
            } else {
                ChainReadings::collect(
                    expression,
                    &AnsiDialect {},
                    &(),
                    evidence,
                    &Guarantees::new(),
                    semantic_settings(),
                )?
            }
        } else {
            None
        };
        let facts = if collected.is_some() {
            None
        } else if self.type_keywords_are_synonyms {
            Some(evaluate_with_facts(
                expression,
                &PostgreSqlDialect {},
                &PostgreSqlOptions::default(),
                evidence,
                &Guarantees::new(),
                semantic_settings(),
            )?)
        } else {
            Some(evaluate_with_facts(
                expression,
                &AnsiDialect {},
                &(),
                evidence,
                &Guarantees::new(),
                semantic_settings(),
            )?)
        };
        let (occurrences, readings) = collected.unzip();
        let evidence = RefCell::new(evidence);
        let context = RenderContext {
            canonicalizer: self,
            rendering: Rendering::Semantic {
                evidence: &evidence,
                facts: occurrences
                    .as_ref()
                    .or_else(|| facts.as_ref().map(|facts| facts.occurrences())),
            },
            in_projection: false,
            site,
        };
        let canonical = if let Some(readings) = readings
            && let Expr::BinaryOp { op, .. } = expression
            && let Some(semantic) = context.semantic_facts()
        {
            semantic_chain(
                expression,
                op,
                0,
                false,
                &context,
                Some(readings),
                &semantic,
            )?
        } else {
            normalize_expr_inner(expression, 0, false, &context)?
        };
        let replay = RenderContext {
            rendering: Rendering::Replay,
            ..context
        };
        let text = confirm_reads_back_as_itself(canonical, &replay)?;
        Ok(CanonicalExpression { text, site })
    }
}

fn normalize_sql_inner<C: SemanticContext>(
    sql: &str,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    if sql.len() > MAX_SQL_LEN {
        return Err(CanonicalizeError::InputTooLong { limit: MAX_SQL_LEN });
    }
    check_sql_sanity(sql)?;

    let statements = Parser::parse_sql(context.canonicalizer.dialect, sql)
        .map_err(|error| CanonicalizeError::Parse(error.to_string()))?;
    let [statement] = statements.as_slice() else {
        return Err(CanonicalizeError::Unsupported(
            "Expected exactly one SELECT statement".to_string(),
        ));
    };
    let where_expr = extract_where(statement)?;
    normalize_where_clause_inner(where_expr, context)
}

fn normalize_where_clause_inner<C: SemanticContext>(
    where_expr: Option<&Expr>,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    match where_expr {
        Some(expr) => normalize_expr_inner(expr, 0, false, context),
        // A missing filter keeps every row. Where `TRUE` is reserved it is spelled as
        // `WHERE TRUE`. Elsewhere a bare `TRUE` may name a column, as in SQLite, so it is spelled
        // as `WHERE 1 = 1`, which keeps every row in every dialect.
        None => {
            let every_row = if context.canonicalizer.true_is_reserved {
                Expr::Value(Value::Boolean(true).with_empty_span())
            } else {
                let one = || {
                    Box::new(Expr::Value(
                        Value::Number("1".into(), false).with_empty_span(),
                    ))
                };
                Expr::BinaryOp {
                    left: one(),
                    op: BinaryOperator::Eq,
                    right: one(),
                }
            };
            normalize_expr_inner(&every_row, 0, false, context)
        }
    }
}

/// Returns the canonical text only if reading it back as an expression reproduces it byte
/// for byte.
///
/// Canonical text is a hash key, so text that reads back as a different predicate would
/// give two distinct predicates one hash. An expression re-read checks the whole rendering
/// because a statement around it adds only scaffolding no caller sent.
fn confirm_reads_back_as_itself<C: SemanticContext>(
    canonical: String,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    if read_back(&canonical, context).is_some_and(|again| again == canonical) {
        Ok(canonical)
    } else {
        Err(CanonicalizeError::NotRoundTrippable(canonical))
    }
}

/// Reads `canonical` back as one complete expression and returns its normalised text.
fn read_back<C: SemanticContext>(
    canonical: &str,
    context: &RenderContext<'_, C>,
) -> Option<String> {
    let mut parser = Parser::new(context.canonicalizer.dialect)
        .try_with_sql(canonical)
        .ok()?;
    let expr = parser.parse_expr().ok()?;
    // parse_expr takes a leading expression and stops, so require nothing to trail it.
    let again = matches!(parser.peek_token_ref().token, Token::EOF)
        .then(|| normalize_expr_inner(&expr, 0, false, context).ok())
        .flatten();
    drop_operator_chains(expr);
    again
}

/// Drops `expr` through a worklist over its binary operations and parentheses.
///
/// A parser builds an operator chain as deep as it is long without recursing, and dropping it
/// node by node would recurse once per operand. Every other nesting is bounded by the parser's
/// recursion limit, so it drops as usual.
fn drop_operator_chains(expr: Expr) {
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        match expr {
            Expr::BinaryOp { left, right, .. } => pending.extend([*left, *right]),
            Expr::Nested(inner) => pending.push(*inner),
            _ => {}
        }
    }
}

/// Returns the stable 128-bit SeaHash value for canonical text.
#[must_use]
pub fn hash_canonical(normalized: &str) -> u128 {
    let mut first = SeaHasher::new();
    normalized.hash(&mut first);
    let first = first.finish();

    let mut second = SeaHasher::with_seeds(
        first,
        first.wrapping_add(1),
        first.wrapping_add(2),
        first.wrapping_add(3),
    );
    normalized.hash(&mut second);
    (u128::from(first) << 64) | u128::from(second.finish())
}

fn check_sql_sanity(sql: &str) -> Result<(), CanonicalizeError> {
    let mut paren_depth = 0usize;
    let mut bracket_depth = 0usize;
    let mut consecutive_ops = 0usize;

    for byte in sql.bytes() {
        match byte {
            b'(' => {
                paren_depth += 1;
                consecutive_ops += 1;
            }
            b')' => {
                paren_depth = paren_depth.saturating_sub(1);
                consecutive_ops = 0;
            }
            b'[' => {
                bracket_depth += 1;
                consecutive_ops = 0;
            }
            b']' => {
                bracket_depth = bracket_depth.saturating_sub(1);
                consecutive_ops = 0;
            }
            b'+' | b'-' | b'*' | b'/' | b'=' | b'<' | b'>' | b'!' | b'~' => {
                consecutive_ops += 1;
            }
            b' ' | b'\t' | b'\n' | b'\r' => {}
            0x00..=0x08 | 0x0B | 0x0C | 0x0E..=0x1F | 0x7F => {
                return Err(CanonicalizeError::Unsupported(
                    "Control character in SQL".to_string(),
                ));
            }
            _ => consecutive_ops = 0,
        }

        if paren_depth > MAX_EXPR_DEPTH
            || bracket_depth > MAX_EXPR_DEPTH
            || consecutive_ops > MAX_EXPR_DEPTH
        {
            return Err(CanonicalizeError::TooDeep {
                limit: MAX_EXPR_DEPTH,
            });
        }
    }

    if paren_depth != 0 {
        return Err(CanonicalizeError::Unsupported(
            "Unbalanced parentheses".to_string(),
        ));
    }
    if bracket_depth != 0 {
        return Err(CanonicalizeError::Unsupported(
            "Unbalanced square brackets".to_string(),
        ));
    }
    Ok(())
}

fn extract_where(statement: &Statement) -> Result<Option<&Expr>, CanonicalizeError> {
    let Statement::Query(query) = statement else {
        return Err(CanonicalizeError::Unsupported(
            "Only SELECT statements are supported".to_string(),
        ));
    };
    Ok(single_table_select(query)?.selection.as_ref())
}

fn single_table_select(query: &Query) -> Result<&Select, CanonicalizeError> {
    let SetExpr::Select(select) = query.body.as_ref() else {
        return Err(CanonicalizeError::Unsupported(
            "Set operations are not supported".to_string(),
        ));
    };
    if select.from.len() != 1 {
        return Err(CanonicalizeError::Unsupported(
            "Exactly one table is required".to_string(),
        ));
    }
    if !select.from[0].joins.is_empty() {
        return Err(CanonicalizeError::Unsupported(
            "JOINs not supported".to_string(),
        ));
    }
    if !matches!(select.from[0].relation, TableFactor::Table { .. }) {
        return Err(CanonicalizeError::Unsupported(
            "Subqueries and derived tables not supported".to_string(),
        ));
    }
    check_served_clauses(query, select)?;
    Ok(select)
}

fn check_served_clauses(query: &Query, select: &Select) -> Result<(), CanonicalizeError> {
    let Query {
        with,
        body: _,
        order_by: _,
        limit_clause,
        fetch,
        locks,
        for_clause,
        settings,
        format_clause,
        pipe_operators,
    } = query;
    let Select {
        select_token: _,
        optimizer_hints,
        distinct,
        select_modifiers,
        top,
        top_before_distinct: _,
        projection: _,
        exclude,
        into,
        from: _,
        lateral_views,
        prewhere,
        selection: _,
        connect_by,
        group_by: _,
        cluster_by,
        distribute_by,
        sort_by,
        having: _,
        named_window,
        qualify,
        window_before_qualify: _,
        value_table_mode,
        flavor: _,
    } = select;

    let deduplicating = !matches!(distinct, None | Some(Distinct::All));
    for (present, clause) in [
        (with.is_some(), "WITH"),
        (deduplicating, "DISTINCT"),
        (
            limit_clause.is_some(),
            limit_clause_name(limit_clause.as_ref()),
        ),
        (fetch.is_some(), "FETCH"),
        (!locks.is_empty(), "FOR UPDATE or FOR SHARE"),
        (for_clause.is_some(), "FOR XML or FOR JSON"),
        (settings.is_some(), "SETTINGS"),
        (format_clause.is_some(), "FORMAT"),
        (!pipe_operators.is_empty(), "pipe operators"),
        (!optimizer_hints.is_empty(), "optimizer hints"),
        (
            select_modifiers
                .as_ref()
                .is_some_and(SelectModifiers::is_any_set),
            "SELECT modifiers",
        ),
        (top.is_some(), "TOP"),
        (exclude.is_some(), "EXCLUDE"),
        (into.is_some(), "INTO"),
        (!lateral_views.is_empty(), "LATERAL VIEW"),
        (prewhere.is_some(), "PREWHERE"),
        (!connect_by.is_empty(), "CONNECT BY"),
        (!cluster_by.is_empty(), "CLUSTER BY"),
        (!distribute_by.is_empty(), "DISTRIBUTE BY"),
        (!sort_by.is_empty(), "SORT BY"),
        (!named_window.is_empty(), "WINDOW"),
        (qualify.is_some(), "QUALIFY"),
        (
            value_table_mode.is_some(),
            "SELECT AS VALUE or SELECT AS STRUCT",
        ),
    ] {
        if present {
            return Err(CanonicalizeError::Unsupported(format!(
                "{clause} is not supported"
            )));
        }
    }
    Ok(())
}

const fn limit_clause_name(limit: Option<&LimitClause>) -> &'static str {
    match limit {
        Some(LimitClause::LimitOffset {
            limit: None,
            offset,
            limit_by,
        }) => {
            if offset.is_some() {
                "OFFSET"
            } else if limit_by.is_empty() {
                "LIMIT"
            } else {
                "LIMIT BY"
            }
        }
        None | Some(LimitClause::LimitOffset { .. } | LimitClause::OffsetCommaLimit { .. }) => {
            "LIMIT"
        }
    }
}

fn render_residual<C: SemanticContext>(
    residual: &Expr,
    depth: usize,
    tight_parent: bool,
    context: &RenderContext<'_, C>,
    evidence: &RefCell<&mut C>,
) -> Result<String, CanonicalizeError> {
    let mut evidence = evidence.borrow_mut();
    let residual_facts = if context.canonicalizer.type_keywords_are_synonyms {
        evaluate_with_facts(
            residual,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut **evidence,
            &Guarantees::new(),
            semantic_settings(),
        )?
    } else {
        evaluate_with_facts(
            residual,
            &AnsiDialect {},
            &(),
            &mut **evidence,
            &Guarantees::new(),
            semantic_settings(),
        )?
    };
    let residual_evidence = RefCell::new(&mut **evidence);
    let residual_context = RenderContext {
        canonicalizer: context.canonicalizer,
        rendering: Rendering::Semantic {
            evidence: &residual_evidence,
            facts: Some(residual_facts.occurrences()),
        },
        in_projection: context.in_projection,
        site: context.site,
    };
    normalize_expr_inner(residual, depth, tight_parent, &residual_context)
}

fn builtin_comparison<C: SemanticContext>(
    expression: &Expr,
    operator: &BinaryOperator,
    operand_type: Option<&Type<C::Type>>,
    evidence: &mut C,
) -> Result<bool, CanonicalizeError> {
    let Some(resolution) = evidence.operator_coercions(expression)? else {
        return Ok(false);
    };
    if resolution.left.as_ref().is_some_and(|conversion| {
        !conversion.steps.is_empty() || Some(&conversion.target) != operand_type
    }) || resolution.right.as_ref().is_some_and(|conversion| {
        !conversion.steps.is_empty() || Some(&conversion.target) != operand_type
    }) {
        return Ok(false);
    }
    Ok(evidence
        .operator(&resolution.operator)?
        .is_some_and(|description| {
            description.builtin.as_ref() == Some(operator)
                && description.returns == Type::Builtin(BuiltinType::Boolean)
        }))
}

fn closed_range<C: SemanticContext>(
    children: &[&Expr],
    semantic: &SemanticFacts<'_, C>,
) -> Result<Option<Expr>, CanonicalizeError> {
    let facts = semantic.facts;
    for (first_index, first) in children.iter().enumerate() {
        let Expr::BinaryOp {
            left: subject,
            op: first_operator,
            right: bound,
        } = first
        else {
            continue;
        };
        if !matches!(first_operator, BinaryOperator::GtEq | BinaryOperator::LtEq) {
            continue;
        }
        let Some((subject_facts, bound_facts)) = facts.get(subject).zip(facts.get(bound)) else {
            continue;
        };
        if !matches!(subject_facts.base().ty(), Some(Type::Builtin(_)))
            || subject_facts.base().ty() != bound_facts.base().ty()
            || bound_facts.base().constant().is_none()
        {
            continue;
        }
        for (second_index, second) in children.iter().enumerate().skip(first_index + 1) {
            let Expr::BinaryOp {
                left,
                op: second_operator,
                right,
            } = second
            else {
                continue;
            };
            if left != subject
                || right != bound
                || !matches!(
                    (first_operator, second_operator),
                    (BinaryOperator::GtEq, BinaryOperator::LtEq)
                        | (BinaryOperator::LtEq, BinaryOperator::GtEq)
                )
                || [*first, *second].iter().any(|expression| {
                    facts.get(expression).is_none_or(|node| {
                        node.base().may_raise() || node.volatility() == Volatility::Volatile
                    })
                })
            {
                continue;
            }
            let mut evidence = semantic.evidence.borrow_mut();
            if !builtin_comparison(
                first,
                first_operator,
                subject_facts.base().ty(),
                &mut **evidence,
            )? || !builtin_comparison(
                second,
                second_operator,
                subject_facts.base().ty(),
                &mut **evidence,
            )? {
                continue;
            }
            let equality = Expr::BinaryOp {
                left: subject.clone(),
                op: BinaryOperator::Eq,
                right: bound.clone(),
            };
            if !builtin_comparison(
                &equality,
                &BinaryOperator::Eq,
                subject_facts.base().ty(),
                &mut **evidence,
            )? {
                continue;
            }
            let retained = children[..first_index]
                .iter()
                .map(|child| (*child).clone())
                .chain(core::iter::once(equality))
                .chain(
                    children[first_index + 1..]
                        .iter()
                        .enumerate()
                        .filter(|(index, _)| index + first_index + 1 != second_index)
                        .map(|(_, child)| (*child).clone()),
                );
            return Ok(retained.reduce(|left, right| Expr::BinaryOp {
                left: Box::new(left),
                op: BinaryOperator::And,
                right: Box::new(right),
            }));
        }
    }
    Ok(None)
}

#[cfg_attr(feature = "std", recursive::recursive)]
fn write_chain_grouping(
    expression: &Expr,
    operator: &BinaryOperator,
    separator: &str,
    children: &[(&Expr, String)],
    output: &mut String,
) -> usize {
    if let Expr::BinaryOp { left, op, right } = unnest(expression)
        && op == operator
    {
        output.push('(');
        let consumed = write_chain_grouping(left, operator, separator, children, output);
        output.push_str(separator);
        let remaining =
            write_chain_grouping(right, operator, separator, &children[consumed..], output);
        output.push(')');
        consumed + remaining
    } else {
        output.push_str(&children[0].1);
        1
    }
}

fn semantic_settings() -> EvaluationSettings {
    EvaluationSettings {
        chain_readings: false,
        ..EvaluationSettings::default()
    }
}

fn boolean_outcome_text(outcomes: Outcomes, site: Site) -> Option<&'static str> {
    match site {
        Site::Value if outcomes == Outcomes::TRUE => Some("true"),
        Site::Value if outcomes == Outcomes::FALSE => Some("false"),
        Site::Filter if !outcomes.truth && !outcomes.is_empty() => Some("false"),
        Site::Filter if outcomes == Outcomes::TRUE => Some("true"),
        Site::Check if !outcomes.falsity && !outcomes.is_empty() => Some("true"),
        Site::Check if outcomes == Outcomes::FALSE => Some("false"),
        _ => None,
    }
}

fn semantic_chain<'expression, C: SemanticContext>(
    expression: &'expression Expr,
    operator: &BinaryOperator,
    depth: usize,
    tight_parent: bool,
    context: &RenderContext<'_, C>,
    supplied_readings: Option<ChainReadings<'expression, C::Reference, C::Type>>,
    semantic: &SemanticFacts<'_, C>,
) -> Result<String, CanonicalizeError> {
    let facts = semantic.facts;
    let children = collect_flat_children(expression, operator);
    if *operator == BinaryOperator::And
        && let Some(residual) = closed_range(&children, semantic)?
    {
        return render_residual(&residual, depth, tight_parent, context, semantic.evidence);
    }
    let mut retained: Vec<(&Expr, String)> = Vec::with_capacity(children.len());
    let mut deduplicated = false;
    for child in children {
        let safe = facts.get(child).is_some_and(|node| {
            !node.base().may_raise() && node.volatility() != Volatility::Volatile
        });
        let text = normalize_expr_inner(child, depth + 1, true, context)?;
        if safe && retained.iter().any(|(_, previous)| *previous == text) {
            deduplicated = true;
        } else {
            retained.push((child, text));
        }
    }
    if retained.len() == 1 {
        return normalize_expr_inner(retained[0].0, depth, tight_parent, context);
    }
    let conjunction = *operator == BinaryOperator::And;
    let peer_outcomes = match (conjunction, context.site) {
        (true, Site::Filter) => Outcomes::TRUE,
        (true, _) => Outcomes::NOT_FALSE,
        (false, Site::Check) => Outcomes::FALSE,
        (false, _) => Outcomes::NOT_TRUE,
    };
    let mut occurrences: Vec<_> = retained.iter().map(|(child, _)| *child).collect();
    let deferred_root = supplied_readings.is_some();
    let mut readings = supplied_readings.unwrap_or_else(|| {
        ChainReadings::new(
            &occurrences,
            conjunction,
            &Guarantees::new(),
            facts,
            semantic_settings(),
        )
    });
    if deduplicated {
        readings.retain(&occurrences);
    }
    let mut evidence = semantic.evidence.borrow_mut();
    let mut changed = deduplicated;
    while retained.len() > 1 {
        let mut candidate = None;
        for (index, (child, _)) in retained.iter().enumerate() {
            if facts.get(child).is_none_or(|node| {
                node.base().may_raise() || node.volatility() == Volatility::Volatile
            }) {
                continue;
            }
            let reading = if context.canonicalizer.type_keywords_are_synonyms {
                readings.read(
                    child,
                    peer_outcomes,
                    &PostgreSqlDialect {},
                    &PostgreSqlOptions::default(),
                    &mut **evidence,
                )?
            } else {
                readings.read(child, peer_outcomes, &AnsiDialect {}, &(), &mut **evidence)?
            };
            let implied = reading.is_some_and(|reading| {
                let outcomes = reading.outcomes();
                !outcomes.is_empty()
                    && !reading.may_raise()
                    && match (conjunction, context.site) {
                        (true, Site::Check) => !outcomes.falsity,
                        (false, Site::Filter) => !outcomes.truth,
                        (true, _) => outcomes == Outcomes::TRUE,
                        (false, _) => outcomes == Outcomes::FALSE,
                    }
            });
            if implied {
                candidate = Some(index);
                break;
            }
        }
        let Some(candidate) = candidate else {
            break;
        };
        retained.remove(candidate);
        occurrences.remove(candidate);
        readings.retain(&occurrences);
        changed = true;
    }
    if retained.len() == 1 {
        drop(evidence);
        return normalize_expr_inner(retained[0].0, depth, tight_parent, context);
    }
    if (changed || deferred_root)
        && retained.iter().all(|(child, _)| {
            facts
                .get(child)
                .is_some_and(|node| node.volatility() != Volatility::Volatile)
        })
    {
        let original = if !changed && deferred_root {
            if context.canonicalizer.type_keywords_are_synonyms {
                readings.original_fact(
                    &PostgreSqlDialect {},
                    &PostgreSqlOptions::default(),
                    &mut **evidence,
                )?
            } else {
                readings.original_fact(&AnsiDialect {}, &(), &mut **evidence)?
            }
        } else {
            None
        };
        let refreshed;
        let value = if let Some(original) = &original {
            original.base()
        } else {
            refreshed = if context.canonicalizer.type_keywords_are_synonyms {
                readings.evaluate(
                    &PostgreSqlDialect {},
                    &PostgreSqlOptions::default(),
                    &mut **evidence,
                )?
            } else {
                readings.evaluate(&AnsiDialect {}, &(), &mut **evidence)?
            };
            &refreshed
        };
        if !value.may_raise()
            && original
                .as_ref()
                .is_none_or(|node| node.volatility() != Volatility::Volatile)
        {
            if let Some(text) = boolean_outcome_text(value.outcomes(), context.site) {
                return Ok(text.to_string());
            }
            if value.outcomes() == Outcomes::NULL
                && let Some(text) =
                    evaluated_constant_text(value, &**evidence, depth, ShowType::IfNeeded, context)?
            {
                return Ok(text);
            }
        }
    }
    drop(evidence);
    let separator = if conjunction { " AND " } else { " OR " };
    let length = retained.iter().map(|(_, text)| text.len()).sum::<usize>()
        + (separator.len() + 2) * (retained.len() - 1);
    let mut text = String::with_capacity(length);
    if !changed {
        write_chain_grouping(expression, operator, separator, &retained, &mut text);
        return Ok(text);
    }
    for _ in 1..retained.len() {
        text.push('(');
    }
    for (index, (_, child)) in retained.iter().enumerate() {
        if index != 0 {
            text.push_str(separator);
        }
        text.push_str(child);
        if index != 0 {
            text.push(')');
        }
    }
    Ok(text)
}

fn boolean_rewrite<C: SemanticContext>(
    expression: &Expr,
    depth: usize,
    tight_parent: bool,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let Some(semantic) = context.semantic_facts() else {
        return Ok(None);
    };
    let facts = semantic.facts;
    if let Expr::BinaryOp {
        op: operator @ (BinaryOperator::And | BinaryOperator::Or),
        ..
    } = expression
    {
        return semantic_chain(
            expression,
            operator,
            depth,
            tight_parent,
            context,
            None,
            &semantic,
        )
        .map(Some);
    }
    if let Expr::UnaryOp {
        op: UnaryOperator::Not,
        expr,
    } = expression
        && let comparison @ Expr::BinaryOp { left, right, .. } = unnest(expr)
    {
        let resolution = {
            let mut evidence = semantic.evidence.borrow_mut();
            if let Some(coercions) = evidence.operator_coercions(comparison)?
                && let Some(description) = evidence.operator(&coercions.operator)?
                && let Some(negator) = description.negator
                && let Some(operator) = evidence.operator_spelling(&negator)?
            {
                Some((coercions, operator.to_string()))
            } else {
                None
            }
        };
        if let Some((coercions, operator)) = resolution {
            let operands = RenderContext {
                site: Site::Value,
                ..*context
            };
            return comparison_text(left, &operator, right, Some(&coercions), depth, &operands);
        }
    }
    let replacement = match expression {
        Expr::Function(function)
            if context.site != Site::Value
                && is_plain_call(function)
                && matches!(function.name.0.as_slice(), [part] if part.as_ident().is_some_and(|name| name.quote_style.is_none() && name.value.eq_ignore_ascii_case("coalesce"))) =>
        {
            let FunctionArguments::List(arguments) = &function.args else {
                return Ok(None);
            };
            let [
                FunctionArg::Unnamed(FunctionArgExpr::Expr(operand)),
                FunctionArg::Unnamed(FunctionArgExpr::Expr(fallback)),
            ] = arguments.args.as_slice()
            else {
                return Ok(None);
            };
            if arguments.duplicate_treatment.is_some() || !arguments.clauses.is_empty() {
                return Ok(None);
            }
            let Some(fallback_facts) = facts.get(fallback) else {
                return Ok(None);
            };
            if fallback_facts.base().may_raise()
                || fallback_facts.volatility() == Volatility::Volatile
                || fallback_facts.base().constant()
                    != Some(&PgValue::Boolean(context.site == Site::Check))
                || facts.get(operand).and_then(|node| node.base().ty())
                    != Some(&Type::Builtin(BuiltinType::Boolean))
            {
                return Ok(None);
            }
            let mut evidence = semantic.evidence.borrow_mut();
            let Some(resolution) =
                evidence.common_type(CommonTypeKind::Coalesce, &[operand, fallback])?
            else {
                return Ok(None);
            };
            if resolution.target != Type::Builtin(BuiltinType::Boolean)
                || resolution.inputs.len() != 2
                || resolution.inputs.iter().any(|conversion| {
                    !conversion.steps.is_empty()
                        || conversion.target != Type::Builtin(BuiltinType::Boolean)
                })
            {
                return Ok(None);
            }
            Some((operand, false))
        }
        Expr::IsTrue(operand) if context.site == Site::Filter => Some((&**operand, false)),
        Expr::IsFalse(operand) if context.site == Site::Filter => Some((&**operand, true)),
        Expr::IsNotFalse(operand) if context.site == Site::Check => Some((&**operand, false)),
        Expr::IsNotTrue(operand) if context.site == Site::Check => Some((&**operand, true)),
        Expr::BinaryOp { left, op, right }
            if matches!(op, BinaryOperator::Eq | BinaryOperator::NotEq) =>
        {
            let replacement = [
                (left.as_ref(), right.as_ref()),
                (right.as_ref(), left.as_ref()),
            ]
            .into_iter()
            .find_map(|(operand, constant)| {
                let constant_facts = facts.get(constant)?;
                if constant_facts.volatility() == Volatility::Volatile {
                    return None;
                }
                let constant = constant_facts.base();
                let PgValue::Boolean(value) = constant.constant()? else {
                    return None;
                };
                if constant.may_raise()
                    || facts.get(operand)?.base().ty() != Some(&Type::Builtin(BuiltinType::Boolean))
                {
                    return None;
                }
                Some((operand, *value == matches!(op, BinaryOperator::NotEq)))
            });
            if replacement.is_none() {
                return Ok(None);
            }
            let mut evidence = semantic.evidence.borrow_mut();
            let Some(coercions) = evidence.operator_coercions(expression)? else {
                return Ok(None);
            };
            if coercions.left.is_some() || coercions.right.is_some() {
                return Ok(None);
            }
            let Some(description) = evidence.operator(&coercions.operator)? else {
                return Ok(None);
            };
            if description.builtin.as_ref() != Some(op) {
                return Ok(None);
            }
            replacement
        }
        _ => None,
    };
    let Some((operand, negated)) = replacement else {
        return Ok(None);
    };
    if facts.get(operand).and_then(|node| node.base().ty())
        != Some(&Type::Builtin(BuiltinType::Boolean))
    {
        return Ok(None);
    }
    let operand_context = RenderContext {
        site: if negated {
            context.site.negated()
        } else {
            context.site
        },
        ..*context
    };
    let text = normalize_expr_inner(
        operand,
        depth + 1,
        negated || tight_parent,
        &operand_context,
    )?;
    Ok(Some(if negated {
        if tight_parent {
            format!("(NOT {text})")
        } else {
            format!("NOT {text}")
        }
    } else {
        text
    }))
}

fn with_expression_facts<C: SemanticContext, Output>(
    expression: &Expr,
    context: &RenderContext<'_, C>,
    render: impl FnOnce(&RenderContext<'_, C>) -> Result<Output, CanonicalizeError>,
) -> Result<Output, CanonicalizeError> {
    let Some(semantic) = context.semantic_facts() else {
        return render(context);
    };
    let facts = semantic.facts;
    if facts.get(expression).is_some() || core::ptr::eq(facts.expression(), expression) {
        return render(context);
    }
    let mut evidence = semantic.evidence.borrow_mut();
    let facts = if context.canonicalizer.type_keywords_are_synonyms {
        evaluate_with_facts(
            expression,
            &PostgreSqlDialect {},
            &PostgreSqlOptions::default(),
            &mut **evidence,
            &Guarantees::new(),
            semantic_settings(),
        )?
    } else {
        evaluate_with_facts(
            expression,
            &AnsiDialect {},
            &(),
            &mut **evidence,
            &Guarantees::new(),
            semantic_settings(),
        )?
    };
    let scoped_evidence = RefCell::new(&mut **evidence);
    render(&RenderContext {
        canonicalizer: context.canonicalizer,
        rendering: Rendering::Semantic {
            evidence: &scoped_evidence,
            facts: Some(facts.occurrences()),
        },
        in_projection: context.in_projection,
        site: context.site,
    })
}

/// Spells `expr` canonically. Every recursion of the renderer passes through here, so with `std`
/// this is where the stack grows when deep nesting would otherwise exhaust it.
#[cfg_attr(feature = "std", recursive::recursive)]
fn normalize_expr_inner<C: SemanticContext>(
    expr: &Expr,
    depth: usize,
    tight_parent: bool,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    if depth > MAX_EXPR_DEPTH {
        return Err(CanonicalizeError::TooDeep {
            limit: MAX_EXPR_DEPTH,
        });
    }
    with_expression_facts(expr, context, |context| {
        normalize_expr_evaluated(expr, depth, tight_parent, context)
    })
}

fn normalize_expr_evaluated<C: SemanticContext>(
    expr: &Expr,
    depth: usize,
    tight_parent: bool,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    if let Some(text) = domain_literal_text(expr, depth, context)? {
        return Ok(text);
    }
    if is_literal_cast(expr, context)
        && let Some(mut evidence) = context.evidence()
        && evidence.stores_constant(expr)?
    {
        let value = evaluate_operand(expr, &mut **evidence, context)?;
        if value.ty().is_none() || (value.constant().is_none() && !value.is_always_null()) {
            return Err(refused(
                "a stored constant without a proved value and exact type",
            ));
        }
        if let Some(text) =
            evaluated_constant_text(&value, &**evidence, depth, ShowType::IfNeeded, context)?
        {
            return Ok(text);
        }
    }
    if let Some(node) = context.facts().and_then(|facts| facts.get(expr))
        && !node.base().may_raise()
        && node.volatility() != Volatility::Volatile
    {
        let value = node.base();
        if value.ty() == Some(&Type::Builtin(BuiltinType::Boolean)) {
            let outcomes = value.outcomes();
            let constant = boolean_outcome_text(outcomes, context.site);
            if let Some(constant) = constant {
                return Ok(constant.to_string());
            }
            if outcomes == Outcomes::NULL
                && let Some(evidence) = context.evidence()
                && let Some(text) =
                    evaluated_constant_text(value, &**evidence, depth, ShowType::IfNeeded, context)?
            {
                return Ok(text);
            }
        } else if !is_literal(expr, context)
            && !matches!(expr, Expr::Collate { .. } | Expr::Nested(_))
            && node.volatility() == Volatility::Immutable
            && (is_literal_cast(expr, context)
                || (matches!(value.constant(), Some(PgValue::Array(_)))
                    && !has_explicit_collation(expr))
                || matches!(value.ty(), Some(Type::Builtin(target)) if target.collation().is_none()))
            && let Some(evidence) = context.evidence()
            && let Some(text) =
                evaluated_constant_text(value, &**evidence, depth, ShowType::IfNeeded, context)?
        {
            return Ok(text);
        }
    }
    if let Expr::Array(constructor) = expr
        && let Some(conversions) = context.facts().and_then(|facts| facts.pushed_cast(expr))
    {
        return array_constructor_text(
            constructor
                .elem
                .iter()
                .zip(conversions.iter().map(Option::as_ref)),
            None,
            true,
            constructor.named,
            depth + 1,
            context,
        )?
        .ok_or_else(|| refused("an unspellable pushed constructor conversion"));
    }

    if let Some(text) = boolean_rewrite(expr, depth, tight_parent, context)? {
        return Ok(text);
    }

    if matches!(expr, Expr::Identifier(_) | Expr::CompoundIdentifier(_))
        && let Some(evidence) = context.evidence()
        && let Some(parts) = evidence.column_reference(expr)?
    {
        if parts.is_empty() {
            return Err(CanonicalizeError::Unsupported(
                "A proved column reference must be nonempty".to_string(),
            ));
        }
        return qualified_name_text(parts.iter(), NamePlace::Operand, context);
    }

    if let Expr::Cast {
        kind: CastKind::Cast | CastKind::DoubleColon,
        expr: operand,
        format: None,
        ..
    } = expr
        && context
            .facts()
            .and_then(|facts| facts.get(expr))
            .is_some_and(|node| node.identity_cast())
    {
        return normalize_expr_inner(operand, depth + 1, tight_parent, context);
    }

    let operands = RenderContext {
        canonicalizer: context.canonicalizer,
        rendering: context.rendering,
        in_projection: context.in_projection,
        site: match expr {
            Expr::Nested(_)
            | Expr::BinaryOp {
                op: BinaryOperator::And | BinaryOperator::Or,
                ..
            } => context.site,
            Expr::UnaryOp {
                op: UnaryOperator::Not,
                ..
            } => context.site.negated(),
            _ => Site::Value,
        },
    };
    let context = &operands;

    if let Expr::In {
        expr: subject,
        target: InTarget::List(list),
        negated,
        global: false,
    } = expr
        && let Some(membership) = context
            .evidence()
            .map(|mut evidence| evidence.membership_coercions(expr))
            .transpose()?
            .flatten()
        && let Some((text, encloses)) =
            membership_text(subject, list, *negated, &membership, depth, context)?
    {
        return Ok(if tight_parent && !encloses {
            format!("({text})")
        } else {
            text
        });
    }

    if let Expr::In {
        expr: subject,
        target: InTarget::Subquery(subquery),
        negated,
        global: false,
    } = expr
        && let Some(coercions) = context
            .evidence()
            .map(|mut evidence| evidence.quantified_coercions(expr))
            .transpose()?
            .flatten()
    {
        if let QuantifiedCoercions::Scalar {
            comparison,
            elements,
            array,
        } = &coercions
            && (!matches!(elements, QuantifiedElements::Whole)
                || array.is_some()
                || comparison.right.is_some())
        {
            return Err(refused(
                "a conversion of subquery membership rows or an array",
            ));
        }
        if let Some(subject) = tested_operand_text(subject, Some(&coercions), true, depth, context)?
        {
            let subquery = subquery_text(subquery, depth, false, context)?;
            let text = if *negated {
                format!("NOT ({subject} IN ({subquery}))")
            } else {
                format!("{subject} IN ({subquery})")
            };
            return Ok(if tight_parent {
                format!("({text})")
            } else {
                text
            });
        }
    }

    if let Expr::Like {
        negated,
        any,
        expr: subject,
        pattern,
        escape_char: escape,
    }
    | Expr::ILike {
        negated,
        any,
        expr: subject,
        pattern,
        escape_char: escape,
    } = expr
        && let Some(coercions) = context
            .evidence()
            .map(|mut evidence| evidence.pattern_coercions(expr))
            .transpose()?
            .flatten()
    {
        if *any {
            return Err(CanonicalizeError::Unsupported(
                "LIKE ANY has no PostgreSQL operator form".to_string(),
            ));
        }
        let operator = match (matches!(expr, Expr::Like { .. }), *negated) {
            (true, false) => "~~",
            (true, true) => "!~~",
            (false, false) => "~~*",
            (false, true) => "!~~*",
        };
        let shape = PatternShape {
            subject,
            operator,
            pattern,
            escape: escape.as_deref(),
            escape_function: "like_escape",
            always_escaped: false,
        };
        if let Some(text) = pattern_text(&shape, &coercions, depth, context)? {
            return Ok(text);
        }
    }

    if let Expr::SimilarTo {
        negated,
        expr: subject,
        pattern,
        escape_char: escape,
    } = expr
        && let Some(coercions) = context
            .evidence()
            .map(|mut evidence| evidence.pattern_coercions(expr))
            .transpose()?
            .flatten()
    {
        let shape = PatternShape {
            subject,
            operator: if *negated { "!~" } else { "~" },
            pattern,
            escape: escape.as_deref(),
            escape_function: "similar_to_escape",
            always_escaped: true,
        };
        if let Some(text) = pattern_text(&shape, &coercions, depth, context)? {
            return Ok(text);
        }
    }

    if let Expr::Between {
        expr: subject,
        negated,
        low,
        high,
    } = expr
        && let Some(range) = context
            .evidence()
            .map(|mut evidence| evidence.range_coercions(expr))
            .transpose()?
            .flatten()
    {
        let (low_operator, joiner, high_operator) = if *negated {
            ("<", "OR", ">")
        } else {
            (">=", "AND", "<=")
        };
        if let Some(low) =
            comparison_text(subject, low_operator, low, Some(&range.low), depth, context)?
            && let Some(high) = comparison_text(
                subject,
                high_operator,
                high,
                Some(&range.high),
                depth,
                context,
            )?
        {
            return Ok(format!("({low} {joiner} {high})"));
        }
    }

    let text = match expr {
        Expr::BinaryOp { left, op, right } => {
            if context.is_semantic()
                && let Some(text) = row_comparison_text(expr, depth, context)?
            {
                text
            } else if context.is_semantic() {
                let operator = operator_text(op)?;
                let coercions = if matches!(op, BinaryOperator::And | BinaryOperator::Or) {
                    None
                } else {
                    context
                        .evidence()
                        .map(|mut evidence| evidence.operator_coercions(expr))
                        .transpose()?
                        .flatten()
                };
                binary_text(left, operator, right, coercions.as_ref(), depth, context)?
            } else if matches!(op, BinaryOperator::And | BinaryOperator::Or) {
                let mut children = collect_flat_children(left, op);
                children.extend(collect_flat_children(right, op));
                let mut child_text: Vec<String> = children
                    .iter()
                    .map(|child| normalize_expr_inner(child, depth + 1, false, context))
                    .collect::<Result<_, _>>()?;
                child_text.sort();
                // One level of parentheses around the whole chain keeps reading it back
                // within the parser's recursion limit however long the chain is.
                let operator = operator_text(op)?;
                let length = child_text.iter().map(String::len).sum::<usize>()
                    + (child_text.len() - 1) * (operator.len() + 2)
                    + 2;
                let mut text = String::with_capacity(length);
                text.push('(');
                for (index, child) in child_text.iter().enumerate() {
                    if index > 0 {
                        text.push(' ');
                        text.push_str(operator);
                        text.push(' ');
                    }
                    text.push_str(child);
                }
                text.push(')');
                text
            } else {
                let operator = operator_text(op)?;
                let order = operand_order(op, context);
                infix_text(left, operator, right, order, depth, context)?
            }
        }
        Expr::IsDistinctFrom(left, right) => {
            let order = OperandOrder::Compared;
            infix_text(left, "IS DISTINCT FROM", right, order, depth, context)?
        }
        Expr::IsNotDistinctFrom(left, right) => {
            let order = OperandOrder::Compared;
            infix_text(left, "IS NOT DISTINCT FROM", right, order, depth, context)?
        }
        Expr::UnaryOp { op, expr } => format!(
            "{} {}",
            unary_operator_text(op)?,
            normalize_expr_inner(expr, depth + 1, true, context)?
        ),
        Expr::IsNull { expr, .. } => postfix_text(expr, "IS NULL", depth, context)?,
        Expr::IsNotNull { expr, .. } => postfix_text(expr, "IS NOT NULL", depth, context)?,
        Expr::IsTrue(operand) => postfix_text(operand, "IS TRUE", depth, context)?,
        Expr::IsNotTrue(operand) => postfix_text(operand, "IS NOT TRUE", depth, context)?,
        Expr::IsFalse(operand) => postfix_text(operand, "IS FALSE", depth, context)?,
        Expr::IsNotFalse(operand) => postfix_text(operand, "IS NOT FALSE", depth, context)?,
        Expr::IsUnknown(operand) => postfix_text(operand, "IS UNKNOWN", depth, context)?,
        Expr::IsNotUnknown(operand) => postfix_text(operand, "IS NOT UNKNOWN", depth, context)?,
        Expr::IsJson {
            expr,
            kind,
            unique_keys,
            negated,
        } => {
            let not = if *negated { "NOT " } else { "" };
            let mut suffix = format!("IS {not}JSON");
            if let Some(kind) = kind {
                suffix.push_str(&format!(" {kind}"));
            }
            if let Some(unique_keys) = unique_keys {
                suffix.push_str(&format!(" {unique_keys}"));
            }
            postfix_text(expr, &suffix, depth, context)?
        }
        Expr::IsNormalized {
            expr,
            form,
            negated,
        } => {
            let not = if *negated { "NOT " } else { "" };
            let suffix = form.as_ref().map_or_else(
                || format!("IS {not}NORMALIZED"),
                |form| format!("IS {not}{form} NORMALIZED"),
            );
            postfix_text(expr, &suffix, depth, context)?
        }
        Expr::In {
            expr,
            target,
            negated,
            global,
        } => {
            let modifiers = membership_modifiers(*global, *negated);
            match target {
                InTarget::List(list) => {
                    let mut items: Vec<String> = list
                        .iter()
                        .map(|item| normalize_expr_inner(item, depth + 1, true, context))
                        .collect::<Result<_, _>>()?;
                    if !context.is_semantic() {
                        items.sort();
                        open_list(&mut items, context);
                    }
                    let mut text = format!(
                        "{} {modifiers}IN (",
                        normalize_expr_inner(expr, depth + 1, true, context)?
                    );
                    for (index, item) in items.iter().enumerate() {
                        if index > 0 {
                            text.push_str(", ");
                        }
                        text.push_str(item);
                    }
                    text.push(')');
                    text
                }
                InTarget::Subquery(subquery) => format!(
                    "{} {modifiers}IN ({})",
                    normalize_expr_inner(expr, depth + 1, true, context)?,
                    subquery_text(subquery, depth, false, context)?
                ),
                InTarget::Table { name, args } => {
                    let mut text = format!(
                        "{} {modifiers}IN {}",
                        normalize_expr_inner(expr, depth + 1, true, context)?,
                        object_name_text(name, NamePlace::Operand, context)?
                    );
                    if let Some(args) = args {
                        text.push('(');
                        append_function_args(&mut text, args, None, depth, context)?;
                        text.push(')');
                    }
                    text
                }
                InTarget::Unnest(_) => return Err(refused("IN UNNEST")),
            }
        }
        Expr::Exists { subquery, negated } => {
            let not = if *negated { "NOT " } else { "" };
            format!(
                "{not}EXISTS ({})",
                subquery_text(subquery, depth, false, context)?
            )
        }
        Expr::Subquery(query) => format!("({})", subquery_text(query, depth, true, context)?),
        Expr::Between {
            expr,
            low,
            high,
            negated,
        } => {
            let not = if *negated { "NOT " } else { "" };
            format!(
                "{} {not}BETWEEN {} AND {}",
                normalize_expr_inner(expr, depth + 1, true, context)?,
                normalize_expr_inner(low, depth + 1, true, context)?,
                normalize_expr_inner(high, depth + 1, true, context)?
            )
        }
        Expr::Like {
            negated,
            any,
            expr,
            pattern,
            escape_char,
        } => {
            let operator = match_operator(*negated, "LIKE");
            let escape = escape_char.as_deref();
            pattern_match_text(expr, &operator, *any, pattern, escape, depth, context)?
        }
        Expr::ILike {
            negated,
            any,
            expr,
            pattern,
            escape_char,
        } => {
            let operator = match_operator(*negated, "ILIKE");
            let escape = escape_char.as_deref();
            pattern_match_text(expr, &operator, *any, pattern, escape, depth, context)?
        }
        Expr::SimilarTo {
            negated,
            expr,
            pattern,
            escape_char,
        } => {
            let operator = match_operator(*negated, "SIMILAR TO");
            let escape = escape_char.as_deref();
            pattern_match_text(expr, &operator, false, pattern, escape, depth, context)?
        }
        // `REGEXP` and `RLIKE` are one operator. `RLIKE` is the spelling every dialect reads
        // back as it, because SQLite reads `REGEXP` as an operator of its own.
        Expr::RLike {
            negated,
            expr,
            pattern,
            regexp: _,
        } => {
            let operator = match_operator(*negated, "RLIKE");
            pattern_match_text(expr, &operator, false, pattern, None, depth, context)?
        }
        // `SOME` and `ANY` are one quantifier.
        Expr::AnyOp {
            left,
            compare_op,
            right,
            is_some: _,
        } => quantified_text(expr, left, compare_op, "ANY", right, depth, context)?,
        Expr::AllOp {
            left,
            compare_op,
            right,
        } => quantified_text(expr, left, compare_op, "ALL", right, depth, context)?,
        Expr::MemberOf(member) => format!(
            "{} MEMBER OF({})",
            normalize_expr_inner(&member.value, depth + 1, true, context)?,
            normalize_expr_inner(&member.array, depth + 1, false, context)?
        ),
        Expr::AtTimeZone {
            timestamp,
            time_zone,
        } => format!(
            "{} AT TIME ZONE {}",
            normalize_expr_inner(timestamp, depth + 1, true, context)?,
            normalize_expr_inner(time_zone, depth + 1, true, context)?
        ),
        // A collation name is kept as written, because whether it is case sensitive differs
        // by dialect and by server.
        Expr::Collate { expr, collation } => format!(
            "{} COLLATE {collation}",
            normalize_expr_inner(expr, depth + 1, true, context)?
        ),
        Expr::MatchAgainst {
            columns,
            match_value,
            opt_search_modifier,
        } => {
            let columns = columns
                .iter()
                .map(|column| object_name_text(column, NamePlace::Operand, context))
                .collect::<Result<Vec<_>, _>>()?
                .join(", ");
            reject_lossy_quoting(&match_value.value)?;
            let modifier = opt_search_modifier
                .as_ref()
                .map_or_else(String::new, |modifier| format!(" {modifier}"));
            format!(
                "MATCH ({columns}) AGAINST ({}{modifier})",
                match_value.value
            )
        }
        Expr::Nested(inner) => normalize_expr_inner(inner, depth + 1, tight_parent, context)?,
        Expr::Identifier(identifier) => identifier_text(
            identifier,
            context.canonicalizer.folding,
            NamePlace::Operand,
            context,
        )?,
        Expr::CompoundIdentifier(parts) => {
            qualified_name_text(parts.iter(), NamePlace::Operand, context)?
        }
        Expr::Value(value) => {
            reject_lossy_quoting(&value.value)?;
            format!("{}", value.value)
        }
        // sqlparser reads `:` as a JSON path even in dialects without one, and can build a
        // tree its printer spells with another grouping.
        Expr::JsonAccess { .. } => {
            return Err(CanonicalizeError::Unsupported(
                "JSON path access is not supported".to_string(),
            ));
        }
        Expr::Function(function) => function_text(expr, function, depth, context)?,
        // `x::T` and `CAST(x AS T)` are one cast, and every dialect reads the `CAST` spelling.
        // Databricks `x?::T` is likewise one with `TRY_CAST(x AS T)`.
        Expr::Cast {
            kind,
            expr: operand,
            data_type,
            format,
        } => {
            if format.is_some() {
                return Err(CanonicalizeError::Unsupported(
                    "CAST with FORMAT is not supported".to_string(),
                ));
            }
            if matches!(kind, CastKind::Cast | CastKind::DoubleColon)
                && let Some(text) = resolved_written_cast_text(
                    expr,
                    operand,
                    data_type,
                    depth,
                    tight_parent,
                    context,
                )?
            {
                return Ok(text);
            }
            let keyword = match kind {
                CastKind::Cast | CastKind::DoubleColon => "CAST",
                CastKind::TryCast | CastKind::QuestionDoubleColon => "TRY_CAST",
                CastKind::SafeCast => "SAFE_CAST",
            };
            let expr = normalize_expr_inner(operand, depth + 1, false, context)?;
            format!("{keyword}({expr} AS {})", type_text(data_type, context))
        }
        Expr::Convert {
            is_try,
            expr,
            data_type,
            charset,
            target_before_value,
            styles,
        } => {
            // The SQL Server form puts the type first and takes styles.
            if *target_before_value || !styles.is_empty() {
                return Err(CanonicalizeError::Unsupported(
                    "CONVERT with the type first is not supported".to_string(),
                ));
            }
            let target = match (data_type, charset) {
                (Some(data_type), Some(charset)) => {
                    format!(
                        ", {} CHARACTER SET {charset}",
                        type_text(data_type, context)
                    )
                }
                (Some(data_type), None) => format!(", {}", type_text(data_type, context)),
                (None, Some(charset)) => format!(" USING {charset}"),
                (None, None) => {
                    return Err(CanonicalizeError::Unsupported(
                        "CONVERT without a target is not supported".to_string(),
                    ));
                }
            };
            let prefix = if *is_try { "TRY_" } else { "" };
            let expr = normalize_expr_inner(expr, depth + 1, false, context)?;
            format!("{prefix}CONVERT({expr}{target})")
        }
        Expr::Extract {
            field,
            syntax,
            expr,
        } => {
            let expr = normalize_expr_inner(expr, depth + 1, false, context)?;
            match syntax {
                ExtractSyntax::From => format!("EXTRACT({field} FROM {expr})"),
                ExtractSyntax::Comma => format!("EXTRACT({field}, {expr})"),
            }
        }
        Expr::Ceil { expr, field } => rounding_text("CEIL", expr, field, depth, context)?,
        Expr::Floor { expr, field } => rounding_text("FLOOR", expr, field, depth, context)?,
        // `IN` could continue the first operand, so it is enclosed like any operand.
        Expr::Position { expr, r#in } => format!(
            "POSITION({} IN {})",
            normalize_expr_inner(expr, depth + 1, true, context)?,
            normalize_expr_inner(r#in, depth + 1, false, context)?
        ),
        Expr::Substring {
            expr,
            substring_from,
            substring_for,
            special,
            shorthand,
        } => {
            let name = if *shorthand { "SUBSTR" } else { "SUBSTRING" };
            let (from, length) = if *special {
                (", ", ", ")
            } else {
                (" FROM ", " FOR ")
            };
            let mut text = format!(
                "{name}({}",
                normalize_expr_inner(expr, depth + 1, false, context)?
            );
            for (separator, part) in [(from, substring_from), (length, substring_for)] {
                if let Some(part) = part {
                    text.push_str(separator);
                    text.push_str(&normalize_expr_inner(part, depth + 1, false, context)?);
                }
            }
            text.push(')');
            text
        }
        Expr::Trim {
            expr,
            trim_where,
            trim_what,
            trim_characters,
        } => {
            let mut text = String::from("TRIM(");
            if let Some(trim_where) = trim_where {
                text.push_str(&format!("{trim_where} "));
            }
            if let Some(trim_what) = trim_what {
                text.push_str(&normalize_expr_inner(trim_what, depth + 1, false, context)?);
                text.push_str(" FROM ");
            }
            text.push_str(&normalize_expr_inner(expr, depth + 1, false, context)?);
            if let Some(characters) = trim_characters {
                text.push_str(", ");
                text.push_str(&list_text(characters, depth, context)?);
            }
            text.push(')');
            text
        }
        Expr::Overlay {
            expr,
            overlay_what,
            overlay_from,
            overlay_for,
        } => {
            let mut text = format!(
                "OVERLAY({} PLACING {} FROM {}",
                normalize_expr_inner(expr, depth + 1, false, context)?,
                normalize_expr_inner(overlay_what, depth + 1, false, context)?,
                normalize_expr_inner(overlay_from, depth + 1, false, context)?
            );
            if let Some(overlay_for) = overlay_for {
                text.push_str(" FOR ");
                text.push_str(&normalize_expr_inner(
                    overlay_for,
                    depth + 1,
                    false,
                    context,
                )?);
            }
            text.push(')');
            text
        }
        Expr::Case {
            case_token: _,
            end_token: _,
            operand,
            conditions,
            else_result,
        } => {
            let offset = usize::from(else_result.is_some());
            let resolution = if let Some(mut evidence) = context.evidence() {
                let inputs: Vec<&Expr> = else_result
                    .as_deref()
                    .into_iter()
                    .chain(conditions.iter().map(|branch| &branch.result))
                    .collect();
                evidence.common_type(CommonTypeKind::Case, &inputs)?
            } else {
                None
            };
            if resolution
                .as_ref()
                .is_some_and(|proof| proof.inputs.len() != conditions.len() + offset)
            {
                return Err(refused("a common type proof with a different input count"));
            }
            let mut text = String::from("CASE");
            if let Some(operand) = operand {
                text.push(' ');
                text.push_str(&normalize_expr_inner(operand, depth + 1, false, context)?);
            }
            for (position, when) in conditions.iter().enumerate() {
                text.push_str(" WHEN ");
                text.push_str(&normalize_expr_inner(
                    &when.condition,
                    depth + 1,
                    false,
                    context,
                )?);
                text.push_str(" THEN ");
                text.push_str(
                    &coerced_operand_text(
                        &when.result,
                        resolution
                            .as_ref()
                            .map(|proof| &proof.inputs[position + offset]),
                        false,
                        false,
                        depth + 1,
                        context,
                    )?
                    .ok_or_else(|| refused("an unspellable common type conversion"))?,
                );
            }
            // `ELSE NULL` is what a missing `ELSE` yields.
            if let Some(result) = else_result.as_deref()
                && !literal_is(result, KnownLiteral::Null)
            {
                text.push_str(" ELSE ");
                text.push_str(
                    &coerced_operand_text(
                        result,
                        resolution.as_ref().map(|proof| &proof.inputs[0]),
                        false,
                        false,
                        depth + 1,
                        context,
                    )?
                    .ok_or_else(|| refused("an unspellable common type conversion"))?,
                );
            }
            text.push_str(" END");
            text
        }
        Expr::Tuple(items) => format!("({})", list_text(items, depth, context)?),
        Expr::Array(array) => {
            let keyword = if array.named { "ARRAY" } else { "" };
            format!("{keyword}[{}]", list_text(&array.elem, depth, context)?)
        }
        Expr::Interval(interval) => interval_text(interval, depth, context)?,
        Expr::TypedString(typed) => {
            if typed.uses_odbc_syntax {
                return Err(CanonicalizeError::Unsupported(
                    "ODBC escape literals are not supported".to_string(),
                ));
            }
            reject_lossy_quoting(&typed.value.value)?;
            if context.is_semantic() {
                format!(
                    "CAST({} AS {})",
                    typed.value,
                    type_text(&typed.data_type, context)
                )
            } else {
                format!("{} {}", type_text(&typed.data_type, context), typed.value)
            }
        }
        Expr::Prefixed { prefix, value } => format!(
            "{prefix} {}",
            normalize_expr_inner(value, depth + 1, true, context)?
        ),
        Expr::CompoundFieldAccess { root, access_chain } => {
            field_access_text(root, access_chain, depth, context)?
        }
        // Named statically, because printing an unbounded tree can be slow in sqlparser.
        Expr::Struct { .. } => return Err(refused("STRUCT")),
        Expr::Named { .. } => return Err(refused("a named expression")),
        Expr::Dictionary(_) => return Err(refused("a dictionary literal")),
        Expr::Map(_) => return Err(refused("a map literal")),
        Expr::Lambda(_) => return Err(refused("a lambda")),
        Expr::OuterJoin(_) => return Err(refused("the (+) outer join marker")),
        Expr::Prior(_) => return Err(refused("PRIOR")),
        Expr::GroupingSets(_) | Expr::Cube(_) | Expr::Rollup(_) => {
            return Err(refused("a grouping set"));
        }
        Expr::Wildcard(_) | Expr::QualifiedWildcard(..) => return Err(refused("a wildcard")),
    };
    Ok(if tight_parent && !encloses_itself(expr) {
        format!("({text})")
    } else {
        text
    })
}

/// Spells `=` or `<>` between two row constructors of one width as the parser reads it, the `AND`
/// or `OR` of one comparison per field pair in written order, each under its proved conversions.
fn row_comparison_text<C: SemanticContext>(
    occurrence: &Expr,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let Expr::BinaryOp {
        left,
        op: operator @ (BinaryOperator::Eq | BinaryOperator::NotEq),
        right,
    } = occurrence
    else {
        return Ok(None);
    };
    if !context.canonicalizer.rows_compare_by_field {
        return Ok(None);
    }
    let (Some(left), Some(right)) = (row_fields(left), row_fields(right)) else {
        return Ok(None);
    };
    if left.is_empty() || left.len() != right.len() {
        return Ok(None);
    }
    let proofs = context
        .evidence()
        .map(|mut evidence| evidence.row_coercions(occurrence))
        .transpose()?
        .flatten();
    if proofs
        .as_ref()
        .is_some_and(|proofs| proofs.len() != left.len())
    {
        return Err(refused("a row proof without one comparison per field"));
    }
    let separator = if *operator == BinaryOperator::Eq {
        " AND "
    } else {
        " OR "
    };
    let operator = operator_text(operator)?;
    let mut text = "(".repeat(left.len() - 1);
    for (index, (left, right)) in left.into_iter().zip(right).enumerate() {
        let proof = proofs.as_ref().and_then(|proofs| proofs[index].as_ref());
        if index != 0 {
            text.push_str(separator);
        }
        text.push_str(&binary_text(
            left,
            operator,
            right,
            proof,
            depth + 1,
            context,
        )?);
        if index != 0 {
            text.push(')');
        }
    }
    Ok(Some(text))
}

/// Spells `(left operator right)` under the proved conversions, or as written when a conversion
/// has no spelling.
fn binary_text<C: SemanticContext>(
    left: &Expr,
    operator: &str,
    right: &Expr,
    coercions: Option<&OperatorCoercions<C::Operator, C::Cast, C::Type>>,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    match comparison_text(left, operator, right, coercions, depth, context)? {
        Some(text) => Ok(text),
        None => Ok(format!(
            "({} {operator} {})",
            normalize_expr_inner(left, depth + 1, true, context)?,
            normalize_expr_inner(right, depth + 1, true, context)?
        )),
    }
}

/// Spells `(left operator right)` with each operand under its proved conversion.
fn comparison_text<C: SemanticContext>(
    left: &Expr,
    operator: &str,
    right: &Expr,
    coercions: Option<&OperatorCoercions<C::Operator, C::Cast, C::Type>>,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let left = spelled!(coerced_operand_text(
        left,
        coercions.and_then(|proof| proof.left.as_ref()),
        false,
        true,
        depth,
        context
    ));
    let right = spelled!(coerced_operand_text(
        right,
        coercions.and_then(|proof| proof.right.as_ref()),
        false,
        true,
        depth,
        context
    ));
    Ok(Some(format!("({left} {operator} {right})")))
}

/// Spells an operand under its proved conversion. `tight` encloses an operand left as written
/// or a constant that does not enclose itself.
///
/// A conversion goes under the operand's `COLLATE` clauses. Only collatable built-in targets retain them. Catalog targets with an explicit collation refuse the conversion spelling.
/// Explicit plans spell the written cast's target without implicit conversion checks.
fn coerced_operand_text<C: SemanticContext>(
    expr: &Expr,
    conversion: Option<&Coercion<C::Cast, C::Type>>,
    explicit: bool,
    tight: bool,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    with_expression_facts(collated_operand(expr).0, context, |context| {
        coerced_operand_evaluated_text(expr, conversion, explicit, tight, depth, context)
    })
}

fn coerced_operand_evaluated_text<C: SemanticContext>(
    expr: &Expr,
    conversion: Option<&Coercion<C::Cast, C::Type>>,
    explicit: bool,
    tight: bool,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let Some(conversion) = conversion else {
        return normalize_expr_inner(expr, depth + 1, tight, context).map(Some);
    };
    let (operand, collations) = collated_operand(expr);
    let keep_collations = if collations.is_empty() {
        false
    } else {
        match &conversion.target {
            Type::Builtin(target) => target.collation().is_some(),
            Type::Catalog(_) => return Ok(None),
        }
    };
    let depth = depth + collations.len();
    if depth > MAX_EXPR_DEPTH {
        return Err(CanonicalizeError::TooDeep {
            limit: MAX_EXPR_DEPTH,
        });
    }
    let mut steps = conversion.steps.as_slice();
    let constant = if let Expr::Cast {
        expr: written_constructor,
        ..
    } = operand
        && let Some(constructor) = cast_constructor(operand)
        && let Some(facts) = context.facts()
        && !steps.is_empty()
        && let Some(node) = facts.get(operand)
        && node.identity_cast()
        && (has_explicit_collation(operand) || node.base().constant().is_none())
        && let Some(conversions) = facts.pushed_cast(unnest(written_constructor))
    {
        let text = array_constructor_text(
            constructor
                .elem
                .iter()
                .zip(conversions.iter().map(Option::as_ref)),
            Some(conversion),
            true,
            constructor.named,
            depth + 1,
            context,
        )?;
        if text.is_some() {
            steps = &[];
        }
        text
    } else if let Some(mut evidence) = context.evidence()
        && (is_literal(operand, context)
            || context
                .facts()
                .and_then(|facts| facts.get(operand))
                .is_some_and(|node| node.volatility() == Volatility::Immutable)
            || (is_literal_cast(operand, context) && evidence.stores_constant(operand)?))
        && (!has_explicit_collation(operand)
            || matches!(&conversion.target, Type::Builtin(target) if target.collation().is_none()))
    {
        let mut value = evaluate_operand(operand, &mut **evidence, context)?;
        let converted = if (value.constant().is_some() || value.is_always_null())
            && let Some(converted) =
                coerced_constant(value.clone(), Some(conversion), &mut **evidence)?
        {
            evaluated_constant_text(&converted, &**evidence, depth, ShowType::IfNeeded, context)?
        } else {
            None
        };
        if let Some(text) = converted {
            steps = &[];
            Some(text)
        } else if let [
            step @ CoercionStep::LiteralInput { type_name },
            remaining @ ..,
        ] = steps
        {
            value = if remaining.is_empty() && type_name == &conversion.target {
                coerce(&mut **evidence, value, conversion)?
            } else {
                let input = Coercion {
                    target: type_name.clone(),
                    steps: vec![step.clone()],
                };
                coerce(&mut **evidence, value, &input)?
            };
            if value.always_raises() {
                return Ok(None);
            }
            let text =
                evaluated_constant_text(&value, &**evidence, depth, ShowType::IfNeeded, context)?;
            if text.is_some() {
                steps = remaining;
            }
            text
        } else {
            evaluated_constant_text(&value, &**evidence, depth, ShowType::IfNeeded, context)?
        }
    } else {
        None
    };
    let mut text = if steps.is_empty() {
        match constant {
            Some(text) => text,
            None => normalize_expr_inner(operand, depth + 1, tight, context)?,
        }
    } else {
        let target = spelled!(conversion_steps_type_text(
            &conversion.target,
            steps,
            explicit,
            context
        ));
        let operand = match constant {
            Some(text) => text,
            None => normalize_expr_inner(operand, depth + 1, false, context)?,
        };
        format!("CAST({operand} AS {target})")
    };
    if keep_collations {
        for (index, collation) in collations.iter().rev().enumerate() {
            text = if index + 1 == collations.len() && !tight {
                format!("{text} COLLATE {collation}")
            } else {
                format!("({text} COLLATE {collation})")
            };
        }
    }
    Ok(Some(text))
}

/// Returns a cast target when the whole conversion and its array element plans are spellable.
fn conversion_type_text<C: SemanticContext>(
    conversion: &Coercion<C::Cast, C::Type>,
    explicit: bool,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    conversion_steps_type_text(&conversion.target, &conversion.steps, explicit, context)
}

fn conversion_steps_type_text<C: SemanticContext>(
    target: &Type<C::Type>,
    mut steps: &[CoercionStep<C::Cast, C::Type>],
    explicit: bool,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let mut evidence = context
        .evidence()
        .ok_or_else(|| refused("a conversion without its context"))?;
    let supported = explicit
        || loop {
            let remaining = match steps {
                [CoercionStep::DomainToBase { .. }, rest @ ..] => rest,
                steps => steps,
            };
            match remaining {
                [] => break true,
                [step] => match step {
                    CoercionStep::LiteralInput { .. } | CoercionStep::Relabel(_) => break true,
                    CoercionStep::Function(handle) => {
                        break matches!(
                            evidence.cast(handle, None)?,
                            Some(CastDescription::Builtin { .. })
                                | Some(CastDescription::Function {
                                    arity: CastFunctionArity::Value,
                                    ..
                                })
                        );
                    }
                    CoercionStep::Array { element } => steps = &element.steps,
                    CoercionStep::DomainToBase { .. }
                    | CoercionStep::InOut(_)
                    | CoercionStep::AutomaticInOut { .. }
                    | CoercionStep::RecordToComposite
                    | CoercionStep::CompositeToRecord
                    | CoercionStep::Inherited
                    | CoercionStep::LengthCoercion { .. }
                    | CoercionStep::DomainCheck { .. } => break false,
                },
                _ => break false,
            }
        };
    if !supported {
        return Ok(None);
    }
    Ok(evidence
        .type_spelling(target)?
        .map(|data_type| type_text(&data_type, context)))
}

/// Reads the original operand's collected evaluation.
fn evaluate_operand<C: SemanticContext>(
    operand: &Expr,
    _evidence: &mut C,
    context: &RenderContext<'_, C>,
) -> Result<Evaluation<C::Type>, CanonicalizeError> {
    Ok(context
        .facts()
        .and_then(|facts| facts.get(operand))
        .map_or_else(|| Evaluation::unknown(None), |facts| facts.base().clone()))
}

fn domain_literal_text<C: SemanticContext>(
    expression: &Expr,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let (literal, data_type) = match expression {
        Expr::Cast {
            kind: CastKind::Cast | CastKind::DoubleColon,
            expr,
            data_type,
            format: None,
        } => match unnest(expr) {
            Expr::Value(literal) => (literal, data_type),
            _ => return Ok(None),
        },
        Expr::TypedString(typed) if !typed.uses_odbc_syntax => (&typed.value, &typed.data_type),
        _ => return Ok(None),
    };
    let Value::SingleQuotedString(value) = &literal.value else {
        return Ok(None);
    };
    let Some(mut evidence) = context.evidence() else {
        return Ok(None);
    };
    let Some(target @ Type::Catalog(_)) = evidence.data_type(data_type) else {
        return Ok(None);
    };
    let Some(conversion) =
        evidence.explicit_coercion(&Type::Builtin(BuiltinType::Unknown), &target)?
    else {
        return Ok(None);
    };
    let [CoercionStep::LiteralInput { type_name }, remaining @ ..] = conversion.steps.as_slice()
    else {
        return Ok(None);
    };
    let (modifier, remaining) = match remaining {
        [CoercionStep::LengthCoercion { typmod, .. }, remaining @ ..] => (Some(*typmod), remaining),
        remaining => (None, remaining),
    };
    if remaining.is_empty()
        || !remaining
            .iter()
            .all(|step| matches!(step, CoercionStep::DomainCheck { .. }))
    {
        return Ok(None);
    }
    let target = evidence
        .type_spelling(&target)?
        .ok_or_else(|| refused("an unspellable domain literal target"))?;
    let target = type_text(&target, context);
    let input_type = match (type_name, modifier) {
        (Type::Builtin(builtin @ BuiltinType::Interval(_)), Some(modifier)) => Type::Builtin(
            builtin
                .with_typmod(modifier)
                .ok_or_else(|| refused("an unspellable domain interval modifier"))?,
        ),
        _ => type_name.clone(),
    };
    let input = Coercion {
        target: input_type.clone(),
        steps: vec![CoercionStep::LiteralInput {
            type_name: input_type,
        }],
    };
    let value = coerce(
        &mut **evidence,
        Evaluation::known(
            PgValue::Text(value.clone()),
            Type::Builtin(BuiltinType::Unknown),
        ),
        &input,
    )?;
    let base =
        match evaluated_constant_text(&value, &**evidence, depth + 1, ShowType::IfNeeded, context)?
        {
            Some(text) => text,
            None => {
                let spelling = evidence
                    .type_spelling(type_name)?
                    .ok_or_else(|| refused("an unspellable domain literal base"))?;
                format!("CAST({literal} AS {})", type_text(&spelling, context))
            }
        };
    Ok(Some(format!("CAST({base} AS {target})")))
}

/// Spells identity casts and constant inputs to same-type modifier functions.
fn resolved_written_cast_text<C: SemanticContext>(
    expression: &Expr,
    operand: &Expr,
    data_type: &DataType,
    depth: usize,
    tight: bool,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    with_expression_facts(unnest(operand), context, |context| {
        resolved_written_cast_evaluated_text(expression, operand, data_type, depth, tight, context)
    })
}

fn resolved_written_cast_evaluated_text<C: SemanticContext>(
    expression: &Expr,
    operand: &Expr,
    data_type: &DataType,
    depth: usize,
    tight: bool,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let Some(mut evidence) = context.evidence() else {
        return Ok(None);
    };
    let operand = unnest(operand);
    let value = evaluate_operand(operand, &mut **evidence, context)?;
    let Some(source) = value.ty() else {
        return Ok(None);
    };
    let Some(conversion) = evidence.explicit_cast(expression, source)? else {
        return Ok(None);
    };
    if conversion.steps.is_empty() && &conversion.target == source {
        drop(evidence);
        return normalize_expr_inner(operand, depth + 1, tight, context).map(Some);
    }
    if matches!(
        conversion.steps.as_slice(),
        [CoercionStep::LengthCoercion { .. }]
    ) && let (Type::Builtin(source), Type::Builtin(target)) = (source, &conversion.target)
        && source.pg_type() == target.pg_type()
        && is_literal_cast(operand, context)
        && evidence.stores_constant(operand)?
        && let Some(text) =
            evaluated_constant_text(&value, &**evidence, depth, ShowType::Never, context)?
    {
        return Ok(Some(format!(
            "CAST({text} AS {})",
            type_text(data_type, context)
        )));
    }
    Ok(None)
}

fn coerced_constant<C: SemanticContext>(
    mut value: Evaluation<C::Type>,
    conversion: Option<&Coercion<C::Cast, C::Type>>,
    evidence: &mut C,
) -> Result<Option<Evaluation<C::Type>>, CanonicalizeError> {
    if let Some(conversion) = conversion {
        if sqlparser_expr_eval::coercion_volatility(evidence, conversion)? != Volatility::Immutable
        {
            return Ok(None);
        }
        value = coerce(evidence, value, conversion)?;
    }
    Ok(
        (!value.may_raise() && (value.constant().is_some() || value.is_always_null()))
            .then_some(value),
    )
}

fn evaluated_constant_text<C: SemanticContext>(
    evaluation: &Evaluation<C::Type>,
    evidence: &C,
    depth: usize,
    show_type: ShowType,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let Some(Type::Builtin(target)) = evaluation.ty() else {
        return Ok(None);
    };
    let output = match evaluation.constant() {
        Some(PgValue::Text(value)) => Some(Cow::Borrowed(value.as_str())),
        Some(PgValue::Boolean(value)) => Some(Cow::Borrowed(if *value { "t" } else { "f" })),
        Some(value) => Some(Cow::Owned(value.to_string())),
        None if evaluation.is_always_null() => None,
        None => return Ok(None),
    };
    let needs_label = ConstExpr::new(output.as_deref(), *target, show_type).needs_type_label();
    if depth + 1 + usize::from(needs_label) > MAX_EXPR_DEPTH {
        return Err(CanonicalizeError::TooDeep {
            limit: MAX_EXPR_DEPTH,
        });
    }
    let literal = ConstExpr::new(output.as_deref(), *target, ShowType::Never);
    if needs_label {
        let Some(spelling) = evidence.type_spelling(&Type::Builtin(*target))? else {
            return Ok(None);
        };
        Ok(Some(format!(
            "CAST({literal} AS {})",
            type_text(&spelling, context)
        )))
    } else {
        Ok(Some(literal.to_string()))
    }
}

/// Reports whether `expr` is a written cast of a literal, which a semantic context may spell as
/// the constant the server stores. That is a typed string, an interval or a plain call with one
/// unnamed argument over a literal, or a `CAST` or `::` without `FORMAT` over a literal or over
/// another such cast, under any parentheses.
fn is_literal_cast<C: SemanticContext>(mut expr: &Expr, context: &RenderContext<'_, C>) -> bool {
    // A loop, because a tree built in code can nest deeper than the stack allows.
    loop {
        match expr {
            Expr::Cast {
                kind: CastKind::Cast | CastKind::DoubleColon,
                expr: operand,
                data_type: _,
                format: None,
            } => {
                if is_literal(operand, context) {
                    return true;
                }
                expr = unnest(operand);
            }
            Expr::TypedString(typed) => return !typed.uses_odbc_syntax,
            Expr::Interval(interval) => return is_literal(&interval.value, context),
            Expr::Function(function) if is_plain_call(function) => {
                return match &function.args {
                    FunctionArguments::List(list)
                        if list.duplicate_treatment.is_none() && list.clauses.is_empty() =>
                    {
                        matches!(
                            list.args.as_slice(),
                            [FunctionArg::Unnamed(FunctionArgExpr::Expr(argument))]
                                if is_literal(argument, context)
                        )
                    }
                    _ => false,
                };
            }
            _ => return false,
        }
    }
}

/// Strips the parentheses and `COLLATE` clauses enclosing an operand, returning the operand and
/// its collations from the outermost in. An operand with no `COLLATE` is returned unchanged.
fn collated_operand(expr: &Expr) -> (&Expr, Vec<&ObjectName>) {
    let mut operand = expr;
    let mut collations = Vec::new();
    loop {
        match operand {
            Expr::Nested(inner) => operand = inner,
            Expr::Collate {
                expr: inner,
                collation,
            } => {
                collations.push(collation);
                operand = inner;
            }
            _ if collations.is_empty() => return (expr, collations),
            _ => return (operand, collations),
        }
    }
}

fn has_explicit_collation(expression: &Expr) -> bool {
    sqlparser::ast::visit_expressions(expression, |expression| {
        if matches!(expression, Expr::Collate { .. }) {
            core::ops::ControlFlow::Break(())
        } else {
            core::ops::ControlFlow::Continue(())
        }
    })
    .is_break()
}

fn array_constructor_text<'expression, C: SemanticContext + 'expression>(
    elements: impl Iterator<
        Item = (
            &'expression Expr,
            Option<&'expression Coercion<C::Cast, C::Type>>,
        ),
    > + Clone,
    conversion: Option<&Coercion<C::Cast, C::Type>>,
    pushed_cast: bool,
    named: bool,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let scalar_elements = || {
        let Some(evidence) = context.evidence() else {
            return false;
        };
        let mut elements = elements.clone().peekable();
        elements.peek().is_some()
            && elements.all(|(expression, conversion)| {
                conversion
                    .map(|conversion| &conversion.target)
                    .or_else(|| {
                        context
                            .facts()
                            .and_then(|facts| facts.get(expression))
                            .and_then(|node| node.base().ty())
                    })
                    .is_some_and(|target| target.element(&**evidence).is_none())
            })
    };
    let (element_cast, conversion) = match conversion {
        Some(conversion) => match conversion.steps.as_slice() {
            [CoercionStep::Array { element }] if scalar_elements() => (Some(element), None),
            _ => (None, Some(conversion)),
        },
        None => (None, None),
    };
    let mut rendered = Vec::new();
    let mut array_values = Some(Vec::new());
    let mut element_type = None;
    for (element, element_conversion) in elements {
        let composed = match (element_conversion, element_cast) {
            (Some(input), Some(cast)) if !input.steps.is_empty() => {
                let mut steps = Vec::with_capacity(input.steps.len() + cast.steps.len());
                steps.extend_from_slice(&input.steps);
                steps.extend_from_slice(&cast.steps);
                Some(Coercion {
                    target: cast.target.clone(),
                    steps,
                })
            }
            _ => None,
        };
        let input_conversion = element_conversion;
        let element_conversion = composed.as_ref().or(element_cast).or(element_conversion);
        let (text, value) = with_expression_facts(element, context, |context| {
            let mut text = coerced_operand_text(
                element,
                element_conversion,
                pushed_cast && composed.is_none(),
                false,
                depth,
                context,
            )?;
            if text.is_none()
                && composed.is_some()
                && let Some(cast) = element_cast
                && (!matches!(&cast.target, Type::Catalog(_)) || !has_explicit_collation(element))
                && let Some(target) = conversion_type_text(cast, false, context)?
            {
                let (operand, collations) = collated_operand(element);
                if let Some(input) = coerced_operand_text(
                    operand,
                    input_conversion,
                    pushed_cast,
                    false,
                    depth + 1,
                    context,
                )? {
                    let mut converted = format!("CAST({input} AS {target})");
                    if matches!(&cast.target, Type::Builtin(target) if target.collation().is_some())
                    {
                        for (position, collation) in collations.iter().rev().enumerate() {
                            converted = if position + 1 == collations.len() {
                                format!("{converted} COLLATE {collation}")
                            } else {
                                format!("({converted} COLLATE {collation})")
                            };
                        }
                    }
                    text = Some(converted);
                }
            }
            let value = if array_values.is_some()
                && let Some(node) = context.facts().and_then(|facts| facts.get(element))
                && node.volatility() == Volatility::Immutable
                && (!has_explicit_collation(element)
                    || matches!(
                        element_conversion.map(|conversion| &conversion.target).or_else(|| node.base().ty()),
                        Some(Type::Builtin(target)) if target.collation().is_none()
                    ))
                && let Some(mut evidence) = context.evidence()
            {
                coerced_constant(node.base().clone(), element_conversion, &mut **evidence)?
            } else {
                None
            };
            Ok((text, value))
        })?;
        let Some(text) = text else {
            return Ok(None);
        };
        rendered.push(text);
        if let Some(value) = value
            && let Some(values) = &mut array_values
            && value.ty().is_some()
            && (element_type.is_none() || element_type.as_ref() == value.ty())
        {
            element_type = value.ty().cloned();
            values.push(value.constant().cloned());
        } else {
            array_values = None;
        }
    }
    if let (Some(values), Some(element_type), Some(mut evidence)) =
        (array_values, element_type, context.evidence())
    {
        let array_type = element_type.array(&**evidence);
        let value = Evaluation::known(
            PgValue::Array(sql_values::postgres::PgArray::new(values)),
            array_type,
        );
        if let Some(value) = coerced_constant(value, conversion, &mut **evidence)?
            && let Some(text) =
                evaluated_constant_text(&value, &**evidence, depth, ShowType::IfNeeded, context)?
        {
            return Ok(Some(text));
        }
    }
    let keyword = if named { "ARRAY" } else { "" };
    let text = format!("{keyword}[{}]", rendered.join(", "));
    match conversion {
        None => Ok(Some(text)),
        Some(conversion) => Ok(Some(format!(
            "CAST({text} AS {})",
            spelled!(conversion_type_text(conversion, false, context))
        ))),
    }
}

/// Spells an `IN` list as the proved array comparison and element comparisons it resolves to,
/// and reports whether the text encloses itself.
fn membership_text<C: SemanticContext>(
    subject: &Expr,
    list: &[Expr],
    negated: bool,
    membership: &MembershipCoercions<C::Operator, C::Cast, C::Type>,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<(String, bool)>, CanonicalizeError> {
    let inconsistent = |reason: &str| CanonicalizeError::Unsupported(reason.to_string());
    if membership.elements.len() != list.len() {
        return Err(inconsistent(
            "A membership proof must resolve every list element",
        ));
    }
    let (operator, quantifier, joiner) = if negated {
        (BinaryOperator::NotEq, "ALL", BinaryOperator::And)
    } else {
        (BinaryOperator::Eq, "ANY", BinaryOperator::Or)
    };
    let operator = operator_text(&operator)?;
    let joiner = operator_text(&joiner)?;
    let has_array = membership
        .elements
        .iter()
        .any(|element| matches!(element, MembershipElement::Array(_)));
    let mut comparisons = Vec::new();
    for (element, resolution) in list.iter().zip(&membership.elements) {
        if let MembershipElement::Comparison(coercions) = resolution {
            comparisons.push(spelled!(comparison_text(
                subject,
                operator,
                element,
                Some(coercions),
                depth,
                context,
            )));
        }
    }
    let mut comparisons = comparisons.into_iter();
    let mut text = match (&membership.array, has_array) {
        (Some(coercions), true) => {
            let left = spelled!(coerced_operand_text(
                subject,
                coercions.comparison.left.as_ref(),
                false,
                true,
                depth,
                context
            ));
            let elements = spelled!(array_constructor_text(
                list.iter()
                    .zip(&membership.elements)
                    .filter_map(|(element, resolution)| match resolution {
                        MembershipElement::Array(conversion) => {
                            Some((element, conversion.as_ref()))
                        }
                        MembershipElement::Comparison(_) => None,
                    }),
                coercions.array.as_ref(),
                false,
                true,
                depth,
                context,
            ));
            let comparison = format!("{left} {operator} {quantifier}({elements})");
            if comparisons.as_slice().is_empty() {
                return Ok(Some((comparison, false)));
            }
            format!("({comparison})")
        }
        (None, false) => comparisons
            .next()
            .ok_or_else(|| inconsistent("An empty IN list resolves to no comparison"))?,
        _ => {
            return Err(inconsistent(
                "A membership proof must have an array comparison exactly when an element is in the array",
            ));
        }
    };
    for comparison in comparisons {
        text = format!("({text} {joiner} {comparison})");
    }
    Ok(Some((text, true)))
}

/// The parts of a `LIKE`, `ILIKE` or `SIMILAR TO` match spelled as the operator PostgreSQL
/// stores.
struct PatternShape<'e> {
    subject: &'e Expr,
    operator: &'static str,
    pattern: &'e Expr,
    escape: Option<&'e Expr>,
    /// The function PostgreSQL wraps the pattern in, `like_escape` or `similar_to_escape`.
    escape_function: &'static str,
    /// Whether the pattern is wrapped even without an `ESCAPE` clause, as `SIMILAR TO` is.
    always_escaped: bool,
}

/// Spells a proved pattern match as `(subject operator pattern)`, with the pattern wrapped in
/// the escape function where PostgreSQL wraps it.
fn pattern_text<C: SemanticContext>(
    shape: &PatternShape<'_>,
    coercions: &PatternCoercions<C::Operator, C::Function, C::Cast, C::Type>,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let subject = spelled!(coerced_operand_text(
        shape.subject,
        coercions.subject.as_ref(),
        false,
        true,
        depth,
        context
    ));
    let pattern = spelled!(coerced_operand_text(
        shape.pattern,
        coercions.pattern.as_ref(),
        false,
        true,
        depth,
        context
    ));
    let right = match (shape.escape, coercions.escape.as_ref()) {
        (Some(escape), conversion) => {
            let escape = spelled!(coerced_operand_text(
                escape, conversion, false, true, depth, context
            ));
            format!("{}({pattern}, {escape})", shape.escape_function)
        }
        (None, Some(_)) => {
            return Err(CanonicalizeError::Unsupported(
                "A pattern proof converts an escape the match does not have".to_string(),
            ));
        }
        (None, None) if shape.always_escaped => format!("{}({pattern})", shape.escape_function),
        (None, None) => pattern,
    };
    Ok(Some(format!("({subject} {} {right})", shape.operator)))
}

/// How a binary operator treats the order of its operands.
#[derive(Clone, Copy)]
enum OperandOrder {
    /// The written order is part of the meaning.
    Written,
    /// Either order is the same predicate or value.
    Sorted,
    /// Either order is the same comparison where the operands' collation does not depend on
    /// their order.
    Compared,
    /// Swapping the operands takes the mirrored operator, as `a < b` is `b > a`.
    Mirrored(&'static str),
}

/// Spells `left operator right` in parentheses, so it reads back whole wherever it is nested,
/// with the operands in sorted order where `order` allows it.
fn infix_text<C: SemanticContext>(
    left: &Expr,
    operator: &'static str,
    right: &Expr,
    order: OperandOrder,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    // Where the left operand's collation wins, as in SQLite, two operands may only swap when
    // one of them is a literal, which has no collation of its own.
    let swappable = !context.is_semantic()
        && (context.canonicalizer.collation_is_symmetric
            || is_literal(left, context)
            || is_literal(right, context));
    let left = normalize_expr_inner(left, depth + 1, true, context)?;
    let right = normalize_expr_inner(right, depth + 1, true, context)?;
    if context.is_semantic() {
        return Ok(format!("({left} {operator} {right})"));
    }
    let (left, operator, right) = match order {
        OperandOrder::Sorted if left > right => (right, operator, left),
        OperandOrder::Compared if swappable && left > right => (right, operator, left),
        // Equal operands take whichever of the two operators sorts first, so `b > b` and
        // `b < b` share one spelling, which holds under any collation.
        OperandOrder::Mirrored(mirrored)
            if (swappable && left > right) || (left == right && mirrored < operator) =>
        {
            (right, mirrored, left)
        }
        _ => (left, operator, right),
    };
    Ok(format!("({left} {operator} {right})"))
}

/// Spells `operand suffix` for a postfix test such as `IS NULL`.
fn postfix_text<C: SemanticContext>(
    operand: &Expr,
    suffix: &str,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let operand = normalize_expr_inner(operand, depth + 1, true, context)?;
    Ok(format!("{operand} {suffix}"))
}

/// Spells the keywords before `IN`, such as `GLOBAL NOT `, in sqlparser's order.
const fn membership_modifiers(global: bool, negated: bool) -> &'static str {
    match (global, negated) {
        (false, false) => "",
        (false, true) => "NOT ",
        (true, false) => "GLOBAL ",
        (true, true) => "GLOBAL NOT ",
    }
}

/// Spells the operator of a pattern match, such as `NOT SIMILAR TO`.
fn match_operator(negated: bool, operator: &str) -> String {
    if negated {
        format!("NOT {operator}")
    } else {
        operator.to_string()
    }
}

/// Spells `subject operator pattern`, with `ANY` before a pattern list and `ESCAPE` after the
/// pattern when the match has them.
fn pattern_match_text<C: SemanticContext>(
    subject: &Expr,
    operator: &str,
    any: bool,
    pattern: &Expr,
    escape: Option<&Expr>,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let subject = normalize_expr_inner(subject, depth + 1, true, context)?;
    let pattern = if any {
        format!("ANY {}", argument_text(pattern, depth, context)?)
    } else {
        normalize_expr_inner(pattern, depth + 1, true, context)?
    };
    let escape = match escape {
        Some(escape) => format!(
            " ESCAPE {}",
            normalize_expr_inner(escape, depth + 1, true, context)?
        ),
        None => String::new(),
    };
    Ok(format!("{subject} {operator} {pattern}{escape}"))
}

/// Spells `left operator quantifier(right)` for `ANY` and `ALL`, with the conversions proved for
/// `occurrence`.
fn quantified_text<C: SemanticContext>(
    occurrence: &Expr,
    left: &Expr,
    operator: &BinaryOperator,
    quantifier: &str,
    right: &Expr,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let coercions = context
        .evidence()
        .map(|mut evidence| evidence.quantified_coercions(occurrence))
        .transpose()?
        .flatten();
    let operator = operator_text(operator)?;
    let rendered = (|| {
        let left = spelled!(tested_operand_text(
            left,
            coercions.as_ref(),
            matches!(unnest(right), Expr::Subquery(_)),
            depth,
            context,
        ));
        let right = match &coercions {
            None
            | Some(QuantifiedCoercions::Scalar {
                elements: QuantifiedElements::Whole,
                array: None,
                ..
            })
            | Some(QuantifiedCoercions::Row(_)) => argument_text(right, depth, context)?,
            Some(QuantifiedCoercions::Scalar {
                elements, array, ..
            }) => format!(
                "({})",
                spelled!(quantified_array_text(
                    right,
                    elements,
                    array.as_ref(),
                    depth,
                    context
                ))
            ),
        };
        Ok::<_, CanonicalizeError>(Some(format!("{left} {operator} {quantifier}{right}")))
    })();
    match rendered? {
        Some(text) => Ok(text),
        None => Ok(format!(
            "{} {operator} {quantifier}{}",
            normalize_expr_inner(left, depth + 1, true, context)?,
            argument_text(right, depth, context)?
        )),
    }
}

/// Spells a row's fields under their comparison conversions.
fn tested_operand_text<C: SemanticContext>(
    left: &Expr,
    proof: Option<&QuantifiedCoercions<C::Operator, C::Cast, C::Type>>,
    against_subquery: bool,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let fields = || against_subquery.then(|| row_fields(left)).flatten();
    let comparisons = match proof {
        Some(QuantifiedCoercions::Row(comparisons)) => comparisons,
        proof => {
            let conversion = match proof {
                Some(QuantifiedCoercions::Scalar { comparison, .. }) => comparison.left.as_ref(),
                _ => None,
            };
            if conversion.is_some() && fields().is_some() {
                return Err(refused("a whole-row conversion against a subquery"));
            }
            return coerced_operand_text(left, conversion, false, true, depth, context);
        }
    };
    let Some(fields) = fields() else {
        return Err(refused(
            "a row proof without a row constructor and subquery",
        ));
    };
    if fields.is_empty() || comparisons.len() != fields.len() {
        return Err(refused("a row proof without one comparison per field"));
    }
    let mut rendered = Vec::with_capacity(fields.len());
    for (field, comparison) in fields.iter().zip(comparisons) {
        let Some(comparison) = comparison else {
            return Ok(None);
        };
        if comparison.right.is_some() {
            return Err(refused("a conversion of a subquery output field"));
        }
        rendered.push(spelled!(coerced_operand_text(
            field,
            comparison.left.as_ref(),
            false,
            fields.len() == 1,
            depth + 1,
            context,
        )));
    }
    if rendered.len() == 1 {
        Ok(rendered.pop())
    } else {
        Ok(Some(format!("({})", rendered.join(", "))))
    }
}

/// Returns the fields of a row constructor, `(a, b)` or `ROW(a, b)`, under any parentheses. A
/// quoted or qualified `ROW` names a function, and so does one with anything beyond unnamed
/// arguments.
fn row_fields(expr: &Expr) -> Option<Vec<&Expr>> {
    match unnest(expr) {
        Expr::Tuple(fields) => Some(fields.iter().collect()),
        Expr::Function(function) if is_plain_call(function) => {
            let ([ObjectNamePart::Identifier(name)], FunctionArguments::List(list)) =
                (function.name.0.as_slice(), &function.args)
            else {
                return None;
            };
            if name.quote_style.is_some()
                || !name.value.eq_ignore_ascii_case("ROW")
                || list.duplicate_treatment.is_some()
                || !list.clauses.is_empty()
            {
                return None;
            }
            list.args
                .iter()
                .map(|argument| match argument {
                    FunctionArg::Unnamed(FunctionArgExpr::Expr(field)) => Some(field),
                    _ => None,
                })
                .collect()
        }
        _ => None,
    }
}

/// Spells the right operand of a quantified comparison with its elements and the array it yields
/// converted as proved.
fn quantified_array_text<C: SemanticContext>(
    right: &Expr,
    element_conversions: &QuantifiedElements<C::Cast, C::Type>,
    array: Option<&Coercion<C::Cast, C::Type>>,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<String>, CanonicalizeError> {
    let inconsistent = |reason: &str| CanonicalizeError::Unsupported(reason.to_string());
    let (constructor, conversions) = match element_conversions {
        QuantifiedElements::Whole => {
            if matches!(unnest(right), Expr::Subquery(_)) {
                return Err(inconsistent(
                    "A quantified subquery yields rows, never an array to convert",
                ));
            }
            return coerced_operand_text(right, array, false, false, depth, context);
        }
        QuantifiedElements::Constructor(conversions) => match unnest(right) {
            Expr::Array(constructor) => (constructor, conversions),
            _ => {
                return Err(inconsistent(
                    "A constructor proof needs an ARRAY constructor on the right",
                ));
            }
        },
        QuantifiedElements::PushedCast(conversions) => match cast_constructor(unnest(right)) {
            Some(constructor) => (constructor, conversions),
            None => {
                return Err(inconsistent(
                    "A pushed cast proof needs a cast over an ARRAY constructor on the right",
                ));
            }
        },
    };
    if conversions.len() != constructor.elem.len() {
        return Err(inconsistent(
            "A constructor proof must convert every array element",
        ));
    }
    array_constructor_text(
        constructor
            .elem
            .iter()
            .zip(conversions.iter().map(Option::as_ref)),
        array,
        matches!(element_conversions, QuantifiedElements::PushedCast(_)),
        constructor.named,
        depth + 1,
        context,
    )
}

/// Returns the `ARRAY[...]` constructor a cast is written over, which PostgreSQL pushes the cast
/// into.
fn cast_constructor(expr: &Expr) -> Option<&Array> {
    let Expr::Cast {
        kind: CastKind::Cast | CastKind::DoubleColon,
        expr,
        data_type: _,
        format: None,
    } = expr
    else {
        return None;
    };
    match unnest(expr) {
        Expr::Array(constructor) => Some(constructor),
        _ => None,
    }
}

/// Spells the parenthesized argument of `ANY`, `ALL` or `LIKE ANY`. A tuple or a subquery
/// brings its own parentheses, so however many enclose it in the input, it gets one pair.
fn argument_text<C: SemanticContext>(
    argument: &Expr,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let text = normalize_expr_inner(argument, depth + 1, false, context)?;
    Ok(
        if matches!(unnest(argument), Expr::Tuple(_) | Expr::Subquery(_)) {
            text
        } else {
            format!("({text})")
        },
    )
}

/// Spells a written type name.
///
/// Under PostgreSQL every keyword spelling its grammar reads as one type takes the spelling
/// PostgreSQL deparses, and array dimensions and bounds, which it ignores, collapse into one
/// `[]`. Quoted, custom and search-path names such as `"char"`, `bpchar` and `int4` keep their
/// spelling, because they are looked up and can name another type.
fn type_text<C: SemanticContext>(data_type: &DataType, context: &RenderContext<'_, C>) -> String {
    if !context.canonicalizer.type_keywords_are_synonyms {
        return data_type.to_string();
    }
    let mut element = data_type;
    let mut array = false;
    while let DataType::Array(
        ArrayElemTypeDef::SquareBracket(inner, _) | ArrayElemTypeDef::Qualified(inner, _),
    ) = element
    {
        element = inner;
        array = true;
    }
    let mut text = postgres_keyword_type(element).unwrap_or_else(|| element.to_string());
    if array {
        text.push_str("[]");
    }
    text
}

/// Spells PostgreSQL keyword types through their built-in identity.
fn postgres_keyword_type(data_type: &DataType) -> Option<String> {
    match data_type {
        DataType::Int(None)
        | DataType::Character(_)
        | DataType::Char(_)
        | DataType::Nchar(_)
        | DataType::NationalCharacter(_)
        | DataType::NationalChar(_)
        | DataType::CharacterVarying(_)
        | DataType::CharVarying(_)
        | DataType::Varchar(_)
        | DataType::NcharVarying(_)
        | DataType::NationalCharacterVarying(_)
        | DataType::NationalCharVarying(_)
        | DataType::Numeric(_)
        | DataType::Decimal(_)
        | DataType::Dec(_)
        | DataType::Float(_)
        | DataType::Bit(None) => {}
        DataType::Timestamp(precision, timezone) | DataType::Time(precision, timezone) => {
            let builtin = sqlparser_expr_eval::builtin_type(data_type)?;
            let precision = precision.map(|_| builtin.typmod());
            let timezone = match timezone {
                TimezoneInfo::None => TimezoneInfo::WithoutTimeZone,
                timezone => *timezone,
            };
            let name = if matches!(data_type, DataType::Timestamp(_, _)) {
                "TIMESTAMP"
            } else {
                "TIME"
            };
            return Some(match (precision, timezone) {
                (Some(precision), TimezoneInfo::Tz) => format!("{name}TZ({precision})"),
                (Some(precision), timezone) => format!("{name}({precision}){timezone}"),
                (None, timezone) => format!("{name}{timezone}"),
            });
        }
        _ => return None,
    }
    Some(match sqlparser_expr_eval::builtin_type(data_type)? {
        BuiltinType::Integer => "INTEGER".to_string(),
        builtin @ (BuiltinType::Bpchar(length) | BuiltinType::Varchar(length)) => {
            let name = if matches!(builtin, BuiltinType::Varchar(_)) {
                "CHARACTER VARYING"
            } else {
                "CHARACTER"
            };
            match length {
                Some(length) => format!("{name}({})", length.get()),
                None => name.to_string(),
            }
        }
        BuiltinType::Numeric(modifier) => match modifier {
            Some(modifier) => format!("NUMERIC({},{})", modifier.precision(), modifier.scale()),
            None => "NUMERIC".to_string(),
        },
        BuiltinType::Real => "REAL".to_string(),
        BuiltinType::DoublePrecision => "DOUBLE PRECISION".to_string(),
        builtin @ BuiltinType::Bit(_) => format!("BIT({})", builtin.typmod()),
        _ => return None,
    })
}

/// Refuses a call to a function named `ANY`, `SOME` or `ALL`.
///
/// Once ordering puts such a call on the right of a comparison, `1 = ANY(x)` reads back as a
/// quantified comparison, which is another predicate with the same text.
fn reject_quantifier_name(name: &ObjectName) -> Result<(), CanonicalizeError> {
    let quantifier = match name.0.as_slice() {
        [part] => part.as_ident().is_some_and(|ident| {
            ident.quote_style.is_none()
                && ["ANY", "SOME", "ALL"]
                    .iter()
                    .any(|keyword| ident.value.eq_ignore_ascii_case(keyword))
        }),
        _ => false,
    };
    if quantifier {
        Err(CanonicalizeError::Unsupported(format!(
            "Function named {name} reads back as a quantifier"
        )))
    } else {
        Ok(())
    }
}

/// Spells a dotted name, folding the last part as a column and the others as qualifiers.
fn qualified_name_text<'i, C: SemanticContext>(
    parts: impl ExactSizeIterator<Item = &'i Ident>,
    place: NamePlace,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let column = parts.len().saturating_sub(1);
    Ok(parts
        .enumerate()
        .map(|(index, part)| {
            let folding = if index == column {
                context.canonicalizer.folding
            } else {
                context.canonicalizer.qualifier_folding
            };
            identifier_text(part, folding, place, context)
        })
        .collect::<Result<Vec<_>, _>>()?
        .join("."))
}

/// Moves to the head of a sorted `IN` list the first item that can stand there.
///
/// sqlparser reads a list that opens with a query as `IN (query)` and does not take that back.
/// Enclosing hides a query that only starts an item, as in `(SELECT a FROM u)[1]`, and a bare
/// subquery keeps its query first however many parentheses enclose it. Every other item keeps
/// its sorted place, and a list whose items all start with a query fails to read back.
fn open_list<C: SemanticContext>(items: &mut [String], context: &RenderContext<'_, C>) {
    if items
        .first()
        .is_none_or(|head| !starts_with_query(head, context))
    {
        return;
    }
    let head = items.iter_mut().position(|item| {
        if !starts_with_query(item, context) {
            return true;
        }
        let enclosed = format!("({item})");
        let can_lead = !starts_with_query(&enclosed, context);
        if can_lead {
            *item = enclosed;
        }
        can_lead
    });
    if let Some(head) = head {
        items[..=head].rotate_right(1);
    }
}

/// Reports whether sqlparser reads a query at the start of `text`, as it tries to at the start
/// of an `IN` list. A query starts with a parenthesis or a keyword, so any other text is
/// answered without parsing.
fn starts_with_query<C: SemanticContext>(text: &str, context: &RenderContext<'_, C>) -> bool {
    let first_word = text
        .split(|character: char| !(character.is_ascii_alphanumeric() || character == '_'))
        .next()
        .unwrap_or_default();
    (text.starts_with('(') || is_keyword(first_word))
        && Parser::new(context.canonicalizer.dialect)
            .try_with_sql(text)
            .and_then(|mut parser| parser.parse_query())
            .is_ok()
}

/// The error for an expression form no `WHERE` clause of a served query can hold.
fn refused(form: &str) -> CanonicalizeError {
    CanonicalizeError::Unsupported(format!("{form} is not supported in a predicate"))
}

/// Spells a subquery in the shape the crate serves, `SELECT items FROM table [WHERE filter]`.
///
/// Grouping and ordering are refused, and projection aliases require a scalar output-name non-use proof.
/// A table alias only names the table for the qualifiers that follow, so it is kept, folded as
/// a qualifier and written without `AS`, which Oracle refuses there. `ONLY` keeps descendant
/// tables out of the rows read, so it is kept, while `u *` reads what a bare `u` reads and is
/// written as `u`.
fn subquery_text<C: SemanticContext>(
    query: &Query,
    depth: usize,
    scalar: bool,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let unsupported = |part: &str| {
        CanonicalizeError::Unsupported(format!("{part} in a subquery is not supported"))
    };
    let select = single_table_select(query)?;
    if query.order_by.is_some() {
        return Err(unsupported("ORDER BY"));
    }
    if !matches!(&select.group_by, GroupByExpr::Expressions(exprs, modifiers) if exprs.is_empty() && modifiers.is_empty())
    {
        return Err(unsupported("GROUP BY"));
    }
    if select.having.is_some() {
        return Err(unsupported("HAVING"));
    }
    let TableFactor::Table {
        name,
        alias,
        args: None,
        with_hints,
        version: None,
        with_ordinality: false,
        partitions,
        json_path: None,
        sample: None,
        index_directives,
        inheritance,
    } = &select.from[0].relation
    else {
        return Err(unsupported("a table option"));
    };
    if !with_hints.is_empty() || !partitions.is_empty() || !index_directives.is_empty() {
        return Err(unsupported("a table hint"));
    }
    let projection = RenderContext {
        in_projection: true,
        ..*context
    };
    let items = select
        .projection
        .iter()
        .map(|item| match item {
            SelectItem::UnnamedExpr(expr) => {
                normalize_expr_inner(expr, depth + 1, false, &projection)
            }
            SelectItem::ExprWithAlias { expr, .. }
                if context.is_semantic()
                    && context.canonicalizer.dialect.is::<PostgreSqlDialect>()
                    && scalar
                    && select.projection.len() == 1 =>
            {
                normalize_expr_inner(expr, depth + 1, false, &projection)
            }
            SelectItem::Wildcard(options)
                if options.opt_ilike.is_none()
                    && options.opt_exclude.is_none()
                    && options.opt_except.is_none()
                    && options.opt_replace.is_none()
                    && options.opt_rename.is_none()
                    && options.opt_alias.is_none() =>
            {
                Ok("*".to_string())
            }
            _ => Err(unsupported("an alias or qualified wildcard")),
        })
        .collect::<Result<Vec<_>, _>>()?
        .join(", ");
    let table = name
        .0
        .iter()
        .map(|part| match part.as_ident() {
            Some(part) => identifier_text(
                part,
                context.canonicalizer.qualifier_folding,
                NamePlace::Operand,
                context,
            ),
            None => Err(unsupported("a computed table name")),
        })
        .collect::<Result<Vec<_>, _>>()?
        .join(".");
    let only = match inheritance {
        Some(TableInheritance::Only { parenthesized: _ }) => "ONLY ",
        Some(TableInheritance::IncludeDescendants) | None => "",
    };
    let mut text = format!("SELECT {items} FROM {only}{table}");
    if let Some(TableAlias {
        explicit: _,
        name,
        columns,
        at,
    }) = alias
    {
        if !columns.is_empty() || at.is_some() {
            return Err(unsupported("a table alias with columns or an index"));
        }
        text.push(' ');
        text.push_str(&identifier_text(
            name,
            context.canonicalizer.qualifier_folding,
            NamePlace::Operand,
            context,
        )?);
    }
    let filter_context = RenderContext {
        in_projection: false,
        ..*context
    };
    // `WHERE TRUE` keeps every row, as a missing `WHERE` does, where `TRUE` is reserved.
    if let Some(filter) = select.selection.as_ref()
        && !(context.canonicalizer.true_is_reserved && literal_is(filter, KnownLiteral::True))
    {
        text.push_str(" WHERE ");
        text.push_str(&normalize_expr_inner(
            filter,
            depth + 1,
            false,
            &filter_context,
        )?);
    }
    Ok(text)
}

/// Spells a plain call, refusing the aggregate and window forms no `WHERE` clause can hold.
///
/// `call` is the expression holding `function`, the occurrence a semantic context proves.
fn function_text<C: SemanticContext>(
    call: &Expr,
    function: &Function,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let Function { name, args, .. } = function;
    reject_quantifier_name(name)?;
    let unsupported =
        || CanonicalizeError::Unsupported(format!("Call to {name} is not a plain function call"));
    if !is_plain_call(function) {
        return Err(unsupported());
    }
    let name = object_name_text(name, NamePlace::Function, context)?;
    match args {
        FunctionArguments::None => Ok(name),
        FunctionArguments::Subquery(_) => Err(unsupported()),
        FunctionArguments::List(list) => {
            if list.duplicate_treatment.is_some() || !list.clauses.is_empty() {
                return Err(unsupported());
            }
            let is_nullif = matches!(function.name.0.as_slice(), [part] if part.as_ident().is_some_and(|name| name.quote_style.is_none() && name.value.eq_ignore_ascii_case("nullif")));
            let common_kind = match function.name.0.as_slice() {
                [part] => part
                    .as_ident()
                    .filter(|name| name.quote_style.is_none())
                    .and_then(|name| {
                        if name.value.eq_ignore_ascii_case("coalesce") {
                            Some(CommonTypeKind::Coalesce)
                        } else if name.value.eq_ignore_ascii_case("greatest") {
                            Some(CommonTypeKind::Greatest)
                        } else if name.value.eq_ignore_ascii_case("least") {
                            Some(CommonTypeKind::Least)
                        } else {
                            None
                        }
                    }),
                _ => None,
            };
            let common = if let Some(kind) = common_kind
                && let Some(mut evidence) = context.evidence()
            {
                let inputs = list
                    .args
                    .iter()
                    .map(|argument| match argument {
                        FunctionArg::Unnamed(FunctionArgExpr::Expr(expression)) => Ok(expression),
                        _ => Err(unsupported()),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                evidence.common_type(kind, &inputs)?
            } else {
                None
            };
            if common
                .as_ref()
                .is_some_and(|proof| proof.inputs.len() != list.args.len())
            {
                return Err(refused("a common type proof with a different input count"));
            }
            let common = common.map(|proof| proof.inputs.into_iter().map(Some).collect::<Vec<_>>());
            let equality = context
                .evidence()
                .filter(|_| is_nullif && list.args.len() == 2)
                .map(|mut evidence| evidence.operator_coercions(call))
                .transpose()?
                .flatten()
                .map(|proof| [proof.left, proof.right]);
            let conversions = match context
                .evidence()
                .filter(|_| !is_nullif && common_kind.is_none())
                .map(|mut evidence| evidence.call_resolution(call))
                .transpose()?
                .flatten()
            {
                Some(CallResolution::Function(proof))
                    if proof.arguments.len() != list.args.len() =>
                {
                    return Err(CanonicalizeError::Unsupported(
                        "A call proof must hold one conversion per written argument".to_string(),
                    ));
                }
                Some(CallResolution::Function(proof)) => Some(proof),
                Some(CallResolution::Coercion(conversion)) => {
                    let [FunctionArg::Unnamed(FunctionArgExpr::Expr(argument))] =
                        list.args.as_slice()
                    else {
                        return Err(unsupported());
                    };
                    if let Some(text) = coerced_operand_text(
                        argument,
                        Some(&conversion),
                        true,
                        false,
                        depth,
                        context,
                    )? {
                        return Ok(text);
                    }
                    None
                }
                None => None,
            };
            let conversions = equality
                .as_ref()
                .map(|arguments| arguments.as_slice())
                .or(common.as_deref())
                .or_else(|| conversions.as_ref().map(|proof| proof.arguments.as_slice()));
            let mut text = name;
            text.push('(');
            let arguments_start = text.len();
            if append_function_args(&mut text, &list.args, conversions, depth, context)?.is_none() {
                text.truncate(arguments_start);
                append_function_args(&mut text, &list.args, None, depth, context)?;
            }
            text.push(')');
            Ok(text)
        }
    }
}

/// Reports whether `function` is a plain call, with no parameters, filter, null treatment,
/// window, ordered set or `KEEP` clause.
fn is_plain_call(function: &Function) -> bool {
    let Function {
        name: _,
        uses_odbc_syntax,
        parameters,
        args: _,
        filter,
        null_treatment,
        over,
        within_group,
        keep,
    } = function;
    !*uses_odbc_syntax
        && matches!(parameters, FunctionArguments::None)
        && filter.is_none()
        && null_treatment.is_none()
        && over.is_none()
        && within_group.is_empty()
        && keep.is_none()
}

/// Spells call arguments in written order, each under its proved conversion when `conversions`
/// holds one per argument, and a named argument as `name => value`.
///
/// Every value is enclosed so it cannot read back as special call syntax. A `*` is spelled only
/// as the sole unnamed argument of a call in a subquery's projection, the row argument of an
/// aggregate such as `count(*)`.
#[expect(
    clippy::type_complexity,
    reason = "argument plans preserve both catalog handle types"
)]
fn append_function_args<C: SemanticContext>(
    text: &mut String,
    args: &[FunctionArg],
    conversions: Option<&[Option<Coercion<C::Cast, C::Type>>]>,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<Option<()>, CanonicalizeError> {
    for (index, arg) in args.iter().enumerate() {
        let (name, value) = match arg {
            FunctionArg::Unnamed(value) => (None, value),
            FunctionArg::Named {
                name,
                arg,
                operator,
            }
            | FunctionArg::ExprNamed {
                name: Expr::Identifier(name),
                arg,
                operator,
            } => {
                // `VALUE` pairs a key with a value and a bare space precedes a keyword
                // argument, so neither names a parameter.
                if matches!(
                    operator,
                    FunctionArgOperator::Value | FunctionArgOperator::Space
                ) {
                    return Err(refused("a function argument that names no parameter"));
                }
                if !context
                    .canonicalizer
                    .dialect
                    .supports_named_fn_args_with_rarrow_operator()
                {
                    return Err(refused("a named argument where `=>` does not read back"));
                }
                (Some(name), arg)
            }
            FunctionArg::ExprNamed { .. } => {
                return Err(refused("a function argument named by an expression"));
            }
        };
        let value = match value {
            FunctionArgExpr::Expr(value) => value,
            FunctionArgExpr::Wildcard
                if context.in_projection && name.is_none() && args.len() == 1 =>
            {
                if conversions.is_some_and(|conversions| conversions[index].is_some()) {
                    return Err(CanonicalizeError::Unsupported(
                        "A `*` call argument takes no conversion".to_string(),
                    ));
                }
                text.push('*');
                continue;
            }
            _ => return Err(refused("a wildcard function argument")),
        };
        if index > 0 {
            text.push_str(", ");
        }
        if let Some(name) = name {
            text.push_str(&identifier_text(
                name,
                context.canonicalizer.folding,
                NamePlace::Operand,
                context,
            )?);
            text.push_str(" => ");
        }
        let conversion = conversions.and_then(|arguments| arguments[index].as_ref());
        text.push_str(&spelled!(coerced_operand_text(
            value, conversion, false, true, depth, context,
        )));
    }
    Ok(Some(()))
}

/// Spells a comma separated list of expressions in their written order.
fn list_text<C: SemanticContext>(
    items: &[Expr],
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    Ok(items
        .iter()
        .map(|item| normalize_expr_inner(item, depth + 1, false, context))
        .collect::<Result<Vec<_>, _>>()?
        .join(", "))
}

/// Spells `CEIL` or `FLOOR` with its optional date part or scale.
fn rounding_text<C: SemanticContext>(
    name: &str,
    expr: &Expr,
    field: &CeilFloorKind,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let expr = normalize_expr_inner(expr, depth + 1, false, context)?;
    Ok(match field {
        CeilFloorKind::DateTimeField(DateTimeField::NoDateTime) => format!("{name}({expr})"),
        CeilFloorKind::DateTimeField(field) => format!("{name}({expr} TO {field})"),
        CeilFloorKind::Scale(scale) => format!("{name}({expr}, {scale})"),
    })
}

/// Spells an interval with its value normalized and its qualifiers as sqlparser writes them.
fn interval_text<C: SemanticContext>(
    interval: &Interval,
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let Interval {
        value,
        leading_field,
        leading_precision,
        last_field,
        fractional_seconds_precision,
    } = interval;
    let mut text = format!(
        "INTERVAL {}",
        normalize_expr_inner(value, depth + 1, true, context)?
    );
    if let (Some(DateTimeField::Second), Some(leading), Some(fractional)) = (
        leading_field,
        leading_precision,
        fractional_seconds_precision,
    ) {
        text.push_str(&format!(" SECOND ({leading}, {fractional})"));
        return Ok(text);
    }
    if let Some(leading_field) = leading_field {
        text.push_str(&format!(" {leading_field}"));
    }
    if let Some(leading_precision) = leading_precision {
        text.push_str(&format!(" ({leading_precision})"));
    }
    if let Some(last_field) = last_field {
        text.push_str(&format!(" TO {last_field}"));
    }
    if let Some(fractional) = fractional_seconds_precision {
        text.push_str(&format!(" ({fractional})"));
    }
    Ok(text)
}

/// Spells a field or subscript access.
///
/// Parentheses around the root decide what it is, since `(c).f` reads a field of the value
/// `c` while `c.f` may read column `f` of table `c`, so a parenthesized root keeps one pair.
/// A bare name in the access may be a table, so it folds with the qualifier rule.
fn field_access_text<C: SemanticContext>(
    root: &Expr,
    access_chain: &[AccessExpr],
    depth: usize,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let mut text = match root {
        Expr::Nested(inner) => format!(
            "({})",
            normalize_expr_inner(inner, depth + 1, false, context)?
        ),
        Expr::Identifier(name) => identifier_text(
            name,
            context.canonicalizer.qualifier_folding,
            NamePlace::Operand,
            context,
        )?,
        Expr::Value(_) => return Err(literal_access()),
        root => normalize_expr_inner(root, depth + 1, true, context)?,
    };
    for access in access_chain {
        match access {
            AccessExpr::Dot(Expr::Identifier(name)) => {
                text.push('.');
                text.push_str(&identifier_text(
                    name,
                    context.canonicalizer.qualifier_folding,
                    NamePlace::Operand,
                    context,
                )?);
            }
            AccessExpr::Dot(Expr::Value(_)) => return Err(literal_access()),
            AccessExpr::Dot(field) => {
                text.push('.');
                text.push_str(&normalize_expr_inner(field, depth + 1, true, context)?);
            }
            AccessExpr::Subscript(Subscript::Index { index }) => {
                text.push('[');
                text.push_str(&normalize_expr_inner(index, depth + 1, false, context)?);
                text.push(']');
            }
            AccessExpr::Subscript(Subscript::Slice {
                lower_bound,
                upper_bound,
                stride,
            }) => {
                text.push('[');
                if let Some(lower_bound) = lower_bound {
                    text.push_str(&normalize_expr_inner(
                        lower_bound,
                        depth + 1,
                        false,
                        context,
                    )?);
                }
                text.push(':');
                if let Some(upper_bound) = upper_bound {
                    text.push_str(&normalize_expr_inner(
                        upper_bound,
                        depth + 1,
                        false,
                        context,
                    )?);
                }
                if let Some(stride) = stride {
                    text.push(':');
                    text.push_str(&normalize_expr_inner(stride, depth + 1, false, context)?);
                }
                text.push(']');
            }
        }
    }
    Ok(text)
}

/// The error for a field access on a literal or naming a field by one. Printed, `0 .l` reads
/// `0.l`, which a tokenizer splits into the number `0.` and a name.
fn literal_access() -> CanonicalizeError {
    CanonicalizeError::Unsupported("A field access on a literal is not supported".to_string())
}

/// Reports whether `expr` is a literal, signed or not, however many parentheses enclose it.
///
/// A boolean counts only where `TRUE` is reserved, because SQLite reads `TRUE` and `FALSE` as
/// columns of those names when the table has them.
fn is_literal<C: SemanticContext>(mut expr: &Expr, context: &RenderContext<'_, C>) -> bool {
    // A loop, because a tree built in code can nest deeper than the stack allows.
    loop {
        match expr {
            Expr::Nested(inner)
            | Expr::UnaryOp {
                op: UnaryOperator::Minus | UnaryOperator::Plus,
                expr: inner,
            } => expr = inner,
            Expr::Value(value) => {
                return context.canonicalizer.true_is_reserved
                    || !matches!(value.value, Value::Boolean(_));
            }
            _ => return false,
        }
    }
}

enum KnownLiteral {
    Null,
    True,
}

fn literal_is(expression: &Expr, expected: KnownLiteral) -> bool {
    let value = match expected {
        KnownLiteral::Null => Value::Null,
        KnownLiteral::True => Value::Boolean(true),
    };
    matches!(unnest(expression), Expr::Value(literal) if literal.value == value)
}

/// Spells an object name that names a column, refusing a part computed by a function.
fn object_name_text<C: SemanticContext>(
    name: &ObjectName,
    place: NamePlace,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let parts = name
        .0
        .iter()
        .map(|part| {
            part.as_ident().ok_or_else(|| {
                CanonicalizeError::Unsupported(format!("Computed name part: {part}"))
            })
        })
        .collect::<Result<Vec<_>, _>>()?;
    qualified_name_text(parts.into_iter(), place, context)
}

/// Reports whether `expr` prints as text no neighbouring operator can split.
///
/// Names, literals, forms with delimiters of their own such as calls and `CASE`, and prefix
/// signs qualify. Every other form is enclosed in parentheses as an operand, because how
/// tightly it binds differs by dialect and its text could read back grouped another way,
/// which can give two predicates one key. The match names every variant, so a variant a later
/// sqlparser adds is classified before the crate builds.
const fn encloses_itself(expr: &Expr) -> bool {
    match expr {
        // NOT binds looser than any operator that can enclose it.
        Expr::UnaryOp { op, .. } => !matches!(op, UnaryOperator::Not),
        Expr::Exists { negated, .. } => !*negated,
        Expr::Identifier(_)
        | Expr::CompoundIdentifier(_)
        | Expr::CompoundFieldAccess { .. }
        | Expr::Value(_)
        | Expr::TypedString(_)
        | Expr::Prefixed { .. }
        | Expr::Nested(_)
        | Expr::BinaryOp { .. }
        | Expr::IsDistinctFrom(..)
        | Expr::IsNotDistinctFrom(..)
        | Expr::Function(_)
        | Expr::Cast { .. }
        | Expr::Convert { .. }
        | Expr::Extract { .. }
        | Expr::Ceil { .. }
        | Expr::Floor { .. }
        | Expr::Position { .. }
        | Expr::Substring { .. }
        | Expr::Trim { .. }
        | Expr::Overlay { .. }
        | Expr::Case { .. }
        | Expr::Subquery(_)
        | Expr::Tuple(_)
        | Expr::Array(_)
        | Expr::MatchAgainst { .. }
        | Expr::Wildcard(_)
        | Expr::QualifiedWildcard(..) => true,
        Expr::IsNull { .. }
        | Expr::IsNotNull { .. }
        | Expr::IsTrue(_)
        | Expr::IsNotTrue(_)
        | Expr::IsFalse(_)
        | Expr::IsNotFalse(_)
        | Expr::IsUnknown(_)
        | Expr::IsNotUnknown(_)
        | Expr::IsJson { .. }
        | Expr::IsNormalized { .. }
        | Expr::In { .. }
        | Expr::Between { .. }
        | Expr::Like { .. }
        | Expr::ILike { .. }
        | Expr::SimilarTo { .. }
        | Expr::RLike { .. }
        | Expr::AnyOp { .. }
        | Expr::AllOp { .. }
        | Expr::MemberOf(_)
        | Expr::AtTimeZone { .. }
        | Expr::Collate { .. }
        | Expr::Interval(_)
        | Expr::JsonAccess { .. }
        | Expr::GroupingSets(_)
        | Expr::Cube(_)
        | Expr::Rollup(_)
        | Expr::Struct { .. }
        | Expr::Named { .. }
        | Expr::Dictionary(_)
        | Expr::Map(_)
        | Expr::Lambda(_)
        | Expr::OuterJoin(_)
        | Expr::Prior(_) => false,
    }
}

/// How a dialect decides whether two spellings name the same column or table.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Folding {
    /// An unquoted name folds to lower case, a quoted one keeps its spelling.
    LowerUnquoted,
    /// An unquoted name folds to upper case, a quoted one keeps its spelling.
    UpperUnquoted,
    /// Every spelling of the same letters is one name.
    CaseInsensitive,
    /// Unknown rule, so keep the name exactly as written and never merge two spellings.
    Exact,
}

/// Canonicalizes predicates under one SQL dialect.
///
/// The dialect decides how identifiers fold, so it decides which two spellings mean one
/// column. Build this from the dialect that parsed whatever you hand it.
pub struct Canonicalizer<'a> {
    dialect: &'a dyn Dialect,
    folding: Folding,
    qualifier_folding: Folding,
    /// Whether a bare `TRUE` is always the boolean, and never a column named `true`.
    true_is_reserved: bool,
    /// Whether type keywords the grammar reads as one type, such as `INT` and `INTEGER`, are
    /// spelled one way.
    type_keywords_are_synonyms: bool,
    /// Whether `+` only adds numbers, so `a + b` and `b + a` are one value.
    plus_is_numeric: bool,
    /// Whether comparing two operands uses the same collation in either order.
    collation_is_symmetric: bool,
    /// Whether the parser reads `=` and `<>` between two row constructors as one comparison per
    /// field pair.
    rows_compare_by_field: bool,
}

impl<'a> Canonicalizer<'a> {
    /// Reads the folding rules for `dialect`.
    #[must_use]
    pub fn new(dialect: &'a dyn Dialect) -> Self {
        let folding = if dialect.is::<PostgreSqlDialect>() {
            Folding::LowerUnquoted
        } else if dialect.is::<AnsiDialect>() {
            Folding::UpperUnquoted
        } else if dialect.is::<MySqlDialect>() || dialect.is::<SQLiteDialect>() {
            Folding::CaseInsensitive
        } else {
            Folding::Exact
        };
        // MySQL matches table and database names by case unless the server sets
        // `lower_case_table_names`, so folding them could merge two tables.
        let qualifier_folding = if dialect.is::<MySqlDialect>() {
            Folding::Exact
        } else {
            folding
        };
        let true_is_reserved = dialect.is::<PostgreSqlDialect>()
            || dialect.is::<MySqlDialect>()
            || dialect.is::<AnsiDialect>();
        let plus_is_numeric = true_is_reserved || dialect.is::<SQLiteDialect>();
        // PostgreSQL, MySQL and ANSI reject two conflicting implicit collations in either order,
        // while SQLite takes the left operand's.
        let collation_is_symmetric = true_is_reserved;
        Self {
            dialect,
            folding,
            qualifier_folding,
            true_is_reserved,
            // MySQL reads a `CHAR` cast without a length as unlimited, so the spellings
            // PostgreSQL reads as one type are merged under PostgreSQL alone.
            type_keywords_are_synonyms: dialect.is::<PostgreSqlDialect>(),
            plus_is_numeric,
            collation_is_symmetric,
            rows_compare_by_field: dialect.is::<PostgreSqlDialect>(),
        }
    }
}

/// Where a name stands in canonical text.
#[derive(Clone, Copy, Eq, PartialEq)]
enum NamePlace {
    /// A column, table or field name, which a keyword spelling can turn into an expression.
    Operand,
    /// A function name, which keeps whether it was quoted, because MySQL looks a quoted
    /// function name up among stored functions and not among its own.
    Function,
}

/// Resolves an identifier to the name the database would see, then spells it the one way
/// that reads back as that same name.
fn identifier_text<C: SemanticContext>(
    identifier: &Ident,
    folding: Folding,
    place: NamePlace,
    context: &RenderContext<'_, C>,
) -> Result<String, CanonicalizeError> {
    let quoted = identifier.quote_style.is_some();
    // Case folding rules are stated for ASCII. Anything else keeps its exact spelling,
    // because merging two names the database might separate is the unsafe direction.
    let folding = if identifier.value.is_ascii() {
        folding
    } else {
        Folding::Exact
    };
    let resolved = match folding {
        Folding::LowerUnquoted if !quoted => identifier.value.to_ascii_lowercase(),
        Folding::UpperUnquoted if !quoted => identifier.value.to_ascii_uppercase(),
        Folding::CaseInsensitive => identifier.value.to_ascii_lowercase(),
        _ => identifier.value.clone(),
    };

    if bare_spelling_is_faithful(&resolved, quoted, folding, place) {
        return Ok(resolved);
    }
    // Where no folding rule ties the two spellings, quoting a bare name could name another
    // column, so a bare name that cannot stay bare is refused.
    if !quoted && folding == Folding::Exact {
        return Err(CanonicalizeError::Unsupported(format!(
            "Name {resolved} reads as a keyword out of its place"
        )));
    }
    // A delimited name escapes its own delimiter by doubling it, so `a"b` is written
    // `"a""b"`. Emitting the delimiter raw produces a name that reads back as something else.
    let quote = identifier
        .quote_style
        .or_else(|| {
            context
                .canonicalizer
                .dialect
                .identifier_quote_style(&resolved)
        })
        .unwrap_or('"');
    let mut delimited = String::with_capacity(resolved.len() + 2);
    delimited.push(quote);
    for character in resolved.chars() {
        if character == quote {
            delimited.push(quote);
        }
        delimited.push(character);
    }
    delimited.push(quote);
    Ok(delimited)
}

/// Reports whether writing `name` without quotes reads back as `name` itself.
///
/// The answer must depend only on the name, never on how canonicalization is going, or one
/// predicate could end up with two spellings and so two keys.
fn bare_spelling_is_faithful(name: &str, quoted: bool, folding: Folding, place: NamePlace) -> bool {
    if !quoted {
        // Folding only applied the change the dialect makes itself, so the bare name is the
        // same name as long as it reads as a name wherever canonicalization puts it. A call
        // keeps its name, because it is only a call once its name failed as special syntax,
        // and its enclosed arguments fail that syntax again.
        return place == NamePlace::Function || !starts_expression_syntax(name);
    }
    // A quoted function name stays quoted, because MySQL looks it up among stored functions.
    if place == NamePlace::Function || !is_plain_non_keyword(name) {
        return false;
    }
    match folding {
        // Dropping the quotes hands the name to the dialect's folding, so it may only go bare
        // when it is already in the folded form.
        Folding::LowerUnquoted => !name.bytes().any(|byte| byte.is_ascii_uppercase()),
        Folding::UpperUnquoted => !name.bytes().any(|byte| byte.is_ascii_lowercase()),
        Folding::CaseInsensitive => true,
        Folding::Exact => false,
    }
}

/// Reports whether `name` is spelled like a keyword of any dialect.
fn is_keyword(name: &str) -> bool {
    let upper = || name.bytes().map(|byte| byte.to_ascii_uppercase());
    ALL_KEYWORDS
        .binary_search_by(|keyword| keyword.bytes().cmp(upper()))
        .is_ok()
}

/// Words sqlparser reads as the start of an expression, taking one as a name only when the
/// expression it starts fails to parse. Such a name, like `NOT` inside `POSITION(NOT - x IN
/// y)`, reads as the keyword again once canonicalization moves it. The list is the one
/// `parse_expr_prefix_by_reserved_word` handles in sqlparser 0.63.
const EXPRESSION_KEYWORDS: &[&str] = &[
    "ARRAY",
    "BOX",
    "CASE",
    "CAST",
    "CEIL",
    "CIRCLE",
    "CONVERT",
    "CURRENT_CATALOG",
    "CURRENT_DATE",
    "CURRENT_TIME",
    "CURRENT_TIMESTAMP",
    "CURRENT_USER",
    "EXISTS",
    "EXTRACT",
    "FALSE",
    "FLOOR",
    "INTERVAL",
    "LAMBDA",
    "LINE",
    "LOCALTIME",
    "LOCALTIMESTAMP",
    "LSEG",
    "MAP",
    "MATCH",
    "NOT",
    "NULL",
    "OVERLAY",
    "PATH",
    "POINT",
    "POLYGON",
    "POSITION",
    "PRIOR",
    "SAFE_CAST",
    "SELECT",
    "SESSION_USER",
    "STRUCT",
    "SUBSTR",
    "SUBSTRING",
    "TRIM",
    "TRUE",
    "TRY_CAST",
    "TRY_CONVERT",
    "USER",
    "WITH",
];

/// Reports whether sqlparser may read `name` written bare as the start of an expression.
fn starts_expression_syntax(name: &str) -> bool {
    EXPRESSION_KEYWORDS
        .iter()
        .any(|keyword| keyword.eq_ignore_ascii_case(name))
}

/// Reports whether `name` is a bare word no dialect reads as a keyword.
///
/// Whether a given keyword may still name a column is dialect and position specific, so this
/// errs towards keeping the quotes. The cost is that a quoted keyword does not share a key
/// with its unquoted spelling, which splits one column into two entries rather than merging
/// two columns into one.
fn is_plain_non_keyword(name: &str) -> bool {
    let mut characters = name.chars();
    let Some(first) = characters.next() else {
        return false;
    };
    if !(first.is_ascii_alphabetic() || first == '_')
        || !characters.all(|character| character.is_ascii_alphanumeric() || character == '_')
    {
        return false;
    }
    !is_keyword(name)
}

/// Rejects a literal the parser cannot print without changing its value.
fn reject_lossy_quoting(value: &Value) -> Result<(), CanonicalizeError> {
    let intact = match value {
        Value::SingleQuotedString(text) | Value::NationalStringLiteral(text) => {
            quoting_survives_printing(text, '\'')
        }
        Value::DoubleQuotedString(text) => quoting_survives_printing(text, '"'),
        _ => true,
    };
    if intact {
        Ok(())
    } else {
        Err(CanonicalizeError::NotRoundTrippable(
            "string literal".to_string(),
        ))
    }
}

/// Reports whether printing `text` inside `quote` delimiters preserves it.
///
/// `sqlparser` leaves a quote alone when it already looks escaped, either doubled or preceded
/// by a backslash, so such text reads back one escape level shorter than it went in.
fn quoting_survives_printing(text: &str, quote: char) -> bool {
    let mut characters = text.chars().peekable();
    let mut previous = char::default();
    while let Some(character) = characters.next() {
        if character == quote
            && (previous == '\\' || characters.peek().is_some_and(|next| *next == quote))
        {
            return false;
        }
        previous = character;
    }
    true
}

/// Collects the operands of a chain of `operator`, through parentheses, from left to right.
///
/// A worklist, because a chain is as long as the predicate and a parser builds it without
/// recursing.
fn collect_flat_children<'a>(expr: &'a Expr, operator: &BinaryOperator) -> Vec<&'a Expr> {
    let mut children = Vec::new();
    let mut pending = vec![expr];
    while let Some(expr) = pending.pop() {
        match expr {
            Expr::Nested(inner) => pending.push(inner),
            Expr::BinaryOp { left, op, right } if op == operator => {
                pending.push(right);
                pending.push(left);
            }
            _ => children.push(expr),
        }
    }
    children
}

/// Reads how `operator` treats the order of its operands under the canonicalizer's dialect.
///
/// `AND` and `OR` never reach here, because their chains are flattened and sorted whole.
const fn operand_order<C: SemanticContext>(
    operator: &BinaryOperator,
    context: &RenderContext<'_, C>,
) -> OperandOrder {
    match operator {
        BinaryOperator::Eq
        | BinaryOperator::NotEq
        | BinaryOperator::Spaceship
        | BinaryOperator::Is
        | BinaryOperator::IsNot => OperandOrder::Compared,
        // SQL Server also concatenates strings with `+`, where the order matters.
        BinaryOperator::Plus | BinaryOperator::Multiply
            if context.canonicalizer.plus_is_numeric =>
        {
            OperandOrder::Sorted
        }
        BinaryOperator::Lt => OperandOrder::Mirrored(">"),
        BinaryOperator::Gt => OperandOrder::Mirrored("<"),
        BinaryOperator::LtEq => OperandOrder::Mirrored(">="),
        BinaryOperator::GtEq => OperandOrder::Mirrored("<="),
        _ => OperandOrder::Written,
    }
}

fn operator_text(operator: &BinaryOperator) -> Result<&'static str, CanonicalizeError> {
    match operator {
        BinaryOperator::And => Ok("AND"),
        BinaryOperator::Or => Ok("OR"),
        BinaryOperator::Eq => Ok("="),
        BinaryOperator::Spaceship => Ok("<=>"),
        BinaryOperator::NotEq => Ok("!="),
        BinaryOperator::Lt => Ok("<"),
        BinaryOperator::LtEq => Ok("<="),
        BinaryOperator::Gt => Ok(">"),
        BinaryOperator::GtEq => Ok(">="),
        BinaryOperator::Plus => Ok("+"),
        BinaryOperator::Minus => Ok("-"),
        BinaryOperator::Multiply => Ok("*"),
        BinaryOperator::Divide => Ok("/"),
        BinaryOperator::Modulo => Ok("%"),
        // SQLite also spells `IS NOT DISTINCT FROM` as `IS`, and `IS DISTINCT FROM` as `IS NOT`.
        BinaryOperator::Is => Ok("IS NOT DISTINCT FROM"),
        BinaryOperator::IsNot => Ok("IS DISTINCT FROM"),
        BinaryOperator::StringConcat => Ok("||"),
        BinaryOperator::BitwiseOr => Ok("|"),
        BinaryOperator::BitwiseAnd => Ok("&"),
        // PostgreSQL reads `^` as exponentiation and spells exclusive or `#`.
        BinaryOperator::PGExp => Ok("^"),
        BinaryOperator::PGBitwiseXor => Ok("#"),
        BinaryOperator::PGBitwiseShiftLeft => Ok("<<"),
        BinaryOperator::PGBitwiseShiftRight => Ok(">>"),
        BinaryOperator::PGOverlap => Ok("&&"),
        BinaryOperator::PGRegexMatch => Ok("~"),
        BinaryOperator::PGRegexIMatch => Ok("~*"),
        BinaryOperator::PGRegexNotMatch => Ok("!~"),
        BinaryOperator::PGRegexNotIMatch => Ok("!~*"),
        BinaryOperator::PGLikeMatch => Ok("~~"),
        BinaryOperator::PGILikeMatch => Ok("~~*"),
        BinaryOperator::PGNotLikeMatch => Ok("!~~"),
        BinaryOperator::PGNotILikeMatch => Ok("!~~*"),
        BinaryOperator::PGStartsWith => Ok("^@"),
        BinaryOperator::Arrow => Ok("->"),
        BinaryOperator::LongArrow => Ok("->>"),
        BinaryOperator::HashArrow => Ok("#>"),
        BinaryOperator::HashLongArrow => Ok("#>>"),
        BinaryOperator::HashMinus => Ok("#-"),
        BinaryOperator::AtArrow => Ok("@>"),
        BinaryOperator::ArrowAt => Ok("<@"),
        BinaryOperator::AtQuestion => Ok("@?"),
        BinaryOperator::AtAt => Ok("@@"),
        BinaryOperator::Question => Ok("?"),
        BinaryOperator::QuestionAnd => Ok("?&"),
        BinaryOperator::QuestionPipe => Ok("?|"),
        other => Err(CanonicalizeError::Unsupported(format!(
            "Unsupported binary operator: {other}"
        ))),
    }
}

fn unary_operator_text(operator: &UnaryOperator) -> Result<&'static str, CanonicalizeError> {
    match operator {
        UnaryOperator::Not => Ok("NOT"),
        UnaryOperator::Plus => Ok("+"),
        UnaryOperator::Minus => Ok("-"),
        other => Err(CanonicalizeError::Unsupported(format!(
            "Unsupported unary operator: {other}"
        ))),
    }
}
