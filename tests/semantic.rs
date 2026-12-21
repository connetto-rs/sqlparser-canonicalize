extern crate alloc;

use alloc::borrow::Cow;
use core::ptr;

use sql_values::postgres::BuiltinType;
use sqlparser::ast::{
    BinaryOperator, DataType, Expr, Function, FunctionArg, FunctionArgExpr, FunctionArguments,
    Ident, InTarget, Query, SelectItem, SetExpr,
};
use sqlparser::dialect::PostgreSqlDialect;
use sqlparser::parser::Parser;
use sqlparser_canonicalize::{
    CanonicalizeError, Canonicalizer, SemanticContext, Site, hash_canonical,
};
use sqlparser_expr_eval::{
    self as evaluate, Callee, CoercionStep, Context, OperatorDescription, Resolved, Type,
};

type Coercion<'a> = evaluate::Coercion<&'a DataType, &'a DataType>;
type OperatorCoercions<'a> =
    evaluate::OperatorCoercions<BinaryOperator, &'a DataType, &'a DataType>;
type ArrayCoercions<'a> = evaluate::ArrayCoercions<BinaryOperator, &'a DataType, &'a DataType>;
type MembershipCoercions<'a> =
    evaluate::MembershipCoercions<BinaryOperator, &'a DataType, &'a DataType>;
type MembershipElement<'a> =
    evaluate::MembershipElement<BinaryOperator, &'a DataType, &'a DataType>;
type PatternCoercions<'a> =
    evaluate::PatternCoercions<BinaryOperator, &'a DataType, &'a DataType, &'a DataType>;
type RangeCoercions<'a> = evaluate::RangeCoercions<BinaryOperator, &'a DataType, &'a DataType>;
type QuantifiedCoercions<'a> =
    evaluate::QuantifiedCoercions<BinaryOperator, &'a DataType, &'a DataType>;
type CallCoercions<'a> = evaluate::CallCoercions<&'a DataType, &'a DataType, &'a DataType>;
use evaluate::QuantifiedElements;

fn cast(target: &DataType) -> Coercion<'_> {
    Coercion {
        target: evaluate::builtin_type(target).map_or(Type::Catalog(target), Type::Builtin),
        steps: vec![CoercionStep::Relabel(target)],
    }
}

fn literal(target: BuiltinType) -> Coercion<'static> {
    Coercion {
        target: Type::Builtin(target),
        steps: vec![CoercionStep::LiteralInput {
            type_name: Type::Builtin(target),
        }],
    }
}

fn integer_constant() -> Coercion<'static> {
    Coercion {
        target: Type::Builtin(BuiltinType::Integer),
        steps: Vec::new(),
    }
}

fn comparison<'a>(
    left: Option<Coercion<'a>>,
    right: Option<Coercion<'a>>,
) -> OperatorCoercions<'a> {
    OperatorCoercions {
        operator: BinaryOperator::Eq,
        left,
        right,
    }
}

struct Evidence<'a> {
    root: &'a Expr,
    columns: Vec<(&'a Expr, Vec<Ident>)>,
    operators: Vec<(&'a Expr, OperatorCoercions<'a>)>,
    memberships: Vec<(&'a Expr, MembershipCoercions<'a>)>,
    patterns: Vec<(&'a Expr, PatternCoercions<'a>)>,
    ranges: Vec<(&'a Expr, RangeCoercions<'a>)>,
    quantified: Vec<(&'a Expr, QuantifiedCoercions<'a>)>,
    rows: Vec<(&'a Expr, Vec<Option<OperatorCoercions<'a>>>)>,
    calls: Vec<(&'a Expr, CallCoercions<'a>)>,
    call_casts: Vec<(&'a Expr, Coercion<'a>)>,
    casts: Vec<(&'a Expr, bool)>,
    evaluations: Vec<(&'a Expr, evaluate::Evaluation<&'a DataType>)>,
    explicit_casts: Vec<(&'a Expr, Coercion<'a>)>,
    hidden_type: Option<BuiltinType>,
    common_text: bool,
    strict: bool,
}

impl<'a> Evidence<'a> {
    fn empty(root: &'a Expr) -> Self {
        Self {
            root,
            columns: Vec::new(),
            operators: Vec::new(),
            memberships: Vec::new(),
            patterns: Vec::new(),
            ranges: Vec::new(),
            quantified: Vec::new(),
            rows: Vec::new(),
            calls: Vec::new(),
            call_casts: Vec::new(),
            casts: Vec::new(),
            evaluations: Vec::new(),
            explicit_casts: Vec::new(),
            hidden_type: None,
            common_text: false,
            strict: false,
        }
    }
}

impl SemanticContext for Evidence<'_> {
    fn operator_spelling(
        &self,
        _: &Self::Operator,
    ) -> Result<Option<Cow<'_, sqlparser::ast::BinaryOperator>>, CanonicalizeError> {
        Ok(None)
    }

    fn type_spelling(
        &self,
        identity: &Type<Self::Type>,
    ) -> Result<Option<Cow<'_, DataType>>, CanonicalizeError> {
        if matches!(identity, Type::Builtin(builtin) if Some(*builtin) == self.hidden_type) {
            return Ok(None);
        }
        Ok(Some(match identity {
            Type::Builtin(builtin) => Cow::Owned(data_type(&builtin.to_string())),
            Type::Catalog(handle) => Cow::Borrowed(*handle),
        }))
    }

    fn column_reference(&self, occurrence: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError> {
        if let Some((_, reference)) = self
            .columns
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(Some(reference));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign column occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn stores_constant(&self, occurrence: &Expr) -> Result<bool, CanonicalizeError> {
        if let Some((_, constant)) = self
            .casts
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(*constant);
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign cast occurrence".into(),
            ));
        }
        Ok(false)
    }
}

impl<'a> Context for Evidence<'a> {
    type Reference = ();
    type Type = &'a DataType;
    type Operator = BinaryOperator;
    type Function = &'a DataType;
    type Cast = &'a DataType;
    type OperatorFamily = ();
    type Error = CanonicalizeError;

    fn has_catalog(&self) -> bool {
        !self.call_casts.is_empty()
    }

    fn common_type(
        &mut self,
        _: evaluate::CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<evaluate::CommonType<Self::Cast, Self::Type>>, Self::Error> {
        Ok(self.common_text.then(|| evaluate::CommonType {
            target: Type::Builtin(BuiltinType::Text),
            inputs: inputs
                .iter()
                .map(|input| {
                    if matches!(input, Expr::Value(_)) {
                        literal(BuiltinType::Text)
                    } else {
                        Coercion {
                            target: Type::Builtin(BuiltinType::Text),
                            steps: Vec::new(),
                        }
                    }
                })
                .collect(),
        }))
    }

    fn expression(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<evaluate::Evaluation<Self::Type>>, Self::Error> {
        Ok(self
            .evaluations
            .iter()
            .find(|(node, _)| ptr::eq(*node, expression))
            .map(|(_, value)| value.clone()))
    }

    fn explicit_cast(
        &mut self,
        expression: &Expr,
        _: &Type<Self::Type>,
    ) -> Result<evaluate::CastResolution<&'a DataType, &'a DataType>, Self::Error> {
        Ok(self
            .explicit_casts
            .iter()
            .find(|(node, _)| ptr::eq(*node, expression))
            .map_or(evaluate::CastResolution::Unresolved, |(_, plan)| {
                evaluate::CastResolution::Coercion(plan.clone())
            }))
    }

    fn operator(
        &mut self,
        handle: &BinaryOperator,
    ) -> Result<
        Option<OperatorDescription<BinaryOperator, &'a DataType, (), &'a DataType>>,
        Self::Error,
    > {
        Ok(Some(OperatorDescription::builtin(
            handle.clone(),
            Type::Builtin(BuiltinType::Boolean),
        )))
    }

    fn cast(
        &mut self,
        handle: &Self::Cast,
        _: Option<i32>,
    ) -> Result<Option<evaluate::CastDescription<Self::Function>>, Self::Error> {
        Ok(Some(match evaluate::builtin_type(handle) {
            Some(target) => evaluate::CastDescription::Builtin {
                source: if matches!(target, BuiltinType::Numeric(_)) {
                    BuiltinType::Integer
                } else {
                    BuiltinType::Text
                },
                target,
            },
            None => evaluate::CastDescription::Function {
                function: *handle,
                arity: evaluate::CastFunctionArity::Value,
            },
        }))
    }

    fn function(
        &mut self,
        handle: &Self::Function,
    ) -> Result<Option<Callee<Self::Type>>, Self::Error> {
        Ok(Some(Callee::new(
            None,
            evaluate::NullInput::Strict,
            evaluate::NullResult::OnlyOnNullInput,
            evaluate::Volatility::Immutable,
            evaluate::CalleeKind::Normal,
            Type::Catalog(*handle),
            false,
            false,
            false,
            0,
        )))
    }

    fn reference(
        &mut self,
        _: &Expr,
    ) -> Result<Option<Resolved<(), &'a DataType>>, CanonicalizeError> {
        Ok(None)
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<&'a DataType>>, CanonicalizeError> {
        Ok(Vec::new())
    }

    fn operator_coercions(
        &mut self,
        occurrence: &Expr,
    ) -> Result<Option<OperatorCoercions<'a>>, CanonicalizeError> {
        if let Some((_, coercions)) = self
            .operators
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            let mut coercions = coercions.clone();
            if let Expr::BinaryOp { op, .. } = occurrence {
                coercions.operator = op.clone();
            }
            return Ok(Some(coercions));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign operator occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn membership_coercions(
        &mut self,
        occurrence: &Expr,
    ) -> Result<Option<MembershipCoercions<'a>>, CanonicalizeError> {
        if let Some((_, membership)) = self
            .memberships
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            let mut membership = membership.clone();
            if let Expr::In { negated, .. } = occurrence {
                let operator = if *negated {
                    BinaryOperator::NotEq
                } else {
                    BinaryOperator::Eq
                };
                if let Some(array) = &mut membership.array {
                    array.comparison.operator = operator.clone();
                }
                for element in &mut membership.elements {
                    if let MembershipElement::Comparison(comparison) = element {
                        comparison.operator = operator.clone();
                    }
                }
            }
            return Ok(Some(membership));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign membership occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn pattern_coercions(
        &mut self,
        occurrence: &Expr,
    ) -> Result<Option<PatternCoercions<'a>>, CanonicalizeError> {
        if let Some((_, pattern)) = self
            .patterns
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            let mut pattern = pattern.clone();
            pattern.operator = match occurrence {
                Expr::Like { negated: false, .. } => BinaryOperator::PGLikeMatch,
                Expr::Like { negated: true, .. } => BinaryOperator::PGNotLikeMatch,
                Expr::ILike { negated: false, .. } => BinaryOperator::PGILikeMatch,
                Expr::ILike { negated: true, .. } => BinaryOperator::PGNotILikeMatch,
                Expr::SimilarTo { negated: false, .. } => BinaryOperator::PGRegexMatch,
                Expr::SimilarTo { negated: true, .. } => BinaryOperator::PGRegexNotMatch,
                _ => unreachable!("expected pattern match"),
            };
            if matches!(occurrence, Expr::SimilarTo { .. }) || pattern.escape.is_some() {
                pattern.escape_function = Some(&DataType::Text);
            }
            return Ok(Some(pattern));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign pattern occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn range_coercions(
        &mut self,
        occurrence: &Expr,
    ) -> Result<Option<RangeCoercions<'a>>, CanonicalizeError> {
        if let Some((_, range)) = self
            .ranges
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            let mut range = range.clone();
            if let Expr::Between { negated, .. } = occurrence {
                range.low.operator = if *negated {
                    BinaryOperator::Lt
                } else {
                    BinaryOperator::GtEq
                };
                range.high.operator = if *negated {
                    BinaryOperator::Gt
                } else {
                    BinaryOperator::LtEq
                };
            }
            return Ok(Some(range));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign range occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn quantified_coercions(
        &mut self,
        occurrence: &Expr,
    ) -> Result<Option<QuantifiedCoercions<'a>>, CanonicalizeError> {
        if let Some((_, quantified)) = self
            .quantified
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            let mut quantified = quantified.clone();
            if let Expr::AnyOp { compare_op, .. } | Expr::AllOp { compare_op, .. } = occurrence {
                match &mut quantified {
                    QuantifiedCoercions::Scalar { comparison, .. } => {
                        comparison.operator = compare_op.clone();
                    }
                    QuantifiedCoercions::Row(comparisons) => {
                        for comparison in comparisons.iter_mut().flatten() {
                            comparison.operator = compare_op.clone();
                        }
                    }
                }
            }
            return Ok(Some(quantified));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign quantified occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn row_coercions(
        &mut self,
        occurrence: &Expr,
    ) -> Result<Option<Vec<Option<OperatorCoercions<'a>>>>, CanonicalizeError> {
        if let Some((_, fields)) = self
            .rows
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            let mut fields = fields.clone();
            if let Expr::BinaryOp { op, .. } = occurrence {
                for field in fields.iter_mut().flatten() {
                    field.operator = op.clone();
                }
            }
            return Ok(Some(fields));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign row occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn call_resolution(
        &mut self,
        occurrence: &Expr,
    ) -> Result<
        Option<evaluate::CallResolution<&'a DataType, &'a DataType, &'a DataType>>,
        CanonicalizeError,
    > {
        if let Some((_, call)) = self
            .calls
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(Some(evaluate::CallResolution::Function(call.clone())));
        }
        if let Some((_, conversion)) = self
            .call_casts
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(Some(evaluate::CallResolution::Coercion(conversion.clone())));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign call occurrence".into(),
            ));
        }
        Ok(None)
    }
}

fn parse(sql: &str) -> Expr {
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(sql)
        .unwrap()
        .parse_expr()
        .unwrap()
}

fn data_type(sql: &str) -> DataType {
    Parser::new(&PostgreSqlDialect {})
        .try_with_sql(sql)
        .unwrap()
        .parse_data_type()
        .unwrap()
}

fn operands(expr: &Expr) -> (&Expr, &Expr) {
    let Expr::BinaryOp { left, right, .. } = expr else {
        panic!("expected comparison")
    };
    (left, right)
}

fn argument(expr: &Expr) -> &Expr {
    let Expr::Function(function) = expr else {
        panic!("expected function")
    };
    let FunctionArguments::List(arguments) = &function.args else {
        panic!("expected arguments")
    };
    let FunctionArg::Unnamed(FunctionArgExpr::Expr(argument)) = &arguments.args[0] else {
        panic!("expected argument")
    };
    argument
}

fn projection(expr: &Expr) -> &Expr {
    let Expr::Subquery(query) = expr else {
        panic!("expected scalar query")
    };
    query_projection(query)
}

fn query_projection(query: &Query) -> &Expr {
    let SetExpr::Select(select) = query.body.as_ref() else {
        panic!("expected select")
    };
    match &select.projection[0] {
        SelectItem::UnnamedExpr(expr) | SelectItem::ExprWithAlias { expr, .. } => expr,
        _ => panic!("expected projection expression"),
    }
}

fn reference(parts: &[&str]) -> Vec<Ident> {
    parts.iter().map(|part| Ident::new(*part)).collect()
}

fn normalize(context: &mut Evidence<'_>) -> Result<String, CanonicalizeError> {
    Canonicalizer::normalize_with_context(&PostgreSqlDialect {}, context.root, context, Site::Check)
        .map(|canonical| canonical.text().to_owned())
}

#[test]
fn proved_text_comparison_materializes_the_literal_conversion() {
    let source = parse("lower(role) = 'admin'");
    let catalog = parse("lower(role) = 'admin'::TEXT");
    let text = data_type("TEXT");
    let mut source_context = Evidence {
        root: &source,
        columns: vec![(argument(operands(&source).0), reference(&["dm", "role"]))],
        operators: vec![(&source, comparison(None, Some(cast(&text))))],
        memberships: Vec::new(),
        patterns: Vec::new(),
        ranges: Vec::new(),
        quantified: Vec::new(),
        rows: Vec::new(),
        calls: vec![(
            operands(&source).0,
            CallCoercions {
                parameters: None,
                function: &DataType::Text,
                arguments: vec![None],
            },
        )],
        call_casts: Vec::new(),
        casts: Vec::new(),
        evaluations: Vec::new(),
        explicit_casts: Vec::new(),
        hidden_type: None,
        common_text: false,
        strict: true,
    };
    let mut catalog_context = Evidence {
        root: &catalog,
        columns: vec![(argument(operands(&catalog).0), reference(&["dm", "role"]))],
        operators: vec![(&catalog, comparison(None, None))],
        memberships: Vec::new(),
        patterns: Vec::new(),
        ranges: Vec::new(),
        quantified: Vec::new(),
        rows: Vec::new(),
        calls: vec![(
            operands(&catalog).0,
            CallCoercions {
                parameters: None,
                function: &DataType::Text,
                arguments: vec![None],
            },
        )],
        call_casts: Vec::new(),
        casts: vec![(operands(&catalog).1, false)],
        evaluations: Vec::new(),
        explicit_casts: Vec::new(),
        hidden_type: None,
        common_text: false,
        strict: true,
    };
    let source = normalize(&mut source_context).unwrap();
    let catalog = normalize(&mut catalog_context).unwrap();
    assert_eq!(source, "(lower(dm.role) = CAST('admin' AS TEXT))");
    assert_eq!(source, catalog);
    assert_eq!(hash_canonical(&source), hash_canonical(&catalog));
}

#[test]
fn check_constraint_matches_postgresql_deparse_of_a_text_comparison() {
    let declared = parse("s <> ''");
    let deparsed = parse("(s <> ''::TEXT)");
    let Expr::Nested(deparsed_comparison) = &deparsed else {
        panic!("expected parenthesized comparison")
    };
    let text = data_type("TEXT");
    let mut declared_context = Evidence {
        operators: vec![(&declared, comparison(None, Some(cast(&text))))],
        ..Evidence::empty(&declared)
    };
    let mut deparsed_context = Evidence {
        operators: vec![(deparsed_comparison, comparison(None, None))],
        ..Evidence::empty(&deparsed)
    };
    let declared = normalize(&mut declared_context).unwrap();
    assert_eq!(declared, "(s != CAST('' AS TEXT))");
    assert_eq!(declared, normalize(&mut deparsed_context).unwrap());
}

#[test]
fn proved_postgresql_operators_match_their_deparse() {
    for (declared, target, deparsed, canonical) in [
        (
            "s ~ '^[a-z]+$'",
            "TEXT",
            "(s ~ '^[a-z]+$'::TEXT)",
            "(s ~ CAST('^[a-z]+$' AS TEXT))",
        ),
        (
            "s ~~ 'a%'",
            "TEXT",
            "(s ~~ 'a%'::TEXT)",
            "(s ~~ CAST('a%' AS TEXT))",
        ),
        (
            "j ? 'k'",
            "TEXT",
            "(j ? 'k'::TEXT)",
            "(j ? CAST('k' AS TEXT))",
        ),
        (
            "j @> '{\"a\": 1}'",
            "JSONB",
            "(j @> '{\"a\": 1}'::JSONB)",
            "(j @> CAST('{\"a\": 1}' AS JSONB))",
        ),
        (
            "n + 1",
            "NUMERIC",
            "(n + (1)::NUMERIC)",
            "(n + CAST('1' AS NUMERIC))",
        ),
    ] {
        let target = data_type(target);
        let declared = parse(declared);
        let mut context = Evidence {
            operators: vec![(&declared, comparison(None, Some(cast(&target))))],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

#[test]
fn proved_pattern_matches_take_the_operators_postgresql_stores() {
    let text = data_type("TEXT");
    let to_text = Some(cast(&text));
    let pattern = PatternCoercions {
        operator: BinaryOperator::PGLikeMatch,
        escape_function: None,
        subject: None,
        pattern: to_text.clone(),
        escape: None,
    };
    let escaped = PatternCoercions {
        escape: to_text.clone(),
        ..pattern.clone()
    };
    let varchar = PatternCoercions {
        subject: to_text.clone(),
        ..pattern.clone()
    };
    for (declared, proof, deparsed, canonical) in [
        (
            "s LIKE 'a%'",
            pattern.clone(),
            "(s ~~ 'a%'::text)",
            "(s ~~ CAST('a%' AS TEXT))",
        ),
        (
            "s NOT LIKE 'a%'",
            pattern.clone(),
            "(s !~~ 'a%'::text)",
            "(s !~~ CAST('a%' AS TEXT))",
        ),
        (
            "s ILIKE 'a%'",
            pattern.clone(),
            "(s ~~* 'a%'::text)",
            "(s ~~* CAST('a%' AS TEXT))",
        ),
        (
            "s NOT ILIKE 'a%'",
            pattern.clone(),
            "(s !~~* 'a%'::text)",
            "(s !~~* CAST('a%' AS TEXT))",
        ),
        (
            "s LIKE 'a%' ESCAPE '#'",
            escaped.clone(),
            "(s ~~ like_escape('a%'::text, '#'::text))",
            "(s ~~ like_escape(CAST('a%' AS TEXT), CAST('#' AS TEXT)))",
        ),
        (
            "s SIMILAR TO 'a%'",
            pattern.clone(),
            "(s ~ similar_to_escape('a%'::text))",
            "(s ~ similar_to_escape(CAST('a%' AS TEXT)))",
        ),
        (
            "s NOT SIMILAR TO 'a%' ESCAPE '#'",
            escaped.clone(),
            "(s !~ similar_to_escape('a%'::text, '#'::text))",
            "(s !~ similar_to_escape(CAST('a%' AS TEXT), CAST('#' AS TEXT)))",
        ),
        (
            "vc LIKE 'a%'",
            varchar.clone(),
            "((vc)::text ~~ 'a%'::text)",
            "(CAST(vc AS TEXT) ~~ CAST('a%' AS TEXT))",
        ),
        (
            "s LIKE vc",
            pattern.clone(),
            "(s ~~ (vc)::text)",
            "(s ~~ CAST(vc AS TEXT))",
        ),
    ] {
        let declared = parse(declared);
        let mut context = Evidence {
            patterns: vec![(&declared, proof.clone())],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

#[test]
fn a_pattern_proof_never_turns_an_oracle_like_kind_into_postgresql_like() {
    let text = data_type("TEXT");
    let oracle = sqlparser::dialect::OracleDialect {};
    for kind in ["LIKEC", "LIKE2", "LIKE4"] {
        let declared = Parser::new(&oracle)
            .try_with_sql(&format!("s {kind} 'a%'"))
            .unwrap()
            .parse_expr()
            .unwrap();
        let proof = PatternCoercions {
            operator: BinaryOperator::PGLikeMatch,
            escape_function: None,
            subject: None,
            pattern: Some(cast(&text)),
            escape: None,
        };
        let mut context = Evidence {
            patterns: vec![(&declared, proof)],
            ..Evidence::empty(&declared)
        };
        let canonical =
            Canonicalizer::normalize_with_context(&oracle, &declared, &mut context, Site::Check)
                .unwrap();
        assert_eq!(canonical.text(), format!("s {kind} 'a%'"));
    }
}

#[test]
fn a_proved_pattern_match_nested_in_a_check_keeps_its_grouping() {
    let text = data_type("TEXT");
    let declared = parse("NOT s LIKE 'a%' AND s LIKE 'b%'");
    let Expr::BinaryOp { left, right, .. } = &declared else {
        panic!("expected conjunction")
    };
    let Expr::UnaryOp { expr: negated, .. } = left.as_ref() else {
        panic!("expected negation")
    };
    let proof = PatternCoercions {
        operator: BinaryOperator::PGLikeMatch,
        escape_function: None,
        subject: None,
        pattern: Some(cast(&text)),
        escape: None,
    };
    let mut context = Evidence {
        patterns: vec![(negated, proof.clone()), (right, proof.clone())],
        ..Evidence::empty(&declared)
    };
    let deparsed = parse("((NOT (s ~~ 'a%'::text)) AND (s ~~ 'b%'::text))");
    let declared = normalize(&mut context).unwrap();
    assert_eq!(
        declared,
        "((NOT (s ~~ CAST('a%' AS TEXT))) AND (s ~~ CAST('b%' AS TEXT)))"
    );
    assert_eq!(
        declared,
        normalize(&mut Evidence::empty(&deparsed)).unwrap()
    );
}

#[test]
fn inconsistent_pattern_proofs_are_refused() {
    let text = data_type("TEXT");
    let escape_without_clause = PatternCoercions {
        operator: BinaryOperator::PGLikeMatch,
        escape_function: None,
        subject: None,
        pattern: None,
        escape: Some(cast(&text)),
    };
    let plain = PatternCoercions {
        escape: None,
        ..escape_without_clause.clone()
    };
    for (sql, proof) in [
        ("s LIKE 'a%'", escape_without_clause.clone()),
        ("s SIMILAR TO 'a%'", escape_without_clause.clone()),
        ("s LIKE ANY ('a%', 'b%')", plain.clone()),
    ] {
        let root = Parser::new(&sqlparser::dialect::SnowflakeDialect {})
            .try_with_sql(sql)
            .unwrap()
            .parse_expr()
            .unwrap();
        let mut context = Evidence {
            patterns: vec![(&root, proof.clone())],
            ..Evidence::empty(&root)
        };
        assert!(matches!(
            normalize(&mut context),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

#[test]
fn proved_ranges_compare_each_bound_as_postgresql_stores_it() {
    let (numeric, text) = (data_type("NUMERIC"), data_type("TEXT"));
    let unconverted = comparison(None, None);
    let to_text = comparison(Some(cast(&text)), Some(cast(&text)));
    for (declared, proof, deparsed, canonical) in [
        (
            "n BETWEEN 1 AND 10.5",
            RangeCoercions {
                low: comparison(None, Some(cast(&numeric))),
                high: unconverted.clone(),
            },
            "((n >= (1)::numeric) AND (n <= 10.5))",
            "((n >= CAST('1' AS NUMERIC)) AND (n <= 10.5))",
        ),
        (
            "v NOT BETWEEN 1 AND g",
            RangeCoercions {
                low: unconverted.clone(),
                high: unconverted.clone(),
            },
            "((v < 1) OR (v > g))",
            "((v < 1) OR (v > g))",
        ),
        (
            "vc NOT BETWEEN 'a' AND 'z'",
            RangeCoercions {
                low: to_text.clone(),
                high: to_text.clone(),
            },
            "(((vc)::text < 'a'::text) OR ((vc)::text > 'z'::text))",
            "((CAST(vc AS TEXT) < CAST('a' AS TEXT)) OR (CAST(vc AS TEXT) > CAST('z' AS TEXT)))",
        ),
        (
            "v BETWEEN -1 AND 2",
            RangeCoercions {
                low: comparison(None, Some(integer_constant())),
                high: unconverted.clone(),
            },
            "((v >= '-1'::integer) AND (v <= 2))",
            "((v >= CAST('-1' AS INTEGER)) AND (v <= 2))",
        ),
    ] {
        let declared = parse(declared);
        let mut context = Evidence {
            ranges: vec![(&declared, proof.clone())],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

#[test]
fn a_proved_range_nested_in_a_check_keeps_its_grouping() {
    let unconverted = RangeCoercions {
        low: comparison(None, None),
        high: comparison(None, None),
    };
    for (declared, deparsed, canonical) in [
        (
            "NOT v BETWEEN 1 AND 2 AND v > 0",
            "((NOT ((v >= 1) AND (v <= 2))) AND (v > 0))",
            "((NOT ((v >= 1) AND (v <= 2))) AND (v > 0))",
        ),
        (
            "(v BETWEEN 1 AND 2) = TRUE",
            "(((v >= 1) AND (v <= 2)) = true)",
            "(((v >= 1) AND (v <= 2)) = true)",
        ),
    ] {
        let declared = parse(declared);
        let Expr::BinaryOp { left, .. } = &declared else {
            panic!("expected a binary operation")
        };
        let (Expr::UnaryOp { expr: range, .. } | Expr::Nested(range)) = left.as_ref() else {
            panic!("expected a negated or parenthesized range")
        };
        let mut context = Evidence {
            ranges: vec![(range, unconverted.clone())],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

#[test]
fn boolean_connectives_are_never_asked_for_operand_conversions() {
    let root = parse("TRUE AND (FALSE OR TRUE)");
    let mut context = Evidence {
        strict: true,
        ..Evidence::empty(&root)
    };
    assert_eq!(normalize(&mut context).unwrap(), "true");
}

/// Canonicalizes `declared` with `membership` proved for its root `IN` list and asserts that
/// PostgreSQL's deparse of it, read without any proof, has the same canonical text.
fn reconcile_membership(
    declared: &str,
    membership: MembershipCoercions<'_>,
    deparsed: &str,
) -> String {
    let declared = parse(declared);
    let mut context = Evidence {
        memberships: vec![(&declared, membership)],
        ..Evidence::empty(&declared)
    };
    let canonical = normalize(&mut context).unwrap();
    let deparsed = parse(deparsed);
    assert_eq!(
        canonical,
        normalize(&mut Evidence::empty(&deparsed)).unwrap()
    );
    canonical
}

fn in_array(conversion: Option<Coercion<'_>>) -> MembershipElement<'_> {
    MembershipElement::Array(conversion)
}

fn compared<'a>(left: Option<Coercion<'a>>, right: Option<Coercion<'a>>) -> MembershipElement<'a> {
    MembershipElement::Comparison(comparison(left, right))
}

fn plain_array() -> Option<ArrayCoercions<'static>> {
    Some(ArrayCoercions {
        comparison: comparison(None, None),
        array: None,
    })
}

#[test]
fn proved_in_lists_match_postgresql_array_comparisons() {
    let text = data_type("TEXT");
    let varchar = data_type("CHARACTER VARYING");
    let text_array = data_type("TEXT[]");
    let bpchar = data_type("bpchar");
    let to_text = Some(cast(&text));
    let text_pair = [in_array(to_text.clone()), in_array(to_text.clone())];

    assert_eq!(
        reconcile_membership(
            "s IN ('a', 'b')",
            MembershipCoercions {
                array: plain_array(),
                elements: text_pair.to_vec(),
            },
            "(s = ANY (ARRAY['a'::text, 'b'::text]))",
        ),
        "s = ANY(CAST('{a,b}' AS TEXT[]))"
    );
    assert_eq!(
        reconcile_membership(
            "s NOT IN ('a', 'b')",
            MembershipCoercions {
                array: plain_array(),
                elements: text_pair.to_vec(),
            },
            "(s <> ALL (ARRAY['a'::text, 'b'::text]))",
        ),
        "s != ALL(CAST('{a,b}' AS TEXT[]))"
    );
    let to_varchar = Some(cast(&varchar));
    assert_eq!(
        reconcile_membership(
            "v IN ('a', 'b')",
            MembershipCoercions {
                array: Some(ArrayCoercions {
                    comparison: comparison(to_text.clone(), None),
                    array: Some(cast(&text_array)),
                }),
                elements: vec![in_array(to_varchar.clone()), in_array(to_varchar.clone())],
            },
            "((v)::text = ANY ((ARRAY['a'::character varying, 'b'::character varying])::text[]))",
        ),
        "CAST(v AS TEXT) = ANY(CAST('{a,b}' AS TEXT[]))"
    );
    let to_bpchar = Some(cast(&bpchar));
    reconcile_membership(
        "c IN ('a', 'b')",
        MembershipCoercions {
            array: plain_array(),
            elements: vec![in_array(to_bpchar.clone()), in_array(to_bpchar.clone())],
        },
        "(c = ANY (ARRAY['a'::bpchar, 'b'::bpchar]))",
    );
    reconcile_membership(
        "s IN ('a', 'b', NULL)",
        MembershipCoercions {
            array: plain_array(),
            elements: vec![
                in_array(to_text.clone()),
                in_array(to_text.clone()),
                in_array(to_text.clone()),
            ],
        },
        "(s = ANY (ARRAY['a'::text, 'b'::text, NULL::text]))",
    );
    assert_eq!(
        reconcile_membership(
            "i IN (1, 2)",
            MembershipCoercions {
                array: plain_array(),
                elements: vec![in_array(None), in_array(None)],
            },
            "(i = ANY (ARRAY[1, 2]))",
        ),
        "i = ANY(CAST('{1,2}' AS INTEGER[]))"
    );
    reconcile_membership(
        "i IN ('1', '2')",
        MembershipCoercions {
            array: plain_array(),
            elements: vec![
                in_array(Some(literal(BuiltinType::Integer))),
                in_array(Some(literal(BuiltinType::Integer))),
            ],
        },
        "(i = ANY (ARRAY[1, 2]))",
    );
    assert_eq!(
        reconcile_membership(
            "i IN (-1, 2)",
            MembershipCoercions {
                array: plain_array(),
                elements: vec![in_array(Some(integer_constant())), in_array(None)],
            },
            "(i = ANY (ARRAY['-1'::integer, 2]))",
        ),
        "i = ANY(CAST('{-1,2}' AS INTEGER[]))"
    );
}

#[test]
fn computed_membership_array_matches_deparse() {
    assert_eq!(
        reconcile_membership(
            "i IN (1, 2)",
            MembershipCoercions {
                array: plain_array(),
                elements: vec![in_array(None), in_array(None)],
            },
            "(i = ANY (ARRAY[1, 2]))",
        ),
        "i = ANY(CAST('{1,2}' AS INTEGER[]))"
    );
}

#[test]
fn membership_and_resolved_constructor_share_constant_admission() {
    let declared = parse("i IN ('1', '2')");
    let deparsed = parse("i = ANY (ARRAY[1, 2])");
    let mut declared_context = Evidence {
        memberships: vec![(
            &declared,
            MembershipCoercions {
                array: plain_array(),
                elements: vec![
                    in_array(Some(literal(BuiltinType::Integer))),
                    in_array(Some(literal(BuiltinType::Integer))),
                ],
            },
        )],
        ..Evidence::empty(&declared)
    };
    let mut deparsed_context = Evidence {
        quantified: vec![(
            &deparsed,
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Constructor(vec![None, None]),
                array: None,
            },
        )],
        ..Evidence::empty(&deparsed)
    };
    assert_eq!(
        normalize(&mut declared_context).unwrap(),
        normalize(&mut deparsed_context).unwrap()
    );
}

#[test]
fn proved_in_lists_match_postgresql_comparison_chains() {
    let text = data_type("TEXT");
    let to_text = Some(cast(&text));
    assert_eq!(
        reconcile_membership(
            "s IN ('a')",
            MembershipCoercions {
                array: None,
                elements: vec![compared(None, to_text.clone())],
            },
            "(s = 'a'::text)",
        ),
        "(s = CAST('a' AS TEXT))"
    );
    reconcile_membership(
        "i IN ('7')",
        MembershipCoercions {
            array: None,
            elements: vec![compared(None, Some(literal(BuiltinType::Integer)))],
        },
        "(i = 7)",
    );
    assert_eq!(
        reconcile_membership(
            "s IN ('a', u, w)",
            MembershipCoercions {
                array: None,
                elements: vec![
                    compared(None, to_text.clone()),
                    compared(None, None),
                    compared(None, None)
                ],
            },
            "(((s = 'a'::text) OR (s = u)) OR (s = w))",
        ),
        "(((s = CAST('a' AS TEXT)) OR (s = u)) OR (s = w))"
    );
    assert_eq!(
        reconcile_membership(
            "s IN ('a', 'b', u, 'c', w)",
            MembershipCoercions {
                array: plain_array(),
                elements: vec![
                    in_array(to_text.clone()),
                    in_array(to_text.clone()),
                    compared(None, None),
                    in_array(to_text.clone()),
                    compared(None, None),
                ],
            },
            "(((s = ANY (ARRAY['a'::text, 'b'::text, 'c'::text])) OR (s = u)) OR (s = w))",
        ),
        "(((s = ANY(CAST('{a,b,c}' AS TEXT[]))) OR (s = u)) OR (s = w))"
    );
    assert_eq!(
        reconcile_membership(
            "s NOT IN ('a', u)",
            MembershipCoercions {
                array: None,
                elements: vec![compared(None, to_text.clone()), compared(None, None)],
            },
            "((s <> 'a'::text) AND (s <> u))",
        ),
        "((s != CAST('a' AS TEXT)) AND (s != u))"
    );
    assert_eq!(
        reconcile_membership(
            "v IN ('a', u)",
            MembershipCoercions {
                array: None,
                elements: vec![
                    compared(to_text.clone(), to_text.clone()),
                    compared(to_text.clone(), None)
                ],
            },
            "(((v)::text = 'a'::text) OR ((v)::text = u))",
        ),
        "((CAST(v AS TEXT) = CAST('a' AS TEXT)) OR (CAST(v AS TEXT) = u))"
    );
    reconcile_membership(
        "i IN (j, 1)",
        MembershipCoercions {
            array: None,
            elements: vec![compared(None, None), compared(None, None)],
        },
        "((i = j) OR (i = 1))",
    );
}

#[test]
fn a_proved_in_list_nested_in_a_check_keeps_the_deparsed_grouping() {
    let text = data_type("TEXT");
    let to_text = Some(cast(&text));
    let elements = [in_array(to_text.clone()), in_array(to_text.clone())];
    let declared = parse("v > 0 AND s IN ('a', 'b')");
    let (_, membership) = operands(&declared);
    let mut context = Evidence {
        memberships: vec![(
            membership,
            MembershipCoercions {
                array: plain_array(),
                elements: elements.to_vec(),
            },
        )],
        ..Evidence::empty(&declared)
    };
    let deparsed = parse("((v > 0) AND (s = ANY (ARRAY['a'::text, 'b'::text])))");
    let declared = normalize(&mut context).unwrap();
    assert_eq!(declared, "((v > 0) AND (s = ANY(CAST('{a,b}' AS TEXT[]))))");
    assert_eq!(
        declared,
        normalize(&mut Evidence::empty(&deparsed)).unwrap()
    );
}

#[test]
fn a_folded_literal_comparison_matches_its_deparse() {
    let declared = parse("i = '7'");
    let mut context = Evidence {
        operators: vec![(
            &declared,
            comparison(None, Some(literal(BuiltinType::Integer))),
        )],
        ..Evidence::empty(&declared)
    };
    let deparsed = parse("(i = 7)");
    let declared = normalize(&mut context).unwrap();
    assert_eq!(declared, "(i = 7)");
    assert_eq!(
        declared,
        normalize(&mut Evidence::empty(&deparsed)).unwrap()
    );
}

#[test]
fn a_converted_folded_number_takes_the_cast_of_its_cast_postgresql_stores() {
    let declared = parse("n = -1");
    let mut context = Evidence {
        operators: vec![(
            &declared,
            comparison(None, Some(literal(BuiltinType::Numeric(None)))),
        )],
        ..Evidence::empty(&declared)
    };
    let canonical = normalize(&mut context).unwrap();
    assert_eq!(canonical, "(n = CAST('-1' AS NUMERIC))");
    let deparsed = parse("(n = ('-1'::integer)::numeric)");
    let Expr::Nested(stored_comparison) = &deparsed else {
        panic!("expected parenthesized comparison");
    };
    let mut stored = Evidence {
        casts: vec![(operands(stored_comparison).1, true)],
        ..Evidence::empty(&deparsed)
    };
    assert_eq!(canonical, normalize(&mut stored).unwrap());

    let array = "(n = ANY (ARRAY[('-1'::integer)::numeric, 2.5]))";
    assert_eq!(
        reconcile_membership(
            "n IN (-1, 2.5)",
            MembershipCoercions {
                array: plain_array(),
                elements: vec![
                    in_array(Some(literal(BuiltinType::Numeric(None)))),
                    in_array(None)
                ],
            },
            array,
        ),
        "n = ANY(CAST('{-1,2.5}' AS NUMERIC[]))"
    );
    reconcile_quantified(
        "n = ANY (ARRAY[-1, 2.5])",
        QuantifiedCoercions::Scalar {
            comparison: comparison(None, None),
            elements: QuantifiedElements::Constructor(vec![
                Some(literal(BuiltinType::Numeric(None))),
                None,
            ]),
            array: None,
        },
        array,
    );
}

#[test]
fn a_conversion_goes_under_the_collation_as_postgresql_applies_it() {
    let text = data_type("TEXT");
    let to_text = Some(cast(&text));
    let to_one = Some(literal(BuiltinType::Integer));
    for (declared, left, right, deparsed, canonical) in [
        (
            "s = 'a' COLLATE \"C\"",
            None,
            to_text.clone(),
            "(s = ('a'::text COLLATE \"C\"))",
            "(s = (CAST('a' AS TEXT) COLLATE \"C\"))",
        ),
        (
            "s = (('a') COLLATE \"C\")",
            None,
            to_text.clone(),
            "(s = ('a'::text COLLATE \"C\"))",
            "(s = (CAST('a' AS TEXT) COLLATE \"C\"))",
        ),
        (
            "vc = ('a' COLLATE \"C\")",
            to_text.clone(),
            to_text.clone(),
            "((vc)::text = ('a'::text COLLATE \"C\"))",
            "(CAST(vc AS TEXT) = (CAST('a' AS TEXT) COLLATE \"C\"))",
        ),
        (
            "v = '1' COLLATE \"C\"",
            None,
            to_one.clone(),
            "(v = 1)",
            "(v = 1)",
        ),
    ] {
        let declared = parse(declared);
        let mut context = Evidence {
            operators: vec![(&declared, comparison(left, right))],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

#[test]
fn an_in_list_element_converts_under_its_collation() {
    let text = data_type("TEXT");
    let to_text = Some(cast(&text));
    assert_eq!(
        reconcile_membership(
            "s IN ('a' COLLATE \"C\", 'b')",
            MembershipCoercions {
                array: plain_array(),
                elements: vec![in_array(to_text.clone()), in_array(to_text.clone())],
            },
            "(s = ANY (ARRAY[('a'::text COLLATE \"C\"), 'b'::text]))",
        ),
        "s = ANY(ARRAY[CAST('a' AS TEXT) COLLATE \"C\", CAST('b' AS TEXT)])"
    );
    reconcile_membership(
        "v IN ('1' COLLATE \"C\", '2')",
        MembershipCoercions {
            array: plain_array(),
            elements: vec![
                in_array(Some(literal(BuiltinType::Integer))),
                in_array(Some(literal(BuiltinType::Integer))),
            ],
        },
        "(v = ANY (ARRAY[1, 2]))",
    );
}

#[test]
fn inconsistent_membership_proofs_are_refused() {
    let text = data_type("TEXT");
    let to_text = Some(cast(&text));
    let root = parse("s IN ('a', u)");
    let empty = Expr::In {
        expr: Box::new(parse("s")),
        target: InTarget::List(Vec::new()),
        negated: false,
        global: false,
    };
    for (root, membership) in [
        (
            &root,
            MembershipCoercions {
                array: None,
                elements: vec![compared(None, to_text.clone())],
            },
        ),
        (
            &root,
            MembershipCoercions {
                array: None,
                elements: vec![in_array(to_text.clone()), compared(None, None)],
            },
        ),
        (
            &root,
            MembershipCoercions {
                array: plain_array(),
                elements: vec![compared(None, to_text.clone()), compared(None, None)],
            },
        ),
        (
            &empty,
            MembershipCoercions {
                array: None,
                elements: vec![],
            },
        ),
    ] {
        let mut context = Evidence {
            memberships: vec![(root, membership)],
            ..Evidence::empty(root)
        };
        assert!(matches!(
            normalize(&mut context),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

/// Canonicalizes `declared` with `coercions` proved for its root quantified comparison and
/// asserts that PostgreSQL's deparse of it, read without any proof, has the same canonical text.
fn reconcile_quantified(
    declared: &str,
    coercions: QuantifiedCoercions<'_>,
    deparsed: &str,
) -> String {
    let declared = parse(declared);
    let mut context = Evidence {
        quantified: vec![(&declared, coercions.clone())],
        ..Evidence::empty(&declared)
    };
    let canonical = normalize(&mut context).unwrap();
    let deparsed = parse(deparsed);
    assert_eq!(
        canonical,
        normalize(&mut Evidence::empty(&deparsed)).unwrap()
    );
    canonical
}

#[test]
fn proved_quantified_comparisons_match_postgresql_deparse() {
    // A proof may spell a target with any keyword PostgreSQL reads as the same type.
    let (text, varchar, bpchar) = (data_type("TEXT"), data_type("VARCHAR"), data_type("bpchar"));
    let (text_array, bpchar_array) = (data_type("TEXT[]"), data_type("bpchar[]"));
    let to_text = Some(cast(&text));
    let to_varchar = Some(cast(&varchar));
    let to_bpchar = Some(cast(&bpchar));
    let to_text_array = Some(cast(&text_array));
    let to_bpchar_array = Some(cast(&bpchar_array));

    assert_eq!(
        reconcile_quantified(
            "c = ANY (ARRAY['ab '::varchar, 'x'])",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Constructor(vec![None, to_varchar.clone()]),
                array: to_bpchar_array.clone(),
            },
            "(c = ANY ((ARRAY['ab '::character varying, 'x'::character varying])::bpchar[]))",
        ),
        "c = ANY(CAST('{\"ab \",x}' AS bpchar[]))"
    );
    assert_eq!(
        reconcile_quantified(
            "c = ANY (ARRAY['x'::char(2), 'ab '::varchar])",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Constructor(vec![None, to_bpchar.clone()]),
                array: None,
            },
            "(c = ANY (ARRAY['x'::character(2), ('ab '::character varying)::bpchar]))",
        ),
        "c = ANY(ARRAY[CAST('x' AS CHARACTER(2)), CAST('ab ' AS bpchar)])"
    );
    reconcile_quantified(
        "c = ANY (ARRAY['ab '::text])",
        QuantifiedCoercions::Scalar {
            comparison: comparison(to_text.clone(), None),
            elements: QuantifiedElements::Constructor(vec![None]),
            array: None,
        },
        "((c)::text = ANY (ARRAY['ab '::text]))",
    );
    reconcile_quantified(
        "s = ANY (ARRAY['ab ', 'x'])",
        QuantifiedCoercions::Scalar {
            comparison: comparison(None, None),
            elements: QuantifiedElements::Constructor(vec![to_text.clone(), to_text.clone()]),
            array: None,
        },
        "(s = ANY (ARRAY['ab '::text, 'x'::text]))",
    );
    assert_eq!(
        reconcile_quantified(
            "v = ANY (ARRAY['a', 'b'])",
            QuantifiedCoercions::Scalar {
                comparison: comparison(to_text.clone(), None),
                elements: QuantifiedElements::Constructor(vec![to_text.clone(), to_text.clone()]),
                array: None,
            },
            "((v)::text = ANY (ARRAY['a'::text, 'b'::text]))",
        ),
        "CAST(v AS TEXT) = ANY(CAST('{a,b}' AS TEXT[]))"
    );
    assert_eq!(
        reconcile_quantified(
            "s <> ALL (ARRAY['a'::varchar, 'b'])",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Constructor(vec![None, to_varchar.clone()]),
                array: to_text_array.clone(),
            },
            "(s <> ALL ((ARRAY['a'::character varying, 'b'::character varying])::text[]))",
        ),
        "s != ALL(CAST('{a,b}' AS TEXT[]))"
    );
    assert_eq!(
        reconcile_quantified(
            "s = ANY (ARRAY['a', 'b']::text[])",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::PushedCast(vec![to_text.clone(), to_text.clone()]),
                array: None,
            },
            "(s = ANY (ARRAY['a'::text, 'b'::text]))",
        ),
        "s = ANY(CAST('{a,b}' AS TEXT[]))"
    );
    reconcile_quantified(
        "c = ANY (CAST((ARRAY['a', 'b']) AS varchar[]))",
        QuantifiedCoercions::Scalar {
            comparison: comparison(None, None),
            elements: QuantifiedElements::PushedCast(vec![to_varchar.clone(), to_varchar.clone()]),
            array: to_bpchar_array.clone(),
        },
        "(c = ANY ((ARRAY['a'::character varying, 'b'::character varying])::bpchar[]))",
    );
    assert_eq!(
        reconcile_quantified(
            "s = ANY ('{a,b}')",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Whole,
                array: to_text_array.clone(),
            },
            "(s = ANY ('{a,b}'::text[]))",
        ),
        "s = ANY(CAST('{a,b}' AS TEXT[]))"
    );
    reconcile_quantified(
        "s = SOME (ARRAY['a'])",
        QuantifiedCoercions::Scalar {
            comparison: comparison(None, None),
            elements: QuantifiedElements::Constructor(vec![to_text.clone()]),
            array: None,
        },
        "(s = ANY (ARRAY['a'::text]))",
    );
}

/// Returns the `IN`, `ANY` or `ALL` occurrence at the root of `expr` or on the right of its
/// connective.
fn tested_occurrence(expr: &Expr) -> &Expr {
    match expr {
        Expr::BinaryOp { right, .. } => tested_occurrence(right),
        Expr::Nested(inner) => tested_occurrence(inner),
        Expr::In { .. } | Expr::AnyOp { .. } | Expr::AllOp { .. } => expr,
        _ => panic!("expected an IN, ANY or ALL occurrence"),
    }
}

#[test]
fn proved_subquery_memberships_match_postgresql_deparse() {
    let text = data_type("TEXT");
    let to_text = Some(cast(&text));
    let to_subject = Some(literal(BuiltinType::Uuid));
    for (declared, left, deparsed, canonical) in [
        (
            "'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11' IN (SELECT s FROM u)",
            Some(literal(BuiltinType::Uuid)),
            "('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid IN ( SELECT s FROM u))",
            "CAST('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11' AS UUID) IN (SELECT s FROM u)",
        ),
        (
            "'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11' NOT IN (SELECT s FROM u)",
            to_subject,
            "(NOT ('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid IN ( SELECT s FROM u)))",
            "NOT (CAST('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11' AS UUID) IN (SELECT s FROM u))",
        ),
        (
            "c NOT IN (SELECT t FROM u)",
            Some(cast(&text)),
            "(NOT ((c)::text IN ( SELECT t FROM u)))",
            "NOT (CAST(c AS TEXT) IN (SELECT t FROM u))",
        ),
        (
            "t IN (SELECT c FROM u)",
            None,
            "(t IN ( SELECT c FROM u))",
            "t IN (SELECT c FROM u)",
        ),
        (
            "i > 0 AND c NOT IN (SELECT t FROM u)",
            to_text,
            "((i > 0) AND (NOT ((c)::text IN ( SELECT t FROM u))))",
            "((i > 0) AND (NOT (CAST(c AS TEXT) IN (SELECT t FROM u))))",
        ),
    ] {
        let declared = parse(declared);
        let mut context = Evidence {
            quantified: vec![(
                tested_occurrence(&declared),
                QuantifiedCoercions::Scalar {
                    comparison: comparison(left, None),
                    elements: QuantifiedElements::Whole,
                    array: None,
                },
            )],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

fn row_subquery_proof<'a>(fields: &[Option<Coercion<'a>>]) -> QuantifiedCoercions<'a> {
    QuantifiedCoercions::Row(
        fields
            .iter()
            .map(|field| Some(comparison(field.clone(), None)))
            .collect(),
    )
}

#[test]
fn proved_row_subquery_comparisons_match_postgresql_deparse() {
    let text = data_type("TEXT");
    let to_text = Some(cast(&text));
    let constants = [
        Some(literal(BuiltinType::Uuid)),
        Some(literal(BuiltinType::Bigint)),
    ];
    for (declared, fields, deparsed, canonical) in [
        (
            "(org, kind) IN (SELECT org, kind FROM caps)",
            &[None, to_text.clone()][..],
            "((org, (kind)::text) IN ( SELECT org, kind FROM caps))",
            "(org, CAST(kind AS TEXT)) IN (SELECT org, kind FROM caps)",
        ),
        (
            "(kind, n) <> ALL (SELECT s, i FROM t)",
            &[to_text.clone(), None],
            "(((kind)::text, n) <> ALL ( SELECT s, i FROM t))",
            "(CAST(kind AS TEXT), n) != ALL(SELECT s, i FROM t)",
        ),
        (
            "(kind, n) NOT IN (SELECT s, i FROM t)",
            &[to_text.clone(), None],
            "(NOT (((kind)::text, n) IN ( SELECT s, i FROM t)))",
            "NOT ((CAST(kind AS TEXT), n) IN (SELECT s, i FROM t))",
        ),
        (
            "(kind, n) < ANY (SELECT s, i FROM t)",
            &[to_text.clone(), None],
            "(((kind)::text, n) < ANY ( SELECT s, i FROM t))",
            "(CAST(kind AS TEXT), n) < ANY(SELECT s, i FROM t)",
        ),
        (
            "('A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11', '7') IN (SELECT g, i FROM t)",
            &constants,
            "(('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid, '7'::bigint) IN ( SELECT g, i FROM t))",
            "(CAST('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11' AS UUID), CAST('7' AS BIGINT)) IN (SELECT g, i FROM t)",
        ),
        (
            "ROW(kind, n) IN (SELECT s, i FROM t)",
            &[to_text.clone(), None],
            "(((kind)::text, n) IN ( SELECT s, i FROM t))",
            "(CAST(kind AS TEXT), n) IN (SELECT s, i FROM t)",
        ),
        (
            "ROW(kind) IN (SELECT s FROM t)",
            core::slice::from_ref(&to_text),
            "((kind)::text IN ( SELECT s FROM t))",
            "CAST(kind AS TEXT) IN (SELECT s FROM t)",
        ),
        (
            "row(kind) <> ALL (SELECT s FROM t)",
            &[None],
            "(kind <> ALL ( SELECT s FROM t))",
            "kind != ALL(SELECT s FROM t)",
        ),
        (
            "(kind COLLATE \"C\", n) IN (SELECT s, i FROM t)",
            &[to_text.clone(), None],
            "((((kind)::text COLLATE \"C\"), n) IN ( SELECT s, i FROM t))",
            "(CAST(kind AS TEXT) COLLATE \"C\", n) IN (SELECT s, i FROM t)",
        ),
        (
            "(org, kind) IN (SELECT r.org, r.kind FROM jsonb_to_recordset(j) AS r(org UUID, kind TEXT))",
            &[None, to_text.clone()],
            "((org, (kind)::text) IN ( SELECT r.org, r.kind FROM jsonb_to_recordset(j) r(org uuid, kind text)))",
            "(org, CAST(kind AS TEXT)) IN (SELECT r.org, r.kind FROM jsonb_to_recordset(j) r(org UUID, kind TEXT))",
        ),
        (
            "i > 0 AND ((kind, n)) IN (SELECT s, i FROM t)",
            &[Some(cast(&text)), None],
            "((i > 0) AND (((kind)::text, n) IN ( SELECT s, i FROM t)))",
            "((i > 0) AND ((CAST(kind AS TEXT), n) IN (SELECT s, i FROM t)))",
        ),
    ] {
        let declared = parse(declared);
        let mut context = Evidence {
            quantified: vec![(tested_occurrence(&declared), row_subquery_proof(fields))],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

/// The row comparison of `expr`, itself or the right operand of a comparison wrapping it.
fn row_occurrence(expr: &Expr) -> &Expr {
    fn is_row(expr: &Expr) -> bool {
        match expr {
            Expr::Nested(inner) => is_row(inner),
            Expr::Tuple(_) | Expr::Function(_) => true,
            _ => false,
        }
    }
    match expr {
        Expr::Nested(inner) => row_occurrence(inner),
        Expr::BinaryOp { left, right, .. } if !is_row(left) => row_occurrence(right),
        _ => expr,
    }
}

fn row_proof<'a>(fields: &[Option<Coercion<'a>>]) -> Vec<Option<OperatorCoercions<'a>>> {
    fields
        .iter()
        .map(|field| Some(comparison(field.clone(), None)))
        .collect()
}

#[test]
fn proved_row_comparisons_match_postgresql_deparse() {
    let text = data_type("TEXT");
    let to_text = Some(cast(&text));
    for (declared, fields, deparsed) in [
        (
            "(a, b) <> (c, d)",
            &[None, None][..],
            "((a <> c) OR (b <> d))",
        ),
        ("(a, b) = (c, d)", &[None, None], "((a = c) AND (b = d))"),
        (
            "(v, b) = (t, d)",
            &[to_text.clone(), None],
            "(((v)::text = t) AND (b = d))",
        ),
        (
            "(v, b) != (t, d)",
            &[to_text.clone(), None],
            "(((v)::text <> t) OR (b <> d))",
        ),
        (
            "(a, b, c) = (b, c, d)",
            &[None, None, None],
            "((a = b) AND (b = c) AND (c = d))",
        ),
        (
            "ROW(a, b) = ROW(c, d)",
            &[None, None],
            "((a = c) AND (b = d))",
        ),
        (
            "ROW(v) = ROW(t)",
            core::slice::from_ref(&to_text),
            "((v)::text = t)",
        ),
        ("((a, b)) = (c, d)", &[None, None], "((a = c) AND (b = d))"),
        (
            "(a = 1) = ((a, b) = (c, d))",
            &[None, None],
            "((a = 1) = ((a = c) AND (b = d)))",
        ),
        (
            "i > 0 AND (v, b) = (t, d)",
            &[to_text.clone(), None],
            "((i > 0) AND (((v)::text = t) AND (b = d)))",
        ),
    ] {
        let declared = parse(declared);
        let mut context = Evidence {
            rows: vec![(row_occurrence(&declared), row_proof(fields))],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&mut context).unwrap();
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

#[test]
fn unproved_row_comparisons_read_field_by_field() {
    for (declared, deparsed) in [
        ("(a, b) <> (c, d)", "((a <> c) OR (b <> d))"),
        (
            "(a = 1) = ((a, b) = (c, d))",
            "((a = 1) = ((a = c) AND (b = d)))",
        ),
    ] {
        let declared = parse(declared);
        let deparsed = parse(deparsed);
        assert_eq!(
            normalize(&mut Evidence::empty(&declared)).unwrap(),
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

/// Asserts that each pair of expressions canonicalizes to two different texts without proofs.
fn assert_canonically_distinct(pairs: &[(&str, &str)]) {
    for (left, right) in pairs {
        let left = parse(left);
        let right = parse(right);
        assert_ne!(
            normalize(&mut Evidence::empty(&left)).unwrap(),
            normalize(&mut Evidence::empty(&right)).unwrap()
        );
    }
}

#[test]
fn row_comparisons_postgresql_keeps_whole_are_not_split() {
    assert_canonically_distinct(&[
        ("(a, b) < (c, d)", "((a < c) AND (b < d))"),
        ("(a, b) = (c, d, e)", "((a = c) AND (b = d))"),
    ]);
}

#[test]
fn a_row_resolution_error_refuses_the_expression() {
    let declared = parse("(a, b) = (c, d)");
    let mut context = Evidence {
        strict: true,
        ..Evidence::empty(&declared)
    };
    assert!(matches!(
        normalize(&mut context),
        Err(CanonicalizeError::Unsupported(reason)) if reason == "foreign row occurrence"
    ));
}

/// PostgreSQL refuses to compare rows of zero width, so they have no field-wise spelling.
#[test]
fn zero_width_rows_are_compared_as_written() {
    let declared = parse("ROW() = ROW()");
    assert_eq!(
        normalize(&mut Evidence::empty(&declared)).unwrap(),
        "(row() = row())"
    );
}

#[test]
fn a_row_proof_without_one_comparison_per_field_is_refused() {
    let declared = parse("(a, b) = (c, d)");
    let mut context = Evidence {
        rows: vec![(&declared, row_proof(&[None]))],
        ..Evidence::empty(&declared)
    };
    assert!(matches!(
        normalize(&mut context),
        Err(CanonicalizeError::Unsupported(_))
    ));
}

/// A strict context lists no call answer, so this renders only when a `ROW(...)` constructor
/// whose fields a row proof converts is never asked of `call_resolution`.
#[test]
fn a_row_converted_field_by_field_is_never_asked_as_a_call() {
    let declared = parse("ROW(kind, n) IN (SELECT 'a', 1 FROM u)");
    let text = data_type("TEXT");
    let fields = [Some(cast(&text)), None];
    let Expr::In { expr: row, .. } = &declared else {
        panic!("expected a subquery membership")
    };
    let Expr::Function(function) = row.as_ref() else {
        panic!("expected a ROW constructor")
    };
    let FunctionArguments::List(arguments) = &function.args else {
        panic!("expected ROW fields")
    };
    let [
        FunctionArg::Unnamed(FunctionArgExpr::Expr(kind)),
        FunctionArg::Unnamed(FunctionArgExpr::Expr(n)),
    ] = arguments.args.as_slice()
    else {
        panic!("expected two unnamed fields")
    };
    let mut context = Evidence {
        columns: vec![
            (kind, reference(&["p", "kind"])),
            (n, reference(&["p", "n"])),
        ],
        quantified: vec![(&declared, row_subquery_proof(&fields))],
        strict: true,
        ..Evidence::empty(&declared)
    };
    assert_eq!(
        normalize(&mut context).unwrap(),
        "(CAST(p.kind AS TEXT), p.n) IN (SELECT 'a', 1 FROM u)"
    );
}

#[test]
fn a_proved_quantified_comparison_nested_in_a_check_keeps_the_deparsed_grouping() {
    let text = data_type("TEXT");
    let elements = [Some(cast(&text))];
    let coercions = QuantifiedCoercions::Scalar {
        comparison: comparison(None, None),
        elements: QuantifiedElements::Constructor(elements.to_vec()),
        array: None,
    };
    for (declared, deparsed, canonical) in [
        (
            "i > 0 AND s = ANY (ARRAY['a'])",
            "((i > 0) AND (s = ANY (ARRAY['a'::text])))",
            "((i > 0) AND (s = ANY(CAST('{a}' AS TEXT[]))))",
        ),
        (
            "NOT (s = ANY (ARRAY['a']))",
            "(NOT (s = ANY (ARRAY['a'::text])))",
            "NOT (s = ANY(CAST('{a}' AS TEXT[])))",
        ),
    ] {
        let declared = parse(declared);
        let quantified = match &declared {
            Expr::BinaryOp { right, .. } => right.as_ref(),
            Expr::UnaryOp { expr, .. } => expr.as_ref(),
            _ => panic!("expected a connective"),
        };
        let quantified = match quantified {
            Expr::Nested(inner) => inner.as_ref(),
            quantified => quantified,
        };
        let mut context = Evidence {
            quantified: vec![(quantified, coercions.clone())],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

#[test]
fn a_pushed_cast_is_never_asked_as_an_identity() {
    let declared = parse("s = ANY (ARRAY['a', 'b']::text[])");
    let text = data_type("TEXT");
    let elements = vec![Some(cast(&text)), Some(cast(&text))];
    let Expr::AnyOp { left, .. } = &declared else {
        panic!("expected a quantified comparison")
    };
    let mut context = Evidence {
        columns: vec![(left, reference(&["s"]))],
        quantified: vec![(
            &declared,
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::PushedCast(elements),
                array: None,
            },
        )],
        strict: true,
        ..Evidence::empty(&declared)
    };
    assert_eq!(
        normalize(&mut context).unwrap(),
        "s = ANY(CAST('{a,b}' AS TEXT[]))"
    );
}

#[test]
fn inconsistent_quantified_proofs_are_refused() {
    let text = data_type("TEXT");
    let text_array = data_type("TEXT[]");
    let to_text = Some(cast(&text));
    let to_text_array = Some(cast(&text_array));
    for (sql, coercions) in [
        (
            "s = ANY ('{a,b}')",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Constructor(vec![to_text.clone(), to_text.clone()]),
                array: None,
            },
        ),
        (
            "s = ANY (ARRAY['a', 'b'])",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Constructor(vec![to_text.clone()]),
                array: None,
            },
        ),
        (
            "s = ANY (ARRAY['a'])",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::PushedCast(vec![to_text.clone()]),
                array: None,
            },
        ),
        (
            "s = ANY ('{a}'::text[])",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::PushedCast(vec![to_text.clone()]),
                array: None,
            },
        ),
        (
            "s = ANY (SELECT t FROM u)",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Whole,
                array: to_text_array.clone(),
            },
        ),
        (
            "s IN (SELECT t FROM u)",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Whole,
                array: to_text_array,
            },
        ),
        (
            "s NOT IN (SELECT t FROM u)",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Constructor(vec![to_text.clone()]),
                array: None,
            },
        ),
        (
            "s IN (SELECT t FROM u)",
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::PushedCast(vec![Some(cast(&text))]),
                array: None,
            },
        ),
        (
            "(s, i) IN (SELECT t, i FROM u)",
            row_subquery_proof(core::slice::from_ref(&to_text)),
        ),
        (
            "s IN (SELECT t FROM u)",
            row_subquery_proof(core::slice::from_ref(&to_text)),
        ),
        (
            "(s, i) = ANY (x)",
            row_subquery_proof(&[to_text.clone(), None]),
        ),
        (
            "(s, i) NOT IN (SELECT t, i FROM u)",
            QuantifiedCoercions::Scalar {
                comparison: comparison(to_text.clone(), None),
                elements: QuantifiedElements::Whole,
                array: None,
            },
        ),
        (
            "ROW(s) = ANY (SELECT t FROM u)",
            QuantifiedCoercions::Scalar {
                comparison: comparison(to_text.clone(), None),
                elements: QuantifiedElements::Whole,
                array: None,
            },
        ),
        (
            "\"row\"(s, i) IN (SELECT t, i FROM u)",
            row_subquery_proof(&[to_text.clone(), None]),
        ),
        (
            "public.row(s, i) IN (SELECT t, i FROM u)",
            row_subquery_proof(&[to_text.clone(), None]),
        ),
        ("ROW() IN (SELECT t FROM u)", row_subquery_proof(&[])),
        (
            "ROW(x => s, i) IN (SELECT t, i FROM u)",
            row_subquery_proof(&[to_text.clone(), None]),
        ),
    ] {
        let root = parse(sql);
        let mut context = Evidence {
            quantified: vec![(&root, coercions.clone())],
            ..Evidence::empty(&root)
        };
        assert!(
            matches!(
                normalize(&mut context),
                Err(CanonicalizeError::Unsupported(_))
            ),
            "{sql}"
        );
    }
}

#[test]
fn a_column_conversion_cannot_invent_a_constant() {
    let root = parse("i = j");
    let conversion = Some(literal(BuiltinType::Integer));
    for (left, right, expected) in [
        (conversion.clone(), None, "(CAST(i AS INTEGER) = j)"),
        (None, conversion, "(i = CAST(j AS INTEGER))"),
    ] {
        let mut context = Evidence {
            operators: vec![(&root, comparison(left, right))],
            ..Evidence::empty(&root)
        };
        assert_eq!(normalize(&mut context).unwrap(), expected);
    }
    let root = parse("(s, i) IN (SELECT t, i FROM u)");
    let mut context = Evidence {
        quantified: vec![(
            &root,
            row_subquery_proof(&[None, Some(literal(BuiltinType::Integer))]),
        )],
        ..Evidence::empty(&root)
    };
    assert_eq!(
        normalize(&mut context).unwrap(),
        "(s, CAST(i AS INTEGER)) IN (SELECT t, i FROM u)"
    );
}

#[test]
fn deeply_parenthesized_folded_literals_do_not_exhaust_the_stack() {
    let mut operand = parse("'7'");
    for _ in 0..1_000_000 {
        operand = Expr::Nested(Box::new(operand));
    }
    let root = Expr::BinaryOp {
        left: Box::new(parse("i")),
        op: BinaryOperator::Eq,
        right: Box::new(operand),
    };
    let mut context = Evidence {
        operators: vec![(&root, comparison(None, Some(literal(BuiltinType::Integer))))],
        ..Evidence::empty(&root)
    };
    assert_eq!(normalize(&mut context), Ok("(i = 7)".to_string()));
    // Dropping a million nested boxes recurses once per level.
    core::mem::forget(root);
}

/// Every nesting shape reaches the depth limit and is refused, on a stack far smaller than the
/// limit's frames need, because the renderer grows its stack on demand.
#[cfg(feature = "std")]
#[test]
fn nesting_past_the_depth_limit_is_refused_on_a_small_stack() {
    const DEPTH: usize = 200;
    let shapes = [
        format!("{}a{}", "(".repeat(DEPTH), ")".repeat(DEPTH)),
        format!("{}a", "NOT ".repeat(DEPTH)),
        format!("{}a{}", "(1 + ".repeat(DEPTH), ")".repeat(DEPTH)),
        format!("{}a{}", "(".repeat(DEPTH), " IS NULL)".repeat(DEPTH)),
        format!("{}a{}", "(1 IN (".repeat(DEPTH), "))".repeat(DEPTH)),
        format!("{}a{}", "f(".repeat(DEPTH), ")".repeat(DEPTH)),
        format!("{}a{}", "CAST(".repeat(DEPTH), " AS INT)".repeat(DEPTH)),
        format!(
            "{}a{}",
            "CASE WHEN ".repeat(DEPTH),
            " THEN 1 END".repeat(DEPTH)
        ),
        format!("{}a{}", "ARRAY[".repeat(DEPTH), "]".repeat(DEPTH)),
    ];
    for sql in shapes {
        let root = Parser::new(&PostgreSqlDialect {})
            .with_recursion_limit(4 * DEPTH)
            .try_with_sql(&sql)
            .unwrap()
            .parse_expr()
            .unwrap();
        let (schema_free, semantic) = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(256 * 1024)
                .spawn_scoped(scope, || {
                    let canonicalizer = Canonicalizer::new(&PostgreSqlDialect {});
                    (
                        canonicalizer.normalize_where_clause(Some(&root)),
                        Canonicalizer::normalize_with_context(
                            &PostgreSqlDialect {},
                            &root,
                            &mut Evidence::empty(&root),
                            Site::Check,
                        )
                        .map(|canonical| canonical.text().to_owned()),
                    )
                })
                .unwrap()
                .join()
                .unwrap()
        });
        let too_deep = Err(CanonicalizeError::TooDeep { limit: 128 });
        assert_eq!(schema_free, too_deep, "{sql}");
        assert_eq!(semantic, too_deep, "{sql}");
    }
}

/// A chain of `AND` or `OR` is flat however long it is, so its length never counts against the
/// depth limit or the stack.
#[test]
fn a_long_boolean_chain_renders_on_a_small_stack() {
    const TERMS: usize = 10_000;
    for operator in ["AND", "OR"] {
        let sql = format!("a{}", format!(" {operator} a").repeat(TERMS));
        let root = parse(&sql);
        let canonical = std::thread::scope(|scope| {
            std::thread::Builder::new()
                .stack_size(256 * 1024)
                .spawn_scoped(scope, || {
                    Canonicalizer::new(&PostgreSqlDialect {}).normalize_where_clause(Some(&root))
                })
                .unwrap()
                .join()
                .unwrap()
        });
        assert_eq!(canonical.unwrap().len(), sql.len() + 2);
        // Dropping the chain recurses once per term.
        core::mem::forget(root);
    }
}

#[test]
fn proved_numeric_comparison_keeps_numeric_conversion_and_scoped_columns() {
    let source = parse("weight > (SELECT avg(weight) FROM \"public\".\"paper_shares\")");
    let catalog = parse(
        "(weight)::NUMERIC > (SELECT avg(paper_shares.weight) AS avg FROM \"public\".\"paper_shares\")",
    );
    let numeric = data_type("NUMERIC");
    let (source_weight, source_query) = operands(&source);
    let (catalog_cast, catalog_query) = operands(&catalog);
    let Expr::Cast {
        expr: catalog_weight,
        ..
    } = catalog_cast
    else {
        panic!("expected cast")
    };
    let Expr::Nested(catalog_weight) = catalog_weight.as_ref() else {
        panic!("expected nested column")
    };
    let mut source_context = Evidence {
        root: &source,
        columns: vec![
            (source_weight, reference(&["s", "weight"])),
            (
                argument(projection(source_query)),
                reference(&["paper_shares", "weight"]),
            ),
        ],
        operators: vec![(&source, comparison(Some(cast(&numeric)), None))],
        memberships: Vec::new(),
        patterns: Vec::new(),
        ranges: Vec::new(),
        quantified: Vec::new(),
        rows: Vec::new(),
        calls: vec![(
            projection(source_query),
            CallCoercions {
                parameters: None,
                function: &DataType::Text,
                arguments: vec![None],
            },
        )],
        call_casts: Vec::new(),
        casts: Vec::new(),
        evaluations: Vec::new(),
        explicit_casts: Vec::new(),
        hidden_type: None,
        common_text: false,
        strict: true,
    };
    let mut catalog_context = Evidence {
        root: &catalog,
        columns: vec![
            (catalog_weight, reference(&["s", "weight"])),
            (
                argument(projection(catalog_query)),
                reference(&["paper_shares", "weight"]),
            ),
        ],
        operators: vec![(&catalog, comparison(None, None))],
        memberships: Vec::new(),
        patterns: Vec::new(),
        ranges: Vec::new(),
        quantified: Vec::new(),
        rows: Vec::new(),
        calls: vec![(
            projection(catalog_query),
            CallCoercions {
                parameters: None,
                function: &DataType::Text,
                arguments: vec![None],
            },
        )],
        call_casts: Vec::new(),
        casts: Vec::new(),
        evaluations: Vec::new(),
        explicit_casts: Vec::new(),
        hidden_type: None,
        common_text: false,
        strict: true,
    };
    let source = normalize(&mut source_context).unwrap();
    let catalog = normalize(&mut catalog_context).unwrap();
    assert_eq!(
        source,
        "(CAST(s.weight AS NUMERIC) > (SELECT avg(paper_shares.weight) FROM \"public\".paper_shares))"
    );
    assert_eq!(source, catalog);
    assert_eq!(hash_canonical(&source), hash_canonical(&catalog));
}

#[test]
fn absent_evidence_does_not_erase_explicit_casts() {
    let source = parse("lower(role) = 'admin'");
    let catalog = parse("lower(role) = 'admin'::TEXT");
    let source = normalize(&mut Evidence::empty(&source)).unwrap();
    let catalog = normalize(&mut Evidence::empty(&catalog)).unwrap();
    assert_ne!(source, catalog);
    assert_ne!(hash_canonical(&source), hash_canonical(&catalog));
    assert!(catalog.contains("CAST('admin' AS TEXT)"));
}

#[test]
fn semantic_rendering_preserves_operation_order_and_boolean_grouping() {
    assert_canonically_distinct(&[
        ("a = b", "b = a"),
        ("a > b", "b < a"),
        ("a + b", "b + a"),
        ("a * b", "b * a"),
        ("a AND (b AND c)", "(a AND b) AND c"),
        ("a OR b", "b OR a"),
        ("a IN (3, 1, 2)", "a IN (1, 2, 3)"),
        ("a IS DISTINCT FROM b", "b IS DISTINCT FROM a"),
    ]);
}

#[test]
fn qualified_type_and_typmod_survive_materialization() {
    let root = parse("weight > 0");
    let target = data_type("\"types\".\"Measure\"(12, 3)");
    let mut context = Evidence {
        operators: vec![(&root, comparison(Some(cast(&target)), None))],
        ..Evidence::empty(&root)
    };
    assert_eq!(
        normalize(&mut context).unwrap(),
        "(CAST(weight AS \"types\".\"Measure\"(12, 3)) > 0)"
    );
}

#[test]
fn materializing_a_coercion_keeps_an_existing_cast() {
    let root = parse("weight::INT > 0");
    let target = data_type("NUMERIC");
    let mut context = Evidence {
        operators: vec![(&root, comparison(Some(cast(&target)), None))],
        ..Evidence::empty(&root)
    };
    assert_eq!(
        normalize(&mut context).unwrap(),
        "(CAST(CAST(weight AS INTEGER) AS NUMERIC) > 0)"
    );
}

#[test]
fn a_shadowed_occurrence_cannot_reuse_another_columns_spelling() {
    let root = parse("weight > (SELECT avg(weight) FROM paper_shares)");
    let (outer, query) = operands(&root);
    let inner = argument(projection(query));
    let mut context = Evidence {
        columns: vec![
            (outer, reference(&["outer_scope", "weight"])),
            (inner, reference(&["paper_shares", "weight"])),
        ],
        ..Evidence::empty(&root)
    };
    let text = normalize(&mut context).unwrap();
    assert_eq!(
        text,
        "(outer_scope.weight > (SELECT avg(paper_shares.weight) FROM paper_shares))"
    );
}

#[test]
fn projection_aliases_with_output_name_consumers_are_refused() {
    for sql in [
        "x > (SELECT avg(weight) AS avg FROM paper_shares ORDER BY avg)",
        "x > (SELECT weight AS w FROM paper_shares GROUP BY w)",
        "x > (SELECT weight AS w FROM paper_shares HAVING w > 1)",
    ] {
        let root = parse(sql);
        assert!(matches!(
            normalize(&mut Evidence::empty(&root)),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

#[test]
fn schema_free_rendering_does_not_adopt_semantic_alias_elision() {
    let root = parse("weight > (SELECT avg(weight) AS avg FROM paper_shares)");
    assert!(matches!(
        Canonicalizer::new(&PostgreSqlDialect {}).normalize_where_clause(Some(&root)),
        Err(CanonicalizeError::Unsupported(_))
    ));
    assert_eq!(
        normalize(&mut Evidence::empty(&root)).unwrap(),
        "(weight > (SELECT avg(weight) FROM paper_shares))"
    );
}

#[test]
fn provider_errors_are_not_silently_treated_as_missing_proofs() {
    for (sql, error) in [
        ("weight > 0", "foreign operator occurrence"),
        ("weight IN (1, 2)", "foreign membership occurrence"),
        ("weight = ANY (ARRAY[1])", "foreign quantified occurrence"),
        ("weight IN (SELECT 1)", "foreign quantified occurrence"),
        ("current_setting('a', true)", "foreign call occurrence"),
        ("'7'::integer", "foreign cast occurrence"),
        ("weight::text", "foreign column occurrence"),
    ] {
        let root = parse(sql);
        let mut context = Evidence {
            strict: true,
            ..Evidence::empty(&root)
        };
        assert_eq!(
            normalize(&mut context),
            Err(CanonicalizeError::Unsupported(error.into()))
        );
    }
}

/// Returns the operand of a cast, under the parentheses PostgreSQL writes around it.
fn cast_operand(expr: &Expr) -> &Expr {
    let Expr::Cast { expr, .. } = expr else {
        panic!("expected cast")
    };
    match expr.as_ref() {
        Expr::Nested(inner) => inner,
        operand => operand,
    }
}

#[test]
fn nullif_arguments_use_the_equality_conversions() {
    let declared = parse("nullif(current_setting('app.a', true), '') = s");
    let nullif = operands(&declared).0;
    let mut context = Evidence {
        operators: vec![(nullif, comparison(None, Some(literal(BuiltinType::Text))))],
        calls: vec![(
            argument(nullif),
            CallCoercions {
                parameters: None,
                function: &DataType::Text,
                arguments: vec![Some(literal(BuiltinType::Text)), None],
            },
        )],
        ..Evidence::empty(&declared)
    };
    let canonical = normalize(&mut context).unwrap();
    let stored = parse("nullif(current_setting('app.a'::text, true), ''::text) = s");
    assert_eq!(canonical, normalize(&mut Evidence::empty(&stored)).unwrap());
    assert_eq!(
        canonical,
        "(nullif(current_setting(CAST('app.a' AS TEXT), true), CAST('' AS TEXT)) = s)"
    );

    let declared = parse("nullif(v, '') = s");
    let mut context = Evidence {
        operators: vec![(
            operands(&declared).0,
            comparison(
                Some(cast(&DataType::Text)),
                Some(literal(BuiltinType::Text)),
            ),
        )],
        ..Evidence::empty(&declared)
    };
    let stored = parse("nullif(v::text, ''::text) = s");
    assert_eq!(
        normalize(&mut context).unwrap(),
        normalize(&mut Evidence::empty(&stored)).unwrap()
    );
}

#[test]
fn proved_call_arguments_match_their_deparse() {
    let text = data_type("TEXT");
    let proof = [Some(cast(&text)), None];
    let positional =
        "(owner_uuid = CAST(current_setting(CAST('app.user_id' AS TEXT), true) AS UUID))";
    let named = "(owner_uuid = CAST(current_setting(setting_name => CAST('app.user_id' AS TEXT), missing_ok => true) AS UUID))";
    for (declared, deparsed, canonical) in [
        (
            "owner_uuid = current_setting('app.user_id', true)::uuid",
            "(owner_uuid = (current_setting('app.user_id'::text, true))::uuid)",
            positional,
        ),
        (
            "owner_uuid = current_setting(setting_name => 'app.user_id', missing_ok => true)::uuid",
            "(owner_uuid = (current_setting(setting_name => 'app.user_id'::text, missing_ok => true))::uuid)",
            named,
        ),
        (
            "owner_uuid = current_setting(Setting_Name := 'app.user_id', \"missing_ok\" := true)::uuid",
            "(owner_uuid = (current_setting(setting_name => 'app.user_id'::text, missing_ok => true))::uuid)",
            named,
        ),
    ] {
        let declared = parse(declared);
        let mut context = Evidence {
            calls: vec![(
                cast_operand(operands(&declared).1),
                CallCoercions {
                    parameters: None,
                    function: &DataType::Text,
                    arguments: proof.to_vec(),
                },
            )],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

#[test]
fn a_proved_literal_argument_takes_the_constant_it_becomes() {
    let declared = parse("make_interval(days => '7')");
    let proof = [Some(literal(BuiltinType::Integer))];
    let mut context = Evidence {
        calls: vec![(
            &declared,
            CallCoercions {
                parameters: None,
                function: &DataType::Text,
                arguments: proof.to_vec(),
            },
        )],
        ..Evidence::empty(&declared)
    };
    assert_eq!(normalize(&mut context).unwrap(), "make_interval(days => 7)");
}

#[test]
fn a_call_proof_must_hold_one_conversion_per_written_argument() {
    let root = parse("current_setting('app.user_id', true)");
    for proof in [&[None][..], &[None, None, None]] {
        let mut context = Evidence {
            calls: vec![(
                &root,
                CallCoercions {
                    parameters: None,
                    function: &DataType::Text,
                    arguments: proof.to_vec(),
                },
            )],
            ..Evidence::empty(&root)
        };
        assert!(matches!(
            normalize(&mut context),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

#[test]
fn a_counted_subquery_matches_its_deparse() {
    let declared = parse("(SELECT count(*) FROM paper_shares) > 0");
    let deparsed = parse("(( SELECT count(*) AS count FROM paper_shares) > 0)");
    let mut context = Evidence {
        calls: vec![(
            projection(operands(&declared).0),
            CallCoercions {
                function: &DataType::Text,
                parameters: None,
                arguments: vec![None],
            },
        )],
        ..Evidence::empty(&declared)
    };
    let declared = normalize(&mut context).unwrap();
    assert_eq!(declared, "((SELECT count(*) FROM paper_shares) > 0)");
    assert_eq!(
        declared,
        normalize(&mut Evidence::empty(&deparsed)).unwrap()
    );
}

#[test]
fn a_star_argument_takes_no_conversion() {
    let root = parse("(SELECT count(*) FROM paper_shares) > 0");
    let text = data_type("TEXT");
    let proof = vec![Some(cast(&text))];
    let mut context = Evidence {
        calls: vec![(
            projection(operands(&root).0),
            CallCoercions {
                function: &DataType::Text,
                parameters: None,
                arguments: proof,
            },
        )],
        ..Evidence::empty(&root)
    };
    assert!(matches!(
        normalize(&mut context),
        Err(CanonicalizeError::Unsupported(_))
    ));
}

#[test]
fn empty_proved_column_references_are_refused() {
    let root = parse("weight");
    let mut context = Evidence {
        columns: vec![(&root, Vec::new())],
        ..Evidence::empty(&root)
    };
    assert!(matches!(
        normalize(&mut context),
        Err(CanonicalizeError::Unsupported(_))
    ));
}

#[test]
fn unquotable_column_and_field_roots_are_refused() {
    let column = || Expr::Identifier(Ident::new("not"));
    for root in [
        column(),
        Expr::CompoundFieldAccess {
            root: Box::new(column()),
            access_chain: vec![sqlparser::ast::AccessExpr::Dot(Expr::Identifier(
                Ident::new("field"),
            ))],
        },
    ] {
        assert!(matches!(
            Canonicalizer::normalize_with_context(
                &sqlparser::dialect::GenericDialect {},
                &root,
                &mut Evidence::empty(&root),
                Site::Check,
            )
            .map(|canonical| canonical.text().to_owned()),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

#[test]
fn signed_constants_keep_their_source_type_under_conversion() {
    let declared = parse("n = -1");
    let numeric = data_type("numeric");
    let mut context = Evidence {
        operators: vec![(&declared, comparison(None, Some(cast(&numeric))))],
        ..Evidence::empty(&declared)
    };
    let deparsed = parse("n = ('-1'::integer)::numeric");
    assert_eq!(
        normalize(&mut context).unwrap(),
        normalize(&mut Evidence::empty(&deparsed)).unwrap()
    );
}

#[test]
fn input_constants_keep_their_type_before_a_remaining_conversion() {
    let declared = parse("n = '007'");
    let numeric = data_type("numeric");
    let mut context = Evidence {
        operators: vec![(
            &declared,
            comparison(
                None,
                Some(Coercion {
                    target: Type::Builtin(BuiltinType::Numeric(None)),
                    steps: vec![
                        CoercionStep::LiteralInput {
                            type_name: Type::Builtin(BuiltinType::Integer),
                        },
                        CoercionStep::Function(&numeric),
                    ],
                }),
            ),
        )],
        ..Evidence::empty(&declared)
    };
    let deparsed = parse("n = (7)::numeric");
    assert_eq!(
        normalize(&mut context).unwrap(),
        normalize(&mut Evidence::empty(&deparsed)).unwrap()
    );
}

#[test]
fn written_literal_casts_preserve_the_exact_stored_type() {
    let declared = parse("n = '0007'::bigint");
    let mut context = Evidence {
        casts: vec![(operands(&declared).1, true)],
        ..Evidence::empty(&declared)
    };
    assert_eq!(
        normalize(&mut context).unwrap(),
        "(n = CAST('7' AS BIGINT))"
    );
}

#[test]
fn resolved_type_name_calls_spell_their_conversion() {
    let integer = data_type("integer");
    for (source, conversion, expected) in [
        ("int4('007')", literal(BuiltinType::Integer), "7"),
        ("int4(n)", cast(&integer), "CAST(n AS INTEGER)"),
    ] {
        let expression = parse(source);
        let mut context = Evidence {
            call_casts: vec![(&expression, conversion)],
            ..Evidence::empty(&expression)
        };
        assert_eq!(normalize(&mut context).unwrap(), expected);
    }
}

#[test]
fn written_casts_of_literals_take_the_constants_postgresql_stores() {
    let uuid_text = "(id = CAST('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11' AS TEXT))";
    for (declared, deparsed, canonical) in [
        (
            "id = 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11'::uuid::text",
            "(id = ('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid)::text)",
            uuid_text,
        ),
        (
            "id = uuid 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11'::text",
            "(id = ('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid)::text)",
            uuid_text,
        ),
        (
            "id = int4('7')::text",
            "(id = (7)::text)",
            "(id = CAST('7' AS TEXT))",
        ),
    ] {
        let declared = parse(declared);
        let mut context = Evidence {
            casts: vec![(cast_operand(operands(&declared).1), true)],
            ..Evidence::empty(&declared)
        };
        let cast = cast_operand(operands(&declared).1);
        if matches!(cast, Expr::Function(_)) {
            context
                .call_casts
                .push((cast, literal(BuiltinType::Integer)));
            context.explicit_casts.push((
                operands(&declared).1,
                Coercion {
                    target: Type::Builtin(BuiltinType::Text),
                    steps: vec![CoercionStep::AutomaticInOut {
                        target: Type::Builtin(BuiltinType::Text),
                    }],
                },
            ));
        }
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
    for (declared, canonical) in [
        ("n = '007'::integer", "(n = 7)"),
        ("n = (-5)::integer", "(n = CAST('-5' AS INTEGER))"),
    ] {
        let declared = parse(declared);
        let mut context = Evidence {
            casts: vec![(operands(&declared).1, true)],
            ..Evidence::empty(&declared)
        };
        assert_eq!(normalize(&mut context).unwrap(), canonical);
    }
}

#[test]
fn proved_constants_are_spelled_without_consulting_the_context() {
    let canonical = "CAST('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11' AS UUID)";
    let written = parse("'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11'::uuid");
    let mut context = Evidence {
        casts: vec![(&written, true)],
        strict: true,
        ..Evidence::empty(&written)
    };
    assert_eq!(normalize(&mut context).unwrap(), canonical);
    let compared = parse("u = 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11'");
    let mut context = Evidence {
        columns: vec![(operands(&compared).0, reference(&["u"]))],
        operators: vec![(
            &compared,
            comparison(None, Some(literal(BuiltinType::Uuid))),
        )],
        strict: true,
        ..Evidence::empty(&compared)
    };
    assert_eq!(
        normalize(&mut context).unwrap(),
        format!("(u = {canonical})")
    );
}

#[test]
fn a_stored_constant_requires_a_proved_value_and_type() {
    let written = parse("'7'::integer");
    for evaluation in [
        evaluate::Evaluation::unknown(None),
        evaluate::Evaluation::unknown(Type::Builtin(BuiltinType::Integer)),
        evaluate::Evaluation::raising(Type::Builtin(BuiltinType::Integer), None),
    ] {
        let mut context = Evidence {
            casts: vec![(&written, true)],
            evaluations: vec![(&written, evaluation)],
            ..Evidence::empty(&written)
        };
        assert!(matches!(
            normalize(&mut context),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

#[test]
fn only_written_casts_of_literals_are_asked_for_a_constant() {
    let try_cast = parse("TRY_CAST('7' AS INTEGER)::text");
    let mut context = Evidence {
        strict: true,
        ..Evidence::empty(&try_cast)
    };
    assert_eq!(
        normalize(&mut context).unwrap(),
        "CAST(TRY_CAST('7' AS INTEGER) AS TEXT)"
    );
}

#[test]
fn a_cast_over_a_folded_constant_is_asked_as_a_whole_then_by_its_operand() {
    let declared = parse("n = '7'::integer::bigint");
    let outer = operands(&declared).1;
    let mut context = Evidence {
        casts: vec![(outer, false), (cast_operand(outer), true)],
        strict: true,
        columns: vec![(operands(&declared).0, reference(&["n"]))],
        operators: vec![(&declared, comparison(None, None))],
        ..Evidence::empty(&declared)
    };
    let declared = normalize(&mut context).unwrap();
    assert_eq!(declared, "(n = CAST('7' AS BIGINT))");
    let deparsed = parse("(n = (7)::bigint)");
    assert_eq!(
        declared,
        normalize(&mut Evidence::empty(&deparsed)).unwrap()
    );
}

#[test]
fn written_intervals_take_the_constants_postgresql_stores() {
    for (declared, deparsed, canonical) in [
        (
            "d < (interval '90 minutes')::interval hour",
            "(d < '01:30:00'::interval hour)",
            "(d < CAST('01:00:00' AS INTERVAL HOUR))",
        ),
        (
            "d < interval '90 minutes' hour",
            "(d < '01:00:00'::interval hour)",
            "(d < CAST('01:00:00' AS INTERVAL HOUR))",
        ),
    ] {
        let declared = parse(declared);
        let occurrence = operands(&declared).1;
        let mut context = Evidence::empty(&declared);
        if let Expr::Cast { data_type, .. } = occurrence {
            let target = evaluate::builtin_type(data_type).unwrap();
            context.casts = vec![(occurrence, false), (cast_operand(occurrence), true)];
            context.explicit_casts.push((
                occurrence,
                Coercion {
                    target: Type::Builtin(target),
                    steps: vec![CoercionStep::LengthCoercion {
                        cast: data_type,
                        typmod: target.typmod(),
                    }],
                },
            ));
        } else {
            context.casts.push((occurrence, true));
        }
        let declared = normalize(&mut context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(
            declared,
            normalize(&mut Evidence::empty(&deparsed)).unwrap()
        );
    }
}

fn array_conversion<'a>(target: &'a DataType, element: Coercion<'a>) -> Coercion<'a> {
    Coercion {
        target: evaluate::builtin_type(target).map_or(Type::Catalog(target), Type::Builtin),
        steps: vec![CoercionStep::Array { element }],
    }
}

#[test]
fn varchar_membership_spells_the_array_element_conversion() {
    let text = data_type("TEXT");
    let text_array = data_type("TEXT[]");
    let canonical = reconcile_membership(
        "v IN ('a', 'b')",
        MembershipCoercions {
            array: Some(ArrayCoercions {
                comparison: comparison(Some(cast(&text)), None),
                array: Some(array_conversion(&text_array, cast(&text))),
            }),
            elements: vec![
                in_array(Some(literal(BuiltinType::Varchar(None)))),
                in_array(Some(literal(BuiltinType::Varchar(None)))),
            ],
        },
        "((v)::text = ANY ((ARRAY['a'::character varying, 'b'::character varying])::text[]))",
    );
    assert_eq!(canonical, "CAST(v AS TEXT) = ANY(CAST('{a,b}' AS TEXT[]))");
}

#[test]
fn quantified_bpchar_spells_the_array_element_conversion() {
    let bpchar = data_type("bpchar");
    let bpchar_array = data_type("bpchar[]");
    let canonical = reconcile_quantified(
        "c = ANY (ARRAY['ab '::varchar, 'x'])",
        QuantifiedCoercions::Scalar {
            comparison: comparison(None, None),
            elements: QuantifiedElements::Constructor(vec![
                None,
                Some(literal(BuiltinType::Varchar(None))),
            ]),
            array: Some(array_conversion(&bpchar_array, cast(&bpchar))),
        },
        "(c = ANY ((ARRAY['ab '::character varying, 'x'::character varying])::bpchar[]))",
    );
    assert_eq!(canonical, "c = ANY(CAST('{\"ab \",x}' AS bpchar[]))");
}

#[test]
fn scalar_conversion_steps_with_proved_cast_spellings_render() {
    let text = data_type("TEXT");
    let array = data_type("TEXT[]");
    for (reason, source, target, steps, expected) in [
        (
            "empty plans insert nothing",
            "subject = operand",
            &text,
            vec![],
            "(subject = operand)",
        ),
        (
            "literal input selects the target input function",
            "subject = 'a'",
            &text,
            vec![CoercionStep::LiteralInput {
                type_name: Type::Catalog(&text),
            }],
            "(subject = CAST('a' AS TEXT))",
        ),
        (
            "domain base conversion drops only the domain wrapper",
            "subject = operand",
            &text,
            vec![CoercionStep::DomainToBase {
                base: Type::Catalog(&text),
            }],
            "(subject = CAST(operand AS TEXT))",
        ),
        (
            "binary relabeling preserves the value",
            "subject = operand",
            &text,
            vec![CoercionStep::Relabel(&text)],
            "(subject = CAST(operand AS TEXT))",
        ),
        (
            "builtin cast metadata proves the conversion",
            "subject = operand",
            &text,
            vec![CoercionStep::Function(&text)],
            "(subject = CAST(operand AS TEXT))",
        ),
        (
            "a domain base may precede a relabel",
            "subject = operand",
            &text,
            vec![
                CoercionStep::DomainToBase {
                    base: Type::Catalog(&text),
                },
                CoercionStep::Relabel(&text),
            ],
            "(subject = CAST(operand AS TEXT))",
        ),
        (
            "array element relabeling uses a whole-array cast",
            "subject = operand",
            &array,
            vec![CoercionStep::Array {
                element: cast(&text),
            }],
            "(subject = CAST(operand AS TEXT[]))",
        ),
        (
            "nested array plans require no additional type spelling",
            "subject = operand",
            &array,
            vec![CoercionStep::Array {
                element: array_conversion(&array, cast(&text)),
            }],
            "(subject = CAST(operand AS TEXT[]))",
        ),
    ] {
        let expression = parse(source);
        let mut evidence = Evidence {
            operators: vec![(
                &expression,
                comparison(
                    None,
                    Some(Coercion {
                        target: Type::Catalog(target),
                        steps,
                    }),
                ),
            )],
            ..Evidence::empty(&expression)
        };
        assert_eq!(normalize(&mut evidence).unwrap(), expected, "{reason}");
    }
}

#[test]
fn conversion_steps_without_equivalent_explicit_cast_proof_are_not_spelled() {
    let text = data_type("TEXT");
    let array = data_type("TEXT[]");
    for (reason, steps) in [
        (
            "input-output conversion does not prove explicit cast selection",
            vec![CoercionStep::InOut(&text)],
        ),
        (
            "automatic input-output conversion does not prove explicit cast selection",
            vec![CoercionStep::AutomaticInOut {
                target: Type::Catalog(&text),
            }],
        ),
        (
            "record conversion lacks the individual field plans",
            vec![CoercionStep::RecordToComposite],
        ),
        (
            "anonymous record projection lacks a proved explicit spelling",
            vec![CoercionStep::CompositeToRecord],
        ),
        (
            "inherited projection lacks a proved explicit spelling",
            vec![CoercionStep::Inherited],
        ),
        (
            "length coercion may distinguish implicit and explicit conversion",
            vec![CoercionStep::LengthCoercion {
                cast: &text,
                typmod: 7,
            }],
        ),
        (
            "domain checks do not prove the explicit base conversion",
            vec![CoercionStep::DomainCheck { domain: &text }],
        ),
        (
            "multiple conversions do not prove one direct cast",
            vec![CoercionStep::Relabel(&text), CoercionStep::Relabel(&text)],
        ),
        (
            "a second domain unwrap is not a direct base cast",
            vec![
                CoercionStep::DomainToBase {
                    base: Type::Catalog(&text),
                },
                CoercionStep::DomainToBase {
                    base: Type::Catalog(&text),
                },
            ],
        ),
    ] {
        for within_array in [false, true] {
            let expression = parse("subject = operand");
            let conversion = Coercion {
                target: Type::Catalog(&text),
                steps: steps.clone(),
            };
            let conversion = if within_array {
                array_conversion(&array, conversion)
            } else {
                conversion
            };
            let mut evidence = Evidence {
                operators: vec![(&expression, comparison(None, Some(conversion)))],
                ..Evidence::empty(&expression)
            };
            assert_eq!(
                normalize(&mut evidence).unwrap(),
                "(subject = operand)",
                "{reason}, within array {within_array}"
            );
        }
    }
}

#[test]
fn failed_uuid_input_leaves_the_operation_unchanged() {
    let expression = parse("g = 'A0EE'");
    let mut evidence = Evidence {
        operators: vec![(
            &expression,
            comparison(None, Some(literal(BuiltinType::Uuid))),
        )],
        ..Evidence::empty(&expression)
    };
    assert_eq!(normalize(&mut evidence).unwrap(), "(g = 'A0EE')");
}

#[test]
fn nested_subquery_omits_a_proved_identity_cast() {
    let source = parse("outer_id IN (SELECT team_id::uuid FROM memberships)");
    let expected = parse("outer_id IN (SELECT team_id FROM memberships)");
    let Expr::In {
        target: InTarget::Subquery(query),
        ..
    } = &source
    else {
        panic!("expected membership subquery");
    };
    let SetExpr::Select(select) = query.body.as_ref() else {
        panic!("expected select");
    };
    let SelectItem::UnnamedExpr(cast) = &select.projection[0] else {
        panic!("expected projection");
    };
    let Expr::Cast { expr: operand, .. } = cast else {
        panic!("expected cast");
    };
    let target = Type::Builtin(BuiltinType::Uuid);
    let mut evidence = Evidence {
        evaluations: vec![(operand, evaluate::Evaluation::unknown(target.clone()))],
        explicit_casts: vec![(
            cast,
            Coercion {
                target,
                steps: Vec::new(),
            },
        )],
        ..Evidence::empty(&source)
    };
    assert_eq!(
        normalize(&mut evidence).unwrap(),
        normalize(&mut Evidence::empty(&expected)).unwrap()
    );
}

#[test]
fn written_casts_keep_type_changes_modifiers_and_domain_checks() {
    let domain = data_type("app.uuid_domain");
    let text = data_type("TEXT");
    for (source, source_type, target, steps) in [
        (
            "team_id::text",
            Type::Builtin(BuiltinType::Uuid),
            Type::Builtin(BuiltinType::Text),
            vec![],
        ),
        (
            "label::varchar(3)",
            Type::Builtin(BuiltinType::Varchar(None)),
            Type::Builtin(BuiltinType::Varchar(None)),
            vec![CoercionStep::LengthCoercion {
                cast: &text,
                typmod: 7,
            }],
        ),
        (
            "team_id::app.uuid_domain",
            Type::Catalog(&domain),
            Type::Catalog(&domain),
            vec![CoercionStep::DomainCheck { domain: &domain }],
        ),
    ] {
        let expression = parse(source);
        let Expr::Cast { expr: operand, .. } = &expression else {
            panic!("expected cast");
        };
        let expected = normalize(&mut Evidence::empty(&expression)).unwrap();
        let mut evidence = Evidence {
            evaluations: vec![(operand, evaluate::Evaluation::unknown(source_type))],
            explicit_casts: vec![(&expression, Coercion { target, steps })],
            ..Evidence::empty(&expression)
        };
        assert_eq!(normalize(&mut evidence).unwrap(), expected);
    }
}

#[test]
fn coerced_noncollatable_literals_drop_collation() {
    for (source, target, expected) in [
        (
            "day = '2020-01-01' COLLATE \"C\"",
            BuiltinType::Date,
            "(day = CAST('2020-01-01' AS DATE))",
        ),
        (
            "flag = 'true' COLLATE \"C\"",
            BuiltinType::Boolean,
            "(flag = true)",
        ),
        (
            "amount = '1.5' COLLATE \"C\"",
            BuiltinType::Numeric(None),
            "(amount = 1.5)",
        ),
        (
            "label = 'abc' COLLATE \"C\"",
            BuiltinType::Text,
            "(label = (CAST('abc' AS TEXT) COLLATE \"C\"))",
        ),
    ] {
        let expression = parse(source);
        let mut evidence = Evidence {
            operators: vec![(&expression, comparison(None, Some(literal(target))))],
            ..Evidence::empty(&expression)
        };
        assert_eq!(normalize(&mut evidence).unwrap(), expected);
    }
}

#[test]
fn catalog_target_with_unknown_collatability_keeps_the_operation() {
    let expression = parse("custom = 'abc' COLLATE \"C\"");
    let target = data_type("app.custom");
    let mut evidence = Evidence {
        operators: vec![(&expression, comparison(None, Some(cast(&target))))],
        ..Evidence::empty(&expression)
    };
    assert_eq!(
        normalize(&mut evidence).unwrap(),
        "(custom = ('abc' COLLATE \"C\"))"
    );
}

#[test]
fn pushed_cast_elements_use_explicit_conversion_plans() {
    let text = Type::Builtin(BuiltinType::Text);
    let canonical = reconcile_quantified(
        "s = ANY (ARRAY['a', 1]::text[])",
        QuantifiedCoercions::Scalar {
            comparison: comparison(None, None),
            elements: QuantifiedElements::PushedCast(vec![
                Some(literal(BuiltinType::Text)),
                Some(Coercion {
                    target: text.clone(),
                    steps: vec![CoercionStep::AutomaticInOut { target: text }],
                }),
            ]),
            array: None,
        },
        "(s = ANY (ARRAY['a'::text, (1)::text]))",
    );
    assert_eq!(canonical, "s = ANY(CAST('{a,1}' AS TEXT[]))");
}

#[test]
fn stored_constants_keep_written_types_when_respelling_is_forbidden() {
    let expression = parse("'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11'::uuid");
    let mut context = Evidence {
        casts: vec![(&expression, true)],
        hidden_type: Some(BuiltinType::Uuid),
        ..Evidence::empty(&expression)
    };
    assert_eq!(
        normalize(&mut context).unwrap(),
        "CAST('A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11' AS UUID)"
    );
}

#[test]
fn catalog_typed_strings_use_cast_syntax_without_a_value_proof() {
    let expression = parse("m = mood 'happy'");
    assert_eq!(
        normalize(&mut Evidence::empty(&expression)).unwrap(),
        "(m = CAST('happy' AS mood))"
    );
}

#[test]
fn empty_conversion_plans_keep_runtime_casts() {
    for (source, target, expected) in [
        ("n = (2)::numeric", "numeric", "(n = CAST('2' AS NUMERIC))"),
        (
            "c = ('x'::text)::bpchar",
            "bpchar",
            "(c = CAST('x' AS bpchar))",
        ),
    ] {
        let expression = parse(source);
        let target = data_type(target);
        let mut context = Evidence {
            operators: vec![(
                &expression,
                comparison(
                    None,
                    Some(Coercion {
                        target: Type::Builtin(evaluate::builtin_type(&target).unwrap()),
                        steps: Vec::new(),
                    }),
                ),
            )],
            ..Evidence::empty(&expression)
        };
        assert_eq!(normalize(&mut context).unwrap(), expected);
    }
}

#[test]
fn a_proved_identity_cast_matches_the_deparse_that_drops_it() {
    let declared = parse("id IN (SELECT team_id::uuid FROM members)");
    let Expr::In {
        expr: id,
        target: InTarget::Subquery(query),
        ..
    } = &declared
    else {
        panic!("expected subquery");
    };
    let cast = query_projection(query);
    let mut context = Evidence {
        columns: vec![
            (id, reference(&["id"])),
            (cast_operand(cast), reference(&["members", "team_id"])),
        ],
        evaluations: vec![(
            cast_operand(cast),
            evaluate::Evaluation::unknown(Type::Builtin(BuiltinType::Uuid)),
        )],
        quantified: vec![(
            &declared,
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Whole,
                array: None,
            },
        )],
        ..Evidence::empty(&declared)
    };
    let canonical = normalize(&mut context).unwrap();
    assert_eq!(canonical, "id IN (SELECT members.team_id FROM members)");
    let deparsed = parse("(id IN ( SELECT members.team_id FROM members))");
    assert_eq!(
        canonical,
        normalize(&mut Evidence::empty(&deparsed)).unwrap()
    );
}

#[test]
fn interval_length_coercion_matches_both_deparsed_constants() {
    let mut canonical = Vec::new();
    for source in [
        "at > now() - (interval '90 minutes')::interval hour",
        "(at > (now() - '01:30:00'::interval hour))",
        "(at > (now() - '01:00:00'::interval hour))",
    ] {
        let expression = parse(source);
        let comparison = match &expression {
            Expr::Nested(inner) => inner,
            expression => expression,
        };
        let difference = match operands(comparison).1 {
            Expr::Nested(inner) => inner,
            expression => expression,
        };
        let occurrence = operands(difference).1;
        let Expr::Cast { data_type, .. } = occurrence else {
            panic!("expected interval cast");
        };
        let target = evaluate::builtin_type(data_type).unwrap();
        let input = cast_operand(occurrence);
        let stored = !matches!(input, Expr::Interval(_));
        let mut context = Evidence {
            casts: vec![(occurrence, stored), (input, true)],
            explicit_casts: vec![(
                occurrence,
                if stored {
                    literal(target)
                } else {
                    Coercion {
                        target: Type::Builtin(target),
                        steps: vec![CoercionStep::LengthCoercion {
                            cast: data_type,
                            typmod: target.typmod(),
                        }],
                    }
                },
            )],
            ..Evidence::empty(&expression)
        };
        canonical.push(normalize(&mut context).unwrap());
    }
    assert_eq!(
        canonical,
        vec!["(at > (now() - CAST('01:00:00' AS INTERVAL HOUR)))"; 3]
    );
}

#[test]
fn typed_constants_have_one_spelling_across_proof_paths() {
    for (input, target, expected) in [
        ("'7'", "BIGINT", "(subject = CAST('7' AS BIGINT))"),
        ("1", "NUMERIC", "(subject = CAST('1' AS NUMERIC))"),
        ("1", "TEXT", "(subject = CAST('1' AS TEXT))"),
        ("NULL", "BIGINT", "(subject = CAST(NULL AS BIGINT))"),
    ] {
        let target = evaluate::builtin_type(&data_type(target)).unwrap();
        let written = parse(&format!("subject = CAST({input} AS {target})"));
        for stored in [false, true] {
            let mut context = Evidence {
                casts: vec![(operands(&written).1, stored)],
                ..Evidence::empty(&written)
            };
            assert_eq!(normalize(&mut context).unwrap(), expected);
        }
        let coerced = parse(&format!("subject = {input}"));
        let mut context = Evidence {
            operators: vec![(&coerced, comparison(None, Some(literal(target))))],
            ..Evidence::empty(&coerced)
        };
        assert_eq!(normalize(&mut context).unwrap(), expected);
    }
}

#[test]
fn numeric_quantified_constants_match_the_stored_decision() {
    let declared = parse("-1e3 = ANY ('{1}')");
    let mut context = Evidence {
        quantified: vec![(
            &declared,
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Whole,
                array: Some(literal(
                    evaluate::builtin_type(&data_type("NUMERIC[]")).unwrap(),
                )),
            },
        )],
        ..Evidence::empty(&declared)
    };
    assert_eq!(normalize(&mut context).unwrap(), "false");
    let stored = parse("'-1000'::numeric = ANY ('{1}'::numeric[])");
    assert_eq!(normalize(&mut Evidence::empty(&stored)).unwrap(), "false");
}

#[test]
fn common_type_conversions_spell_conditional_inputs() {
    for (source, expected) in [
        ("coalesce(s, 'x')", "coalesce(s, CAST('x' AS TEXT))"),
        ("greatest(s, 'x')", "greatest(s, CAST('x' AS TEXT))"),
        ("least(s, 'x')", "least(s, CAST('x' AS TEXT))"),
        (
            "CASE WHEN flag THEN s ELSE 'x' END",
            "CASE WHEN flag THEN s ELSE CAST('x' AS TEXT) END",
        ),
    ] {
        let expression = parse(source);
        let mut evidence = Evidence {
            common_text: true,
            ..Evidence::empty(&expression)
        };
        assert_eq!(normalize(&mut evidence).unwrap(), expected, "{source}");
    }
}

#[test]
fn catalog_literal_inputs_keep_the_quantified_target_spelling() {
    let expression = parse("'happy' = ANY (ARRAY[m])");
    let target = data_type("mood");
    let mut evidence = Evidence {
        quantified: vec![(
            &expression,
            QuantifiedCoercions::Scalar {
                comparison: comparison(
                    Some(Coercion {
                        target: Type::Catalog(&target),
                        steps: vec![CoercionStep::LiteralInput {
                            type_name: Type::Catalog(&target),
                        }],
                    }),
                    None,
                ),
                elements: QuantifiedElements::Whole,
                array: None,
            },
        )],
        ..Evidence::empty(&expression)
    };
    assert_eq!(
        normalize(&mut evidence).unwrap(),
        "CAST('happy' AS mood) = ANY(ARRAY[m])"
    );
}

#[test]
fn array_element_conversions_compose_with_collated_literal_inputs() {
    let expression = parse("v IN ('a' COLLATE \"C\", 'b')");
    let text = data_type("TEXT");
    let mut evidence = Evidence {
        memberships: vec![(
            &expression,
            MembershipCoercions {
                array: Some(ArrayCoercions {
                    comparison: comparison(Some(cast(&text)), None),
                    array: Some(Coercion {
                        target: Type::Builtin(BuiltinType::TextArray),
                        steps: vec![CoercionStep::Array {
                            element: cast(&text),
                        }],
                    }),
                }),
                elements: vec![
                    in_array(Some(literal(BuiltinType::Varchar(None)))),
                    in_array(Some(literal(BuiltinType::Varchar(None)))),
                ],
            },
        )],
        ..Evidence::empty(&expression)
    };
    assert_eq!(
        normalize(&mut evidence).unwrap(),
        "CAST(v AS TEXT) = ANY(ARRAY[CAST('a' AS TEXT) COLLATE \"C\", CAST('b' AS TEXT)])",
    );
}

#[test]
fn empty_constructor_retains_its_array_conversion() {
    let expression = parse("v = ANY (ARRAY[])");
    let text = data_type("TEXT");
    let mut evidence = Evidence {
        quantified: vec![(
            &expression,
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Constructor(Vec::new()),
                array: Some(Coercion {
                    target: Type::Builtin(BuiltinType::TextArray),
                    steps: vec![CoercionStep::Array {
                        element: cast(&text),
                    }],
                }),
            },
        )],
        ..Evidence::empty(&expression)
    };
    assert_eq!(
        normalize(&mut evidence).unwrap(),
        "v = ANY(CAST(ARRAY[] AS TEXT[]))",
    );
}

#[test]
fn composed_runtime_array_conversions_keep_each_cast() {
    let expression = parse("c = ANY (ARRAY[d])");
    let varchar = data_type("varchar");
    let character = data_type("bpchar");
    let mut evidence = Evidence {
        quantified: vec![(
            &expression,
            QuantifiedCoercions::Scalar {
                comparison: comparison(None, None),
                elements: QuantifiedElements::Constructor(vec![Some(Coercion {
                    target: Type::Builtin(BuiltinType::Varchar(None)),
                    steps: vec![
                        CoercionStep::DomainToBase {
                            base: Type::Builtin(BuiltinType::Text),
                        },
                        CoercionStep::Relabel(&varchar),
                    ],
                })]),
                array: Some(Coercion {
                    target: Type::Builtin(BuiltinType::BpcharArray(None)),
                    steps: vec![CoercionStep::Array {
                        element: cast(&character),
                    }],
                }),
            },
        )],
        ..Evidence::empty(&expression)
    };
    assert_eq!(
        normalize(&mut evidence).unwrap(),
        "c = ANY(ARRAY[CAST(CAST(d AS CHARACTER VARYING) AS bpchar)])",
    );
}
