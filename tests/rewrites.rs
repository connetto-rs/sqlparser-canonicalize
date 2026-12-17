extern crate alloc;
use alloc::borrow::Cow;
use core::convert::Infallible;
use sql_values::postgres::BuiltinType;
use sqlparser::ast::{BinaryOperator, DataType, Expr, Function, Ident};
use sqlparser::dialect::PostgreSqlDialect;
use sqlparser::parser::Parser;
use sqlparser_canonicalize::{CanonicalizeError, Canonicalizer, SemanticContext, Site};
use sqlparser_expr_eval::{
    Callee, Context, Evaluation, OperatorCoercions, OperatorDescription, Resolved, Type,
};

#[derive(Default)]
struct Scope {
    refuse_negator: bool,
    custom_comparison: bool,
    opaque_expression: bool,
    expression_reads: Vec<usize>,
    operator_resolutions: usize,
    allowed_occurrences: Vec<usize>,
}
impl Context for Scope {
    type Reference = String;
    type Type = Infallible;
    type Operator = BinaryOperator;
    type Function = Infallible;
    type Cast = Infallible;
    type OperatorFamily = Infallible;
    type Error = CanonicalizeError;
    fn expression(&mut self, expression: &Expr) -> Result<Option<Evaluation>, Self::Error> {
        if !self.allowed_occurrences.is_empty()
            && !self
                .allowed_occurrences
                .contains(&core::ptr::from_ref(expression).addr())
        {
            return Err(CanonicalizeError::Unsupported("foreign occurrence".into()));
        }
        if !self.opaque_expression {
            return Ok(None);
        }
        self.expression_reads
            .push(core::ptr::from_ref(expression).addr());
        Ok(matches!(expression, Expr::BinaryOp { .. }).then(|| Evaluation::unknown(None)))
    }
    fn reference(&mut self, expression: &Expr) -> Result<Option<Resolved<String>>, Self::Error> {
        Ok(if let Expr::Identifier(name) = expression {
            Some(Resolved {
                reference: name.value.clone(),
                evaluation: Evaluation::unknown(Some(Type::Builtin(if name.value == "x" {
                    BuiltinType::Integer
                } else {
                    BuiltinType::Boolean
                })))
                .with_raises(sqlparser_expr_eval::Raises::Never),
            })
        } else {
            None
        })
    }
    fn common_type(
        &mut self,
        _: sqlparser_expr_eval::CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<sqlparser_expr_eval::CommonType<Infallible, Infallible>>, Self::Error> {
        Ok(Some(sqlparser_expr_eval::CommonType {
            target: Type::Builtin(BuiltinType::Boolean),
            inputs: inputs
                .iter()
                .map(|_| sqlparser_expr_eval::Coercion {
                    target: Type::Builtin(BuiltinType::Boolean),
                    steps: Vec::new(),
                })
                .collect(),
        }))
    }
    fn callees(&mut self, _: &Function) -> Result<Vec<Callee>, Self::Error> {
        Ok(Vec::new())
    }
    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<BinaryOperator, Infallible, Infallible>>, Self::Error>
    {
        self.operator_resolutions += 1;
        Ok(if let Expr::BinaryOp { op, .. } = expression {
            Some(OperatorCoercions {
                operator: op.clone(),
                left: None,
                right: None,
            })
        } else {
            None
        })
    }
    fn operator(
        &mut self,
        operator: &BinaryOperator,
    ) -> Result<
        Option<OperatorDescription<BinaryOperator, Infallible, Infallible, Infallible>>,
        Self::Error,
    > {
        let mut description =
            OperatorDescription::builtin(operator.clone(), Type::Builtin(BuiltinType::Boolean));
        if self.custom_comparison {
            description.builtin = None;
        }
        description.negator = match operator {
            BinaryOperator::Lt => Some(BinaryOperator::GtEq),
            BinaryOperator::GtEq => Some(BinaryOperator::Lt),
            _ => None,
        };
        Ok(Some(description))
    }
}
impl SemanticContext for Scope {
    fn operator_spelling(
        &self,
        identity: &Self::Operator,
    ) -> Result<Option<Cow<'_, BinaryOperator>>, CanonicalizeError> {
        if self.refuse_negator {
            return Ok(None);
        }
        Ok(Some(Cow::Owned(identity.clone())))
    }
    fn column_reference(&self, _: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError> {
        Ok(None)
    }
    fn type_spelling(
        &self,
        _: &Type<Infallible>,
    ) -> Result<Option<Cow<'_, DataType>>, CanonicalizeError> {
        Ok(None)
    }
    fn stores_constant(&self, _: &Expr) -> Result<bool, CanonicalizeError> {
        Ok(false)
    }
}
fn normalized(source: &str, site: Site) -> String {
    normalized_in(source, site, &mut Scope::default())
}
fn normalized_in(source: &str, site: Site, scope: &mut Scope) -> String {
    let expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql(source)
        .unwrap()
        .parse_expr()
        .unwrap();
    Canonicalizer::normalize_with_context(&PostgreSqlDialect {}, &expression, scope, site)
        .unwrap()
        .text()
        .to_owned()
}
#[test]
fn boolean_comparison_retains_nullable_operand() {
    for site in [Site::Value, Site::Filter, Site::Check] {
        assert_eq!(normalized("b = TRUE", site), "b");
        assert_eq!(normalized("b <> FALSE", site), "b");
        assert_eq!(normalized("b = FALSE", site), "NOT b");
    }
}
#[test]
fn boolean_tests_respect_site() {
    assert_eq!(normalized("b IS TRUE", Site::Filter), "b");
    assert_eq!(normalized("b IS NOT FALSE", Site::Check), "b");
    assert_ne!(normalized("b IS TRUE", Site::Value), "b");
    assert_ne!(normalized("b IS TRUE", Site::Check), "b");
}

#[test]
fn comparison_uses_catalog_negator() {
    for site in [Site::Value, Site::Filter, Site::Check] {
        assert_eq!(normalized("NOT (b < c)", site), normalized("b >= c", site));
    }
}

#[test]
fn decided_booleans_respect_site() {
    assert_eq!(normalized("TRUE AND FALSE", Site::Value), "false");
    assert_eq!(normalized("NULL::boolean", Site::Filter), "false");
    assert_eq!(normalized("NULL::boolean", Site::Check), "true");
}

#[test]
fn immutable_arithmetic_folds() {
    assert_eq!(
        normalized("1 + 1", Site::Value),
        normalized("2", Site::Value)
    );
}

#[test]
fn computed_constant_matches_deparsed_expression() {
    for site in [Site::Value, Site::Filter, Site::Check] {
        assert_eq!(
            normalized("x = 1 + 1", site),
            normalized("(x = (1 + 1))", site)
        );
        assert_eq!(normalized("x = 1 + 1", site), normalized("x = 2", site));
    }
}

#[test]
fn provider_skipped_operands_are_evaluated_once_when_rendered() {
    let mut scope = Scope {
        opaque_expression: true,
        ..Scope::default()
    };
    assert_eq!(normalized_in("1 + 2", Site::Value, &mut scope), "(1 + 2)");
    assert_eq!(scope.expression_reads.len(), 3);
    scope.expression_reads.sort_unstable();
    scope.expression_reads.dedup();
    assert_eq!(scope.expression_reads.len(), 3);
}

#[test]
fn coalesce_respects_site() {
    assert_eq!(normalized("COALESCE(b, FALSE)", Site::Filter), "b");
    assert_eq!(normalized("COALESCE(b, TRUE)", Site::Check), "b");
    assert_ne!(normalized("COALESCE(b, FALSE)", Site::Value), "b");
}

#[test]
fn chain_redundancy_is_idempotent() {
    for source in [
        "b AND b AND b AND b",
        "b OR b OR b",
        "x > 3 AND x > 5 AND x > 4",
        "x > 3 AND x > 3 AND x > 5",
        "x IS NOT NULL AND x = 5",
    ] {
        for site in [Site::Value, Site::Filter, Site::Check] {
            let text = normalized(source, site);
            assert_eq!(normalized(&text, site), text, "{source} at {site:?}");
        }
    }
    assert_eq!(normalized("b AND b AND b AND b", Site::Value), "b");
    assert_eq!(
        normalized("x > 3 AND x > 5 AND x > 4", Site::Filter),
        normalized("x > 5", Site::Filter)
    );
    assert_eq!(
        normalized("x IS NOT NULL AND x = 5", Site::Filter),
        normalized("x = 5", Site::Filter)
    );
}

#[test]
fn closed_range_becomes_equality() {
    for site in [Site::Value, Site::Filter, Site::Check] {
        for source in ["x >= 5 AND x <= 5", "x <= 5 AND x >= 5"] {
            assert_eq!(normalized(source, site), normalized("x = 5", site));
        }
        assert_ne!(
            normalized("x >= 4 AND x <= 5", site),
            normalized("x = 5", site)
        );
    }
}

#[test]
fn catalog_refusals_preserve_comparisons() {
    let mut scope = Scope {
        refuse_negator: true,
        ..Scope::default()
    };
    assert!(normalized_in("NOT (x < 5)", Site::Value, &mut scope).contains("NOT"));
    let mut scope = Scope {
        custom_comparison: true,
        ..Scope::default()
    };
    assert_ne!(normalized_in("b = TRUE", Site::Value, &mut scope), "b");
    assert!(normalized_in("x >= 5 AND x <= 5", Site::Value, &mut scope).contains("AND"));
}

#[test]
fn discarded_effects_are_preserved() {
    for source in ["random() > 0 AND random() > 0", "1 / 0 = 0 AND 1 / 0 = 0"] {
        for site in [Site::Value, Site::Filter, Site::Check] {
            assert!(
                normalized(source, site).contains("AND"),
                "{source} at {site:?}"
            );
        }
    }
    assert!(normalized("1 / 0", Site::Value).contains('/'));
}

#[test]
fn nonboolean_equality_skips_boolean_rewrite_resolution() {
    let mut scope = Scope::default();
    assert_eq!(normalized_in("x = 5", Site::Filter, &mut scope), "(x = 5)");
    assert_eq!(scope.operator_resolutions, 1);
}

#[test]
fn chain_refresh_preserves_original_occurrences() {
    for (source, expected) in [
        ("x > 3 AND x > 5 AND x > 4", "(x > 5)"),
        ("x > 3 AND x > 3 AND x > 5", "(x > 5)"),
        ("x > 3 AND x > 3 AND b", "((x > 3) AND b)"),
    ] {
        let expression = Parser::new(&PostgreSqlDialect {})
            .try_with_sql(source)
            .unwrap()
            .parse_expr()
            .unwrap();
        let mut scope = Scope::default();
        let mut pending = vec![&expression];
        while let Some(node) = pending.pop() {
            scope
                .allowed_occurrences
                .push(core::ptr::from_ref(node).addr());
            if let Expr::BinaryOp { left, right, .. } = node {
                pending.extend([left.as_ref(), right.as_ref()]);
            }
        }
        assert_eq!(
            Canonicalizer::normalize_with_context(
                &PostgreSqlDialect {},
                &expression,
                &mut scope,
                Site::Filter
            )
            .unwrap()
            .text(),
            expected
        );
    }
}
