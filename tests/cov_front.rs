extern crate alloc;
use alloc::borrow::Cow;
use core::convert::Infallible;
use sql_values::postgres::BuiltinType;
use sqlparser::ast::{BinaryOperator, DataType, Expr, Function, Ident};
use sqlparser::dialect::{AnsiDialect, Dialect, PostgreSqlDialect};
use sqlparser::parser::Parser;
use sqlparser_canonicalize::{
    CanonicalizeError, Canonicalizer, EvalDialect, SemanticContext, Site,
};
use sqlparser_expr_eval::{
    Callee, CommonType, CommonTypeKind, Context, Evaluation, OperatorCoercions,
    OperatorDescription, Resolved, Type,
};

#[derive(Default)]
struct Scope {
    opaque: bool,
    reject_equality: bool,
    malformed_common: bool,
    absent_common: bool,
    coerced_comparison: bool,
    fail_resolution: bool,
    unspellable_input: Option<usize>,
    absent_operator: bool,
    unspellable_patterns: bool,
    changed_comparison_type: bool,
    identity_cast: bool,
    nullable_truth: Option<bool>,
    invalid_reference: bool,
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
        Ok((self.opaque
            && matches!(
                expression,
                Expr::BinaryOp { .. }
                    | Expr::Like { .. }
                    | Expr::SimilarTo { .. }
                    | Expr::Cast { .. }
                    | Expr::In { .. }
                    | Expr::Between { .. }
                    | Expr::Function(_)
            ))
        .then(|| Evaluation::unknown(None)))
    }

    fn reference(&mut self, expression: &Expr) -> Result<Option<Resolved<String>>, Self::Error> {
        Ok(if let Expr::Identifier(name) = expression {
            Some(Resolved {
                reference: name.value.clone(),
                evaluation: if let Some(truth) = self.nullable_truth {
                    Evaluation::condition(
                        if name.value == "b" {
                            sqlparser_expr_eval::Outcomes::NULL
                        } else if truth {
                            sqlparser_expr_eval::Outcomes::NOT_FALSE
                        } else {
                            sqlparser_expr_eval::Outcomes::NOT_TRUE
                        },
                        sqlparser_expr_eval::Raises::Never,
                    )
                } else {
                    Evaluation::unknown(Some(Type::Builtin(
                        if name.value.eq_ignore_ascii_case("x") {
                            BuiltinType::Integer
                        } else {
                            BuiltinType::Boolean
                        },
                    )))
                    .with_raises(sqlparser_expr_eval::Raises::Never)
                },
            })
        } else {
            None
        })
    }

    fn common_type(
        &mut self,
        _: CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<CommonType<Infallible, Infallible>>, Self::Error> {
        if self.absent_common {
            return Ok(None);
        }
        Ok(Some(CommonType {
            target: Type::Builtin(BuiltinType::Boolean),
            inputs: inputs
                .iter()
                .enumerate()
                .skip(usize::from(self.malformed_common))
                .map(|(index, _)| sqlparser_expr_eval::Coercion {
                    target: Type::Builtin(BuiltinType::Boolean),
                    steps: if self.unspellable_input == Some(index) {
                        vec![sqlparser_expr_eval::CoercionStep::AutomaticInOut {
                            target: Type::Builtin(BuiltinType::Integer),
                        }]
                    } else {
                        Vec::new()
                    },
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
        Ok(if let Expr::BinaryOp { op, .. } = expression {
            if self.reject_equality && *op == BinaryOperator::Eq {
                None
            } else {
                Some(OperatorCoercions {
                    operator: op.clone(),
                    left: self
                        .coerced_comparison
                        .then(|| sqlparser_expr_eval::Coercion {
                            target: Type::Builtin(if self.changed_comparison_type {
                                BuiltinType::Boolean
                            } else {
                                BuiltinType::Integer
                            }),
                            steps: Vec::new(),
                        }),
                    right: self
                        .coerced_comparison
                        .then(|| sqlparser_expr_eval::Coercion {
                            target: Type::Builtin(if self.changed_comparison_type {
                                BuiltinType::Boolean
                            } else {
                                BuiltinType::Integer
                            }),
                            steps: Vec::new(),
                        }),
                })
            }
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
        if self.absent_operator {
            return Ok(None);
        }
        Ok(Some(OperatorDescription::builtin(
            operator.clone(),
            Type::Builtin(BuiltinType::Boolean),
        )))
    }

    fn pattern_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<
        Option<
            sqlparser_expr_eval::PatternCoercions<
                BinaryOperator,
                Infallible,
                Infallible,
                Infallible,
            >,
        >,
        Self::Error,
    > {
        if self.fail_resolution {
            Err(CanonicalizeError::Unsupported(
                "pattern catalog unavailable".into(),
            ))
        } else if self.unspellable_patterns {
            Ok(Some(sqlparser_expr_eval::PatternCoercions {
                escape_function: None,
                operator: if matches!(expression, Expr::SimilarTo { .. }) {
                    BinaryOperator::PGRegexMatch
                } else {
                    BinaryOperator::PGLikeMatch
                },
                subject: Some(unspellable_conversion()),
                pattern: None,
                escape: None,
            }))
        } else {
            Ok(None)
        }
    }

    fn range_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<
        Option<sqlparser_expr_eval::RangeCoercions<BinaryOperator, Infallible, Infallible>>,
        Self::Error,
    > {
        if self.fail_resolution {
            Err(CanonicalizeError::Unsupported(
                "range catalog unavailable".into(),
            ))
        } else if self.unspellable_patterns {
            Ok(Some(sqlparser_expr_eval::RangeCoercions {
                low: OperatorCoercions {
                    operator: BinaryOperator::GtEq,
                    left: Some(unspellable_conversion()),
                    right: None,
                },
                high: OperatorCoercions {
                    operator: BinaryOperator::LtEq,
                    left: None,
                    right: None,
                },
            }))
        } else {
            Ok(None)
        }
    }

    fn explicit_cast(
        &mut self,
        _: &Expr,
        source: &Type<Infallible>,
    ) -> Result<sqlparser_expr_eval::CastResolution<Infallible, Infallible>, Self::Error> {
        Ok(if self.identity_cast {
            sqlparser_expr_eval::CastResolution::Coercion(sqlparser_expr_eval::Coercion {
                target: source.clone(),
                steps: Vec::new(),
            })
        } else {
            sqlparser_expr_eval::CastResolution::Unresolved
        })
    }

    fn quantified_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<
        Option<sqlparser_expr_eval::QuantifiedCoercions<BinaryOperator, Infallible, Infallible>>,
        Self::Error,
    > {
        Ok(self
            .unspellable_patterns
            .then(|| sqlparser_expr_eval::QuantifiedCoercions::Scalar {
                comparison: OperatorCoercions {
                    operator: BinaryOperator::Eq,
                    left: Some(unspellable_conversion()),
                    right: None,
                },
                elements: sqlparser_expr_eval::QuantifiedElements::Whole,
                array: None,
            }))
    }
}

impl SemanticContext for Scope {
    fn operator_spelling(
        &self,
        identity: &BinaryOperator,
    ) -> Result<Option<Cow<'_, BinaryOperator>>, CanonicalizeError> {
        Ok(Some(Cow::Owned(identity.clone())))
    }
    fn column_reference(&self, _: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError> {
        Ok(self.invalid_reference.then_some(&[]))
    }
    fn type_spelling(
        &self,
        target: &Type<Infallible>,
    ) -> Result<Option<Cow<'_, DataType>>, CanonicalizeError> {
        Ok(match target {
            Type::Builtin(BuiltinType::Boolean) => Some(Cow::Owned(DataType::Boolean)),
            _ => None,
        })
    }
    fn stores_constant(&self, _: &Expr) -> Result<bool, CanonicalizeError> {
        Ok(false)
    }
}

/// Renders a predicate with its supplied catalog and dialect.
fn normalize<D: Dialect + EvalDialect>(
    source: &str,
    dialect: &D,
    site: Site,
    scope: &mut Scope,
) -> Result<String, CanonicalizeError> {
    let expression = Parser::new(dialect)
        .try_with_sql(source)
        .map_err(|error| CanonicalizeError::Parse(error.to_string()))?
        .parse_expr()
        .map_err(|error| CanonicalizeError::Parse(error.to_string()))?;
    Canonicalizer::new(dialect)
        .normalize_with_context(&expression, scope, site)
        .map(|canonical| canonical.text().to_owned())
}

#[test]
fn ansi_chains_preserve_and_reduce_predicates() {
    for (source, expected) in [
        ("b AND c", "(b AND c)"),
        ("b OR c", "(b OR c)"),
        ("x >= 5 AND b AND x <= 5 AND c", "(((x = 5) AND b) AND c)"),
        ("b AND x >= 5 AND x <= 5", "(b AND (x = 5))"),
        ("b AND b AND c", "(b AND c)"),
        ("b IS FALSE", "NOT b"),
        ("b IS FALSE AND c", "((NOT b) AND c)"),
    ] {
        assert_eq!(
            normalize(source, &AnsiDialect {}, Site::Filter, &mut Scope::default()).unwrap(),
            expected.to_uppercase(),
            "{source}"
        );
    }
    assert_eq!(
        normalize(
            "b IS NOT TRUE",
            &AnsiDialect {},
            Site::Check,
            &mut Scope::default()
        )
        .unwrap(),
        "NOT B"
    );
}

#[test]
fn absent_equality_proof_preserves_closed_range() {
    let mut scope = Scope {
        reject_equality: true,
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "x >= 5 AND x <= 5",
            &PostgreSqlDialect {},
            Site::Value,
            &mut scope
        )
        .unwrap(),
        "((x >= 5) AND (x <= 5))"
    );
}

#[test]
fn ansi_opaque_arithmetic_keeps_its_operands() {
    let mut scope = Scope {
        opaque: true,
        ..Scope::default()
    };
    assert_eq!(
        normalize("1 + 2", &AnsiDialect {}, Site::Value, &mut scope).unwrap(),
        "(1 + 2)"
    );
}

#[test]
fn boolean_null_preserves_value_site() {
    assert_eq!(
        normalize(
            "NOT CAST(NULL AS BOOLEAN)",
            &PostgreSqlDialect {},
            Site::Value,
            &mut Scope::default()
        )
        .unwrap(),
        "CAST(NULL AS BOOLEAN)"
    );
}

#[test]
fn malformed_case_proof_is_rejected() {
    let mut scope = Scope {
        malformed_common: true,
        ..Scope::default()
    };
    assert!(matches!(
        normalize(
            "CASE WHEN b THEN c ELSE d END",
            &PostgreSqlDialect {},
            Site::Value,
            &mut scope
        ),
        Err(CanonicalizeError::Unsupported(_))
    ));
}

#[test]
fn disjunction_preserves_nullable_check_operands() {
    for (source, expected) in [
        ("b OR c", "(b OR c)"),
        ("b OR NOT b", "true"),
        ("b AND NOT b", "(b AND (NOT b))"),
        ("CAST(NULL AS BOOLEAN) AND CAST(NULL AS BOOLEAN)", "true"),
    ] {
        assert_eq!(
            normalize(
                source,
                &PostgreSqlDialect {},
                Site::Check,
                &mut Scope::default()
            )
            .unwrap(),
            expected,
            "{source}"
        );
    }
}

#[test]
fn coalesce_requires_complete_boolean_conversion_proof() {
    let mut scope = Scope {
        absent_common: true,
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "COALESCE(b, FALSE)",
            &PostgreSqlDialect {},
            Site::Filter,
            &mut scope
        )
        .unwrap(),
        "coalesce(b, false)"
    );
    let mut scope = Scope {
        malformed_common: true,
        ..Scope::default()
    };
    assert!(matches!(
        normalize(
            "COALESCE(b, FALSE)",
            &PostgreSqlDialect {},
            Site::Filter,
            &mut scope
        ),
        Err(CanonicalizeError::Unsupported(_))
    ));
    assert_eq!(
        normalize(
            "COALESCE(b, c, FALSE)",
            &PostgreSqlDialect {},
            Site::Filter,
            &mut Scope::default()
        )
        .unwrap(),
        "coalesce(b, c, false)"
    );
}

#[test]
fn coerced_comparisons_keep_their_type_operations() {
    let mut scope = Scope {
        coerced_comparison: true,
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "x >= 5 AND x <= 5",
            &PostgreSqlDialect {},
            Site::Value,
            &mut scope
        )
        .unwrap(),
        "(x = 5)"
    );
}

#[test]
fn nonboolean_operands_do_not_receive_boolean_elision() {
    for (source, expected) in [("x IS FALSE", "x IS FALSE"), ("x = TRUE", "(x = true)")] {
        assert_eq!(
            normalize(
                source,
                &PostgreSqlDialect {},
                Site::Filter,
                &mut Scope::default()
            )
            .unwrap(),
            expected
        );
    }
    assert!(
        matches!(normalize("COALESCE(DISTINCT b, FALSE)", &PostgreSqlDialect {}, Site::Filter, &mut Scope::default()), Err(CanonicalizeError::Unsupported(error)) if error == "Call to COALESCE is not a plain function call")
    );
}

#[test]
fn rendering_propagates_catalog_failures_for_opaque_expressions() {
    for (source, message) in [
        ("b LIKE c", "pattern catalog unavailable"),
        ("b SIMILAR TO c", "pattern catalog unavailable"),
        ("x BETWEEN 1 AND 2", "range catalog unavailable"),
    ] {
        let mut scope = Scope {
            opaque: true,
            fail_resolution: true,
            ..Scope::default()
        };
        assert!(
            matches!(normalize(source, &PostgreSqlDialect {}, Site::Value, &mut scope), Err(CanonicalizeError::Unsupported(error)) if error == message)
        );
    }
}

#[test]
fn case_refuses_unspellable_result_conversions() {
    for index in [0, 1] {
        let mut scope = Scope {
            unspellable_input: Some(index),
            ..Scope::default()
        };
        assert!(
            matches!(normalize("CASE WHEN b THEN c ELSE d END", &PostgreSqlDialect {}, Site::Value, &mut scope), Err(CanonicalizeError::Unsupported(error)) if error.contains("unspellable common type conversion"))
        );
    }
}

#[test]
fn boolean_equality_keeps_unproved_operator_and_conversions() {
    for mut scope in [
        Scope {
            absent_operator: true,
            ..Scope::default()
        },
        Scope {
            coerced_comparison: true,
            ..Scope::default()
        },
    ] {
        assert_eq!(
            normalize("b = TRUE", &PostgreSqlDialect {}, Site::Filter, &mut scope).unwrap(),
            "(b = true)"
        );
    }
}

/// Returns a conversion whose target has no available spelling.
fn unspellable_conversion() -> sqlparser_expr_eval::Coercion<Infallible, Infallible> {
    sqlparser_expr_eval::Coercion {
        target: Type::Builtin(BuiltinType::Integer),
        steps: vec![sqlparser_expr_eval::CoercionStep::AutomaticInOut {
            target: Type::Builtin(BuiltinType::Integer),
        }],
    }
}

#[test]
fn unspellable_predicate_conversions_keep_written_syntax() {
    for (source, expected) in [
        ("(b) LIKE (c)", "b LIKE c"),
        ("(b) SIMILAR TO (c)", "b SIMILAR TO c"),
        ("(x) BETWEEN 1 AND 2", "x BETWEEN 1 AND 2"),
        ("(x) IN (SELECT y FROM t)", "x IN (SELECT y FROM t)"),
    ] {
        let mut scope = Scope {
            opaque: true,
            unspellable_patterns: true,
            ..Scope::default()
        };
        assert_eq!(
            normalize(source, &PostgreSqlDialect {}, Site::Value, &mut scope).unwrap(),
            expected
        );
    }
}

#[test]
fn closed_range_requires_operand_facts_and_unchanged_types() {
    for mut scope in [
        Scope {
            opaque: true,
            ..Scope::default()
        },
        Scope {
            coerced_comparison: true,
            changed_comparison_type: true,
            ..Scope::default()
        },
    ] {
        assert_eq!(
            normalize(
                "x >= 5 AND x <= 5",
                &PostgreSqlDialect {},
                Site::Value,
                &mut scope
            )
            .unwrap(),
            "((x >= 5) AND (x <= 5))"
        );
    }
}

#[test]
fn opaque_coalesce_keeps_nullable_fallback() {
    let mut scope = Scope {
        opaque: true,
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "COALESCE(b, FALSE)",
            &PostgreSqlDialect {},
            Site::Filter,
            &mut scope
        )
        .unwrap(),
        "coalesce(b, false)"
    );
}

#[test]
fn opaque_cast_uses_the_proved_operand_identity() {
    let mut scope = Scope {
        opaque: true,
        identity_cast: true,
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "CAST(b AS BOOLEAN)",
            &PostgreSqlDialect {},
            Site::Value,
            &mut scope
        )
        .unwrap(),
        "b"
    );
}

#[test]
fn nullable_chain_folds_without_discarding_null() {
    for (source, truth) in [("b AND c", true), ("b OR c", false)] {
        let mut scope = Scope {
            nullable_truth: Some(truth),
            ..Scope::default()
        };
        assert_eq!(
            normalize(source, &PostgreSqlDialect {}, Site::Value, &mut scope).unwrap(),
            "CAST(NULL AS BOOLEAN)"
        );
    }
}

#[test]
fn malformed_coalesce_argument_shape_is_refused() {
    let mut expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql("coalesce(b, false)")
        .unwrap()
        .parse_expr()
        .unwrap();
    let Expr::Function(function) = &mut expression else {
        panic!("expected function")
    };
    let Expr::Subquery(query) = Parser::new(&PostgreSqlDialect {})
        .try_with_sql("(SELECT b FROM t)")
        .unwrap()
        .parse_expr()
        .unwrap()
    else {
        panic!("expected subquery")
    };
    function.args = sqlparser::ast::FunctionArguments::Subquery(query);
    assert!(matches!(
        Canonicalizer::new(&PostgreSqlDialect {}).normalize_with_context(
            &expression,
            &mut Scope::default(),
            Site::Filter
        ),
        Err(CanonicalizeError::Unsupported(_))
    ));
}

#[test]
fn nested_rewrites_propagate_invalid_column_proofs() {
    for source in ["b IS FALSE", "CASE WHEN TRUE THEN c ELSE d END"] {
        let mut scope = Scope {
            invalid_reference: true,
            ..Scope::default()
        };
        assert!(
            matches!(normalize(source, &PostgreSqlDialect {}, Site::Filter, &mut scope), Err(CanonicalizeError::Unsupported(error)) if error == "A proved column reference must be nonempty")
        );
    }
}
