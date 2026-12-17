extern crate alloc;
use alloc::borrow::Cow;
use sql_values::postgres::BuiltinType;
use sqlparser::ast::{BinaryOperator, DataType, Expr, Function, Ident};
use sqlparser::dialect::PostgreSqlDialect;
use sqlparser::parser::Parser;
use sqlparser_canonicalize::{CanonicalizeError, Canonicalizer, SemanticContext, Site};
use sqlparser_expr_eval::{
    CallResolution, Callee, CastResolution, Coercion, CoercionStep, CommonType, CommonTypeKind,
    Context, OperatorCoercions, QuantifiedCoercions, Resolved, Type,
};

#[derive(Default)]
struct Scope {
    row: Option<Vec<Option<OperatorCoercions<(), (), ()>>>>,
    call: Option<CallResolution<(), (), ()>>,
    common: Option<CommonType<(), ()>>,
    comparison: Option<OperatorCoercions<(), (), ()>>,
    domain: bool,
    explicit: Option<Coercion<(), ()>>,
    scalar: Option<QuantifiedCoercions<(), (), ()>>,
    written: Option<Coercion<(), ()>>,
    stored_literals: bool,
    column_type: Option<BuiltinType>,
    catalog: bool,
    hidden_array: bool,
    operator_error: bool,
    widen_integer: bool,
}

impl Context for Scope {
    type Reference = ();
    type Type = ();
    type Operator = ();
    type Function = ();
    type Cast = ();
    type OperatorFamily = ();
    type Error = CanonicalizeError;
    fn has_catalog(&self) -> bool {
        self.catalog
    }

    fn reference(&mut self, _: &Expr) -> Result<Option<Resolved<(), ()>>, Self::Error> {
        Ok(None)
    }
    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<()>>, Self::Error> {
        Ok(Vec::new())
    }
    fn quantified_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<QuantifiedCoercions<(), (), ()>>, Self::Error> {
        Ok(self
            .scalar
            .clone()
            .or_else(|| self.row.clone().map(QuantifiedCoercions::Row)))
    }
    fn call_resolution(
        &mut self,
        _: &Expr,
    ) -> Result<Option<CallResolution<(), (), ()>>, Self::Error> {
        Ok(self.call.clone())
    }
    fn common_type(
        &mut self,
        _: CommonTypeKind,
        _: &[&Expr],
    ) -> Result<Option<CommonType<(), ()>>, Self::Error> {
        Ok(self.common.clone())
    }
    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<(), (), ()>>, Self::Error> {
        if self.operator_error && matches!(expression, Expr::Function(_)) {
            return Err(CanonicalizeError::Unsupported(
                "operator lookup failed".into(),
            ));
        }
        Ok(self.comparison.clone())
    }
    fn cast(
        &mut self,
        _: &(),
        _: Option<i32>,
    ) -> Result<Option<sqlparser_expr_eval::CastDescription<()>>, Self::Error> {
        Ok(self
            .widen_integer
            .then_some(sqlparser_expr_eval::CastDescription::Builtin {
                source: BuiltinType::Integer,
                target: BuiltinType::Bigint,
            }))
    }
    fn data_type(&self, target: &DataType) -> Option<Type<()>> {
        if self.domain && matches!(target, DataType::Custom(..)) {
            Some(Type::Catalog(()))
        } else {
            sqlparser_expr_eval::builtin_type(target).map(Type::Builtin)
        }
    }
    fn explicit_coercion(
        &mut self,
        _: &Type<()>,
        _: &Type<()>,
    ) -> Result<CastResolution<(), ()>, Self::Error> {
        Ok(self
            .explicit
            .clone()
            .map_or(CastResolution::Unresolved, CastResolution::Coercion))
    }
    fn explicit_cast(
        &mut self,
        expression: &Expr,
        _: &Type<()>,
    ) -> Result<CastResolution<(), ()>, Self::Error> {
        Ok(matches!(expression, Expr::Cast { expr, .. } if !matches!(expr.as_ref(), Expr::Value(_)))
            .then(|| self.written.clone())
            .flatten()
            .map_or(CastResolution::Unresolved, CastResolution::Coercion))
    }
    fn expression(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<sqlparser_expr_eval::Evaluation<()>>, Self::Error> {
        if self.written.is_some()
            && let Expr::Cast {
                expr, data_type, ..
            } = expression
            && !matches!(expr.as_ref(), Expr::Value(_))
        {
            return Ok(Some(sqlparser_expr_eval::Evaluation::unknown(
                self.data_type(data_type),
            )));
        }
        Ok(matches!(expression, Expr::Identifier(_))
            .then(|| {
                self.column_type
                    .map(|builtin| sqlparser_expr_eval::Evaluation::unknown(Type::Builtin(builtin)))
            })
            .flatten())
    }
}
impl SemanticContext for Scope {
    fn operator_spelling(
        &self,
        _: &(),
    ) -> Result<Option<Cow<'_, BinaryOperator>>, CanonicalizeError> {
        Ok(None)
    }
    fn column_reference(&self, _: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError> {
        Ok(None)
    }
    fn type_spelling(
        &self,
        identity: &Type<()>,
    ) -> Result<Option<Cow<'_, DataType>>, CanonicalizeError> {
        if self.hidden_array && identity.element(self).is_some() {
            return Ok(None);
        }
        if self.domain && matches!(identity, Type::Catalog(())) {
            return Ok(Some(Cow::Owned(DataType::Custom(
                sqlparser::ast::ObjectName::from(vec![Ident::new("duration")]),
                vec![],
            ))));
        }
        let Type::Builtin(builtin) = identity else {
            return Ok(None);
        };
        Parser::new(&PostgreSqlDialect {})
            .try_with_sql(&builtin.to_string())
            .and_then(|mut parser| parser.parse_data_type())
            .map(|target| Some(Cow::Owned(target)))
            .map_err(|error| CanonicalizeError::Parse(error.to_string()))
    }
    fn stores_constant(&self, expression: &Expr) -> Result<bool, CanonicalizeError> {
        Ok(self.stored_literals
            && matches!(expression, Expr::Cast { expr, .. } if matches!(expr.as_ref(), Expr::Value(_))))
    }
}

/// Canonicalizes a PostgreSQL expression with the supplied proofs.
fn normalize(source: &str, scope: &mut Scope) -> Result<String, CanonicalizeError> {
    let expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql(source)
        .and_then(|mut parser| parser.parse_expr())
        .map_err(|error| CanonicalizeError::Parse(error.to_string()))?;
    Canonicalizer::normalize_with_context(&PostgreSqlDialect {}, &expression, scope, Site::Value)
        .map(|result| result.text().to_owned())
}

#[test]
fn incomplete_row_comparison_preserves_unconverted_fields() {
    let mut scope = Scope {
        row: Some(vec![None, None]),
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "(left_value, right_value) = ANY (SELECT first_value, second_value FROM source)",
            &mut scope
        )
        .unwrap(),
        "(left_value, right_value) = ANY(SELECT first_value, second_value FROM source)"
    );
}

#[test]
fn row_comparison_refuses_converted_subquery_output() {
    let mut scope = Scope {
        row: Some(vec![
            Some(OperatorCoercions {
                operator: (),
                left: None,
                right: Some(Coercion {
                    target: Type::Builtin(BuiltinType::Integer),
                    steps: vec![],
                }),
            }),
            None,
        ]),
        ..Scope::default()
    };
    assert!(
        matches!(normalize("(left_value, right_value) = ANY (SELECT first_value, second_value FROM source)", &mut scope), Err(CanonicalizeError::Unsupported(reason)) if reason.contains("subquery output field"))
    );
}

#[test]
fn common_type_refuses_missing_argument_proofs() {
    let mut scope = Scope {
        common: Some(CommonType {
            target: Type::Builtin(BuiltinType::Text),
            inputs: vec![],
        }),
        ..Scope::default()
    };
    assert!(
        matches!(normalize("coalesce(first_value, second_value)", &mut scope), Err(CanonicalizeError::Unsupported(reason)) if reason.contains("different input count"))
    );
}

#[test]
fn common_type_refuses_named_arguments() {
    assert!(matches!(
        normalize("coalesce(value => first_value)", &mut Scope::default()),
        Err(CanonicalizeError::Unsupported(_))
    ));
}

#[test]
fn cast_call_refuses_multiple_arguments() {
    let mut scope = Scope {
        call: Some(CallResolution::Coercion(Coercion {
            target: Type::Builtin(BuiltinType::Text),
            steps: vec![],
        })),
        ..Scope::default()
    };
    assert!(matches!(
        normalize("convert_value(first_value, second_value)", &mut scope),
        Err(CanonicalizeError::Unsupported(_))
    ));
}

#[test]
fn unspellable_cast_call_retains_its_name_and_collation() {
    let mut scope = Scope {
        call: Some(CallResolution::Coercion(Coercion {
            target: Type::Catalog(()),
            steps: vec![CoercionStep::Relabel(())],
        })),
        ..Scope::default()
    };
    assert_eq!(
        normalize("convert_value(first_value COLLATE custom)", &mut scope).unwrap(),
        "convert_value((first_value COLLATE custom))"
    );
}

#[test]
fn unspellable_function_conversion_preserves_all_arguments() {
    let mut scope = Scope {
        call: Some(CallResolution::Function(
            sqlparser_expr_eval::CallCoercions {
                function: (),
                parameters: None,
                arguments: vec![
                    Some(Coercion {
                        target: Type::Catalog(()),
                        steps: vec![CoercionStep::Relabel(())],
                    }),
                    None,
                ],
            },
        )),
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "compare_values(first_value COLLATE custom, second_value)",
            &mut scope
        )
        .unwrap(),
        "compare_values((first_value COLLATE custom), second_value)"
    );
}

#[test]
fn partial_literal_conversion_keeps_runtime_domain_check() {
    let mut scope = Scope {
        call: Some(CallResolution::Coercion(Coercion {
            target: Type::Builtin(BuiltinType::Integer),
            steps: vec![
                CoercionStep::LiteralInput {
                    type_name: Type::Builtin(BuiltinType::Integer),
                },
                CoercionStep::DomainCheck { domain: () },
            ],
        })),
        ..Scope::default()
    };
    assert_eq!(
        normalize("convert_value('007')", &mut scope).unwrap(),
        "CAST(7 AS INTEGER)"
    );
}

#[test]
fn interval_domain_input_applies_its_modifier_before_checking() {
    let target = Parser::new(&PostgreSqlDialect {})
        .try_with_sql("interval hour")
        .unwrap()
        .parse_data_type()
        .unwrap();
    let builtin = sqlparser_expr_eval::builtin_type(&target).unwrap();
    let mut scope = Scope {
        domain: true,
        explicit: Some(Coercion {
            target: Type::Catalog(()),
            steps: vec![
                CoercionStep::LiteralInput {
                    type_name: Type::Builtin(BuiltinType::Interval(
                        sql_values::postgres::IntervalTypmod::UNMODIFIED,
                    )),
                },
                CoercionStep::LengthCoercion {
                    cast: (),
                    typmod: builtin.typmod(),
                },
                CoercionStep::DomainCheck { domain: () },
            ],
        }),
        ..Scope::default()
    };
    assert_eq!(
        normalize("CAST('90 minutes' AS duration)", &mut scope).unwrap(),
        "CAST(CAST('01:00:00' AS INTERVAL HOUR) AS duration)"
    );
}

#[test]
fn unproved_domain_input_keeps_the_literal() {
    let mut scope = Scope {
        domain: true,
        ..Scope::default()
    };
    assert_eq!(
        normalize("'0007'::duration", &mut scope).unwrap(),
        "CAST('0007' AS duration)"
    );
}

#[test]
fn domain_conversion_without_checks_keeps_the_written_literal() {
    let mut scope = Scope {
        domain: true,
        explicit: Some(Coercion {
            target: Type::Catalog(()),
            steps: vec![CoercionStep::LiteralInput {
                type_name: Type::Builtin(BuiltinType::Integer),
            }],
        }),
        ..Scope::default()
    };
    assert_eq!(
        normalize("'0007'::duration", &mut scope).unwrap(),
        "CAST('0007' AS duration)"
    );
}

#[test]
fn converted_collation_chain_obeys_expression_depth_limit() {
    let mut expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql("convert_value(column_value)")
        .unwrap()
        .parse_expr()
        .unwrap();
    let Expr::Function(function) = &mut expression else {
        panic!("expected function");
    };
    let sqlparser::ast::FunctionArguments::List(arguments) = &mut function.args else {
        panic!("expected arguments");
    };
    let sqlparser::ast::FunctionArg::Unnamed(sqlparser::ast::FunctionArgExpr::Expr(argument)) =
        &mut arguments.args[0]
    else {
        panic!("expected expression");
    };
    for _ in 0..129 {
        *argument = Expr::Collate {
            expr: Box::new(core::mem::replace(
                argument,
                Expr::Identifier(Ident::new("unused")),
            )),
            collation: sqlparser::ast::ObjectName::from(vec![Ident::new("custom")]),
        };
    }
    let mut scope = Scope {
        call: Some(CallResolution::Coercion(Coercion {
            target: Type::Builtin(BuiltinType::Text),
            steps: vec![CoercionStep::Relabel(())],
        })),
        ..Scope::default()
    };
    assert!(matches!(
        Canonicalizer::normalize_with_context(
            &PostgreSqlDialect {},
            &expression,
            &mut scope,
            Site::Value
        ),
        Err(CanonicalizeError::TooDeep { limit: 128 })
    ));
}

#[test]
fn typed_constant_label_counts_toward_expression_depth() {
    let mut expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql("DATE '2024-01-01'")
        .unwrap()
        .parse_expr()
        .unwrap();
    for _ in 0..127 {
        expression = Expr::Nested(Box::new(expression));
    }
    assert!(matches!(
        Canonicalizer::normalize_with_context(
            &PostgreSqlDialect {},
            &expression,
            &mut Scope::default(),
            Site::Value
        ),
        Err(CanonicalizeError::TooDeep { limit: 128 })
    ));
}

#[test]
fn composed_array_cast_retains_each_explicit_collation() {
    let element = Type::Builtin(BuiltinType::Varchar(None));
    let mut scope = Scope {
        scalar: Some(QuantifiedCoercions::Scalar {
            comparison: OperatorCoercions {
                operator: (),
                left: None,
                right: None,
            },
            elements: sqlparser_expr_eval::QuantifiedElements::Constructor(vec![Some(Coercion {
                target: Type::Builtin(BuiltinType::Text),
                steps: vec![CoercionStep::LiteralInput {
                    type_name: Type::Builtin(BuiltinType::Text),
                }],
            })]),
            array: Some(Coercion {
                target: element.array(&Scope::default()).unwrap(),
                steps: vec![CoercionStep::Array {
                    element: Coercion {
                        target: element,
                        steps: vec![CoercionStep::Relabel(())],
                    },
                }],
            }),
        }),
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "subject = ANY(ARRAY[('007' COLLATE first_collation) COLLATE second_collation])",
            &mut scope
        )
        .unwrap(),
        "subject = ANY(ARRAY[(CAST(CAST('007' AS TEXT) AS CHARACTER VARYING) COLLATE first_collation) COLLATE second_collation])"
    );
}

#[test]
fn inferred_array_element_type_allows_scalar_cast_distribution() {
    let element = Type::Builtin(BuiltinType::Varchar(None));
    let mut scope = Scope {
        column_type: Some(BuiltinType::Text),
        catalog: true,
        scalar: Some(QuantifiedCoercions::Scalar {
            comparison: OperatorCoercions {
                operator: (),
                left: None,
                right: None,
            },
            elements: sqlparser_expr_eval::QuantifiedElements::Constructor(vec![None]),
            array: Some(Coercion {
                target: element.array(&Scope::default()).unwrap(),
                steps: vec![CoercionStep::Array {
                    element: Coercion {
                        target: element,
                        steps: vec![CoercionStep::Relabel(())],
                    },
                }],
            }),
        }),
        ..Scope::default()
    };
    assert_eq!(
        normalize("subject = ANY(ARRAY[column_value])", &mut scope).unwrap(),
        "subject = ANY(ARRAY[CAST(column_value AS CHARACTER VARYING)])"
    );
}

#[test]
fn runtime_length_coercion_uses_the_stored_literal_input() {
    let target = Parser::new(&PostgreSqlDialect {})
        .try_with_sql("varchar(2)")
        .unwrap()
        .parse_data_type()
        .unwrap();
    let builtin = sqlparser_expr_eval::builtin_type(&target).unwrap();
    let mut scope = Scope {
        stored_literals: true,
        written: Some(Coercion {
            target: Type::Builtin(builtin),
            steps: vec![CoercionStep::LengthCoercion {
                cast: (),
                typmod: builtin.typmod(),
            }],
        }),
        ..Scope::default()
    };
    assert_eq!(
        normalize("CAST(CAST('hello' AS varchar) AS varchar(2))", &mut scope).unwrap(),
        "CAST('hello' AS CHARACTER VARYING(2))"
    );
}

#[test]
fn identity_cast_proof_applies_to_provider_evaluated_expression() {
    let mut scope = Scope {
        written: Some(Coercion {
            target: Type::Builtin(BuiltinType::Varchar(None)),
            steps: vec![],
        }),
        ..Scope::default()
    };
    assert_eq!(
        normalize("CAST(CAST('hello' AS varchar) AS varchar)", &mut scope).unwrap(),
        "CAST('hello' AS CHARACTER VARYING)"
    );
}

#[test]
fn invalid_interval_domain_modifier_is_refused() {
    let mut scope = Scope {
        domain: true,
        explicit: Some(Coercion {
            target: Type::Catalog(()),
            steps: vec![
                CoercionStep::LiteralInput {
                    type_name: Type::Builtin(BuiltinType::Interval(
                        sql_values::postgres::IntervalTypmod::UNMODIFIED,
                    )),
                },
                CoercionStep::LengthCoercion {
                    cast: (),
                    typmod: i32::MAX,
                },
                CoercionStep::DomainCheck { domain: () },
            ],
        }),
        ..Scope::default()
    };
    assert!(
        matches!(normalize("'90 minutes'::duration", &mut scope), Err(CanonicalizeError::Unsupported(reason)) if reason.contains("domain interval modifier"))
    );
}

#[test]
fn pushed_array_cast_composes_with_operator_conversion() {
    let element = Type::Builtin(BuiltinType::Varchar(None));
    let mut scope = Scope {
        catalog: true,
        explicit: Some(Coercion {
            target: Type::Builtin(BuiltinType::Text),
            steps: vec![CoercionStep::LiteralInput {
                type_name: Type::Builtin(BuiltinType::Text),
            }],
        }),
        comparison: Some(OperatorCoercions {
            operator: (),
            left: None,
            right: Some(Coercion {
                target: element.array(&Scope::default()).unwrap(),
                steps: vec![CoercionStep::Array {
                    element: Coercion {
                        target: element,
                        steps: vec![CoercionStep::Relabel(())],
                    },
                }],
            }),
        }),
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "subject = CAST(ARRAY['007' COLLATE custom] AS text[])",
            &mut scope
        )
        .unwrap(),
        "(subject = ARRAY[CAST(CAST('007' AS TEXT) AS CHARACTER VARYING) COLLATE custom])"
    );
}

#[test]
fn unspellable_array_constant_retains_converted_elements() {
    let mut scope = Scope {
        hidden_array: true,
        catalog: true,
        scalar: Some(QuantifiedCoercions::Scalar {
            comparison: OperatorCoercions {
                operator: (),
                left: None,
                right: None,
            },
            elements: sqlparser_expr_eval::QuantifiedElements::Constructor(vec![Some(Coercion {
                target: Type::Builtin(BuiltinType::Integer),
                steps: vec![CoercionStep::LiteralInput {
                    type_name: Type::Builtin(BuiltinType::Integer),
                }],
            })]),
            array: None,
        }),
        ..Scope::default()
    };
    assert_eq!(
        normalize("subject = ANY(ARRAY['007'])", &mut scope).unwrap(),
        "subject = ANY(ARRAY[7])"
    );
}

#[test]
fn noncollatable_conversion_discards_operand_collation() {
    let mut scope = Scope {
        comparison: Some(OperatorCoercions {
            operator: (),
            left: None,
            right: Some(Coercion {
                target: Type::Builtin(BuiltinType::Bigint),
                steps: vec![CoercionStep::Function(())],
            }),
        }),
        widen_integer: true,
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "subject = CAST('007' COLLATE custom AS integer)",
            &mut scope
        )
        .unwrap(),
        "(subject = CAST('7' AS BIGINT))"
    );
}

#[test]
fn array_element_conversion_propagates_depth_errors() {
    let mut expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql("subject = ANY(ARRAY[column_value])")
        .unwrap()
        .parse_expr()
        .unwrap();
    let Expr::AnyOp { right, .. } = &mut expression else {
        panic!("expected quantified comparison");
    };
    let Expr::Array(array) = right.as_mut() else {
        panic!("expected array");
    };
    let argument = &mut array.elem[0];
    for _ in 0..129 {
        *argument = Expr::Collate {
            expr: Box::new(core::mem::replace(
                argument,
                Expr::Identifier(Ident::new("unused")),
            )),
            collation: sqlparser::ast::ObjectName::from(vec![Ident::new("custom")]),
        };
    }
    let mut scope = Scope {
        scalar: Some(QuantifiedCoercions::Scalar {
            comparison: OperatorCoercions {
                operator: (),
                left: None,
                right: None,
            },
            elements: sqlparser_expr_eval::QuantifiedElements::Constructor(vec![Some(Coercion {
                target: Type::Builtin(BuiltinType::Text),
                steps: vec![CoercionStep::Relabel(())],
            })]),
            array: None,
        }),
        ..Scope::default()
    };
    assert!(matches!(
        Canonicalizer::normalize_with_context(
            &PostgreSqlDialect {},
            &expression,
            &mut scope,
            Site::Value
        ),
        Err(CanonicalizeError::TooDeep { limit: 128 })
    ));
}

#[test]
fn runtime_array_cast_composition_preserves_collations() {
    for (element, steps, expected) in [
        (
            Type::Builtin(BuiltinType::Varchar(None)),
            vec![CoercionStep::Relabel(())],
            "subject = ANY(ARRAY[(CAST(CAST(column_value AS TEXT) AS CHARACTER VARYING) COLLATE first_collation) COLLATE second_collation])",
        ),
        (
            Type::Builtin(BuiltinType::Varchar(None)),
            vec![CoercionStep::Relabel(()), CoercionStep::Relabel(())],
            "subject = ANY(ARRAY[(column_value COLLATE first_collation) COLLATE second_collation])",
        ),
        (
            Type::Builtin(BuiltinType::Integer),
            vec![CoercionStep::Relabel(())],
            "subject = ANY(ARRAY[CAST(CAST(column_value AS TEXT) AS INTEGER)])",
        ),
    ] {
        let mut scope = Scope {
            scalar: Some(QuantifiedCoercions::Scalar {
                comparison: OperatorCoercions {
                    operator: (),
                    left: None,
                    right: None,
                },
                elements: sqlparser_expr_eval::QuantifiedElements::Constructor(vec![Some(
                    Coercion {
                        target: Type::Builtin(BuiltinType::Text),
                        steps,
                    },
                )]),
                array: Some(Coercion {
                    target: element.array(&Scope::default()).unwrap(),
                    steps: vec![CoercionStep::Array {
                        element: Coercion {
                            target: element,
                            steps: vec![CoercionStep::Relabel(())],
                        },
                    }],
                }),
            }),
            ..Scope::default()
        };
        assert_eq!(normalize("subject = ANY(ARRAY[(column_value COLLATE first_collation) COLLATE second_collation])", &mut scope).unwrap(), expected);
    }
}

#[test]
fn nullif_propagates_operator_lookup_failure_during_rendering() {
    let mut scope = Scope {
        operator_error: true,
        ..Scope::default()
    };
    assert!(
        matches!(normalize("nullif(first_value, second_value)", &mut scope), Err(CanonicalizeError::Unsupported(reason)) if reason == "operator lookup failed")
    );
}

#[test]
fn unspellable_pushed_array_conversion_preserves_element_input() {
    let mut scope = Scope {
        catalog: true,
        explicit: Some(Coercion {
            target: Type::Builtin(BuiltinType::Text),
            steps: vec![CoercionStep::LiteralInput {
                type_name: Type::Builtin(BuiltinType::Text),
            }],
        }),
        comparison: Some(OperatorCoercions {
            operator: (),
            left: None,
            right: Some(Coercion {
                target: Type::Catalog(()),
                steps: vec![CoercionStep::Array {
                    element: Coercion {
                        target: Type::Catalog(()),
                        steps: vec![CoercionStep::Relabel(())],
                    },
                }],
            }),
        }),
        ..Scope::default()
    };
    assert_eq!(
        normalize(
            "subject = CAST(ARRAY['007' COLLATE custom] AS text[])",
            &mut scope
        )
        .unwrap(),
        "(subject = ARRAY[CAST('007' AS TEXT) COLLATE custom])"
    );
}
