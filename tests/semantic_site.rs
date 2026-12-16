use core::convert::Infallible;
extern crate alloc;
use alloc::borrow::Cow;
use sql_values::postgres::BuiltinType;
use sqlparser::{
    ast::{DataType, Expr, Function, Ident},
    dialect::PostgreSqlDialect,
    parser::Parser,
};
use sqlparser_canonicalize::{CanonicalizeError, Canonicalizer, SemanticContext, Site};
use sqlparser_expr_eval::{
    ArrayCoercions, CastDescription, CastFunctionArity, CastResolution, Coercion, CoercionStep,
    MembershipCoercions, MembershipElement, OperatorCoercions, Type,
};
use sqlparser_expr_eval::{Callee, Context, Resolved};

#[derive(Default)]
struct Scope {
    shadow_bpchar: bool,
    shadow_uuid: bool,
    cast_arity: Option<CastFunctionArity>,
    fail_description: bool,
    fail_literals: bool,
}

impl Context for Scope {
    type Reference = Infallible;
    type Type = Infallible;
    type Operator = ();
    type Function = ();
    type Cast = ();
    type OperatorFamily = Infallible;
    type Error = CanonicalizeError;

    fn reference(
        &mut self,
        _: &Expr,
    ) -> Result<Option<Resolved<Self::Reference, Self::Type>>, Self::Error> {
        Ok(None)
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<Self::Type>>, Self::Error> {
        Ok(Vec::new())
    }

    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<(), (), Infallible>>, Self::Error> {
        if matches!(expression, Expr::BinaryOp { .. })
            && (self.shadow_bpchar || self.shadow_uuid || self.cast_arity.is_some())
        {
            Ok(Some(OperatorCoercions {
                operator: (),
                left: None,
                right: Some(self.conversion()),
            }))
        } else {
            Ok(None)
        }
    }

    fn membership_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<MembershipCoercions<(), (), Infallible>>, Self::Error> {
        let Expr::In {
            target: sqlparser::ast::InTarget::List(list),
            ..
        } = expression
        else {
            return Ok(None);
        };
        Ok(self.shadow_bpchar.then(|| MembershipCoercions {
            array: Some(ArrayCoercions {
                comparison: OperatorCoercions {
                    operator: (),
                    left: None,
                    right: None,
                },
                array: None,
            }),
            elements: list
                .iter()
                .map(|_| MembershipElement::Array(Some(self.conversion())))
                .collect(),
        }))
    }

    fn cast(&mut self, _: &(), _: Option<i32>) -> Result<Option<CastDescription<()>>, Self::Error> {
        if self.fail_description {
            return Err(CanonicalizeError::Unsupported(
                "cast description unavailable".into(),
            ));
        }
        Ok(self.cast_arity.map(|arity| CastDescription::Function {
            function: (),
            arity,
        }))
    }

    fn expression(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<sqlparser_expr_eval::Evaluation<Self::Type>>, Self::Error> {
        if self.fail_literals && matches!(expression, Expr::Value(_)) {
            Err(CanonicalizeError::Unsupported(
                "literal fact unavailable".into(),
            ))
        } else {
            Ok(None)
        }
    }
}

impl SemanticContext for Scope {
    fn operator_spelling(
        &self,
        _: &Self::Operator,
    ) -> Result<Option<Cow<'_, sqlparser::ast::BinaryOperator>>, CanonicalizeError> {
        Ok(None)
    }

    fn column_reference(&self, _: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError> {
        Ok(None)
    }

    fn type_spelling(
        &self,
        identity: &Type<Infallible>,
    ) -> Result<Option<Cow<'_, DataType>>, CanonicalizeError> {
        let Type::Builtin(builtin) = identity else {
            return Ok(None);
        };
        if (self.shadow_bpchar && *builtin == BuiltinType::Bpchar(None))
            || (self.shadow_uuid && *builtin == BuiltinType::Uuid)
        {
            return Ok(None);
        }
        Parser::new(&PostgreSqlDialect {})
            .try_with_sql(&builtin.to_string())
            .and_then(|mut parser| parser.parse_data_type())
            .map(|data_type| Some(Cow::Owned(data_type)))
            .map_err(|error| CanonicalizeError::Parse(error.to_string()))
    }

    fn stores_constant(&self, _: &Expr) -> Result<bool, CanonicalizeError> {
        Ok(false)
    }
}

#[test]
fn null_predicate_has_distinct_filter_and_check_keys() {
    let expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql("NULL")
        .unwrap()
        .parse_expr()
        .unwrap();
    let canonicalizer = Canonicalizer::new(&PostgreSqlDialect {});
    let filter = canonicalizer
        .normalize_with_context(&expression, &mut Scope::default(), Site::Filter)
        .unwrap();
    let check = canonicalizer
        .normalize_with_context(&expression, &mut Scope::default(), Site::Check)
        .unwrap();
    let value = canonicalizer
        .normalize_with_context(&expression, &mut Scope::default(), Site::Value)
        .unwrap();
    assert_eq!(filter.to_string(), "NULL");
    assert_eq!(filter.text(), check.text());
    assert_ne!(filter, check);
    assert_ne!(filter.hash(), check.hash());
    assert_ne!(filter.hash(), value.hash());
    assert_ne!(check.hash(), value.hash());
    assert_eq!(filter.site(), Site::Filter);
}

impl Scope {
    fn conversion(&self) -> Coercion<(), Infallible> {
        let target = Type::Builtin(if self.shadow_uuid {
            BuiltinType::Uuid
        } else {
            BuiltinType::Bpchar(None)
        });
        Coercion {
            target: target.clone(),
            steps: vec![if self.cast_arity.is_some() {
                CoercionStep::Function(())
            } else {
                CoercionStep::LiteralInput { type_name: target }
            }],
        }
    }
}

#[test]
fn shadowed_bpchar_keeps_operations_as_written() {
    for (sql, expected) in [
        ("letter = 'x'", "(letter = 'x')"),
        ("letter IN ('x', 'y')", "letter IN ('x', 'y')"),
    ] {
        let expression = Parser::new(&PostgreSqlDialect {})
            .try_with_sql(sql)
            .unwrap()
            .parse_expr()
            .unwrap();
        let mut scope = Scope {
            shadow_bpchar: true,
            ..Scope::default()
        };
        let result = Canonicalizer::new(&PostgreSqlDialect {})
            .normalize_with_context(&expression, &mut scope, Site::Filter)
            .unwrap();
        assert_eq!(result.text(), expected);
    }
}

#[test]
fn cast_function_spelling_respects_arity() {
    for (arity, expected) in [
        (CastFunctionArity::Value, "(letter = CAST(other AS bpchar))"),
        (CastFunctionArity::ValueAndTypeModifier, "(letter = other)"),
        (
            CastFunctionArity::ValueTypeModifierAndExplicitFlag,
            "(letter = other)",
        ),
    ] {
        let expression = Parser::new(&PostgreSqlDialect {})
            .try_with_sql("letter = other")
            .unwrap()
            .parse_expr()
            .unwrap();
        let mut scope = Scope {
            cast_arity: Some(arity),
            ..Scope::default()
        };
        let result = Canonicalizer::new(&PostgreSqlDialect {})
            .normalize_with_context(&expression, &mut scope, Site::Filter)
            .unwrap();
        assert_eq!(result.text(), expected);
    }
}

#[test]
fn cast_description_errors_propagate() {
    let expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql("letter = other")
        .unwrap()
        .parse_expr()
        .unwrap();
    let mut scope = Scope {
        cast_arity: Some(CastFunctionArity::Value),
        fail_description: true,
        ..Scope::default()
    };
    let result = Canonicalizer::new(&PostgreSqlDialect {}).normalize_with_context(
        &expression,
        &mut scope,
        Site::Filter,
    );
    assert_eq!(
        result.unwrap_err(),
        CanonicalizeError::Unsupported("cast description unavailable".into())
    );
}

#[test]
fn shadowed_uuid_keeps_literal_input_as_written() {
    let expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql("identifier = 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11'")
        .unwrap()
        .parse_expr()
        .unwrap();
    let mut scope = Scope {
        shadow_uuid: true,
        ..Scope::default()
    };
    let result = Canonicalizer::new(&PostgreSqlDialect {})
        .normalize_with_context(&expression, &mut scope, Site::Filter)
        .unwrap();
    assert_eq!(
        result.text(),
        "(identifier = 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11')"
    );
}

#[test]
fn existing_literal_elisions_use_the_evaluation_context() {
    for sql in [
        "CASE WHEN letter THEN 1 ELSE NULL END",
        "EXISTS (SELECT 1 FROM letters WHERE TRUE)",
    ] {
        let expression = Parser::new(&PostgreSqlDialect {})
            .try_with_sql(sql)
            .unwrap()
            .parse_expr()
            .unwrap();
        let mut scope = Scope {
            fail_literals: true,
            ..Scope::default()
        };
        let result = Canonicalizer::new(&PostgreSqlDialect {}).normalize_with_context(
            &expression,
            &mut scope,
            Site::Filter,
        );
        assert_eq!(
            result.unwrap_err(),
            CanonicalizeError::Unsupported("literal fact unavailable".into())
        );
    }
}

#[derive(Default)]
struct CastScope {
    column_type: Option<BuiltinType>,
    convert_array: bool,
    quantified: bool,
    missing_cast: bool,
    hide_catalog: bool,
    hide_base: bool,
}

impl Context for CastScope {
    type Reference = ();
    type Type = u32;
    type Operator = ();
    type Function = ();
    type Cast = ();
    type OperatorFamily = Infallible;
    type Error = CanonicalizeError;

    fn has_catalog(&self) -> bool {
        true
    }

    fn reference(&mut self, expression: &Expr) -> Result<Option<Resolved<(), u32>>, Self::Error> {
        Ok(matches!(expression, Expr::Identifier(_)).then(|| Resolved {
            reference: (),
            evaluation: sqlparser_expr_eval::Evaluation::unknown(Type::Builtin(
                self.column_type.unwrap_or(BuiltinType::Uuid),
            ))
            .with_raises(sqlparser_expr_eval::Raises::Never),
        }))
    }

    fn callees(&mut self, _: &Function) -> Result<Vec<Callee<u32>>, Self::Error> {
        Ok(Vec::new())
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<u32>> {
        match data_type {
            DataType::Custom(name, _) if name.to_string() == "d" => Some(Type::Catalog(1)),
            DataType::Custom(name, _) if name.to_string() == "dt" => Some(Type::Catalog(2)),
            DataType::Custom(name, _) if name.to_string() == "role_domain" => {
                Some(Type::Catalog(4))
            }
            DataType::Custom(name, _) if name.to_string() == "role" => Some(Type::Catalog(5)),
            data_type if data_type.to_string() == "dt[]" => Some(Type::Catalog(3)),
            _ => sqlparser_expr_eval::builtin_type(data_type).map(Type::Builtin),
        }
    }

    fn domain_base(&self, handle: &u32) -> Option<Type<u32>> {
        match handle {
            1 => Some(Type::Builtin(BuiltinType::TextArray)),
            2 => Some(Type::Builtin(BuiltinType::Text)),
            4 => Some(Type::Catalog(5)),
            _ => None,
        }
    }

    fn array_element(&self, handle: &u32) -> Option<Type<u32>> {
        (*handle == 3).then_some(Type::Catalog(2))
    }

    fn array_type(&self, element: &Type<u32>) -> Option<Type<u32>> {
        (*element == Type::Catalog(2)).then_some(Type::Catalog(3))
    }

    fn explicit_coercion(
        &mut self,
        source: &Type<u32>,
        target: &Type<u32>,
    ) -> Result<CastResolution<(), u32>, Self::Error> {
        if self.missing_cast {
            return Ok(CastResolution::Missing);
        }
        let steps = match (source, target) {
            (source, target) if source == target => Vec::new(),
            (Type::Builtin(BuiltinType::Unknown), Type::Catalog(domain))
                if self.domain_base(domain).is_some() =>
            {
                vec![
                    CoercionStep::LiteralInput {
                        type_name: self.domain_base(domain).unwrap(),
                    },
                    CoercionStep::DomainCheck { domain: *domain },
                ]
            }
            (_, Type::Catalog(domain)) => vec![CoercionStep::DomainCheck { domain: *domain }],
            (Type::Builtin(BuiltinType::Unknown), _) => vec![CoercionStep::LiteralInput {
                type_name: target.clone(),
            }],
            _ => vec![CoercionStep::AutomaticInOut {
                target: target.clone(),
            }],
        };
        Ok(CastResolution::Coercion(Coercion {
            target: target.clone(),
            steps,
        }))
    }

    fn cast(
        &mut self,
        _: &(),
        _: Option<i32>,
    ) -> Result<Option<sqlparser_expr_eval::CastDescription<()>>, Self::Error> {
        Ok(Some(sqlparser_expr_eval::CastDescription::Builtin {
            source: BuiltinType::Varchar(None),
            target: BuiltinType::Text,
        }))
    }

    fn explicit_cast(
        &mut self,
        expression: &Expr,
        source: &Type<u32>,
    ) -> Result<CastResolution<(), u32>, Self::Error> {
        let Expr::Cast { data_type, .. } = expression else {
            return Ok(CastResolution::Unresolved);
        };
        let Some(target) = self.data_type(data_type) else {
            return Ok(CastResolution::Unresolved);
        };
        self.explicit_coercion(source, &target)
    }

    fn common_type(
        &mut self,
        _: sqlparser_expr_eval::CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<sqlparser_expr_eval::CommonType<(), u32>>, Self::Error> {
        let input_type = |expression: &Expr| match expression {
            Expr::Cast { data_type, .. } => self.data_type(data_type),
            _ => None,
        };
        let Some(target) = inputs.first().and_then(|input| input_type(input)) else {
            return Ok(None);
        };
        if inputs
            .iter()
            .any(|input| input_type(input).as_ref() != Some(&target))
        {
            return Ok(None);
        }
        Ok(Some(sqlparser_expr_eval::CommonType {
            target: target.clone(),
            inputs: inputs
                .iter()
                .map(|_| Coercion {
                    target: target.clone(),
                    steps: Vec::new(),
                })
                .collect(),
        }))
    }

    fn operator_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<OperatorCoercions<(), (), u32>>, Self::Error> {
        Ok(self.convert_array.then(|| OperatorCoercions {
            operator: (),
            left: None,
            right: Some(Coercion {
                target: Type::Builtin(BuiltinType::TextArray),
                steps: vec![CoercionStep::Array {
                    element: Coercion {
                        target: Type::Builtin(BuiltinType::Text),
                        steps: vec![CoercionStep::AutomaticInOut {
                            target: Type::Builtin(BuiltinType::Text),
                        }],
                    },
                }],
            }),
        }))
    }

    fn quantified_coercions(
        &mut self,
        _: &Expr,
    ) -> Result<Option<sqlparser_expr_eval::QuantifiedCoercions<(), (), u32>>, Self::Error> {
        Ok(self
            .quantified
            .then_some(sqlparser_expr_eval::QuantifiedCoercions::Scalar {
                comparison: OperatorCoercions {
                    operator: (),
                    left: None,
                    right: None,
                },
                elements: sqlparser_expr_eval::QuantifiedElements::Whole,
                array: self.convert_array.then(|| Coercion {
                    target: Type::Builtin(BuiltinType::TextArray),
                    steps: vec![CoercionStep::Array {
                        element: Coercion {
                            target: Type::Builtin(BuiltinType::Text),
                            steps: vec![CoercionStep::Relabel(())],
                        },
                    }],
                }),
            }))
    }

    fn call_resolution(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<sqlparser_expr_eval::CallResolution<(), (), u32>>, Self::Error> {
        let Expr::Function(function) = expression else {
            return Ok(None);
        };
        if function.name.to_string() != "current_setting" {
            return Ok(None);
        }
        let sqlparser::ast::FunctionArguments::List(arguments) = &function.args else {
            return Ok(None);
        };
        let conversion = matches!(
            arguments.args.first(),
            Some(sqlparser::ast::FunctionArg::Unnamed(
                sqlparser::ast::FunctionArgExpr::Expr(Expr::Value(_))
            ))
        )
        .then(|| Coercion {
            target: Type::Builtin(BuiltinType::Text),
            steps: vec![CoercionStep::LiteralInput {
                type_name: Type::Builtin(BuiltinType::Text),
            }],
        });
        Ok(Some(sqlparser_expr_eval::CallResolution::Function(
            sqlparser_expr_eval::CallCoercions {
                function: (),
                parameters: None,
                arguments: vec![conversion, None],
            },
        )))
    }

    fn function(&mut self, _: &()) -> Result<Option<Callee<u32>>, Self::Error> {
        Ok(Some(Callee::new(
            None,
            sqlparser_expr_eval::NullInput::Strict,
            sqlparser_expr_eval::NullResult::AnyInput,
            sqlparser_expr_eval::Volatility::Stable,
            sqlparser_expr_eval::CalleeKind::Normal,
            Type::Builtin(BuiltinType::Text),
            false,
            false,
            false,
            0,
        )))
    }
}

impl SemanticContext for CastScope {
    fn operator_spelling(
        &self,
        _: &(),
    ) -> Result<Option<Cow<'_, sqlparser::ast::BinaryOperator>>, CanonicalizeError> {
        Ok(None)
    }

    fn column_reference(&self, _: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError> {
        Ok(None)
    }

    fn type_spelling(
        &self,
        identity: &Type<u32>,
    ) -> Result<Option<Cow<'_, DataType>>, CanonicalizeError> {
        if self.hide_base && *identity == Type::Catalog(5) {
            return Ok(None);
        }
        if self.hide_catalog && matches!(identity, Type::Catalog(_)) {
            return Ok(None);
        }
        let spelling = match identity {
            Type::Builtin(builtin) => builtin.to_string(),
            Type::Catalog(handle) => match handle {
                2 => "dt",
                3 => "dt[]",
                4 => "role_domain",
                5 => "role",
                _ => "d",
            }
            .to_owned(),
        };
        Parser::new(&PostgreSqlDialect {})
            .try_with_sql(&spelling)
            .and_then(|mut parser| parser.parse_data_type())
            .map(|data_type| Some(Cow::Owned(data_type)))
            .map_err(|error| CanonicalizeError::Parse(error.to_string()))
    }

    fn stores_constant(&self, _: &Expr) -> Result<bool, CanonicalizeError> {
        Ok(false)
    }
}

fn cast_text(source: &str, scope: &mut CastScope) -> Result<String, CanonicalizeError> {
    let expression = Parser::new(&PostgreSqlDialect {})
        .try_with_sql(source)
        .and_then(|mut parser| parser.parse_expr())
        .map_err(|error| CanonicalizeError::Parse(error.to_string()))?;
    Canonicalizer::new(&PostgreSqlDialect {})
        .normalize_with_context(&expression, scope, Site::Value)
        .map(|canonical| canonical.text().to_owned())
}

#[test]
fn domain_literals_keep_the_base_constant() {
    for (written, stored) in [
        ("'abc'::dt", "('abc'::text)::dt"),
        ("CAST('abc' AS dt)", "('abc'::text)::dt"),
        ("dt 'abc'", "('abc'::text)::dt"),
        ("'{a, b}'::d", "('{a,b}'::text[])::d"),
        ("'write'::role_domain", "('write'::role)::role_domain"),
        ("role_domain 'write'", "('write'::role)::role_domain"),
    ] {
        assert_eq!(
            cast_text(written, &mut CastScope::default()).unwrap(),
            cast_text(stored, &mut CastScope::default()).unwrap(),
            "{written}",
        );
        assert!(
            cast_text(
                written,
                &mut CastScope {
                    hide_catalog: true,
                    ..CastScope::default()
                },
            )
            .is_err()
        );
    }
    assert!(
        cast_text(
            "'write'::role_domain",
            &mut CastScope {
                hide_base: true,
                ..CastScope::default()
            },
        )
        .is_err()
    );
}

#[test]
fn a_domain_literal_without_a_cast_stays_as_written() {
    assert_eq!(
        cast_text(
            "'abc'::dt",
            &mut CastScope {
                missing_cast: true,
                ..CastScope::default()
            },
        )
        .unwrap(),
        "CAST('abc' AS dt)",
    );
}

#[test]
fn each_cast_of_a_chain_is_asked_on_its_own() {
    for (source, column_type, expected) in [
        ("j::text::uuid", BuiltinType::Text, "CAST(j AS UUID)"),
        ("j::uuid::uuid", BuiltinType::Text, "CAST(j AS UUID)"),
        (
            "j::text::uuid",
            BuiltinType::Integer,
            "CAST(CAST(j AS TEXT) AS UUID)",
        ),
    ] {
        assert_eq!(
            cast_text(
                source,
                &mut CastScope {
                    column_type: Some(column_type),
                    ..CastScope::default()
                }
            )
            .unwrap(),
            expected
        );
    }
}

#[test]
fn a_dropped_cast_keeps_its_operand_enclosed() {
    assert_eq!(
        cast_text("(j IS NULL)::boolean = true", &mut CastScope::default()).unwrap(),
        "((j IS NULL) = true)"
    );
}

#[test]
fn a_conversion_of_a_pushed_cast_array_encloses_the_constructor() {
    assert_eq!(
        cast_text(
            "t = ARRAY['a']::varchar[]",
            &mut CastScope {
                convert_array: true,
                ..CastScope::default()
            }
        )
        .unwrap(),
        "(t = CAST('{a}' AS TEXT[]))"
    );
}

#[test]
fn a_constructor_cast_outside_a_proved_quantified_comparison_is_pushed() {
    for quantified in [false, true] {
        assert_eq!(
            cast_text(
                "s = ANY (ARRAY['a']::text[])",
                &mut CastScope {
                    quantified,
                    ..CastScope::default()
                }
            )
            .unwrap(),
            "s = ANY(CAST('{a}' AS TEXT[]))"
        );
        assert_eq!(
            cast_text(
                "s = ANY (ARRAY['a', 'b']::text[])",
                &mut CastScope {
                    quantified,
                    ..CastScope::default()
                }
            )
            .unwrap(),
            "s = ANY(CAST('{a,b}' AS TEXT[]))"
        );
    }
}

#[test]
fn pushed_domain_conversion_survives_the_constructor_identity_cast() {
    for source in ["ARRAY[s]::dt[]", "ARRAY[s::dt]"] {
        assert_eq!(
            cast_text(
                source,
                &mut CastScope {
                    column_type: Some(BuiltinType::Text),
                    ..CastScope::default()
                },
            )
            .unwrap(),
            "ARRAY[CAST(s AS dt)]",
        );
    }
}

#[test]
fn unspellable_pushed_domain_conversion_is_refused() {
    assert!(
        cast_text(
            "ARRAY[s]::dt[]",
            &mut CastScope {
                column_type: Some(BuiltinType::Text),
                hide_catalog: true,
                ..CastScope::default()
            },
        )
        .is_err()
    );
}

#[test]
fn pushed_constructor_casts_keep_domains_and_recurse() {
    for (source, expected) in [
        ("(ARRAY['a'])::d", "CAST(CAST('{a}' AS TEXT[]) AS d)"),
        (
            "ARRAY[ARRAY['a'], (ARRAY['b'])]::text[]",
            "CAST('{{a},{b}}' AS TEXT[])",
        ),
        ("ARRAY[]::text[]", "CAST('{}' AS TEXT[])"),
        ("ARRAY[NULL]::text[]", "CAST('{NULL}' AS TEXT[])"),
    ] {
        assert_eq!(
            cast_text(source, &mut CastScope::default()).unwrap(),
            expected
        );
    }
}

#[test]
fn a_cast_over_a_constructor_matches_the_deparse_that_pushes_it() {
    for (source, stored, expected) in [
        (
            "owners @> ARRAY[current_setting('app.user_id', true)]::uuid[]",
            "(owners @> ARRAY[(current_setting('app.user_id'::text, true))::uuid])",
            "(owners @> ARRAY[CAST(current_setting(CAST('app.user_id' AS TEXT), true) AS UUID)])",
        ),
        (
            "owners @> CAST((ARRAY['a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11', id::text]) AS uuid[])",
            "(owners @> ARRAY['a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid, ((id)::text)::uuid])",
            "(owners @> ARRAY[CAST('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11' AS UUID), CAST(CAST(id AS TEXT) AS UUID)])",
        ),
    ] {
        assert_eq!(
            cast_text(source, &mut CastScope::default()).unwrap(),
            expected
        );
        assert_eq!(
            cast_text(stored, &mut CastScope::default()).unwrap(),
            expected
        );
    }
}

#[test]
fn constructor_casts_follow_available_element_plans() {
    for (column_type, missing_cast, expected) in [
        (BuiltinType::Text, false, "(o @> ARRAY[CAST(x AS UUID)])"),
        (BuiltinType::Text, true, "(o @> CAST(ARRAY[x] AS UUID[]))"),
        (BuiltinType::Uuid, false, "(o @> ARRAY[x])"),
    ] {
        assert_eq!(
            cast_text(
                "o @> ARRAY[x]::uuid[]",
                &mut CastScope {
                    column_type: Some(column_type),
                    missing_cast,
                    ..CastScope::default()
                }
            )
            .unwrap(),
            expected
        );
    }
}

#[test]
fn constant_constructor_casts_share_the_stored_array_spelling() {
    for (declared, stored, expected) in [
        (
            "tags @> ARRAY['a', 'b']::text[]",
            "(tags @> ARRAY['a'::text, 'b'::text])",
            "(tags @> CAST('{a,b}' AS TEXT[]))",
        ),
        (
            "s = ANY (ARRAY['a', 1]::text[])",
            "s = ANY (ARRAY['a'::text, '1'::text])",
            "s = ANY(CAST('{a,1}' AS TEXT[]))",
        ),
        (
            "c = ANY(CAST(ARRAY[CAST('ab ' AS CHARACTER VARYING), CAST('x' AS CHARACTER VARYING)] AS bpchar[]))",
            "c = ANY(ARRAY[CAST('ab ' AS bpchar), CAST('x' AS bpchar)])",
            "c = ANY(CAST('{\"ab \",x}' AS bpchar[]))",
        ),
        (
            "CAST(v AS TEXT) = ANY(CAST(ARRAY[CAST('a' AS CHARACTER VARYING), CAST('b' AS CHARACTER VARYING)] AS TEXT[]))",
            "CAST(v AS TEXT) = ANY(ARRAY[CAST('a' AS TEXT), CAST('b' AS TEXT)])",
            "CAST(v AS TEXT) = ANY(CAST('{a,b}' AS TEXT[]))",
        ),
    ] {
        for quantified in [false, true] {
            for site in [Site::Value, Site::Check] {
                for source in [declared, stored] {
                    let expression = Parser::new(&PostgreSqlDialect {})
                        .try_with_sql(source)
                        .unwrap()
                        .parse_expr()
                        .unwrap();
                    let canonical = Canonicalizer::new(&PostgreSqlDialect {})
                        .normalize_with_context(
                            &expression,
                            &mut CastScope {
                                quantified,
                                ..CastScope::default()
                            },
                            site,
                        )
                        .unwrap();
                    assert_eq!(canonical.text(), expected, "{source}");
                }
            }
        }
    }
}

#[test]
fn pushed_domain_element_casts_match_the_stored_constructor() {
    for source in ["ARRAY[s]::dt[]", "ARRAY[s::dt]"] {
        assert_eq!(
            cast_text(
                source,
                &mut CastScope {
                    column_type: Some(BuiltinType::Text),
                    ..CastScope::default()
                }
            )
            .unwrap(),
            "ARRAY[CAST(s AS dt)]",
        );
    }
}

#[test]
fn constant_arrays_retain_explicit_element_collations() {
    for source in [
        "tags @> ARRAY['a'::text COLLATE \"C\", 'b']::text[]",
        "tags @> ARRAY['a'::text COLLATE \"C\", 'b'::text]",
    ] {
        assert_eq!(
            cast_text(source, &mut CastScope::default()).unwrap(),
            "(tags @> ARRAY[CAST('a' AS TEXT) COLLATE \"C\", CAST('b' AS TEXT)])",
        );
    }
}

#[test]
fn whole_array_conversion_composes_with_a_pushed_constructor_cast() {
    assert_eq!(
        cast_text(
            "s = ANY (ARRAY['a' COLLATE \"C\"]::varchar(2)[])",
            &mut CastScope {
                quantified: true,
                convert_array: true,
                ..CastScope::default()
            },
        )
        .unwrap(),
        "s = ANY(ARRAY[CAST('a' AS TEXT) COLLATE \"C\"])",
    );
}
