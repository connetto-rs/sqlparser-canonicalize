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
    ArrayCoercions, CastDescription, CastFunctionArity, Coercion, CoercionStep,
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

    fn literal_cast(&self, _: &Expr) -> Result<Option<&Expr>, CanonicalizeError> {
        Ok(None)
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
