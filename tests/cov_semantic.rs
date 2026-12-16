use sqlparser::dialect::{PostgreSqlDialect, SQLiteDialect};
use sqlparser_canonicalize::Canonicalizer;

#[test]
fn case_omits_a_null_else_branch() {
    assert_eq!(
        Canonicalizer::new(&PostgreSqlDialect {})
            .normalize_sql(
                "SELECT * FROM records WHERE CASE WHEN enabled THEN 1 ELSE (NULL) END = 1"
            )
            .as_deref(),
        Ok("(1 = CASE WHEN enabled THEN 1 END)")
    );
}

#[test]
fn subquery_omits_a_true_filter() {
    assert_eq!(
        Canonicalizer::new(&PostgreSqlDialect {}).normalize_sql(
            "SELECT * FROM records WHERE identifier IN (SELECT identifier FROM permitted WHERE (TRUE))"
        ).as_deref(),
        Ok("identifier IN (SELECT identifier FROM permitted)")
    );
}

struct LiteralContext;

impl sqlparser_expr_eval::Context for LiteralContext {
    type Reference = core::convert::Infallible;
    type Type = core::convert::Infallible;
    type Operator = core::convert::Infallible;
    type Function = core::convert::Infallible;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = sqlparser_canonicalize::CanonicalizeError;

    fn reference(
        &mut self,
        _: &sqlparser::ast::Expr,
    ) -> Result<Option<sqlparser_expr_eval::Resolved<Self::Reference, Self::Type>>, Self::Error>
    {
        Ok(None)
    }

    fn callees(
        &mut self,
        _: &sqlparser::ast::Function,
    ) -> Result<Vec<sqlparser_expr_eval::Callee<Self::Type>>, Self::Error> {
        Ok(Vec::new())
    }
}

impl sqlparser_canonicalize::SemanticContext for LiteralContext {
    fn column_reference(
        &self,
        _: &sqlparser::ast::Expr,
    ) -> Result<Option<&[sqlparser::ast::Ident]>, Self::Error> {
        Ok(None)
    }

    fn operator_spelling(
        &self,
        identity: &Self::Operator,
    ) -> Result<Option<std::borrow::Cow<'_, sqlparser::ast::BinaryOperator>>, Self::Error> {
        match *identity {}
    }

    fn type_spelling(
        &self,
        _: &sqlparser_expr_eval::Type<Self::Type>,
    ) -> Result<Option<std::borrow::Cow<'_, sqlparser::ast::DataType>>, Self::Error> {
        Ok(None)
    }

    fn stores_constant(&self, _: &sqlparser::ast::Expr) -> Result<bool, Self::Error> {
        Ok(false)
    }
}

#[test]
fn semantic_case_omits_a_proven_null_else_branch() {
    let dialect = PostgreSqlDialect {};
    let expression = sqlparser::parser::Parser::new(&dialect)
        .try_with_sql("CASE WHEN enabled THEN 1 ELSE NULL END")
        .unwrap()
        .parse_expr()
        .unwrap();
    assert_eq!(
        Canonicalizer::new(&dialect)
            .normalize_with_context(
                &expression,
                &mut LiteralContext,
                sqlparser_canonicalize::Site::Value,
            )
            .unwrap()
            .to_string(),
        "CASE WHEN enabled THEN 1 END"
    );
}

#[test]
fn semantic_subquery_omits_a_proven_true_filter() {
    let dialect = PostgreSqlDialect {};
    let expression = sqlparser::parser::Parser::new(&dialect)
        .try_with_sql("identifier IN (SELECT identifier FROM permitted WHERE TRUE)")
        .unwrap()
        .parse_expr()
        .unwrap();
    assert_eq!(
        Canonicalizer::new(&dialect)
            .normalize_with_context(
                &expression,
                &mut LiteralContext,
                sqlparser_canonicalize::Site::Filter,
            )
            .unwrap()
            .to_string(),
        "identifier IN (SELECT identifier FROM permitted)"
    );
}

#[test]
fn sqlite_proves_facts_under_its_own_evaluation() {
    // Only SQLite's evaluation knows that `GLOB` over two non-null operands is never null.
    let dialect = SQLiteDialect {};
    let expression = sqlparser::parser::Parser::new(&dialect)
        .try_with_sql("('abc' GLOB 'a*') IS NULL")
        .unwrap()
        .parse_expr()
        .unwrap();
    assert_eq!(
        Canonicalizer::new(&dialect)
            .normalize_with_context(
                &expression,
                &mut LiteralContext,
                sqlparser_canonicalize::Site::Filter,
            )
            .unwrap()
            .to_string(),
        "false"
    );
}
