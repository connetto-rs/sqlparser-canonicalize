use alloc::{borrow::Cow, string::String};
use core::{
    fmt,
    hash::{Hash, Hasher},
};

use seahash::SeaHasher;
use sqlparser::ast::{DataType, Expr, Ident};
use sqlparser_expr_eval::Context;

use crate::CanonicalizeError;

/// The treatment of `NULL` at an expression's use site.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Site {
    /// Only `TRUE` admits a row.
    Filter,
    /// Only `FALSE` rejects a row.
    Check,
    /// All values remain distinguishable.
    Value,
}

impl Site {
    pub(crate) const fn negated(self) -> Self {
        match self {
            Self::Filter => Self::Check,
            Self::Check => Self::Filter,
            Self::Value => Self::Value,
        }
    }
}

/// Canonical SQL paired with the site that determines its meaning.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CanonicalExpression {
    pub(crate) text: String,
    pub(crate) site: Site,
}

impl CanonicalExpression {
    /// Returns the canonical SQL text.
    #[must_use]
    pub fn text(&self) -> &str {
        &self.text
    }

    /// Returns the expression's use site.
    #[must_use]
    pub const fn site(&self) -> Site {
        self.site
    }

    /// Returns the stable key of the canonical text and its site.
    #[must_use]
    pub fn hash(&self) -> u128 {
        let mut first = SeaHasher::new();
        let mut second = SeaHasher::with_seeds(1, 2, 3, 4);
        let site = match self.site {
            Site::Filter => 0_u8,
            Site::Check => 1,
            Site::Value => 2,
        };
        for hasher in [&mut first, &mut second] {
            hasher.write(b"sqlparser-canonicalize/semantic");
            hasher.write_u8(site);
            self.text.hash(hasher);
        }
        (u128::from(first.finish()) << 64) | u128::from(second.finish())
    }
}

impl fmt::Display for CanonicalExpression {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str(&self.text)
    }
}

/// Supplies occurrence-bound spellings for the same context that resolves SQL meaning.
pub trait SemanticContext: Context<Error = CanonicalizeError> {
    /// Returns the reference's spelling in the output scope.
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn column_reference(&self, occurrence: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError>;

    /// Returns a search-path-safe spelling, with `None` forbidding operator respelling.
    ///
    /// # Errors
    /// Returns an error when the output scope cannot be resolved.
    fn operator_spelling(
        &self,
        identity: &Self::Operator,
    ) -> Result<Option<Cow<'_, sqlparser::ast::BinaryOperator>>, CanonicalizeError>;

    /// Returns a search-path-safe spelling, with `None` forbidding type respelling.
    ///
    /// # Errors
    /// Returns an error when the output scope cannot be resolved.
    fn type_spelling(
        &self,
        identity: &sqlparser_expr_eval::Type<Self::Type>,
    ) -> Result<Option<Cow<'_, DataType>>, CanonicalizeError>;

    /// Proves PostgreSQL stores a constant for this written literal-cast occurrence.
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn stores_constant(&self, occurrence: &Expr) -> Result<bool, CanonicalizeError>;
}

pub(crate) enum SchemaFree {}

impl Context for SchemaFree {
    type Reference = core::convert::Infallible;
    type Type = core::convert::Infallible;
    type Operator = core::convert::Infallible;
    type Function = core::convert::Infallible;
    type Cast = core::convert::Infallible;
    type OperatorFamily = core::convert::Infallible;
    type Error = CanonicalizeError;

    fn reference(
        &mut self,
        _: &Expr,
    ) -> Result<Option<sqlparser_expr_eval::Resolved<Self::Reference, Self::Type>>, Self::Error>
    {
        match *self {}
    }

    fn callees(
        &mut self,
        _: &sqlparser::ast::Function,
    ) -> Result<alloc::vec::Vec<sqlparser_expr_eval::Callee<Self::Type>>, Self::Error> {
        match *self {}
    }
}

impl SemanticContext for SchemaFree {
    fn operator_spelling(
        &self,
        _: &Self::Operator,
    ) -> Result<Option<Cow<'_, sqlparser::ast::BinaryOperator>>, CanonicalizeError> {
        match *self {}
    }

    fn column_reference(&self, _: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError> {
        match *self {}
    }

    fn type_spelling(
        &self,
        _: &sqlparser_expr_eval::Type<Self::Type>,
    ) -> Result<Option<Cow<'_, DataType>>, CanonicalizeError> {
        match *self {}
    }

    fn stores_constant(&self, _: &Expr) -> Result<bool, CanonicalizeError> {
        match *self {}
    }
}
