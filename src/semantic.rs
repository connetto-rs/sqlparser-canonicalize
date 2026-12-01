use sqlparser::ast::{DataType, Expr, Ident};

use crate::CanonicalizeError;

/// A proved conversion of one operand, as the server spells the converted operand.
///
/// The conversion applies under the operand's `COLLATE` clauses, as PostgreSQL applies it.
#[derive(Clone, Copy, Debug)]
pub enum Conversion<'a> {
    /// Spelled `CAST(operand AS target)`, with the target's proved qualification and typmod.
    ///
    /// A collated operand keeps its collation, so `'a' COLLATE "C"` cast to `TEXT` is spelled
    /// `CAST('a' AS TEXT) COLLATE "C"`.
    Cast(&'a DataType),
    /// A literal operand the server converts when it reads the expression, spelled as the
    /// constant it becomes, such as `1` for `'1'` compared with an `INTEGER`, or
    /// `('-1'::integer)::numeric` for `-1` compared with a `NUMERIC`.
    ///
    /// The constant must be a literal or a chain of casts over one, and only a literal operand
    /// takes it. A literal under `COLLATE` takes it only when the constant's type is not
    /// collatable, because the constant replaces the collated literal and PostgreSQL drops such a
    /// collation. The constant is spelled without consulting the semantic context.
    Constant(&'a Expr),
}

/// Proved conversions of a binary operator's operands.
#[derive(Clone, Copy, Debug)]
pub struct OperatorCoercions<'a> {
    /// The left operand's conversion.
    pub left: Option<Conversion<'a>>,
    /// The right operand's conversion.
    pub right: Option<Conversion<'a>>,
}

/// Proved conversions of the array comparison an `IN` list resolves to.
#[derive(Clone, Copy, Debug)]
pub struct ArrayCoercions<'a> {
    /// The tested operand's conversion.
    pub left: Option<Conversion<'a>>,
    /// The cast target of the array built from the elements, such as `TEXT[]`.
    pub array: Option<&'a DataType>,
}

/// How the server compares one element of an `IN` list with the tested operand.
#[derive(Clone, Copy, Debug)]
pub enum MembershipElement<'a> {
    /// An element of the array the tested operand is compared with, with its conversion.
    Array(Option<Conversion<'a>>),
    /// An element compared on its own, as the comparison's right operand.
    Comparison(OperatorCoercions<'a>),
}

/// Proved resolution of an `IN` list into comparisons, as PostgreSQL resolves it.
///
/// `x IN (...)` becomes `x = ANY(ARRAY[...])` over the `Array` elements, followed by one
/// `x = element` per `Comparison` element in list order, joined left to right by `OR`.
/// `NOT IN` takes `!=`, `ALL` and `AND` instead.
#[derive(Clone, Copy, Debug)]
pub struct MembershipCoercions<'a> {
    /// The array comparison, present exactly when some element is an `Array` element.
    pub array: Option<ArrayCoercions<'a>>,
    /// One resolution per list element, in list order.
    pub elements: &'a [MembershipElement<'a>],
}

/// Proved conversions of a `LIKE`, `ILIKE` or `SIMILAR TO` match, applied where PostgreSQL
/// applies them.
///
/// The match takes the operator PostgreSQL stores, `~~`, `!~~`, `~~*` or `!~~*` for the `LIKE`
/// family and `~` or `!~` for `SIMILAR TO`. An `ESCAPE` clause makes the right operand
/// `like_escape(pattern, escape)`, and `SIMILAR TO` always makes it
/// `similar_to_escape(pattern[, escape])`, so there `pattern` and `escape` convert that
/// function's arguments.
#[derive(Clone, Copy, Debug)]
pub struct PatternCoercions<'a> {
    /// The matched operand's conversion.
    pub subject: Option<Conversion<'a>>,
    /// The pattern's conversion.
    pub pattern: Option<Conversion<'a>>,
    /// The escape character's conversion, present only when the match has an `ESCAPE` clause.
    pub escape: Option<Conversion<'a>>,
}

/// Proved conversions of a `BETWEEN` range, which PostgreSQL resolves into a comparison with
/// each bound.
///
/// `x BETWEEN low AND high` becomes `x >= low AND x <= high`, and `NOT BETWEEN` becomes
/// `x < low OR x > high`. The tested operand appears in both comparisons, so each one carries
/// its own conversion of it.
#[derive(Clone, Copy, Debug)]
pub struct RangeCoercions<'a> {
    /// The conversions of the comparison with the low bound.
    pub low: OperatorCoercions<'a>,
    /// The conversions of the comparison with the high bound.
    pub high: OperatorCoercions<'a>,
}

/// How the right operand of a quantified comparison converts before the comparison.
#[derive(Clone, Copy, Debug)]
pub enum QuantifiedElements<'a> {
    /// The right operand converts only as a whole, as one that is not an `ARRAY[...]`
    /// constructor does.
    Whole,
    /// The right operand is an `ARRAY[...]` constructor, with each element's conversion into
    /// the constructor's element type in element order.
    Constructor(&'a [Option<Conversion<'a>>]),
    /// The right operand is a cast over an `ARRAY[...]` constructor, which PostgreSQL pushes
    /// into the constructor. The cast is dropped and each element takes its conversion into the
    /// cast's element type, in element order.
    ///
    /// `ARRAY['a', 'b']::TEXT[]` is spelled `ARRAY[CAST('a' AS TEXT), CAST('b' AS TEXT)]`.
    PushedCast(&'a [Option<Conversion<'a>>]),
}

/// How the tested operand of a quantified comparison or a subquery membership converts before
/// the comparison.
#[derive(Clone, Copy, Debug)]
pub enum QuantifiedOperand<'a> {
    /// The tested operand converts as one value.
    Value(Option<Conversion<'a>>),
    /// The tested operand is a row constructor, `(a, b)` or `ROW(a, b)`, compared with a
    /// subquery, with each field's conversion in written order.
    ///
    /// PostgreSQL compares each field with the subquery's output column at its position, so each
    /// field converts on its own. The row is spelled `(a, b)` without `ROW`, and a one-field
    /// `ROW(a)` as its field alone, as PostgreSQL stores them.
    Row(&'a [Option<Conversion<'a>>]),
}

/// Proved conversions of a quantified comparison, `left op ANY (right)`, `left op SOME (right)`
/// or `left op ALL (right)`, or of a subquery membership, `left IN (subquery)` or
/// `left NOT IN (subquery)`, applied where PostgreSQL applies them.
///
/// The comparison keeps its operator and quantifier, with `SOME` spelled `ANY`. A subquery
/// membership resolves `left = ANY (subquery)`, which PostgreSQL stores as `left IN (subquery)`
/// and, for `NOT IN`, as `NOT (left IN (subquery))`, so its proof converts only `left`.
#[derive(Clone, Copy, Debug)]
pub struct QuantifiedCoercions<'a> {
    /// How the left operand converts.
    pub left: QuantifiedOperand<'a>,
    /// The conversions of the right operand's elements.
    pub elements: QuantifiedElements<'a>,
    /// The conversion of the array the right operand yields once its elements convert, such
    /// as the cast to `bpchar[]` PostgreSQL applies for a `bpchar` left operand.
    pub array: Option<Conversion<'a>>,
}

/// Proved conversions of a plain function call's arguments, applied where PostgreSQL applies them.
///
/// The call keeps its name, its written arguments in their written order and its named
/// notation, because PostgreSQL stores them so and fills default arguments only when it plans
/// the call. A named argument is spelled `name => value`, the spelling PostgreSQL writes back.
#[derive(Clone, Copy, Debug)]
pub struct CallCoercions<'a> {
    /// One conversion per written argument, in written order.
    pub arguments: &'a [Option<Conversion<'a>>],
}

/// Authorizes semantic rendering operations on exact occurrences in one immutable expression.
///
/// Implementations own the semantic proof, including resolved operation and conversion identities,
/// effective collation, and the output scope in which emitted references will execute.
/// Occurrences are identified by their original location, never by structural or textual equality.
pub trait SemanticContext {
    /// Returns the original expression whose occurrences this context accepts.
    fn expression(&self) -> &Expr;

    /// Returns a column spelling proved to resolve to the same range-table occurrence in the output scope.
    ///
    /// `None` grants no rewrite, and returned identifiers must form a nonempty reference.
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn column_reference(&self, occurrence: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError>;

    /// Returns conversions proved to preserve a resolved binary operator, asked for every binary
    /// operation other than `AND` and `OR`.
    ///
    /// Each conversion must preserve the selected conversion's typmod, implicit-versus-explicit
    /// behavior, and effective collation as spelled, including lookup of a supplied type spelling.
    /// `None` grants no authorization, while two absent conversions prove none is needed.
    /// Neither result authorizes reordering or removal of explicit casts.
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn operator_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<OperatorCoercions<'_>>, CanonicalizeError>;

    /// Returns the proved resolution of an `IN` list occurrence into comparisons.
    ///
    /// Every comparison and conversion is bound by the same proof obligations as
    /// [`operator_coercions`](Self::operator_coercions). `None` keeps the `IN` list as written.
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn membership_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<MembershipCoercions<'_>>, CanonicalizeError>;

    /// Returns the proved conversions of a `LIKE`, `ILIKE` or `SIMILAR TO` occurrence, which is
    /// then spelled as the operator PostgreSQL stores.
    ///
    /// Every conversion is bound by the same proof obligations as
    /// [`operator_coercions`](Self::operator_coercions). `None` keeps the match as written.
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn pattern_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<PatternCoercions<'_>>, CanonicalizeError>;

    /// Returns the proved conversions of a `BETWEEN` occurrence, which is then spelled as the
    /// two comparisons PostgreSQL stores.
    ///
    /// Both comparisons are bound by the same proof obligations as
    /// [`operator_coercions`](Self::operator_coercions). `None` keeps the range as written.
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn range_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<RangeCoercions<'_>>, CanonicalizeError>;

    /// Returns the proved conversions of an `ANY`, `SOME` or `ALL` comparison occurrence, and of
    /// an `IN` or `NOT IN` subquery occurrence, which PostgreSQL resolves to an `= ANY`
    /// comparison in both cases.
    ///
    /// Every conversion is bound by the same proof obligations as
    /// [`operator_coercions`](Self::operator_coercions). `None` keeps the comparison as
    /// written. A cast the right operand is written with is dropped only by
    /// [`QuantifiedElements::PushedCast`], [`constructor_cast`](Self::constructor_cast) or
    /// [`identity_cast`](Self::identity_cast). A subquery membership is then spelled as
    /// PostgreSQL stores it, and its proof must convert neither the subquery's rows nor an
    /// array, as [`QuantifiedElements::Whole`] with no `array`. A row constructor compared with a
    /// subquery converts only field by field, as [`QuantifiedOperand::Row`] with one conversion
    /// per field. A proof converting such a row as one value is refused, and so is a field proof
    /// for any other operand.
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn quantified_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<QuantifiedCoercions<'_>>, CanonicalizeError>;

    /// Returns the proved conversions of a call's arguments, asked for every plain function
    /// call with an argument list, except a `ROW(...)` constructor whose fields
    /// [`QuantifiedOperand::Row`] converts.
    ///
    /// Every conversion is bound by the same proof obligations as
    /// [`operator_coercions`](Self::operator_coercions), and the proof must hold one entry per
    /// written argument. `None` keeps the arguments as written. A call the server reads as a
    /// cast, or one collecting `VARIADIC` arguments into an array, has no proof here. A call with
    /// one unnamed literal argument is first asked of [`literal_cast`](Self::literal_cast).
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn call_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<CallCoercions<'_>>, CanonicalizeError>;

    /// Returns the constant the server stores for a written cast of a literal, asked for every
    /// typed string such as `UUID '...'`, every interval and every plain call with one unnamed
    /// argument, such as `int4('7')`, over a literal, signed or not, under any parentheses, and
    /// for every `CAST` or `::` without `FORMAT` over such a literal or such an occurrence.
    ///
    /// The constant must be a literal or a chain of casts over one, proved to be the value and
    /// type the server makes of the occurrence when it reads the expression. It replaces the
    /// occurrence alone and is spelled without consulting this context. A cast over another
    /// asked occurrence is asked as a whole first, and on `None` its operand is asked in turn, so
    /// `'7'::integer::bigint` can be spelled `CAST(7 AS BIGINT)` as PostgreSQL stores it. `None`
    /// leaves a cast to [`identity_cast`](Self::identity_cast), and for a call leaves its
    /// arguments to [`call_coercions`](Self::call_coercions).
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn literal_cast(&self, occurrence: &Expr) -> Result<Option<&Expr>, CanonicalizeError>;

    /// Returns the conversions the server pushes into the elements of an `ARRAY[...]` constructor
    /// under a written cast, asked for every `CAST` or `::` without `FORMAT` over such a
    /// constructor under any parentheses, except a cast that [`QuantifiedElements::PushedCast`]
    /// pushes into its constructor.
    ///
    /// PostgreSQL pushes such a cast into the constructor wherever it stands, so
    /// `owners @> ARRAY[x]::uuid[]` is stored as `owners @> ARRAY[x::uuid]`. `Some` holds one
    /// conversion per element, in element order, each into the cast's element type and type
    /// modifier, and spells the constructor with each element under its conversion and without
    /// the cast. The proof must show that the server keeps nothing of the cast over the
    /// constructor, which rules out a domain whose check the server keeps there. A conversion a
    /// parent proves for the cast's array as a whole, such as an operator converting `varchar[]`
    /// to `text[]`, stays the parent's and encloses the spelled constructor. Every conversion is
    /// bound by the same proof obligations as [`operator_coercions`](Self::operator_coercions).
    /// `None` leaves the cast to [`identity_cast`](Self::identity_cast).
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn constructor_cast(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<&[Option<Conversion<'_>>]>, CanonicalizeError>;

    /// Returns whether the server stores the operand of a written cast in place of the cast,
    /// asked for every `CAST` or `::` without `FORMAT` that [`literal_cast`](Self::literal_cast)
    /// and [`constructor_cast`](Self::constructor_cast) leave as written, except a cast that
    /// [`QuantifiedElements::PushedCast`] pushes into its `ARRAY[...]` constructor.
    ///
    /// `true` spells the cast's own operand in its place, still consulting this context for the
    /// operand, so each cast of a chain such as `team_id::text::uuid` is asked on its own. The
    /// proof must show that the operand already has the cast's type and type modifier, keeps its
    /// effective collation and passes no domain check, as when PostgreSQL drops `team_id::uuid`
    /// over a `uuid` column. A cast that changes only the type modifier, such as a `varchar(10)`
    /// column cast to `varchar`, is stored and so is no identity. `false` keeps the cast as
    /// written.
    ///
    /// # Errors
    /// Returns an error for a foreign occurrence or unavailable required proof.
    fn identity_cast(&self, occurrence: &Expr) -> Result<bool, CanonicalizeError>;
}
