use core::ptr;

use sqlparser::ast::{
    BinaryOperator, DataType, Expr, FunctionArg, FunctionArgExpr, FunctionArguments, Ident,
    InTarget, Query, SelectItem, SetExpr,
};
use sqlparser::dialect::PostgreSqlDialect;
use sqlparser::parser::Parser;
use sqlparser_canonicalize::{
    ArrayCoercions, CallCoercions, CanonicalizeError, Canonicalizer, Conversion,
    MembershipCoercions, MembershipElement, OperatorCoercions, PatternCoercions,
    QuantifiedCoercions, QuantifiedElements, QuantifiedOperand, RangeCoercions, SemanticContext,
    hash_canonical,
};

struct Evidence<'a> {
    root: &'a Expr,
    columns: Vec<(&'a Expr, Vec<Ident>)>,
    operators: Vec<(&'a Expr, OperatorCoercions<'a>)>,
    memberships: Vec<(&'a Expr, MembershipCoercions<'a>)>,
    patterns: Vec<(&'a Expr, PatternCoercions<'a>)>,
    ranges: Vec<(&'a Expr, RangeCoercions<'a>)>,
    quantified: Vec<(&'a Expr, QuantifiedCoercions<'a>)>,
    calls: Vec<(&'a Expr, CallCoercions<'a>)>,
    casts: Vec<(&'a Expr, Option<&'a Expr>)>,
    constructors: Vec<(&'a Expr, Option<&'a [Option<Conversion<'a>>]>)>,
    identities: Vec<(&'a Expr, bool)>,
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
            calls: Vec::new(),
            casts: Vec::new(),
            constructors: Vec::new(),
            identities: Vec::new(),
            strict: false,
        }
    }
}

impl SemanticContext for Evidence<'_> {
    fn expression(&self) -> &Expr {
        self.root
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

    fn operator_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<OperatorCoercions<'_>>, CanonicalizeError> {
        if let Some((_, coercions)) = self
            .operators
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(Some(OperatorCoercions {
                left: coercions.left,
                right: coercions.right,
            }));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign operator occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn membership_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<MembershipCoercions<'_>>, CanonicalizeError> {
        if let Some((_, membership)) = self
            .memberships
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(Some(*membership));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign membership occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn pattern_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<PatternCoercions<'_>>, CanonicalizeError> {
        if let Some((_, pattern)) = self
            .patterns
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(Some(*pattern));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign pattern occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn range_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<RangeCoercions<'_>>, CanonicalizeError> {
        if let Some((_, range)) = self
            .ranges
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(Some(*range));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign range occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn quantified_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<QuantifiedCoercions<'_>>, CanonicalizeError> {
        if let Some((_, quantified)) = self
            .quantified
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(Some(*quantified));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign quantified occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn call_coercions(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<CallCoercions<'_>>, CanonicalizeError> {
        if let Some((_, call)) = self
            .calls
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(Some(*call));
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign call occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn literal_cast(&self, occurrence: &Expr) -> Result<Option<&Expr>, CanonicalizeError> {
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
        Ok(None)
    }

    fn constructor_cast(
        &self,
        occurrence: &Expr,
    ) -> Result<Option<&[Option<Conversion<'_>>]>, CanonicalizeError> {
        if let Some((_, conversions)) = self
            .constructors
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(*conversions);
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign constructor cast occurrence".into(),
            ));
        }
        Ok(None)
    }

    fn identity_cast(&self, occurrence: &Expr) -> Result<bool, CanonicalizeError> {
        if let Some((_, identity)) = self
            .identities
            .iter()
            .find(|(node, _)| ptr::eq(*node, occurrence))
        {
            return Ok(*identity);
        }
        if self.strict {
            return Err(CanonicalizeError::Unsupported(
                "foreign identity cast occurrence".into(),
            ));
        }
        Ok(false)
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

fn normalize(context: &dyn SemanticContext) -> Result<String, CanonicalizeError> {
    Canonicalizer::new(&PostgreSqlDialect {}).normalize_with_context(context)
}

#[test]
fn proved_text_comparison_materializes_the_literal_conversion() {
    let source = parse("lower(role) = 'admin'");
    let catalog = parse("lower(role) = 'admin'::TEXT");
    let text = data_type("TEXT");
    let source_context = Evidence {
        root: &source,
        columns: vec![(argument(operands(&source).0), reference(&["dm", "role"]))],
        operators: vec![(
            &source,
            OperatorCoercions {
                left: None,
                right: Some(Conversion::Cast(&text)),
            },
        )],
        memberships: Vec::new(),
        patterns: Vec::new(),
        ranges: Vec::new(),
        quantified: Vec::new(),
        calls: vec![(operands(&source).0, CallCoercions { arguments: &[None] })],
        casts: Vec::new(),
        constructors: Vec::new(),
        identities: Vec::new(),
        strict: true,
    };
    let catalog_context = Evidence {
        root: &catalog,
        columns: vec![(argument(operands(&catalog).0), reference(&["dm", "role"]))],
        operators: vec![(
            &catalog,
            OperatorCoercions {
                left: None,
                right: None,
            },
        )],
        memberships: Vec::new(),
        patterns: Vec::new(),
        ranges: Vec::new(),
        quantified: Vec::new(),
        calls: vec![(operands(&catalog).0, CallCoercions { arguments: &[None] })],
        casts: vec![(operands(&catalog).1, None)],
        constructors: Vec::new(),
        identities: vec![(operands(&catalog).1, false)],
        strict: true,
    };
    let source = normalize(&source_context).unwrap();
    let catalog = normalize(&catalog_context).unwrap();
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
    let declared_context = Evidence {
        operators: vec![(
            &declared,
            OperatorCoercions {
                left: None,
                right: Some(Conversion::Cast(&text)),
            },
        )],
        ..Evidence::empty(&declared)
    };
    let deparsed_context = Evidence {
        operators: vec![(
            deparsed_comparison,
            OperatorCoercions {
                left: None,
                right: None,
            },
        )],
        ..Evidence::empty(&deparsed)
    };
    let declared = normalize(&declared_context).unwrap();
    assert_eq!(declared, "(s != CAST('' AS TEXT))");
    assert_eq!(declared, normalize(&deparsed_context).unwrap());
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
            "(n + CAST(1 AS NUMERIC))",
        ),
    ] {
        let target = data_type(target);
        let declared = parse(declared);
        let context = Evidence {
            operators: vec![(
                &declared,
                OperatorCoercions {
                    left: None,
                    right: Some(Conversion::Cast(&target)),
                },
            )],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
    }
}

#[test]
fn proved_pattern_matches_take_the_operators_postgresql_stores() {
    let text = data_type("TEXT");
    let to_text = Some(Conversion::Cast(&text));
    let pattern = PatternCoercions {
        subject: None,
        pattern: to_text,
        escape: None,
    };
    let escaped = PatternCoercions {
        escape: to_text,
        ..pattern
    };
    let varchar = PatternCoercions {
        subject: to_text,
        ..pattern
    };
    for (declared, proof, deparsed, canonical) in [
        (
            "s LIKE 'a%'",
            pattern,
            "(s ~~ 'a%'::text)",
            "(s ~~ CAST('a%' AS TEXT))",
        ),
        (
            "s NOT LIKE 'a%'",
            pattern,
            "(s !~~ 'a%'::text)",
            "(s !~~ CAST('a%' AS TEXT))",
        ),
        (
            "s ILIKE 'a%'",
            pattern,
            "(s ~~* 'a%'::text)",
            "(s ~~* CAST('a%' AS TEXT))",
        ),
        (
            "s NOT ILIKE 'a%'",
            pattern,
            "(s !~~* 'a%'::text)",
            "(s !~~* CAST('a%' AS TEXT))",
        ),
        (
            "s LIKE 'a%' ESCAPE '#'",
            escaped,
            "(s ~~ like_escape('a%'::text, '#'::text))",
            "(s ~~ like_escape(CAST('a%' AS TEXT), CAST('#' AS TEXT)))",
        ),
        (
            "s SIMILAR TO 'a%'",
            pattern,
            "(s ~ similar_to_escape('a%'::text))",
            "(s ~ similar_to_escape(CAST('a%' AS TEXT)))",
        ),
        (
            "s NOT SIMILAR TO 'a%' ESCAPE '#'",
            escaped,
            "(s !~ similar_to_escape('a%'::text, '#'::text))",
            "(s !~ similar_to_escape(CAST('a%' AS TEXT), CAST('#' AS TEXT)))",
        ),
        (
            "vc LIKE 'a%'",
            varchar,
            "((vc)::text ~~ 'a%'::text)",
            "(CAST(vc AS TEXT) ~~ CAST('a%' AS TEXT))",
        ),
        (
            "s LIKE vc",
            pattern,
            "(s ~~ (vc)::text)",
            "(s ~~ CAST(vc AS TEXT))",
        ),
    ] {
        let declared = parse(declared);
        let context = Evidence {
            patterns: vec![(&declared, proof)],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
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
        subject: None,
        pattern: Some(Conversion::Cast(&text)),
        escape: None,
    };
    let context = Evidence {
        patterns: vec![(negated, proof), (right, proof)],
        ..Evidence::empty(&declared)
    };
    let deparsed = parse("((NOT (s ~~ 'a%'::text)) AND (s ~~ 'b%'::text))");
    let declared = normalize(&context).unwrap();
    assert_eq!(
        declared,
        "((NOT (s ~~ CAST('a%' AS TEXT))) AND (s ~~ CAST('b%' AS TEXT)))"
    );
    assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
}

#[test]
fn inconsistent_pattern_proofs_are_refused() {
    let text = data_type("TEXT");
    let escape_without_clause = PatternCoercions {
        subject: None,
        pattern: None,
        escape: Some(Conversion::Cast(&text)),
    };
    let plain = PatternCoercions {
        escape: None,
        ..escape_without_clause
    };
    for (sql, proof) in [
        ("s LIKE 'a%'", escape_without_clause),
        ("s SIMILAR TO 'a%'", escape_without_clause),
        ("s LIKE ANY ('a%', 'b%')", plain),
    ] {
        let root = Parser::new(&sqlparser::dialect::SnowflakeDialect {})
            .try_with_sql(sql)
            .unwrap()
            .parse_expr()
            .unwrap();
        let context = Evidence {
            patterns: vec![(&root, proof)],
            ..Evidence::empty(&root)
        };
        assert!(matches!(
            normalize(&context),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

#[test]
fn proved_ranges_compare_each_bound_as_postgresql_stores_it() {
    let (numeric, text) = (data_type("NUMERIC"), data_type("TEXT"));
    let minus_one = parse("'-1'::INTEGER");
    let unconverted = OperatorCoercions {
        left: None,
        right: None,
    };
    let to_text = OperatorCoercions {
        left: Some(Conversion::Cast(&text)),
        right: Some(Conversion::Cast(&text)),
    };
    for (declared, proof, deparsed, canonical) in [
        (
            "n BETWEEN 1 AND 10.5",
            RangeCoercions {
                low: OperatorCoercions {
                    left: None,
                    right: Some(Conversion::Cast(&numeric)),
                },
                high: unconverted,
            },
            "((n >= (1)::numeric) AND (n <= 10.5))",
            "((n >= CAST(1 AS NUMERIC)) AND (n <= 10.5))",
        ),
        (
            "v NOT BETWEEN 1 AND g",
            RangeCoercions {
                low: unconverted,
                high: unconverted,
            },
            "((v < 1) OR (v > g))",
            "((v < 1) OR (v > g))",
        ),
        (
            "vc NOT BETWEEN 'a' AND 'z'",
            RangeCoercions {
                low: to_text,
                high: to_text,
            },
            "(((vc)::text < 'a'::text) OR ((vc)::text > 'z'::text))",
            "((CAST(vc AS TEXT) < CAST('a' AS TEXT)) OR (CAST(vc AS TEXT) > CAST('z' AS TEXT)))",
        ),
        (
            "v BETWEEN -1 AND 2",
            RangeCoercions {
                low: OperatorCoercions {
                    left: None,
                    right: Some(Conversion::Constant(&minus_one)),
                },
                high: unconverted,
            },
            "((v >= '-1'::integer) AND (v <= 2))",
            "((v >= CAST('-1' AS INTEGER)) AND (v <= 2))",
        ),
    ] {
        let declared = parse(declared);
        let context = Evidence {
            ranges: vec![(&declared, proof)],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
    }
}

#[test]
fn a_proved_range_nested_in_a_check_keeps_its_grouping() {
    let unconverted = RangeCoercions {
        low: OperatorCoercions {
            left: None,
            right: None,
        },
        high: OperatorCoercions {
            left: None,
            right: None,
        },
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
        let context = Evidence {
            ranges: vec![(range, unconverted)],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
    }
}

#[test]
fn boolean_connectives_are_never_asked_for_operand_conversions() {
    let root = parse("TRUE AND (FALSE OR TRUE)");
    let context = Evidence {
        strict: true,
        ..Evidence::empty(&root)
    };
    assert_eq!(normalize(&context).unwrap(), "(true AND (false OR true))");
}

/// Canonicalizes `declared` with `membership` proved for its root `IN` list and asserts that
/// PostgreSQL's deparse of it, read without any proof, has the same canonical text.
fn reconcile_membership(
    declared: &str,
    membership: MembershipCoercions<'_>,
    deparsed: &str,
) -> String {
    let declared = parse(declared);
    let context = Evidence {
        memberships: vec![(&declared, membership)],
        ..Evidence::empty(&declared)
    };
    let canonical = normalize(&context).unwrap();
    let deparsed = parse(deparsed);
    assert_eq!(canonical, normalize(&Evidence::empty(&deparsed)).unwrap());
    canonical
}

fn in_array(conversion: Option<Conversion<'_>>) -> MembershipElement<'_> {
    MembershipElement::Array(conversion)
}

fn compared<'a>(
    left: Option<Conversion<'a>>,
    right: Option<Conversion<'a>>,
) -> MembershipElement<'a> {
    MembershipElement::Comparison(OperatorCoercions { left, right })
}

const PLAIN_ARRAY: Option<ArrayCoercions<'static>> = Some(ArrayCoercions {
    left: None,
    array: None,
});

#[test]
fn proved_in_lists_match_postgresql_array_comparisons() {
    let text = data_type("TEXT");
    let varchar = data_type("CHARACTER VARYING");
    let text_array = data_type("TEXT[]");
    let bpchar = data_type("bpchar");
    let (one, two, minus_one) = (parse("1"), parse("2"), parse("'-1'::INTEGER"));
    let to_text = Some(Conversion::Cast(&text));
    let text_pair = [in_array(to_text), in_array(to_text)];

    assert_eq!(
        reconcile_membership(
            "s IN ('a', 'b')",
            MembershipCoercions {
                array: PLAIN_ARRAY,
                elements: &text_pair,
            },
            "(s = ANY (ARRAY['a'::text, 'b'::text]))",
        ),
        "s = ANY(ARRAY[CAST('a' AS TEXT), CAST('b' AS TEXT)])"
    );
    assert_eq!(
        reconcile_membership(
            "s NOT IN ('a', 'b')",
            MembershipCoercions {
                array: PLAIN_ARRAY,
                elements: &text_pair,
            },
            "(s <> ALL (ARRAY['a'::text, 'b'::text]))",
        ),
        "s != ALL(ARRAY[CAST('a' AS TEXT), CAST('b' AS TEXT)])"
    );
    let to_varchar = Some(Conversion::Cast(&varchar));
    assert_eq!(
        reconcile_membership(
            "v IN ('a', 'b')",
            MembershipCoercions {
                array: Some(ArrayCoercions {
                    left: to_text,
                    array: Some(&text_array),
                }),
                elements: &[in_array(to_varchar), in_array(to_varchar)],
            },
            "((v)::text = ANY ((ARRAY['a'::character varying, 'b'::character varying])::text[]))",
        ),
        "CAST(v AS TEXT) = ANY(CAST(ARRAY[CAST('a' AS CHARACTER VARYING), CAST('b' AS CHARACTER VARYING)] AS TEXT[]))"
    );
    let to_bpchar = Some(Conversion::Cast(&bpchar));
    reconcile_membership(
        "c IN ('a', 'b')",
        MembershipCoercions {
            array: PLAIN_ARRAY,
            elements: &[in_array(to_bpchar), in_array(to_bpchar)],
        },
        "(c = ANY (ARRAY['a'::bpchar, 'b'::bpchar]))",
    );
    reconcile_membership(
        "s IN ('a', 'b', NULL)",
        MembershipCoercions {
            array: PLAIN_ARRAY,
            elements: &[in_array(to_text), in_array(to_text), in_array(to_text)],
        },
        "(s = ANY (ARRAY['a'::text, 'b'::text, NULL::text]))",
    );
    assert_eq!(
        reconcile_membership(
            "i IN (1, 2)",
            MembershipCoercions {
                array: PLAIN_ARRAY,
                elements: &[in_array(None), in_array(None)],
            },
            "(i = ANY (ARRAY[1, 2]))",
        ),
        "i = ANY(ARRAY[1, 2])"
    );
    reconcile_membership(
        "i IN ('1', '2')",
        MembershipCoercions {
            array: PLAIN_ARRAY,
            elements: &[
                in_array(Some(Conversion::Constant(&one))),
                in_array(Some(Conversion::Constant(&two))),
            ],
        },
        "(i = ANY (ARRAY[1, 2]))",
    );
    assert_eq!(
        reconcile_membership(
            "i IN (-1, 2)",
            MembershipCoercions {
                array: PLAIN_ARRAY,
                elements: &[
                    in_array(Some(Conversion::Constant(&minus_one))),
                    in_array(None)
                ],
            },
            "(i = ANY (ARRAY['-1'::integer, 2]))",
        ),
        "i = ANY(ARRAY[CAST('-1' AS INTEGER), 2])"
    );
}

#[test]
fn proved_in_lists_match_postgresql_comparison_chains() {
    let text = data_type("TEXT");
    let seven = parse("7");
    let to_text = Some(Conversion::Cast(&text));
    assert_eq!(
        reconcile_membership(
            "s IN ('a')",
            MembershipCoercions {
                array: None,
                elements: &[compared(None, to_text)],
            },
            "(s = 'a'::text)",
        ),
        "(s = CAST('a' AS TEXT))"
    );
    reconcile_membership(
        "i IN ('7')",
        MembershipCoercions {
            array: None,
            elements: &[compared(None, Some(Conversion::Constant(&seven)))],
        },
        "(i = 7)",
    );
    assert_eq!(
        reconcile_membership(
            "s IN ('a', u, w)",
            MembershipCoercions {
                array: None,
                elements: &[
                    compared(None, to_text),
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
                array: PLAIN_ARRAY,
                elements: &[
                    in_array(to_text),
                    in_array(to_text),
                    compared(None, None),
                    in_array(to_text),
                    compared(None, None),
                ],
            },
            "(((s = ANY (ARRAY['a'::text, 'b'::text, 'c'::text])) OR (s = u)) OR (s = w))",
        ),
        "(((s = ANY(ARRAY[CAST('a' AS TEXT), CAST('b' AS TEXT), CAST('c' AS TEXT)])) OR (s = u)) OR (s = w))"
    );
    assert_eq!(
        reconcile_membership(
            "s NOT IN ('a', u)",
            MembershipCoercions {
                array: None,
                elements: &[compared(None, to_text), compared(None, None)],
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
                elements: &[compared(to_text, to_text), compared(to_text, None)],
            },
            "(((v)::text = 'a'::text) OR ((v)::text = u))",
        ),
        "((CAST(v AS TEXT) = CAST('a' AS TEXT)) OR (CAST(v AS TEXT) = u))"
    );
    reconcile_membership(
        "i IN (j, 1)",
        MembershipCoercions {
            array: None,
            elements: &[compared(None, None), compared(None, None)],
        },
        "((i = j) OR (i = 1))",
    );
}

#[test]
fn a_proved_in_list_nested_in_a_check_keeps_the_deparsed_grouping() {
    let text = data_type("TEXT");
    let to_text = Some(Conversion::Cast(&text));
    let elements = [in_array(to_text), in_array(to_text)];
    let declared = parse("v > 0 AND s IN ('a', 'b')");
    let (_, membership) = operands(&declared);
    let context = Evidence {
        memberships: vec![(
            membership,
            MembershipCoercions {
                array: PLAIN_ARRAY,
                elements: &elements,
            },
        )],
        ..Evidence::empty(&declared)
    };
    let deparsed = parse("((v > 0) AND (s = ANY (ARRAY['a'::text, 'b'::text])))");
    let declared = normalize(&context).unwrap();
    assert_eq!(
        declared,
        "((v > 0) AND (s = ANY(ARRAY[CAST('a' AS TEXT), CAST('b' AS TEXT)])))"
    );
    assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
}

#[test]
fn a_folded_literal_comparison_matches_its_deparse() {
    let declared = parse("i = '7'");
    let seven = parse("7");
    let context = Evidence {
        operators: vec![(
            &declared,
            OperatorCoercions {
                left: None,
                right: Some(Conversion::Constant(&seven)),
            },
        )],
        ..Evidence::empty(&declared)
    };
    let deparsed = parse("(i = 7)");
    let declared = normalize(&context).unwrap();
    assert_eq!(declared, "(i = 7)");
    assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
}

#[test]
fn a_converted_folded_number_takes_the_cast_of_its_cast_postgresql_stores() {
    let constant = parse("('-1'::integer)::numeric");
    let to_constant = Some(Conversion::Constant(&constant));
    let declared = parse("n = -1");
    let context = Evidence {
        operators: vec![(
            &declared,
            OperatorCoercions {
                left: None,
                right: to_constant,
            },
        )],
        ..Evidence::empty(&declared)
    };
    let canonical = normalize(&context).unwrap();
    assert_eq!(canonical, "(n = CAST(CAST('-1' AS INTEGER) AS NUMERIC))");
    let deparsed = parse("(n = ('-1'::integer)::numeric)");
    assert_eq!(canonical, normalize(&Evidence::empty(&deparsed)).unwrap());

    let array = "(n = ANY (ARRAY[('-1'::integer)::numeric, 2.5]))";
    assert_eq!(
        reconcile_membership(
            "n IN (-1, 2.5)",
            MembershipCoercions {
                array: PLAIN_ARRAY,
                elements: &[in_array(to_constant), in_array(None)],
            },
            array,
        ),
        "n = ANY(ARRAY[CAST(CAST('-1' AS INTEGER) AS NUMERIC), 2.5])"
    );
    reconcile_quantified(
        "n = ANY (ARRAY[-1, 2.5])",
        QuantifiedCoercions {
            left: QuantifiedOperand::Value(None),
            elements: QuantifiedElements::Constructor(&[to_constant, None]),
            array: None,
        },
        array,
    );
}

#[test]
fn a_conversion_goes_under_the_collation_as_postgresql_applies_it() {
    let text = data_type("TEXT");
    let to_text = Some(Conversion::Cast(&text));
    let one = parse("1");
    let to_one = Some(Conversion::Constant(&one));
    for (declared, left, right, deparsed, canonical) in [
        (
            "s = 'a' COLLATE \"C\"",
            None,
            to_text,
            "(s = ('a'::text COLLATE \"C\"))",
            "(s = (CAST('a' AS TEXT) COLLATE \"C\"))",
        ),
        (
            "s = (('a') COLLATE \"C\")",
            None,
            to_text,
            "(s = ('a'::text COLLATE \"C\"))",
            "(s = (CAST('a' AS TEXT) COLLATE \"C\"))",
        ),
        (
            "vc = ('a' COLLATE \"C\")",
            to_text,
            to_text,
            "((vc)::text = ('a'::text COLLATE \"C\"))",
            "(CAST(vc AS TEXT) = (CAST('a' AS TEXT) COLLATE \"C\"))",
        ),
        ("v = '1' COLLATE \"C\"", None, to_one, "(v = 1)", "(v = 1)"),
    ] {
        let declared = parse(declared);
        let context = Evidence {
            operators: vec![(&declared, OperatorCoercions { left, right })],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
    }
}

#[test]
fn an_in_list_element_converts_under_its_collation() {
    let text = data_type("TEXT");
    let to_text = Some(Conversion::Cast(&text));
    let (one, two) = (parse("1"), parse("2"));
    assert_eq!(
        reconcile_membership(
            "s IN ('a' COLLATE \"C\", 'b')",
            MembershipCoercions {
                array: PLAIN_ARRAY,
                elements: &[in_array(to_text), in_array(to_text)],
            },
            "(s = ANY (ARRAY[('a'::text COLLATE \"C\"), 'b'::text]))",
        ),
        "s = ANY(ARRAY[CAST('a' AS TEXT) COLLATE \"C\", CAST('b' AS TEXT)])"
    );
    reconcile_membership(
        "v IN ('1' COLLATE \"C\", '2')",
        MembershipCoercions {
            array: PLAIN_ARRAY,
            elements: &[
                in_array(Some(Conversion::Constant(&one))),
                in_array(Some(Conversion::Constant(&two))),
            ],
        },
        "(v = ANY (ARRAY[1, 2]))",
    );
}

#[test]
fn inconsistent_membership_proofs_are_refused() {
    let text = data_type("TEXT");
    let one = parse("1");
    let to_text = Some(Conversion::Cast(&text));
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
                elements: &[compared(None, to_text)],
            },
        ),
        (
            &root,
            MembershipCoercions {
                array: None,
                elements: &[in_array(to_text), compared(None, None)],
            },
        ),
        (
            &root,
            MembershipCoercions {
                array: PLAIN_ARRAY,
                elements: &[compared(None, to_text), compared(None, None)],
            },
        ),
        (
            &root,
            MembershipCoercions {
                array: None,
                elements: &[
                    compared(None, to_text),
                    compared(None, Some(Conversion::Constant(&one))),
                ],
            },
        ),
        (
            &empty,
            MembershipCoercions {
                array: None,
                elements: &[],
            },
        ),
    ] {
        let context = Evidence {
            memberships: vec![(root, membership)],
            ..Evidence::empty(root)
        };
        assert!(matches!(
            normalize(&context),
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
    let context = Evidence {
        quantified: vec![(&declared, coercions)],
        ..Evidence::empty(&declared)
    };
    let canonical = normalize(&context).unwrap();
    let deparsed = parse(deparsed);
    assert_eq!(canonical, normalize(&Evidence::empty(&deparsed)).unwrap());
    canonical
}

#[test]
fn proved_quantified_comparisons_match_postgresql_deparse() {
    // A proof may spell a target with any keyword PostgreSQL reads as the same type.
    let (text, varchar, bpchar) = (data_type("TEXT"), data_type("VARCHAR"), data_type("bpchar"));
    let (text_array, bpchar_array) = (data_type("TEXT[]"), data_type("bpchar[]"));
    let to_text = Some(Conversion::Cast(&text));
    let to_varchar = Some(Conversion::Cast(&varchar));
    let to_bpchar = Some(Conversion::Cast(&bpchar));
    let to_text_array = Some(Conversion::Cast(&text_array));
    let to_bpchar_array = Some(Conversion::Cast(&bpchar_array));

    assert_eq!(
        reconcile_quantified(
            "c = ANY (ARRAY['ab '::varchar, 'x'])",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Constructor(&[None, to_varchar]),
                array: to_bpchar_array,
            },
            "(c = ANY ((ARRAY['ab '::character varying, 'x'::character varying])::bpchar[]))",
        ),
        "c = ANY(CAST(ARRAY[CAST('ab ' AS CHARACTER VARYING), CAST('x' AS CHARACTER VARYING)] AS bpchar[]))"
    );
    assert_eq!(
        reconcile_quantified(
            "c = ANY (ARRAY['x'::char(2), 'ab '::varchar])",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Constructor(&[None, to_bpchar]),
                array: None,
            },
            "(c = ANY (ARRAY['x'::character(2), ('ab '::character varying)::bpchar]))",
        ),
        "c = ANY(ARRAY[CAST('x' AS CHARACTER(2)), CAST(CAST('ab ' AS CHARACTER VARYING) AS bpchar)])"
    );
    reconcile_quantified(
        "c = ANY (ARRAY['ab '::text])",
        QuantifiedCoercions {
            left: QuantifiedOperand::Value(to_text),
            elements: QuantifiedElements::Constructor(&[None]),
            array: None,
        },
        "((c)::text = ANY (ARRAY['ab '::text]))",
    );
    reconcile_quantified(
        "s = ANY (ARRAY['ab ', 'x'])",
        QuantifiedCoercions {
            left: QuantifiedOperand::Value(None),
            elements: QuantifiedElements::Constructor(&[to_text, to_text]),
            array: None,
        },
        "(s = ANY (ARRAY['ab '::text, 'x'::text]))",
    );
    assert_eq!(
        reconcile_quantified(
            "v = ANY (ARRAY['a', 'b'])",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(to_text),
                elements: QuantifiedElements::Constructor(&[to_text, to_text]),
                array: None,
            },
            "((v)::text = ANY (ARRAY['a'::text, 'b'::text]))",
        ),
        "CAST(v AS TEXT) = ANY(ARRAY[CAST('a' AS TEXT), CAST('b' AS TEXT)])"
    );
    assert_eq!(
        reconcile_quantified(
            "s <> ALL (ARRAY['a'::varchar, 'b'])",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Constructor(&[None, to_varchar]),
                array: to_text_array,
            },
            "(s <> ALL ((ARRAY['a'::character varying, 'b'::character varying])::text[]))",
        ),
        "s != ALL(CAST(ARRAY[CAST('a' AS CHARACTER VARYING), CAST('b' AS CHARACTER VARYING)] AS TEXT[]))"
    );
    assert_eq!(
        reconcile_quantified(
            "s = ANY (ARRAY['a', 'b']::text[])",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::PushedCast(&[to_text, to_text]),
                array: None,
            },
            "(s = ANY (ARRAY['a'::text, 'b'::text]))",
        ),
        "s = ANY(ARRAY[CAST('a' AS TEXT), CAST('b' AS TEXT)])"
    );
    reconcile_quantified(
        "c = ANY (CAST((ARRAY['a', 'b']) AS varchar[]))",
        QuantifiedCoercions {
            left: QuantifiedOperand::Value(None),
            elements: QuantifiedElements::PushedCast(&[to_varchar, to_varchar]),
            array: to_bpchar_array,
        },
        "(c = ANY ((ARRAY['a'::character varying, 'b'::character varying])::bpchar[]))",
    );
    assert_eq!(
        reconcile_quantified(
            "s = ANY ('{a,b}')",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Whole,
                array: to_text_array,
            },
            "(s = ANY ('{a,b}'::text[]))",
        ),
        "s = ANY(CAST('{a,b}' AS TEXT[]))"
    );
    reconcile_quantified(
        "s = SOME (ARRAY['a'])",
        QuantifiedCoercions {
            left: QuantifiedOperand::Value(None),
            elements: QuantifiedElements::Constructor(&[to_text]),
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
    let to_text = Some(Conversion::Cast(&text));
    let subject = parse("'a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid");
    let to_subject = Some(Conversion::Constant(&subject));
    for (declared, left, deparsed, canonical) in [
        (
            "'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11' IN (SELECT s FROM u)",
            to_subject,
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
            to_text,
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
        let context = Evidence {
            quantified: vec![(
                tested_occurrence(&declared),
                QuantifiedCoercions {
                    left: QuantifiedOperand::Value(left),
                    elements: QuantifiedElements::Whole,
                    array: None,
                },
            )],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
    }
}

/// Returns the proof of a comparison with a subquery that converts only `left`.
fn subquery_proof(left: QuantifiedOperand<'_>) -> QuantifiedCoercions<'_> {
    QuantifiedCoercions {
        left,
        elements: QuantifiedElements::Whole,
        array: None,
    }
}

#[test]
fn proved_row_subquery_comparisons_match_postgresql_deparse() {
    let text = data_type("TEXT");
    let to_text = Some(Conversion::Cast(&text));
    let (uuid, bigint) = (
        parse("'a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid"),
        parse("'7'::bigint"),
    );
    let constants = [
        Some(Conversion::Constant(&uuid)),
        Some(Conversion::Constant(&bigint)),
    ];
    for (declared, fields, deparsed, canonical) in [
        (
            "(org, kind) IN (SELECT org, kind FROM caps)",
            &[None, to_text][..],
            "((org, (kind)::text) IN ( SELECT org, kind FROM caps))",
            "(org, CAST(kind AS TEXT)) IN (SELECT org, kind FROM caps)",
        ),
        (
            "(kind, n) <> ALL (SELECT s, i FROM t)",
            &[to_text, None],
            "(((kind)::text, n) <> ALL ( SELECT s, i FROM t))",
            "(CAST(kind AS TEXT), n) != ALL(SELECT s, i FROM t)",
        ),
        (
            "(kind, n) NOT IN (SELECT s, i FROM t)",
            &[to_text, None],
            "(NOT (((kind)::text, n) IN ( SELECT s, i FROM t)))",
            "NOT ((CAST(kind AS TEXT), n) IN (SELECT s, i FROM t))",
        ),
        (
            "(kind, n) < ANY (SELECT s, i FROM t)",
            &[to_text, None],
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
            &[to_text, None],
            "(((kind)::text, n) IN ( SELECT s, i FROM t))",
            "(CAST(kind AS TEXT), n) IN (SELECT s, i FROM t)",
        ),
        (
            "ROW(kind) IN (SELECT s FROM t)",
            &[to_text],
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
            &[to_text, None],
            "((((kind)::text COLLATE \"C\"), n) IN ( SELECT s, i FROM t))",
            "(CAST(kind AS TEXT) COLLATE \"C\", n) IN (SELECT s, i FROM t)",
        ),
        (
            "i > 0 AND ((kind, n)) IN (SELECT s, i FROM t)",
            &[to_text, None],
            "((i > 0) AND (((kind)::text, n) IN ( SELECT s, i FROM t)))",
            "((i > 0) AND ((CAST(kind AS TEXT), n) IN (SELECT s, i FROM t)))",
        ),
    ] {
        let declared = parse(declared);
        let context = Evidence {
            quantified: vec![(
                tested_occurrence(&declared),
                subquery_proof(QuantifiedOperand::Row(fields)),
            )],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
    }
}

/// A strict context lists no call answer, so this renders only when a `ROW(...)` constructor
/// whose fields a row proof converts is never asked of `call_coercions`.
#[test]
fn a_row_converted_field_by_field_is_never_asked_as_a_call() {
    let declared = parse("ROW(kind, n) IN (SELECT 'a', 1 FROM u)");
    let text = data_type("TEXT");
    let fields = [Some(Conversion::Cast(&text)), None];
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
    let context = Evidence {
        columns: vec![
            (kind, reference(&["p", "kind"])),
            (n, reference(&["p", "n"])),
        ],
        quantified: vec![(&declared, subquery_proof(QuantifiedOperand::Row(&fields)))],
        strict: true,
        ..Evidence::empty(&declared)
    };
    assert_eq!(
        normalize(&context).unwrap(),
        "(CAST(p.kind AS TEXT), p.n) IN (SELECT 'a', 1 FROM u)"
    );
}

#[test]
fn a_proved_quantified_comparison_nested_in_a_check_keeps_the_deparsed_grouping() {
    let text = data_type("TEXT");
    let elements = [Some(Conversion::Cast(&text))];
    let coercions = QuantifiedCoercions {
        left: QuantifiedOperand::Value(None),
        elements: QuantifiedElements::Constructor(&elements),
        array: None,
    };
    for (declared, deparsed, canonical) in [
        (
            "i > 0 AND s = ANY (ARRAY['a'])",
            "((i > 0) AND (s = ANY (ARRAY['a'::text])))",
            "((i > 0) AND (s = ANY(ARRAY[CAST('a' AS TEXT)])))",
        ),
        (
            "NOT (s = ANY (ARRAY['a']))",
            "(NOT (s = ANY (ARRAY['a'::text])))",
            "NOT (s = ANY(ARRAY[CAST('a' AS TEXT)]))",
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
        let context = Evidence {
            quantified: vec![(quantified, coercions)],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
    }
}

/// A strict context lists no identity or constructor cast answer, so this renders only when a cast
/// PostgreSQL pushes into an `ARRAY[...]` constructor is asked of neither `identity_cast` nor
/// `constructor_cast`.
#[test]
fn a_pushed_cast_is_never_asked_as_an_identity() {
    let declared = parse("s = ANY (ARRAY['a', 'b']::text[])");
    let text = data_type("TEXT");
    let to_text = Some(Conversion::Cast(&text));
    let elements = [to_text, to_text];
    let Expr::AnyOp { left, .. } = &declared else {
        panic!("expected a quantified comparison")
    };
    let context = Evidence {
        columns: vec![(left, reference(&["s"]))],
        quantified: vec![(
            &declared,
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::PushedCast(&elements),
                array: None,
            },
        )],
        strict: true,
        ..Evidence::empty(&declared)
    };
    assert_eq!(
        normalize(&context).unwrap(),
        "s = ANY(ARRAY[CAST('a' AS TEXT), CAST('b' AS TEXT)])"
    );
}

#[test]
fn inconsistent_quantified_proofs_are_refused() {
    let text = data_type("TEXT");
    let text_array = data_type("TEXT[]");
    let constant = parse("'{a}'");
    let to_text = Some(Conversion::Cast(&text));
    let to_text_array = Some(Conversion::Cast(&text_array));
    for (sql, coercions) in [
        (
            "s = ANY ('{a,b}')",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Constructor(&[to_text, to_text]),
                array: None,
            },
        ),
        (
            "s = ANY (ARRAY['a', 'b'])",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Constructor(&[to_text]),
                array: None,
            },
        ),
        (
            "s = ANY (ARRAY['a'])",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::PushedCast(&[to_text]),
                array: None,
            },
        ),
        (
            "s = ANY ('{a}'::text[])",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::PushedCast(&[to_text]),
                array: None,
            },
        ),
        (
            "s = ANY (SELECT t FROM u)",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Whole,
                array: to_text_array,
            },
        ),
        (
            "s = ANY (ARRAY['a'])",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Constructor(&[None]),
                array: Some(Conversion::Constant(&constant)),
            },
        ),
        (
            "s IN (SELECT t FROM u)",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Whole,
                array: to_text_array,
            },
        ),
        (
            "s NOT IN (SELECT t FROM u)",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Constructor(&[to_text]),
                array: None,
            },
        ),
        (
            "s IN (SELECT t FROM u)",
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::PushedCast(&[to_text]),
                array: None,
            },
        ),
        (
            "(s, i) IN (SELECT t, i FROM u)",
            subquery_proof(QuantifiedOperand::Row(&[to_text])),
        ),
        (
            "s IN (SELECT t FROM u)",
            subquery_proof(QuantifiedOperand::Row(&[to_text])),
        ),
        (
            "(s, i) = ANY (x)",
            subquery_proof(QuantifiedOperand::Row(&[to_text, None])),
        ),
        (
            "(s, i) NOT IN (SELECT t, i FROM u)",
            subquery_proof(QuantifiedOperand::Value(to_text)),
        ),
        (
            "ROW(s) = ANY (SELECT t FROM u)",
            subquery_proof(QuantifiedOperand::Value(to_text)),
        ),
        (
            "\"row\"(s, i) IN (SELECT t, i FROM u)",
            subquery_proof(QuantifiedOperand::Row(&[to_text, None])),
        ),
        (
            "public.row(s, i) IN (SELECT t, i FROM u)",
            subquery_proof(QuantifiedOperand::Row(&[to_text, None])),
        ),
        (
            "ROW() IN (SELECT t FROM u)",
            subquery_proof(QuantifiedOperand::Row(&[])),
        ),
        (
            "ROW(x => s, i) IN (SELECT t, i FROM u)",
            subquery_proof(QuantifiedOperand::Row(&[to_text, None])),
        ),
        (
            "(s, i) IN (SELECT t, i FROM u)",
            subquery_proof(QuantifiedOperand::Row(&[
                None,
                Some(Conversion::Constant(&constant)),
            ])),
        ),
    ] {
        let root = parse(sql);
        let context = Evidence {
            quantified: vec![(&root, coercions)],
            ..Evidence::empty(&root)
        };
        assert!(
            matches!(normalize(&context), Err(CanonicalizeError::Unsupported(_))),
            "{sql}"
        );
    }
}

#[test]
fn folding_a_column_into_a_constant_is_refused() {
    let root = parse("i = j");
    let one = parse("1");
    let fold = Some(Conversion::Constant(&one));
    for (left, right) in [(fold, None), (None, fold)] {
        let context = Evidence {
            operators: vec![(&root, OperatorCoercions { left, right })],
            ..Evidence::empty(&root)
        };
        assert!(matches!(
            normalize(&context),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

#[test]
fn deeply_parenthesized_folded_literals_do_not_exhaust_the_stack() {
    fn parenthesized(depth: usize) -> Expr {
        let mut expr = parse("'1'");
        for _ in 0..depth {
            expr = Expr::Nested(Box::new(expr));
        }
        expr
    }
    let seven = parse("7");
    let unfoldable = parse("i = j");
    let deep_constant = parenthesized(1_000_000);
    let deep_operand = Expr::BinaryOp {
        left: Box::new(parse("i")),
        op: BinaryOperator::Eq,
        right: Box::new(parenthesized(1_000_000)),
    };
    let fold = |root, constant| {
        normalize(&Evidence {
            operators: vec![(
                root,
                OperatorCoercions {
                    left: None,
                    right: Some(Conversion::Constant(constant)),
                },
            )],
            ..Evidence::empty(root)
        })
    };
    assert!(matches!(
        fold(&unfoldable, &deep_constant),
        Err(CanonicalizeError::Unsupported(_))
    ));
    assert_eq!(fold(&deep_operand, &seven), Ok("(i = 7)".to_string()));
    // Dropping a million nested boxes recurses once per level.
    core::mem::forget((deep_constant, deep_operand));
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
                        canonicalizer.normalize_with_context(&Evidence::empty(&root)),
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
    let source_context = Evidence {
        root: &source,
        columns: vec![
            (source_weight, reference(&["s", "weight"])),
            (
                argument(projection(source_query)),
                reference(&["paper_shares", "weight"]),
            ),
        ],
        operators: vec![(
            &source,
            OperatorCoercions {
                left: Some(Conversion::Cast(&numeric)),
                right: None,
            },
        )],
        memberships: Vec::new(),
        patterns: Vec::new(),
        ranges: Vec::new(),
        quantified: Vec::new(),
        calls: vec![(
            projection(source_query),
            CallCoercions { arguments: &[None] },
        )],
        casts: Vec::new(),
        constructors: Vec::new(),
        identities: Vec::new(),
        strict: true,
    };
    let catalog_context = Evidence {
        root: &catalog,
        columns: vec![
            (catalog_weight, reference(&["s", "weight"])),
            (
                argument(projection(catalog_query)),
                reference(&["paper_shares", "weight"]),
            ),
        ],
        operators: vec![(
            &catalog,
            OperatorCoercions {
                left: None,
                right: None,
            },
        )],
        memberships: Vec::new(),
        patterns: Vec::new(),
        ranges: Vec::new(),
        quantified: Vec::new(),
        calls: vec![(
            projection(catalog_query),
            CallCoercions { arguments: &[None] },
        )],
        casts: Vec::new(),
        constructors: Vec::new(),
        identities: vec![(catalog_cast, false)],
        strict: true,
    };
    let source = normalize(&source_context).unwrap();
    let catalog = normalize(&catalog_context).unwrap();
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
    let source = normalize(&Evidence::empty(&source)).unwrap();
    let catalog = normalize(&Evidence::empty(&catalog)).unwrap();
    assert_ne!(source, catalog);
    assert_ne!(hash_canonical(&source), hash_canonical(&catalog));
    assert!(catalog.contains("CAST('admin' AS TEXT)"));
}

#[test]
fn semantic_rendering_preserves_operation_order_and_boolean_grouping() {
    for (left, right) in [
        ("a = b", "b = a"),
        ("a > b", "b < a"),
        ("a + b", "b + a"),
        ("a * b", "b * a"),
        ("a AND (b AND c)", "(a AND b) AND c"),
        ("a OR b", "b OR a"),
        ("a IN (3, 1, 2)", "a IN (1, 2, 3)"),
        ("a IS DISTINCT FROM b", "b IS DISTINCT FROM a"),
    ] {
        let left = parse(left);
        let right = parse(right);
        assert_ne!(
            normalize(&Evidence::empty(&left)).unwrap(),
            normalize(&Evidence::empty(&right)).unwrap()
        );
    }
}

#[test]
fn qualified_type_and_typmod_survive_materialization() {
    let root = parse("weight > 0");
    let target = data_type("\"types\".\"Measure\"(12, 3)");
    let context = Evidence {
        operators: vec![(
            &root,
            OperatorCoercions {
                left: Some(Conversion::Cast(&target)),
                right: None,
            },
        )],
        ..Evidence::empty(&root)
    };
    assert_eq!(
        normalize(&context).unwrap(),
        "(CAST(weight AS \"types\".\"Measure\"(12, 3)) > 0)"
    );
}

#[test]
fn materializing_a_coercion_keeps_an_existing_cast() {
    let root = parse("weight::INT > 0");
    let target = data_type("NUMERIC");
    let context = Evidence {
        operators: vec![(
            &root,
            OperatorCoercions {
                left: Some(Conversion::Cast(&target)),
                right: None,
            },
        )],
        ..Evidence::empty(&root)
    };
    assert_eq!(
        normalize(&context).unwrap(),
        "(CAST(CAST(weight AS INTEGER) AS NUMERIC) > 0)"
    );
}

#[test]
fn a_shadowed_occurrence_cannot_reuse_another_columns_spelling() {
    let root = parse("weight > (SELECT avg(weight) FROM paper_shares)");
    let (outer, query) = operands(&root);
    let inner = argument(projection(query));
    let context = Evidence {
        columns: vec![
            (outer, reference(&["outer_scope", "weight"])),
            (inner, reference(&["paper_shares", "weight"])),
        ],
        ..Evidence::empty(&root)
    };
    let text = normalize(&context).unwrap();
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
            normalize(&Evidence::empty(&root)),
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
        normalize(&Evidence::empty(&root)).unwrap(),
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
        ("weight::text", "foreign identity cast occurrence"),
    ] {
        let root = parse(sql);
        let context = Evidence {
            strict: true,
            ..Evidence::empty(&root)
        };
        assert_eq!(
            normalize(&context),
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
fn proved_call_arguments_match_their_deparse() {
    let text = data_type("TEXT");
    let proof = [Some(Conversion::Cast(&text)), None];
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
        let context = Evidence {
            calls: vec![(
                cast_operand(operands(&declared).1),
                CallCoercions { arguments: &proof },
            )],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
    }
}

#[test]
fn a_proved_literal_argument_takes_the_constant_it_becomes() {
    let declared = parse("make_interval(days => '7')");
    let seven = parse("7");
    let proof = [Some(Conversion::Constant(&seven))];
    let context = Evidence {
        calls: vec![(&declared, CallCoercions { arguments: &proof })],
        ..Evidence::empty(&declared)
    };
    assert_eq!(normalize(&context).unwrap(), "make_interval(days => 7)");
}

#[test]
fn a_call_proof_must_hold_one_conversion_per_written_argument() {
    let root = parse("current_setting('app.user_id', true)");
    for proof in [&[None][..], &[None, None, None]] {
        let context = Evidence {
            calls: vec![(&root, CallCoercions { arguments: proof })],
            ..Evidence::empty(&root)
        };
        assert!(matches!(
            normalize(&context),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

#[test]
fn a_counted_subquery_matches_its_deparse() {
    let declared = parse("(SELECT count(*) FROM paper_shares) > 0");
    let deparsed = parse("(( SELECT count(*) AS count FROM paper_shares) > 0)");
    let context = Evidence {
        calls: vec![(
            projection(operands(&declared).0),
            CallCoercions { arguments: &[None] },
        )],
        ..Evidence::empty(&declared)
    };
    let declared = normalize(&context).unwrap();
    assert_eq!(declared, "((SELECT count(*) FROM paper_shares) > 0)");
    assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
}

#[test]
fn a_star_argument_takes_no_conversion() {
    let root = parse("(SELECT count(*) FROM paper_shares) > 0");
    let text = data_type("TEXT");
    let proof = [Some(Conversion::Cast(&text))];
    let context = Evidence {
        calls: vec![(
            projection(operands(&root).0),
            CallCoercions { arguments: &proof },
        )],
        ..Evidence::empty(&root)
    };
    assert!(matches!(
        normalize(&context),
        Err(CanonicalizeError::Unsupported(_))
    ));
}

#[test]
fn empty_proved_column_references_are_refused() {
    let root = parse("weight");
    let context = Evidence {
        columns: vec![(&root, Vec::new())],
        ..Evidence::empty(&root)
    };
    assert!(matches!(
        normalize(&context),
        Err(CanonicalizeError::Unsupported(_))
    ));
}

#[test]
fn unquotable_column_and_field_roots_are_refused() {
    let column = || Expr::Identifier(Ident::new("not"));
    let canonicalizer = Canonicalizer::new(&sqlparser::dialect::GenericDialect {});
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
            canonicalizer.normalize_with_context(&Evidence::empty(&root)),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

#[test]
fn written_casts_of_literals_take_the_constants_postgresql_stores() {
    let uuid = "'a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid";
    let uuid_text = "(id = CAST(CAST('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11' AS UUID) AS TEXT))";
    for (declared, constant, deparsed, canonical) in [
        (
            "id = 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11'::uuid::text",
            uuid,
            "(id = ('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid)::text)",
            uuid_text,
        ),
        (
            "id = uuid 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11'::text",
            uuid,
            "(id = ('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid)::text)",
            uuid_text,
        ),
        (
            "id = int4('7')::text",
            "7",
            "(id = (7)::text)",
            "(id = CAST(7 AS TEXT))",
        ),
    ] {
        let declared = parse(declared);
        let constant = parse(constant);
        let context = Evidence {
            casts: vec![(cast_operand(operands(&declared).1), Some(&constant))],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
    }
    for (declared, constant, canonical) in [
        ("n = '007'::integer", "7", "(n = 7)"),
        ("n = (-5)::integer", "-5", "(n = - 5)"),
    ] {
        let declared = parse(declared);
        let constant = parse(constant);
        let context = Evidence {
            casts: vec![(operands(&declared).1, Some(&constant))],
            ..Evidence::empty(&declared)
        };
        assert_eq!(normalize(&context).unwrap(), canonical);
    }
}

#[test]
fn proved_constants_are_spelled_without_consulting_the_context() {
    let constant = parse("'a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid");
    let canonical = "CAST('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11' AS UUID)";
    let written = parse("'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11'::uuid");
    let context = Evidence {
        casts: vec![(&written, Some(&constant))],
        strict: true,
        ..Evidence::empty(&written)
    };
    assert_eq!(normalize(&context).unwrap(), canonical);
    let compared = parse("u = 'A0EEBC99-9C0B-4EF8-BB6D-6BB9BD380A11'");
    let context = Evidence {
        columns: vec![(operands(&compared).0, reference(&["u"]))],
        operators: vec![(
            &compared,
            OperatorCoercions {
                left: None,
                right: Some(Conversion::Constant(&constant)),
            },
        )],
        strict: true,
        ..Evidence::empty(&compared)
    };
    assert_eq!(normalize(&context).unwrap(), format!("(u = {canonical})"));
}

#[test]
fn a_written_cast_folds_only_into_a_literal_or_a_chain_of_casts_over_one() {
    let written = parse("'7'::integer");
    for constant in [
        "j",
        "int4(7)",
        "CAST(j AS INTEGER)",
        "CAST(CAST(j AS INTEGER) AS NUMERIC)",
        "CAST(int4(7) AS NUMERIC)",
        "CAST(-(7::integer) AS NUMERIC)",
    ] {
        let constant = parse(constant);
        let context = Evidence {
            casts: vec![(&written, Some(&constant))],
            ..Evidence::empty(&written)
        };
        assert!(matches!(
            normalize(&context),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}

/// A strict context fails every occurrence it is asked about and lists no answer for, so this
/// renders only when the renderer asks `literal_cast` about neither `TRY_CAST` nor the cast over
/// it, and asks `identity_cast` only about the cast over it.
#[test]
fn only_written_casts_of_literals_are_asked_for_a_constant() {
    let try_cast = parse("TRY_CAST('7' AS INTEGER)::text");
    let context = Evidence {
        identities: vec![(&try_cast, false)],
        strict: true,
        ..Evidence::empty(&try_cast)
    };
    assert_eq!(
        normalize(&context).unwrap(),
        "CAST(TRY_CAST('7' AS INTEGER) AS TEXT)"
    );
}

#[test]
fn a_cast_over_a_folded_constant_is_asked_as_a_whole_then_by_its_operand() {
    let declared = parse("n = '7'::integer::bigint");
    let outer = operands(&declared).1;
    let seven = parse("7");
    let context = Evidence {
        casts: vec![(outer, None), (cast_operand(outer), Some(&seven))],
        identities: vec![(outer, false)],
        strict: true,
        columns: vec![(operands(&declared).0, reference(&["n"]))],
        operators: vec![(
            &declared,
            OperatorCoercions {
                left: None,
                right: None,
            },
        )],
        ..Evidence::empty(&declared)
    };
    let declared = normalize(&context).unwrap();
    assert_eq!(declared, "(n = CAST(7 AS BIGINT))");
    let deparsed = parse("(n = (7)::bigint)");
    assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
}

#[test]
fn written_intervals_take_the_constants_postgresql_stores() {
    for (declared, constant, deparsed, canonical) in [
        (
            "d < (interval '90 minutes')::interval hour",
            "'01:30:00'::interval hour",
            "(d < '01:30:00'::interval hour)",
            "(d < CAST('01:30:00' AS INTERVAL HOUR))",
        ),
        (
            "d < interval '90 minutes' hour",
            "'01:00:00'::interval hour",
            "(d < '01:00:00'::interval hour)",
            "(d < CAST('01:00:00' AS INTERVAL HOUR))",
        ),
    ] {
        let declared = parse(declared);
        let constant = parse(constant);
        let context = Evidence {
            casts: vec![(operands(&declared).1, Some(&constant))],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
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
        panic!("expected IN subquery")
    };
    let cast = query_projection(query);
    let context = Evidence {
        columns: vec![
            (id, reference(&["id"])),
            (cast_operand(cast), reference(&["members", "team_id"])),
        ],
        quantified: vec![(
            &declared,
            QuantifiedCoercions {
                left: QuantifiedOperand::Value(None),
                elements: QuantifiedElements::Whole,
                array: None,
            },
        )],
        identities: vec![(cast, true)],
        strict: true,
        ..Evidence::empty(&declared)
    };
    let declared = normalize(&context).unwrap();
    assert_eq!(declared, "id IN (SELECT members.team_id FROM members)");
    let deparsed = parse("(id IN ( SELECT members.team_id FROM members))");
    assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
}

#[test]
fn each_cast_of_a_chain_is_asked_on_its_own() {
    for (declared, outer_identity, inner_identity, canonical) in [
        ("j::text::uuid", false, true, "CAST(j AS UUID)"),
        ("j::uuid::uuid", true, false, "CAST(j AS UUID)"),
        (
            "j::text::uuid",
            false,
            false,
            "CAST(CAST(j AS TEXT) AS UUID)",
        ),
    ] {
        let declared = parse(declared);
        let inner = cast_operand(&declared);
        let context = Evidence {
            columns: vec![(cast_operand(inner), reference(&["j"]))],
            identities: vec![(&declared, outer_identity), (inner, inner_identity)],
            strict: true,
            ..Evidence::empty(&declared)
        };
        assert_eq!(normalize(&context).unwrap(), canonical);
    }
}

#[test]
fn a_dropped_cast_keeps_its_operand_enclosed() {
    let declared = parse("(j IS NULL)::boolean = true");
    let context = Evidence {
        identities: vec![(operands(&declared).0, true)],
        ..Evidence::empty(&declared)
    };
    assert_eq!(normalize(&context).unwrap(), "((j IS NULL) = true)");
}

#[test]
fn a_cast_over_a_constructor_matches_the_deparse_that_pushes_it() {
    let uuid = data_type("UUID");
    let to_uuid = Some(Conversion::Cast(&uuid));
    let setting = parse("'app.user_id'::text");
    let constant = parse("'a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid");
    for (declared, elements, deparsed, canonical) in [
        (
            "owners @> ARRAY[current_setting('app.user_id', true)]::uuid[]",
            vec![to_uuid],
            "(owners @> ARRAY[(current_setting('app.user_id'::text, true))::uuid])",
            "(owners @> ARRAY[CAST(current_setting(CAST('app.user_id' AS TEXT), true) AS UUID)])",
        ),
        (
            "owners @> CAST((ARRAY['a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11', id::text]) AS uuid[])",
            vec![Some(Conversion::Constant(&constant)), to_uuid],
            "(owners @> ARRAY['a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11'::uuid, ((id)::text)::uuid])",
            "(owners @> ARRAY[CAST('a0eebc99-9c0b-4ef8-bb6d-6bb9bd380a11' AS UUID), CAST(CAST(id AS TEXT) AS UUID)])",
        ),
    ] {
        let declared = parse(declared);
        let cast = operands(&declared).1;
        let Expr::Cast { expr: operand, .. } = cast else {
            panic!("expected a cast")
        };
        let mut constructor = operand.as_ref();
        while let Expr::Nested(inner) = constructor {
            constructor = inner;
        }
        let Expr::Array(constructor) = constructor else {
            panic!("expected an ARRAY constructor")
        };
        let arguments = [Some(Conversion::Constant(&setting)), None];
        let context = Evidence {
            constructors: vec![(cast, Some(elements.as_slice()))],
            calls: vec![(
                &constructor.elem[0],
                CallCoercions {
                    arguments: &arguments,
                },
            )],
            ..Evidence::empty(&declared)
        };
        let declared = normalize(&context).unwrap();
        assert_eq!(declared, canonical);
        let deparsed = parse(deparsed);
        assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
    }
}

#[test]
fn a_conversion_of_a_pushed_cast_array_encloses_the_constructor() {
    let declared = parse("t = ARRAY['a']::varchar[]");
    let varchar = data_type("VARCHAR");
    let text_array = data_type("TEXT[]");
    let elements = [Some(Conversion::Cast(&varchar))];
    let context = Evidence {
        operators: vec![(
            &declared,
            OperatorCoercions {
                left: None,
                right: Some(Conversion::Cast(&text_array)),
            },
        )],
        constructors: vec![(operands(&declared).1, Some(&elements[..]))],
        ..Evidence::empty(&declared)
    };
    let declared = normalize(&context).unwrap();
    assert_eq!(
        declared,
        "(t = CAST(ARRAY[CAST('a' AS CHARACTER VARYING)] AS TEXT[]))"
    );
    let deparsed = parse("(t = (ARRAY['a'::character varying])::text[])");
    assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
}

#[test]
fn a_constructor_cast_outside_a_proved_quantified_comparison_is_pushed() {
    let declared = parse("s = ANY (ARRAY['a']::text[])");
    let Expr::AnyOp { right, .. } = &declared else {
        panic!("expected a quantified comparison")
    };
    let text = data_type("TEXT");
    let elements = [Some(Conversion::Cast(&text))];
    let context = Evidence {
        constructors: vec![(right, Some(&elements[..]))],
        ..Evidence::empty(&declared)
    };
    let declared = normalize(&context).unwrap();
    assert_eq!(declared, "s = ANY(ARRAY[CAST('a' AS TEXT)])");
    let deparsed = parse("(s = ANY (ARRAY['a'::text]))");
    assert_eq!(declared, normalize(&Evidence::empty(&deparsed)).unwrap());
}

/// A strict context fails every occurrence it is asked about and lists no answer for, so the
/// pushed cast renders only when it is never asked of `identity_cast`, and the unpushed one only
/// when it is asked of `identity_cast` after `constructor_cast`.
#[test]
fn only_a_constructor_cast_left_unpushed_is_asked_as_an_identity() {
    let uuid = data_type("UUID");
    let elements = [Some(Conversion::Cast(&uuid))];
    for (pushed, identity, canonical) in [
        (Some(&elements[..]), None, "(o @> ARRAY[CAST(x AS UUID)])"),
        (None, Some(false), "(o @> CAST(ARRAY[x] AS UUID[]))"),
        (None, Some(true), "(o @> ARRAY[x])"),
    ] {
        let declared = parse("o @> ARRAY[x]::uuid[]");
        let (left, cast) = operands(&declared);
        let Expr::Cast { expr: operand, .. } = cast else {
            panic!("expected a cast")
        };
        let Expr::Array(constructor) = operand.as_ref() else {
            panic!("expected an ARRAY constructor")
        };
        let context = Evidence {
            columns: vec![
                (left, reference(&["o"])),
                (&constructor.elem[0], reference(&["x"])),
            ],
            operators: vec![(
                &declared,
                OperatorCoercions {
                    left: None,
                    right: None,
                },
            )],
            constructors: vec![(cast, pushed)],
            identities: identity
                .map(|identity| (cast, identity))
                .into_iter()
                .collect(),
            strict: true,
            ..Evidence::empty(&declared)
        };
        assert_eq!(normalize(&context).unwrap(), canonical);
    }
}

#[test]
fn inconsistent_constructor_cast_proofs_are_refused() {
    let text = data_type("TEXT");
    let to_text = Some(Conversion::Cast(&text));
    let constant = parse("'a'::text");
    let to_constant = Some(Conversion::Constant(&constant));
    for (sql, elements) in [
        ("o @> ARRAY['a', 'b']::text[]", vec![to_text]),
        ("o @> ARRAY[x]::text[]", vec![to_constant]),
    ] {
        let declared = parse(sql);
        let context = Evidence {
            constructors: vec![(operands(&declared).1, Some(elements.as_slice()))],
            ..Evidence::empty(&declared)
        };
        assert!(matches!(
            normalize(&context),
            Err(CanonicalizeError::Unsupported(_))
        ));
    }
}
