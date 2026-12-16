extern crate alloc;

use alloc::borrow::Cow;
use core::hint::black_box;

use criterion::{BenchmarkId, Criterion, criterion_group, criterion_main};
use sql_values::postgres::BuiltinType;
use sqlparser::ast::{BinaryOperator, DataType, Expr, Function, Ident, SetExpr, Statement};
use sqlparser::dialect::PostgreSqlDialect;
use sqlparser::parser::Parser;
use sqlparser_canonicalize::{
    CanonicalizeError, Canonicalizer, SemanticContext, Site, hash_canonical,
};
use sqlparser_expr_eval::{
    ArrayCoercions, Builtin, CallCoercions, Callee, CalleeKind, Coercion, CoercionStep, Context,
    Evaluation, MembershipCoercions, MembershipElement, NullInput, NullResult, OperatorCoercions,
    OperatorDescription, Resolved, Type, Volatility,
};

/// One case per predicate shape, so a regression names the shape that caused it.
const CORPUS: &[(&str, &str)] = &[
    ("no_filter", "SELECT * FROM t"),
    ("comparison", "SELECT * FROM t WHERE age > 18"),
    ("and_pair", "SELECT * FROM t WHERE a = 1 AND b = 2"),
    ("or_triple", "SELECT * FROM t WHERE a = 1 OR b = 2 OR c = 3"),
    ("in_small", "SELECT * FROM t WHERE x IN (3, 1, 2)"),
    ("between", "SELECT * FROM t WHERE age BETWEEN 18 AND 65"),
    ("like", "SELECT * FROM t WHERE name LIKE 'A%'"),
    (
        "quoted_identifier",
        "SELECT * FROM t WHERE \"Status\" = 'paid'",
    ),
    (
        "in_subquery",
        "SELECT * FROM t WHERE x IN (SELECT id FROM m WHERE owner = 'a')",
    ),
    ("aggregate", "SELECT SUM(amount) FROM t WHERE amount > 10"),
    (
        "group_by_having",
        "SELECT region, SUM(amount) FROM orders WHERE active = TRUE GROUP BY region HAVING COUNT(*) > 2",
    ),
    (
        "type_keywords",
        "SELECT * FROM t WHERE a::INT = b::INTEGER AND c::CHAR = d::CHARACTER(1) AND e::DECIMAL(8,2) = f::NUMERIC(8,2) AND g::FLOAT(24) = h::REAL",
    ),
    (
        "type_temporal",
        "SELECT * FROM t WHERE a::TIMESTAMP(3) = b::TIMESTAMP(3) WITHOUT TIME ZONE AND c::TIME = d::TIME WITHOUT TIME ZONE AND e::TIMESTAMP(6) WITH TIME ZONE = f::TIMESTAMP(6) WITH TIME ZONE",
    ),
    (
        "type_arrays",
        "SELECT * FROM t WHERE a::INT[][] = b::INTEGER[] AND c::VARCHAR(8)[] = d::CHARACTER VARYING(8)[] AND e::BIT[] = f::BIT(1)[]",
    ),
];

/// Sorting operands is the only super-linear work in the crate, so it gets the widest inputs.
fn wide_in_list(items: usize) -> String {
    let values: Vec<String> = (0..items).map(|item| (items - item).to_string()).collect();
    format!("SELECT * FROM t WHERE x IN ({})", values.join(", "))
}

/// Short names keep the widest chain within the crate's 8192-byte input limit.
fn long_boolean_chain(terms: usize) -> String {
    let predicates: Vec<String> = (0..terms)
        .map(|term| format!("c{:03} = {}", terms - term, term))
        .collect();
    format!("SELECT * FROM t WHERE {}", predicates.join(" AND "))
}

fn where_expr(sql: &str) -> sqlparser::ast::Expr {
    let statement = Parser::parse_sql(&PostgreSqlDialect {}, sql)
        .expect("benchmark SQL parses")
        .pop()
        .expect("benchmark SQL has one statement");
    let Statement::Query(query) = statement else {
        panic!("benchmark SQL is a query");
    };
    let SetExpr::Select(select) = *query.body else {
        panic!("benchmark SQL is a plain SELECT");
    };
    select.selection.expect("benchmark SQL has a WHERE clause")
}

fn shapes(c: &mut Criterion) {
    let dialect = PostgreSqlDialect {};
    let mut group = c.benchmark_group("normalize_sql");
    for (name, sql) in CORPUS {
        group.bench_function(*name, |b| {
            b.iter(|| {
                black_box(
                    Canonicalizer::new(&dialect)
                        .normalize_sql(black_box(sql))
                        .unwrap(),
                )
            });
        });
    }
    group.finish();
}

fn sorting(c: &mut Criterion) {
    let dialect = PostgreSqlDialect {};
    let mut group = c.benchmark_group("sorted_operands");
    for items in [8usize, 64, 512] {
        let sql = wide_in_list(items);
        group.bench_with_input(BenchmarkId::new("in_list", items), &sql, |b, sql| {
            b.iter(|| {
                black_box(
                    Canonicalizer::new(&dialect)
                        .normalize_sql(black_box(sql))
                        .unwrap(),
                )
            });
        });
        let sql = long_boolean_chain(items);
        group.bench_with_input(BenchmarkId::new("and_chain", items), &sql, |b, sql| {
            b.iter(|| {
                black_box(
                    Canonicalizer::new(&dialect)
                        .normalize_sql(black_box(sql))
                        .unwrap(),
                )
            });
        });
    }
    group.finish();
}

/// Separates the two costs `normalize_sql` pays: parsing the input, and the canonicalization
/// that follows, which includes parsing the canonical text back to prove it reads as itself.
fn entry_points(c: &mut Criterion) {
    let dialect = PostgreSqlDialect {};
    let sql = "SELECT * FROM t WHERE (a = 1 AND b = 2) OR (c = 3 AND d = 4) AND e IN (5, 6, 7)";
    let expr = where_expr(sql);
    let canonical = Canonicalizer::new(&dialect).normalize_sql(sql).unwrap();

    let mut group = c.benchmark_group("entry_points");
    group.bench_function("normalize_sql", |b| {
        b.iter(|| {
            black_box(
                Canonicalizer::new(&dialect)
                    .normalize_sql(black_box(sql))
                    .unwrap(),
            )
        });
    });
    group.bench_function("normalize_where_clause", |b| {
        b.iter(|| {
            black_box(
                Canonicalizer::new(&dialect)
                    .normalize_where_clause(Some(black_box(&expr)))
                    .unwrap(),
            )
        });
    });
    group.bench_function("parse_only", |b| {
        b.iter(|| black_box(Parser::parse_sql(&dialect, black_box(sql)).unwrap()));
    });
    group.bench_function("hash_canonical", |b| {
        b.iter(|| black_box(hash_canonical(black_box(&canonical))));
    });
    group.finish();
}

const SEMANTIC_CORPUS: &[(&str, &str)] = &[
    ("operator_conversion", "SELECT * FROM t WHERE s = 'a'"),
    ("in_list", "SELECT * FROM t WHERE s IN ('a', 'b')"),
    ("function_call", "SELECT * FROM t WHERE length('abc') = 3"),
    (
        "chain_implied_pair",
        "SELECT * FROM t WHERE x > 3 AND x > 5",
    ),
    (
        "chain_multiple_candidates",
        "SELECT * FROM t WHERE x > 3 AND x > 5 AND x > 4",
    ),
    (
        "chain_duplicate_then_implied",
        "SELECT * FROM t WHERE x > 3 AND x > 3 AND x > 5",
    ),
];

struct SemanticFixture<'expression> {
    root: &'expression Expr,
}

fn text_input() -> Coercion<(), ()> {
    Coercion {
        target: Type::Builtin(BuiltinType::Text),
        steps: vec![CoercionStep::LiteralInput {
            type_name: Type::Builtin(BuiltinType::Text),
        }],
    }
}

fn length_callee() -> Callee<()> {
    Callee::new(
        Some(Builtin::Length),
        NullInput::Strict,
        NullResult::OnlyOnNullInput,
        Volatility::Immutable,
        CalleeKind::Normal,
        Type::Builtin(BuiltinType::Integer),
        false,
        false,
        false,
        0,
    )
}

impl Context for SemanticFixture<'_> {
    type Reference = ();
    type Type = ();
    type Operator = BinaryOperator;
    type Function = ();
    type Cast = ();
    type OperatorFamily = ();
    type Error = CanonicalizeError;

    fn reference(&mut self, expression: &Expr) -> Result<Option<Resolved<(), ()>>, Self::Error> {
        if matches!(expression, Expr::Identifier(name) if name.value == "x") {
            return Ok(Some(Resolved {
                reference: (),
                evaluation: Evaluation::unknown(Type::Builtin(BuiltinType::Integer))
                    .with_raises(sqlparser_expr_eval::Raises::Never),
            }));
        }
        Ok(self.column_reference(expression)?.map(|_| Resolved {
            reference: (),
            evaluation: Evaluation::unknown(Type::Builtin(BuiltinType::Text)),
        }))
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<()>>, Self::Error> {
        let Expr::BinaryOp { left, .. } = self.root else {
            return Ok(Vec::new());
        };
        Ok(match left.as_ref() {
            Expr::Function(function) if core::ptr::eq(function, call) => vec![length_callee()],
            _ => Vec::new(),
        })
    }

    fn function(&mut self, _: &()) -> Result<Option<Callee<()>>, Self::Error> {
        Ok(Some(length_callee()))
    }

    fn operator(
        &mut self,
        operator: &BinaryOperator,
    ) -> Result<Option<OperatorDescription<BinaryOperator, (), (), ()>>, Self::Error> {
        Ok(Some(OperatorDescription::builtin(
            operator.clone(),
            Type::Builtin(BuiltinType::Boolean),
        )))
    }

    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<BinaryOperator, (), ()>>, Self::Error> {
        if let Expr::BinaryOp { left, op, .. } = expression
            && matches!(left.as_ref(), Expr::Identifier(name) if name.value == "x")
        {
            return Ok(Some(OperatorCoercions {
                operator: op.clone(),
                left: None,
                right: None,
            }));
        }
        if !core::ptr::eq(expression, self.root) {
            return Ok(None);
        }
        let Expr::BinaryOp { left, .. } = expression else {
            return Ok(None);
        };
        Ok(Some(OperatorCoercions {
            operator: BinaryOperator::Eq,
            left: None,
            right: matches!(left.as_ref(), Expr::Identifier(_)).then(text_input),
        }))
    }

    fn membership_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<MembershipCoercions<BinaryOperator, (), ()>>, Self::Error> {
        if !core::ptr::eq(expression, self.root) || !matches!(expression, Expr::In { .. }) {
            return Ok(None);
        }
        Ok(Some(MembershipCoercions {
            array: Some(ArrayCoercions {
                comparison: OperatorCoercions {
                    operator: BinaryOperator::Eq,
                    left: None,
                    right: None,
                },
                array: None,
            }),
            elements: vec![
                MembershipElement::Array(Some(text_input())),
                MembershipElement::Array(Some(text_input())),
            ],
        }))
    }

    fn call_resolution(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<sqlparser_expr_eval::CallResolution<(), (), ()>>, Self::Error> {
        let Expr::BinaryOp { left, .. } = self.root else {
            return Ok(None);
        };
        Ok(
            (core::ptr::eq(left.as_ref(), expression) && matches!(expression, Expr::Function(_)))
                .then(|| {
                    sqlparser_expr_eval::CallResolution::Function(CallCoercions {
                        parameters: None,
                        function: (),
                        arguments: vec![Some(text_input())],
                    })
                }),
        )
    }
}

impl SemanticContext for SemanticFixture<'_> {
    fn operator_spelling(
        &self,
        _: &Self::Operator,
    ) -> Result<Option<Cow<'_, sqlparser::ast::BinaryOperator>>, CanonicalizeError> {
        Ok(None)
    }

    fn column_reference(&self, occurrence: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError> {
        let column = match self.root {
            Expr::BinaryOp { left, .. } => left.as_ref(),
            Expr::In { expr, .. } => expr.as_ref(),
            _ => return Ok(None),
        };
        Ok(match column {
            Expr::Identifier(identifier) if core::ptr::eq(column, occurrence) => {
                Some(core::slice::from_ref(identifier))
            }
            _ => None,
        })
    }

    fn type_spelling(
        &self,
        data_type: &Type<()>,
    ) -> Result<Option<Cow<'_, DataType>>, CanonicalizeError> {
        Ok(match data_type {
            Type::Builtin(BuiltinType::Text) => Some(Cow::Owned(DataType::Text)),
            Type::Builtin(BuiltinType::Integer) => Some(Cow::Owned(DataType::Integer(None))),
            Type::Builtin(BuiltinType::Boolean) => Some(Cow::Owned(DataType::Boolean)),
            _ => None,
        })
    }

    fn stores_constant(&self, _: &Expr) -> Result<bool, CanonicalizeError> {
        Ok(false)
    }
}

fn semantic(criterion: &mut Criterion) {
    let dialect = PostgreSqlDialect {};
    let canonicalizer = Canonicalizer::new(&dialect);
    let mut group = criterion.benchmark_group("semantic");
    for (name, sql) in SEMANTIC_CORPUS {
        let expression = where_expr(sql);
        let mut context = SemanticFixture { root: &expression };
        group.bench_function(*name, |benchmark| {
            benchmark.iter(|| {
                let canonical = canonicalizer
                    .normalize_with_context(
                        black_box(&expression),
                        black_box(&mut context),
                        Site::Filter,
                    )
                    .unwrap();
                black_box(canonical.hash())
            });
        });
    }
    group.finish();
}

criterion_group!(benches, shapes, sorting, entry_points, semantic);
criterion_main!(benches);
