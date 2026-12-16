#![no_main]

#[path = "../../tests/oracle/mod.rs"]
mod oracle;

use libfuzzer_sys::fuzz_target;
use sqlparser::ast::{SetExpr, Statement};
use sqlparser::dialect::{
    AnsiDialect, Dialect, GenericDialect, MySqlDialect, PostgreSqlDialect, SQLiteDialect,
};
use sqlparser::parser::Parser;
use sqlparser_canonicalize::{Canonicalizer, EvalDialect};

fn dialect(selector: u8) -> &'static dyn Dialect {
    match selector % 5 {
        0 => &PostgreSqlDialect {},
        1 => &MySqlDialect {},
        2 => &SQLiteDialect {},
        3 => &GenericDialect {},
        _ => &AnsiDialect {},
    }
}

fuzz_target!(|data: &[u8]| {
    let [parse_selector, verify_selector, sql @ ..] = data else {
        return;
    };
    let Ok(predicate) = core::str::from_utf8(sql) else {
        return;
    };
    let parse_dialect = dialect(*parse_selector);
    // The verification dialect is chosen independently, because the public entry point takes
    // it from the caller and nothing forces it to be the one that parsed the expression.
    let same_dialect = parse_selector % 5 == verify_selector % 5;
    match verify_selector % 5 {
        0 => verify(predicate, parse_dialect, &PostgreSqlDialect {}, same_dialect),
        1 => verify(predicate, parse_dialect, &MySqlDialect {}, same_dialect),
        2 => verify(predicate, parse_dialect, &SQLiteDialect {}, same_dialect),
        3 => verify(predicate, parse_dialect, &GenericDialect {}, same_dialect),
        _ => verify(predicate, parse_dialect, &AnsiDialect {}, same_dialect),
    }
});

fn verify<D: Dialect + EvalDialect>(
    predicate: &str,
    parse_dialect: &dyn Dialect,
    verify_dialect: &D,
    same_dialect: bool,
) {
    let statement = format!("SELECT * FROM t WHERE {predicate}");
    let Ok(mut statements) = Parser::parse_sql(parse_dialect, &statement) else {
        return;
    };
    let Some(Statement::Query(query)) = statements.pop() else {
        return;
    };
    let SetExpr::Select(select) = *query.body else {
        return;
    };

    let Ok(canonical) =
        Canonicalizer::new(verify_dialect).normalize_where_clause(select.selection.as_ref())
    else {
        return;
    };
    // Accepted canonical text re-reads as one complete expression that re-normalises to itself.
    let expr = Parser::new(verify_dialect)
        .try_with_sql(&canonical)
        .and_then(|mut parser| parser.parse_expr())
        .expect("accepted canonical text must parse as one expression");
    // Parsed and read back by one dialect, the canonical text keeps the input's meaning.
    if same_dialect && let Some(input) = select.selection.as_ref()
    {
        let folding = oracle::Folding::of(verify_dialect);
        assert_eq!(
            oracle::meaning(&expr, folding),
            oracle::meaning(input, folding),
            "canonical text {canonical} means something other than the input"
        );
    }
    assert_eq!(
        Canonicalizer::new(verify_dialect)
            .normalize_where_clause(Some(&expr))
            .expect("accepted canonical text must re-normalise as itself"),
        canonical,
    );
    // The statement entry has envelope limits the clause entry lacks, so assert where it accepts.
    let replay = format!("SELECT * FROM t WHERE {canonical}");
    if let Ok(again) = Canonicalizer::new(verify_dialect).normalize_sql(&replay) {
        assert_eq!(
            again, canonical,
            "accepted canonical text must read back as itself"
        );
    }
}
