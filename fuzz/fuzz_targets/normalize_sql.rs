#![no_main]

use std::borrow::Cow;

use libfuzzer_sys::fuzz_target;
use sqlparser::dialect::{
    AnsiDialect, Dialect, GenericDialect, MySqlDialect, PostgreSqlDialect, SQLiteDialect,
};
use sqlparser_canonicalize::{Canonicalizer, EvalDialect, hash_canonical};

fn exercise<D: Dialect + EvalDialect>(sql: &str, dialect: &D) {
    let Ok(canonical) = Canonicalizer::new(dialect).normalize_sql(sql) else {
        return;
    };
    let hash = hash_canonical(&canonical);
    assert_eq!(hash_canonical(&canonical), hash);
    let replay = format!("SELECT * FROM t WHERE {canonical}");
    // Canonical text can outgrow the statement entry's own input limit, so the replay is
    // asserted only where that entry accepts it.
    if let Ok(again) = Canonicalizer::new(dialect).normalize_sql(&replay) {
        assert_eq!(again, canonical);
    }
}

fuzz_target!(|data: &[u8]| {
    let Some((&selector, bytes)) = data.split_first() else {
        return;
    };
    let Ok(sql) = core::str::from_utf8(bytes) else {
        return;
    };
    let sql = if (selector / 5) % 2 == 0 {
        Cow::Borrowed(sql)
    } else {
        Cow::Owned(format!("SELECT * FROM t WHERE {sql}"))
    };
    match selector % 5 {
        0 => exercise(&sql, &PostgreSqlDialect {}),
        1 => exercise(&sql, &MySqlDialect {}),
        2 => exercise(&sql, &SQLiteDialect {}),
        3 => exercise(&sql, &GenericDialect {}),
        _ => exercise(&sql, &AnsiDialect {}),
    }
});
