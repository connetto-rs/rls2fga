//! A `char(n)` cell arrives blank-padded, and a guard on it replays as `PostgreSQL` compares
//! it: ignoring trailing blanks, except against a value compared as `text`.

use rls2fga::types::{records_from_row, ConfidenceLevel, RecordDerivation, RecordDescription};

use crate::support::footgun::{db_of, translator};
use crate::support::row;

const EQUALITY: &str = "code = 'ab'";
const LEADING_BLANK: &str = "code = ' ab'";
const VARCHAR_ARRAY: &str = "code = ANY (ARRAY['ab '::varchar, 'x'])";
const MIXED_ARRAY: &str = "code = ANY (ARRAY['x'::char(2), 'ab '::varchar])";
const TEXT_ARRAY: &str = "code = ANY (ARRAY['ab ', 'x']::text[])";
const ARRAY: &str = "code = ANY (ARRAY['ab', 'x'])";
const BPCHAR_EQUALITY: &str = "code = 'ab'::bpchar";
const BPCHAR_ARRAY: &str = "code = ANY (ARRAY['ab '::bpchar, 'x'::bpchar])";

fn literal_schema(column_type: &str, clause: &str) -> String {
    format!(
        "CREATE TABLE public.docs(id TEXT PRIMARY KEY, code {column_type});
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY docs_sel ON docs FOR SELECT USING ({clause});"
    )
}

/// The record description of the gate on a `code` column of `column_type`.
fn gate_description_on(column_type: &str, clause: &str) -> RecordDescription {
    let schema = literal_schema(column_type, clause);
    let outputs = db_of(&schema)
        .translate(&translator(ConfidenceLevel::B))
        .expect("translation should plan")
        .outputs_accepting_gaps();
    let description = outputs
        .tuple_queries()
        .iter()
        .find(|query| query.sql.contains("\"code\""))
        .and_then(|query| query.description.clone())
        .unwrap_or_else(|| panic!("`{clause}` on {column_type} opens a described gate"));
    assert!(
        matches!(description.derivation, RecordDerivation::FromRow { .. }),
        "the row alone decides `{clause}` on {column_type}"
    );
    description
}

/// Which of the padded cells `clause` admits, each as `to_jsonb` prints a `char(4)` value.
fn admitted(clause: &str, cells: &[&'static str]) -> Vec<&'static str> {
    admitted_on("CHAR(4)", clause, cells)
}

/// Which of `cells` the gate `clause` on a `code` column of `column_type` admits.
fn admitted_on(column_type: &str, clause: &str, cells: &[&'static str]) -> Vec<&'static str> {
    let description = gate_description_on(column_type, clause);
    cells
        .iter()
        .copied()
        .filter(|cell| {
            let records = records_from_row(&description, &row(&[("id", "d"), ("code", cell)]))
                .unwrap_or_else(|error| {
                    panic!("`{clause}` on {column_type} `{cell:?}`: {error:?}")
                });
            !records.is_empty()
        })
        .collect()
}

/// `'ab'`, `' ab'`, `'ab' || chr(9)` and `''` stored in a `char(4)` column.
const CELLS: &[&str] = &["ab  ", " ab ", "ab\t ", "    "];

#[test]
fn an_equality_ignores_the_trailing_blanks_on_both_sides() {
    assert_eq!(admitted(EQUALITY, CELLS), ["ab  "]);
    assert_eq!(admitted("code = 'ab   '", CELLS), ["ab  "]);
    assert_eq!(admitted("'ab' = code", CELLS), ["ab  "]);
    assert_eq!(admitted("code = 'ab'::varchar", CELLS), ["ab  "]);
    assert_eq!(admitted("code = 'ab '::varchar(5)", CELLS), ["ab  "]);
    assert_eq!(admitted("code = 'ab'::char(3)", CELLS), ["ab  "]);
}

#[test]
fn leading_blanks_and_tabs_still_count() {
    assert_eq!(admitted(LEADING_BLANK, CELLS), [" ab "]);
    assert_eq!(admitted("code = 'ab\t'", CELLS), ["ab\t "]);
    assert_eq!(admitted("code = ''", CELLS), ["    "]);
}

#[test]
fn an_inequality_is_the_equality_negated() {
    assert_eq!(admitted("code <> 'ab '", CELLS), [" ab ", "ab\t ", "    "]);
}

#[test]
fn a_value_compared_as_text_keeps_its_trailing_blanks() {
    assert_eq!(admitted("code = 'ab'::text", CELLS), ["ab  "]);
    assert_eq!(admitted("code = 'ab '::text", CELLS), Vec::<&str>::new());
    assert_eq!(admitted("code <> 'ab '::text", CELLS), CELLS);
    assert_eq!(admitted("'ab '::text <> code", CELLS), CELLS);
    assert_eq!(admitted("code::text <> 'ab '", CELLS), CELLS);
    assert_eq!(admitted("code::varchar <> 'ab '", CELLS), CELLS);
}

#[test]
fn a_list_compares_every_item_as_char() {
    assert_eq!(admitted("code IN ('ab ', 'x'::text)", CELLS), ["ab  "]);
    assert_eq!(
        admitted("code IN ('ab '::text, 'x'::text)", CELLS),
        ["ab  "]
    );
    assert_eq!(
        admitted("code IN ('ab '::text, 'ab '::text)", CELLS),
        ["ab  "]
    );
    assert_eq!(admitted("code IN ('ab '::text)", CELLS), Vec::<&str>::new());
    assert_eq!(
        admitted("code::text IN ('ab ', 'x')", CELLS),
        Vec::<&str>::new()
    );
}

#[test]
fn an_array_compares_as_its_own_element_type() {
    assert_eq!(
        admitted("code = ANY (ARRAY['ab ', 'x'])", CELLS),
        Vec::<&str>::new()
    );
    assert_eq!(admitted(VARCHAR_ARRAY, CELLS), ["ab  "]);
    assert_eq!(
        admitted("code = ANY (ARRAY['ab '::char(3), 'x'])", CELLS),
        ["ab  "]
    );
    assert_eq!(admitted(MIXED_ARRAY, CELLS), ["ab  "]);
    assert_eq!(admitted(TEXT_ARRAY, CELLS), Vec::<&str>::new());
    assert_eq!(admitted(ARRAY, CELLS), ["ab  "]);
}

#[test]
fn proved_character_arrays_have_identical_outputs() {
    const TEXT_ARRAY_CAST_CHAINS: [&str; 2] = [
        "code = ANY (ARRAY['ab '::varchar::text, 'x'])",
        "code = ANY (ARRAY['ab '::text::varchar::text, 'x'])",
    ];

    let stored = literal_outputs("CHAR(4)", BPCHAR_ARRAY);
    for written in [VARCHAR_ARRAY, MIXED_ARRAY] {
        assert_eq!(literal_outputs("CHAR(4)", written), stored, "{written}");
    }
    for written in TEXT_ARRAY_CAST_CHAINS {
        assert_eq!(
            literal_outputs("CHAR(4)", written),
            literal_outputs("CHAR(4)", TEXT_ARRAY),
            "{written}",
        );
        assert_ne!(literal_outputs("CHAR(4)", written), stored, "{written}");
        assert_eq!(admitted(written, CELLS), Vec::<&str>::new(), "{written}");
    }
}

#[test]
fn explicit_array_casts_preserve_element_values() {
    const BPCHAR_ARRAY_CASTS: [&str; 2] = [
        "code = ANY (ARRAY['ab '::text, 'x'::text]::bpchar[])",
        "code = ANY (ARRAY['ab '::text, 'x'::text]::varchar[]::bpchar[])",
    ];

    for clause in BPCHAR_ARRAY_CASTS {
        assert_eq!(admitted(clause, CELLS), ["ab  "], "{clause}");
        assert_eq!(
            literal_outputs("CHAR(4)", clause),
            literal_outputs("CHAR(4)", BPCHAR_ARRAY),
            "{clause}",
        );
    }
    assert_eq!(
        admitted(
            "code = ANY (ARRAY['ab  '::text]::char(1)[])",
            &["a   ", "ab  "]
        ),
        ["a   "],
    );
}

/// `pg_policies` and `pg_dump` print every literal compared with a `char(n)` column cast to
/// the unbounded `bpchar`, which keeps the literal's own blanks and compares as `char`.
#[test]
fn a_literal_printed_as_bpchar_compares_as_char() {
    assert_eq!(admitted(BPCHAR_EQUALITY, CELLS), ["ab  "]);
    assert_eq!(admitted("code = 'ab   '::bpchar", CELLS), ["ab  "]);
    assert_eq!(admitted("'ab '::bpchar = code", CELLS), ["ab  "]);
    assert_eq!(admitted("code = ' ab'::bpchar", CELLS), [" ab "]);
    assert_eq!(
        admitted("code <> 'ab '::bpchar", CELLS),
        [" ab ", "ab\t ", "    "]
    );
    assert_eq!(admitted("(code = 'ab'::bpchar)", CELLS), ["ab  "]);
    assert_eq!(admitted(BPCHAR_ARRAY, CELLS), ["ab  "]);
    assert_eq!(
        admitted("code IN ('ab '::bpchar, 'x'::bpchar)", CELLS),
        ["ab  "]
    );
    assert_eq!(
        admitted("code = ('ab'::character varying)::bpchar", CELLS),
        ["ab  "]
    );
    assert_eq!(admitted("code = 'ab '::bpchar::text", CELLS), ["ab  "]);
    assert_eq!(
        admitted("code = 'ab  x'::bpchar::text", CELLS),
        Vec::<&str>::new()
    );
    assert_eq!(
        admitted("code = 'ab'::character", CELLS),
        Vec::<&str>::new()
    );
    assert_eq!(admitted("code = 'abcd'::bpchar(2)", CELLS), ["ab  "]);
    assert_eq!(
        admitted("code = 'ab '::pg_catalog.bpchar(3)", CELLS),
        ["ab  "]
    );
}

fn literal_outputs(column_type: &str, clause: &str) -> (String, String, String, String) {
    let schema = literal_schema(column_type, clause);
    let outputs = db_of(&schema)
        .translate(&translator(ConfidenceLevel::B))
        .expect("translation should plan")
        .outputs_accepting_gaps();
    (
        outputs.model(),
        serde_json::to_string(&outputs.json_model()).expect("model serializes"),
        format!("{:?}", outputs.tuple_queries()),
        format!("{:?}", outputs.notes()),
    )
}

#[test]
fn proved_bpchar_literals_have_identical_outputs() {
    const PROVED_BPCHAR: [(&str, &str); 4] = [
        ("code = 'ab '", BPCHAR_EQUALITY),
        ("'ab ' = code", "'ab'::bpchar = code"),
        (
            "code IN ('ab ', 'x ')",
            "code IN ('ab'::bpchar, 'x'::bpchar)",
        ),
        (
            "code BETWEEN 'ab ' AND 'x '",
            "code BETWEEN 'ab'::bpchar AND 'x'::bpchar",
        ),
    ];

    for (written, stored) in PROVED_BPCHAR {
        assert_eq!(
            literal_outputs("CHAR(4)", written),
            literal_outputs("CHAR(4)", stored),
            "{written}"
        );
    }
    assert_ne!(
        literal_outputs("CHAR(4)", LEADING_BLANK),
        literal_outputs("CHAR(4)", EQUALITY)
    );
    assert_ne!(
        literal_outputs("TEXT", PROVED_BPCHAR[0].0),
        literal_outputs("TEXT", EQUALITY)
    );
}

#[test]
fn proved_timestamptz_instants_have_identical_outputs() {
    const EQUIVALENT_INSTANTS: [&str; 3] = [
        "code > '2026-01-01 14:00:00+14'",
        "code > '2026-01-01 00:00:00+00'::timestamptz",
        "code > '2026-01-01 14:00:00+14'::timestamptz",
    ];

    let instant = literal_outputs("TIMESTAMPTZ", "code > '2026-01-01 00:00:00+00'");
    for clause in EQUIVALENT_INSTANTS {
        assert_eq!(instant, literal_outputs("TIMESTAMPTZ", clause), "{clause}");
    }
    assert_ne!(
        instant,
        literal_outputs("TIMESTAMPTZ", "code > '2026-01-01 00:00:00+14'")
    );
    assert_ne!(
        literal_outputs("TEXT", "code = '2026-01-01 00:00:00+00'"),
        literal_outputs("TEXT", "code = '2026-01-01 14:00:00+14'")
    );
}

/// The national spellings are `char(n)` and `varchar(n)` under another name, so the fixed
/// ones drop their padding and the varying ones keep every blank, as on `PostgreSQL` 18.6.
#[test]
fn the_national_spellings_compare_as_char_and_varchar() {
    for column_type in ["NATIONAL CHARACTER(4)", "NATIONAL CHAR(4)", "NCHAR(4)"] {
        assert_eq!(
            admitted_on(column_type, "code = 'ab '", CELLS),
            ["ab  "],
            "{column_type} pads"
        );
        assert_eq!(
            admitted_on(column_type, "code <> 'ab '", CELLS),
            [" ab ", "ab\t ", "    "],
            "{column_type} pads"
        );
    }
    for column_type in [
        "NATIONAL CHARACTER VARYING(4)",
        "NATIONAL CHAR VARYING(4)",
        "NCHAR VARYING(4)",
    ] {
        assert_eq!(
            admitted_on(column_type, "code = 'ab '", &["ab", " ab", "ab "]),
            ["ab "],
            "{column_type} keeps every blank"
        );
    }
}
