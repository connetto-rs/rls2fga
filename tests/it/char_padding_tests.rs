//! A `char(n)` cell arrives blank-padded, and a guard on it replays as `PostgreSQL` compares
//! it: ignoring trailing blanks, except against a value compared as `text`.

use rls2fga::types::{records_from_row, ConfidenceLevel, RecordDerivation, RecordDescription};

use crate::support::footgun::{db_of, translator};
use crate::support::row;

const EQUALITY: &str = "code = 'ab'";
const PADDED_EQUALITY: &str = "code = 'ab   '";
const REVERSED_EQUALITY: &str = "'ab' = code";
const VARCHAR_EQUALITY: &str = "code = 'ab'::varchar";
const BOUNDED_VARCHAR_EQUALITY: &str = "code = 'ab '::varchar(5)";
const CHAR_EQUALITY: &str = "code = 'ab'::char(3)";
const LEADING_BLANK: &str = "code = ' ab'";
const TAB: &str = "code = 'ab\t'";
const EMPTY: &str = "code = ''";
const INEQUALITY: &str = "code <> 'ab '";
const TEXT_EQUALITY: &str = "code = 'ab'::text";
const PADDED_TEXT_EQUALITY: &str = "code = 'ab '::text";
const TEXT_INEQUALITY: &str = "code <> 'ab '::text";
const REVERSED_TEXT_INEQUALITY: &str = "'ab '::text <> code";
const TEXT_COLUMN_INEQUALITY: &str = "code::text <> 'ab '";
const VARCHAR_COLUMN_INEQUALITY: &str = "code::varchar <> 'ab '";
const MIXED_LIST: &str = "code IN ('ab ', 'x'::text)";
const TEXT_LIST: &str = "code IN ('ab '::text, 'x'::text)";
const REPEATED_TEXT_LIST: &str = "code IN ('ab '::text, 'ab '::text)";
const SINGLE_TEXT_LIST: &str = "code IN ('ab '::text)";
const TEXT_COLUMN_LIST: &str = "code::text IN ('ab ', 'x')";
const PADDED_ARRAY: &str = "code = ANY (ARRAY['ab ', 'x'])";
const VARCHAR_ARRAY: &str = "code = ANY (ARRAY['ab '::varchar, 'x'])";
const CHAR_ARRAY: &str = "code = ANY (ARRAY['ab '::char(3), 'x'])";
const MIXED_ARRAY: &str = "code = ANY (ARRAY['x'::char(2), 'ab '::varchar])";
const TEXT_ARRAY: &str = "code = ANY (ARRAY['ab ', 'x']::text[])";
const ARRAY: &str = "code = ANY (ARRAY['ab', 'x'])";
const TEXT_ARRAY_CAST_CHAINS: [&str; 2] = [
    "code = ANY (ARRAY['ab '::varchar::text, 'x'])",
    "code = ANY (ARRAY['ab '::text::varchar::text, 'x'])",
];
const BPCHAR_ARRAY_CASTS: [&str; 2] = [
    "code = ANY (ARRAY['ab '::text, 'x'::text]::bpchar[])",
    "code = ANY (ARRAY['ab '::text, 'x'::text]::varchar[]::bpchar[])",
];
const TRUNCATED_ARRAY_CAST: &str = "code = ANY (ARRAY['ab  '::text]::char(1)[])";
const BPCHAR_EQUALITY: &str = "code = 'ab'::bpchar";
const PADDED_BPCHAR_EQUALITY: &str = "code = 'ab   '::bpchar";
const REVERSED_BPCHAR_EQUALITY: &str = "'ab '::bpchar = code";
const BPCHAR_LEADING_BLANK: &str = "code = ' ab'::bpchar";
const BPCHAR_INEQUALITY: &str = "code <> 'ab '::bpchar";
const PARENTHESIZED_BPCHAR: &str = "(code = 'ab'::bpchar)";
const BPCHAR_ARRAY: &str = "code = ANY (ARRAY['ab '::bpchar, 'x'::bpchar])";
const BPCHAR_LIST: &str = "code IN ('ab '::bpchar, 'x'::bpchar)";
const VARCHAR_BPCHAR: &str = "code = ('ab'::character varying)::bpchar";
const BPCHAR_TEXT: &str = "code = 'ab '::bpchar::text";
const BPCHAR_TEXT_INTERNAL_BLANKS: &str = "code = 'ab  x'::bpchar::text";
const DEFAULT_CHARACTER: &str = "code = 'ab'::character";
const TRUNCATED_BPCHAR: &str = "code = 'abcd'::bpchar(2)";
const QUALIFIED_BPCHAR: &str = "code = 'ab '::pg_catalog.bpchar(3)";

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
const UTC_INSTANT: &str = "code > '2026-01-01 00:00:00+00'";
const EQUIVALENT_INSTANTS: [&str; 3] = [
    "code > '2026-01-01 14:00:00+14'",
    "code > '2026-01-01 00:00:00+00'::timestamptz",
    "code > '2026-01-01 14:00:00+14'::timestamptz",
];
const OTHER_INSTANT: &str = "code > '2026-01-01 00:00:00+14'";
const UTC_TEXT: &str = "code = '2026-01-01 00:00:00+00'";
const OFFSET_TEXT: &str = "code = '2026-01-01 14:00:00+14'";

fn gate_schema(clause: &str) -> String {
    format!(
        "CREATE TABLE public.docs(id TEXT PRIMARY KEY, code CHAR(4));\n\
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY docs_sel ON docs FOR SELECT USING ({clause});\n"
    )
}

fn literal_schema(column_type: &str, clause: &str) -> String {
    format!(
        "CREATE TABLE public.docs(id TEXT PRIMARY KEY, code {column_type});
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
         CREATE POLICY docs_sel ON docs FOR SELECT USING ({clause});"
    )
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<crate::support::catalog::CatalogCase> {
    let gates = [
        EQUALITY,
        PADDED_EQUALITY,
        REVERSED_EQUALITY,
        VARCHAR_EQUALITY,
        BOUNDED_VARCHAR_EQUALITY,
        CHAR_EQUALITY,
        LEADING_BLANK,
        TAB,
        EMPTY,
        INEQUALITY,
        TEXT_EQUALITY,
        PADDED_TEXT_EQUALITY,
        TEXT_INEQUALITY,
        REVERSED_TEXT_INEQUALITY,
        TEXT_COLUMN_INEQUALITY,
        VARCHAR_COLUMN_INEQUALITY,
        MIXED_LIST,
        TEXT_LIST,
        REPEATED_TEXT_LIST,
        SINGLE_TEXT_LIST,
        TEXT_COLUMN_LIST,
        PADDED_ARRAY,
        VARCHAR_ARRAY,
        CHAR_ARRAY,
        MIXED_ARRAY,
        TEXT_ARRAY,
        ARRAY,
        BPCHAR_EQUALITY,
        PADDED_BPCHAR_EQUALITY,
        REVERSED_BPCHAR_EQUALITY,
        BPCHAR_LEADING_BLANK,
        BPCHAR_INEQUALITY,
        PARENTHESIZED_BPCHAR,
        BPCHAR_ARRAY,
        BPCHAR_LIST,
        VARCHAR_BPCHAR,
        BPCHAR_TEXT,
        BPCHAR_TEXT_INTERNAL_BLANKS,
        DEFAULT_CHARACTER,
        TRUNCATED_BPCHAR,
        QUALIFIED_BPCHAR,
        TRUNCATED_ARRAY_CAST,
    ]
    .into_iter()
    .chain(TEXT_ARRAY_CAST_CHAINS)
    .chain(BPCHAR_ARRAY_CASTS)
    .map(|clause| (format!("gate/{clause}"), gate_schema(clause)));
    let proved = PROVED_BPCHAR
        .into_iter()
        .flat_map(|(written, stored)| [("CHAR(4)", written), ("CHAR(4)", stored)]);
    let instants = [UTC_INSTANT, OTHER_INSTANT]
        .into_iter()
        .chain(EQUIVALENT_INSTANTS)
        .map(|clause| ("TIMESTAMPTZ", clause));
    let distinct = [
        ("CHAR(4)", LEADING_BLANK),
        ("CHAR(4)", EQUALITY),
        ("TEXT", PROVED_BPCHAR[0].0),
        ("TEXT", EQUALITY),
        ("TEXT", UTC_TEXT),
        ("TEXT", OFFSET_TEXT),
    ];
    let literals = proved
        .chain(instants)
        .chain(distinct)
        .map(|(column_type, clause)| {
            (
                format!("literal/{column_type}/{clause}"),
                literal_schema(column_type, clause),
            )
        });
    gates
        .chain(literals)
        .map(|(name, schema)| crate::support::catalog::CatalogCase {
            name: format!("char_padding/{name}"),
            schema: format!("{}{schema}", crate::support::deployment::ROLES),
            translator: translator(ConfidenceLevel::B),
            session_time_zone: None,
        })
        .collect()
}

/// The record description of the gate on a `code` column of `column_type`.
fn gate_description_on(column_type: &str, clause: &str) -> RecordDescription {
    let schema = literal_schema(column_type, clause);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db_of(&schema))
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
    assert_eq!(admitted(PADDED_EQUALITY, CELLS), ["ab  "]);
    assert_eq!(admitted(REVERSED_EQUALITY, CELLS), ["ab  "]);
    assert_eq!(admitted(VARCHAR_EQUALITY, CELLS), ["ab  "]);
    assert_eq!(admitted(BOUNDED_VARCHAR_EQUALITY, CELLS), ["ab  "]);
    assert_eq!(admitted(CHAR_EQUALITY, CELLS), ["ab  "]);
}

#[test]
fn leading_blanks_and_tabs_still_count() {
    assert_eq!(admitted(LEADING_BLANK, CELLS), [" ab "]);
    assert_eq!(admitted(TAB, CELLS), ["ab\t "]);
    assert_eq!(admitted(EMPTY, CELLS), ["    "]);
}

#[test]
fn an_inequality_is_the_equality_negated() {
    assert_eq!(admitted(INEQUALITY, CELLS), [" ab ", "ab\t ", "    "]);
}

#[test]
fn a_value_compared_as_text_keeps_its_trailing_blanks() {
    assert_eq!(admitted(TEXT_EQUALITY, CELLS), ["ab  "]);
    assert_eq!(admitted(PADDED_TEXT_EQUALITY, CELLS), Vec::<&str>::new());
    assert_eq!(admitted(TEXT_INEQUALITY, CELLS), CELLS);
    assert_eq!(admitted(REVERSED_TEXT_INEQUALITY, CELLS), CELLS);
    assert_eq!(admitted(TEXT_COLUMN_INEQUALITY, CELLS), CELLS);
    assert_eq!(admitted(VARCHAR_COLUMN_INEQUALITY, CELLS), CELLS);
}

#[test]
fn a_list_compares_every_item_as_char() {
    assert_eq!(admitted(MIXED_LIST, CELLS), ["ab  "]);
    assert_eq!(admitted(TEXT_LIST, CELLS), ["ab  "]);
    assert_eq!(admitted(REPEATED_TEXT_LIST, CELLS), ["ab  "]);
    assert_eq!(admitted(SINGLE_TEXT_LIST, CELLS), Vec::<&str>::new());
    assert_eq!(admitted(TEXT_COLUMN_LIST, CELLS), Vec::<&str>::new());
}

#[test]
fn an_array_compares_as_its_own_element_type() {
    assert_eq!(admitted(PADDED_ARRAY, CELLS), Vec::<&str>::new());
    assert_eq!(admitted(VARCHAR_ARRAY, CELLS), ["ab  "]);
    assert_eq!(admitted(CHAR_ARRAY, CELLS), ["ab  "]);
    assert_eq!(admitted(MIXED_ARRAY, CELLS), ["ab  "]);
    assert_eq!(admitted(TEXT_ARRAY, CELLS), Vec::<&str>::new());
    assert_eq!(admitted(ARRAY, CELLS), ["ab  "]);
}

#[test]
fn proved_character_arrays_have_identical_outputs() {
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
    for clause in BPCHAR_ARRAY_CASTS {
        assert_eq!(admitted(clause, CELLS), ["ab  "], "{clause}");
        assert_eq!(
            literal_outputs("CHAR(4)", clause),
            literal_outputs("CHAR(4)", BPCHAR_ARRAY),
            "{clause}",
        );
    }
    assert_eq!(admitted(TRUNCATED_ARRAY_CAST, &["a   ", "ab  "]), ["a   "],);
}

/// `pg_policies` and `pg_dump` print every literal compared with a `char(n)` column cast to
/// the unbounded `bpchar`, which keeps the literal's own blanks and compares as `char`.
#[test]
fn a_literal_printed_as_bpchar_compares_as_char() {
    assert_eq!(admitted(BPCHAR_EQUALITY, CELLS), ["ab  "]);
    assert_eq!(admitted(PADDED_BPCHAR_EQUALITY, CELLS), ["ab  "]);
    assert_eq!(admitted(REVERSED_BPCHAR_EQUALITY, CELLS), ["ab  "]);
    assert_eq!(admitted(BPCHAR_LEADING_BLANK, CELLS), [" ab "]);
    assert_eq!(
        admitted(BPCHAR_INEQUALITY, CELLS),
        [" ab ", "ab\t ", "    "]
    );
    assert_eq!(admitted(PARENTHESIZED_BPCHAR, CELLS), ["ab  "]);
    assert_eq!(admitted(BPCHAR_ARRAY, CELLS), ["ab  "]);
    assert_eq!(admitted(BPCHAR_LIST, CELLS), ["ab  "]);
    assert_eq!(admitted(VARCHAR_BPCHAR, CELLS), ["ab  "]);
    assert_eq!(admitted(BPCHAR_TEXT, CELLS), ["ab  "]);
    assert_eq!(
        admitted(BPCHAR_TEXT_INTERNAL_BLANKS, CELLS),
        Vec::<&str>::new()
    );
    assert_eq!(admitted(DEFAULT_CHARACTER, CELLS), Vec::<&str>::new());
    assert_eq!(admitted(TRUNCATED_BPCHAR, CELLS), ["ab  "]);
    assert_eq!(admitted(QUALIFIED_BPCHAR, CELLS), ["ab  "]);
}

fn literal_outputs(column_type: &str, clause: &str) -> (String, String, String, String) {
    let schema = literal_schema(column_type, clause);
    let outputs = translator(ConfidenceLevel::B)
        .translate(&db_of(&schema))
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
    let instant = literal_outputs("TIMESTAMPTZ", UTC_INSTANT);
    for clause in EQUIVALENT_INSTANTS {
        assert_eq!(instant, literal_outputs("TIMESTAMPTZ", clause), "{clause}");
    }
    assert_ne!(instant, literal_outputs("TIMESTAMPTZ", OTHER_INSTANT));
    assert_ne!(
        literal_outputs("TEXT", UTC_TEXT),
        literal_outputs("TEXT", OFFSET_TEXT)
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
