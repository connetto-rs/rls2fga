//! Guards comparing a `timestamptz` column with a `date` or `timestamp` literal.
//!
//! `PostgreSQL` stores such a literal as written and converts it to an instant in the
//! session `TimeZone` of each query, so the same policy admits different rows in different
//! zones. The literal becomes a condition parameter the checker computes per check with
//! [`Translation::clock_context`]. Every expected instant sits beside the answer
//! `PostgreSQL` 18.6 gives for it.

use rls2fga::translator::Translation;
use rls2fga::types::{ConfidenceLevel, TranslationNote};
use sql_values::postgres::{InputContext, PgTimeZone, PgTimestampTz};

use crate::support::footgun::{db_of, relation_definition, translation, translator};

const DATE_CAST: &str = "expires_at < '2026-01-01'::date";
const DATE_TYPED: &str = "expires_at < DATE '2026-01-01'";
const DATE_FUNCTION_CAST: &str = "expires_at < CAST('2026-01-01' AS date)";
const DATE_OFFSET: &str = "expires_at < '2026-01-01 12:00+05'::date";
const TIMESTAMP_CAST: &str = "expires_at < '2026-01-01 12:00'::timestamp";
const TIMESTAMP_FRACTION: &str = "expires_at = '2026-01-01 12:00:00.5'::timestamp";
const TIMESTAMP_TYPED: &str = "expires_at < TIMESTAMP '2026-01-01 12:00'";
const TIMESTAMP_OFFSET: &str = "expires_at < '2026-01-01 12:00+05'::timestamp";
const TIMESTAMP_ROUNDED: &str = "expires_at < '2026-01-01 23:00:00.6'::timestamp(0)";
const REVERSED_DATE: &str = "'2026-01-01'::date > expires_at";
const DATE_RANGE: &str = "expires_at BETWEEN '2026-01-01'::date AND '2026-02-01'::date";
const DATE_LIST: &str = "expires_at IN ('2026-01-01'::date, '2026-02-01'::date)";
const SPRING_DATE: &str = "expires_at < '2026-03-29'::date";
const ROME_SPRING: &str = "expires_at < '2026-03-29 02:30'::timestamp";
const ROME_AUTUMN: &str = "expires_at < '2026-10-25 02:30'::timestamp";
const NEW_YORK_SPRING: &str = "expires_at < '2026-03-08 02:30'::timestamp";
const NEW_YORK_AUTUMN: &str = "expires_at < '2026-11-01 01:30'::timestamp";
const DISTINCT_DATE: &str = "expires_at IS DISTINCT FROM '2026-01-01'::date";
const NOT_DISTINCT_DATE: &str = "expires_at IS NOT DISTINCT FROM '2026-01-01'::date";
const FAR_DATE: &str = "expires_at < '294277-01-01'::date";
const DISTINCT_FAR_DATE: &str = "expires_at IS DISTINCT FROM '294277-01-01'::date";
const INSTANT_OFFSET: &str = "expires_at < '2026-01-01 00:00+00'";
const INSTANT_ZONE: &str = "expires_at < '2026-01-01 12:00 Europe/Rome'";
const LOCAL_TIMESTAMP: &str = "starts_on < '2026-01-01 12:00'";
const LOCAL_DATE: &str = "due < '2026-01-01'";
const LOCAL_CAST_THRESHOLDS: [(&str, &str, &str); 2] = [
    (
        "expires_at < (TIMESTAMP '2026-01-01 12:34:56'::date)::timestamptz",
        "request_time_at_2026_01_01",
        "2025-12-31T23:00:00Z",
    ),
    (
        "expires_at < (TIMESTAMP '2026-01-01 23:00:00.6'::timestamp(0))::timestamptz",
        "request_time_at_2026_01_01_23_00_01",
        "2026-01-01T22:00:01Z",
    ),
];
const ZONED_PRECISION: &str = "expires_at < TIMESTAMP '2000-01-01 00:00:00.5'::timestamptz(0)";

#[cfg(all(not(target_os = "windows"), feature = "client"))]
pub(crate) fn catalog_cases() -> Vec<crate::support::catalog::CatalogCase> {
    [
        DATE_CAST,
        DATE_TYPED,
        DATE_FUNCTION_CAST,
        DATE_OFFSET,
        TIMESTAMP_CAST,
        TIMESTAMP_FRACTION,
        TIMESTAMP_TYPED,
        TIMESTAMP_OFFSET,
        TIMESTAMP_ROUNDED,
        REVERSED_DATE,
        DATE_RANGE,
        DATE_LIST,
        SPRING_DATE,
        ROME_SPRING,
        ROME_AUTUMN,
        NEW_YORK_SPRING,
        NEW_YORK_AUTUMN,
        DISTINCT_DATE,
        NOT_DISTINCT_DATE,
        FAR_DATE,
        DISTINCT_FAR_DATE,
        INSTANT_OFFSET,
        INSTANT_ZONE,
        LOCAL_TIMESTAMP,
        LOCAL_DATE,
        ZONED_PRECISION,
    ]
    .into_iter()
    .chain(
        LOCAL_CAST_THRESHOLDS
            .into_iter()
            .map(|(clause, _, _)| clause),
    )
    .map(|clause| crate::support::catalog::CatalogCase {
        name: format!("zoned_literal/{clause}"),
        schema: format!("{}{}", crate::support::deployment::ROLES, schema(clause)),
        translator: translator(ConfidenceLevel::B),
        session_time_zone: None,
    })
    .collect()
}

/// A table with one column of each kind a literal is compared with.
fn schema(clause: &str) -> String {
    format!(
        "CREATE TABLE docs(id UUID PRIMARY KEY, expires_at TIMESTAMPTZ, starts_on TIMESTAMP, \
         due DATE);\n\
         ALTER TABLE docs ENABLE ROW LEVEL SECURITY;\n\
         CREATE POLICY docs_sel ON docs FOR SELECT USING ({clause});\n"
    )
}

fn translated(clause: &str) -> Translation {
    translator(ConfidenceLevel::B)
        .translate(&db_of(&schema(clause)))
        .expect("translation should plan")
}

fn zone(name: &str) -> PgTimeZone {
    PgTimeZone::parse(name).expect("a zone PostgreSQL reads")
}

/// Any instant, since a literal's threshold does not read the clock.
fn request_time() -> PgTimestampTz {
    PgTimestampTz::parse("2026-06-15 12:00+00", InputContext::new()).expect("a valid instant")
}

/// Each spelling of a `date` or `timestamp` literal compares the row with a parameter named
/// after the local time, instead of a tuple filter the loader evaluates in its own zone.
#[test]
fn a_local_literal_against_an_instant_column_becomes_a_threshold() {
    for (clause, fragment, parameter) in [
        (
            DATE_CAST,
            "expires_at < request_time_at_2026_01_01",
            "request_time_at_2026_01_01",
        ),
        (
            DATE_TYPED,
            "expires_at < request_time_at_2026_01_01",
            "request_time_at_2026_01_01",
        ),
        (
            DATE_FUNCTION_CAST,
            "expires_at < request_time_at_2026_01_01",
            "request_time_at_2026_01_01",
        ),
        (
            DATE_OFFSET,
            "expires_at < request_time_at_2026_01_01",
            "request_time_at_2026_01_01",
        ),
        (
            TIMESTAMP_CAST,
            "expires_at < request_time_at_2026_01_01_12_00_00",
            "request_time_at_2026_01_01_12_00_00",
        ),
        (
            TIMESTAMP_FRACTION,
            "expires_at == request_time_at_2026_01_01_12_00_00_5",
            "request_time_at_2026_01_01_12_00_00_5",
        ),
        (
            TIMESTAMP_TYPED,
            "expires_at < request_time_at_2026_01_01_12_00_00",
            "request_time_at_2026_01_01_12_00_00",
        ),
        (
            TIMESTAMP_OFFSET,
            "expires_at < request_time_at_2026_01_01_12_00_00",
            "request_time_at_2026_01_01_12_00_00",
        ),
        (
            TIMESTAMP_ROUNDED,
            "expires_at < request_time_at_2026_01_01_23_00_01",
            "request_time_at_2026_01_01_23_00_01",
        ),
        (
            REVERSED_DATE,
            "expires_at < request_time_at_2026_01_01",
            "request_time_at_2026_01_01",
        ),
    ] {
        let (dsl, tuples) = translation(&schema(clause));
        assert!(
            dsl.contains(fragment),
            "`{clause}` must compare the row with `{parameter}`:\n{dsl}"
        );
        assert!(
            dsl.contains(&format!("{parameter}: timestamp")),
            "`{clause}` must declare `{parameter}`:\n{dsl}"
        );
        assert!(
            !tuples.contains("AND \"expires_at\" <") && !tuples.contains("AND \"expires_at\" ="),
            "`{clause}` must leave no filter the loader evaluates in its own zone:\n{tuples}"
        );
        assert!(
            tuples.contains("jsonb_build_object('expires_at', \"expires_at\")"),
            "the row's own value travels as context:\n{tuples}"
        );
        let translation = translated(clause);
        assert!(
            translation.notes().iter().any(|note| matches!(
                note,
                TranslationNote::CallerSuppliesConditionParameter { parameter: supplied, .. }
                    if supplied == parameter
            )),
            "the checker must be told to supply `{parameter}`: {:?}",
            translation.notes()
        );
    }
}

/// A range or a list of local literals is a comparison per bound or per value, as
/// `PostgreSQL` stores `BETWEEN` as two comparisons, each with its own threshold.
#[test]
fn a_range_or_a_list_of_local_literals_compares_each_value() {
    for (clause, fragments) in [
        (
            DATE_RANGE,
            &[
                "expires_at >= request_time_at_2026_01_01",
                "expires_at <= request_time_at_2026_02_01",
            ][..],
        ),
        (
            DATE_LIST,
            &[
                "expires_at == request_time_at_2026_01_01",
                "expires_at == request_time_at_2026_02_01",
            ],
        ),
    ] {
        let (dsl, _) = translation(&schema(clause));
        for fragment in fragments {
            assert!(
                dsl.contains(fragment),
                "`{clause}` must compare `{fragment}`:\n{dsl}"
            );
        }
        for (zone_name, january, february) in [
            ("UTC", "2026-01-01T00:00:00Z", "2026-02-01T00:00:00Z"),
            (
                "Europe/Rome",
                "2025-12-31T23:00:00Z",
                "2026-01-31T23:00:00Z",
            ),
        ] {
            let context = translated(clause)
                .clock_context(request_time(), &zone(zone_name))
                .expect("the thresholds are in range");
            for (parameter, expected) in [
                ("request_time_at_2026_01_01", january),
                ("request_time_at_2026_02_01", february),
            ] {
                assert_eq!(
                    context.get(parameter).and_then(serde_json::Value::as_str),
                    Some(expected),
                    "`{clause}` in {zone_name}"
                );
            }
        }
    }
}

/// The threshold is the instant the local time names in the request's zone, measured on
/// `PostgreSQL` 18.6 as `('<literal>')::timestamptz AT TIME ZONE 'UTC'` after `SET TIME
/// ZONE`, a skipped hour read an hour later.
#[test]
fn a_local_literal_threshold_is_the_instant_postgres_reads_in_the_request_zone() {
    for (clause, zone_name, parameter, expected) in [
        (
            DATE_CAST,
            "Europe/Rome",
            "request_time_at_2026_01_01",
            "2025-12-31T23:00:00Z",
        ),
        (
            DATE_CAST,
            "Pacific/Kiritimati",
            "request_time_at_2026_01_01",
            "2025-12-31T10:00:00Z",
        ),
        (
            DATE_CAST,
            "UTC",
            "request_time_at_2026_01_01",
            "2026-01-01T00:00:00Z",
        ),
        (
            DATE_CAST,
            "America/New_York",
            "request_time_at_2026_01_01",
            "2026-01-01T05:00:00Z",
        ),
        (
            SPRING_DATE,
            "Europe/Rome",
            "request_time_at_2026_03_29",
            "2026-03-28T23:00:00Z",
        ),
        (
            TIMESTAMP_CAST,
            "Pacific/Kiritimati",
            "request_time_at_2026_01_01_12_00_00",
            "2025-12-31T22:00:00Z",
        ),
        (
            ROME_SPRING,
            "Europe/Rome",
            "request_time_at_2026_03_29_02_30_00",
            "2026-03-29T01:30:00Z",
        ),
        (
            ROME_AUTUMN,
            "Europe/Rome",
            "request_time_at_2026_10_25_02_30_00",
            "2026-10-25T01:30:00Z",
        ),
        (
            NEW_YORK_SPRING,
            "America/New_York",
            "request_time_at_2026_03_08_02_30_00",
            "2026-03-08T07:30:00Z",
        ),
        (
            NEW_YORK_AUTUMN,
            "America/New_York",
            "request_time_at_2026_11_01_01_30_00",
            "2026-11-01T06:30:00Z",
        ),
        (
            TIMESTAMP_ROUNDED,
            "Europe/Rome",
            "request_time_at_2026_01_01_23_00_01",
            "2026-01-01T22:00:01Z",
        ),
    ] {
        let context = translated(clause)
            .clock_context(request_time(), &zone(zone_name))
            .expect("the threshold is in range");
        assert_eq!(
            context.get(parameter).and_then(serde_json::Value::as_str),
            Some(expected),
            "`{clause}` in {zone_name}: {context:?}"
        );
    }
}

#[test]
fn local_literal_casts_apply_before_the_request_zone() {
    for (clause, parameter, expected) in LOCAL_CAST_THRESHOLDS {
        let context = translated(clause)
            .clock_context(request_time(), &zone("Europe/Rome"))
            .expect("the threshold is in range");
        assert_eq!(
            context.get(parameter).and_then(serde_json::Value::as_str),
            Some(expected),
            "{clause}"
        );
    }
}

#[test]
fn precision_after_zone_conversion_is_not_applied_to_the_local_literal() {
    let outputs = translated(ZONED_PRECISION).outputs_accepting_gaps();
    assert_eq!(
        relation_definition(&outputs.model(), "docs", "can_select").as_deref(),
        Some("no_access")
    );
}

/// A null-safe comparison, which no threshold condition carries, and a literal with no value
/// here fall closed, and the report names why.
#[test]
fn a_local_literal_with_no_threshold_falls_closed_naming_why() {
    const NOT_AN_ORDERING: &str = "compares expires_at with a local time PostgreSQL converts \
                                   in the session TimeZone, which only an ordering or an \
                                   equality carries as a threshold";
    for (clause, reason) in [
        (
            DISTINCT_DATE,
            format!("expires_at IS DISTINCT FROM DATE '2026-01-01' {NOT_AN_ORDERING}"),
        ),
        (
            NOT_DISTINCT_DATE,
            format!("expires_at IS NOT DISTINCT FROM DATE '2026-01-01' {NOT_AN_ORDERING}"),
        ),
        (
            FAR_DATE,
            "'294277-01-01' as a date has no value rls2fga computes (date out of range for \
             timestamp)"
                .to_string(),
        ),
        (
            DISTINCT_FAR_DATE,
            "'294277-01-01' as a date has no value rls2fga computes (date out of range for \
             timestamp)"
                .to_string(),
        ),
    ] {
        let outputs = translated(clause).outputs_accepting_gaps();
        let dsl = outputs.model();
        assert_eq!(
            relation_definition(&dsl, "docs", "can_select").as_deref(),
            Some("no_access"),
            "`{clause}` must fall closed:\n{dsl}"
        );
        assert!(
            outputs.report().contains(&format!("Unknown: {reason}")),
            "`{clause}` must be refused naming why:\n{}",
            outputs.report()
        );
    }
}

/// A literal naming its instant, and a literal against a column with no zone, read alike
/// in every zone, so they stay filters on the row.
#[test]
fn a_literal_no_zone_decides_stays_a_row_filter() {
    for (clause, column) in [
        (INSTANT_OFFSET, "expires_at"),
        (INSTANT_ZONE, "expires_at"),
        (LOCAL_TIMESTAMP, "starts_on"),
        (LOCAL_DATE, "due"),
    ] {
        let (dsl, tuples) = translation(&schema(clause));
        assert!(
            tuples.contains(&format!("AND \"{column}\" < '")),
            "`{clause}` must stay a filter on the row:\n{tuples}"
        );
        assert!(
            !dsl.contains("request_time_at_"),
            "`{clause}` needs no threshold:\n{dsl}"
        );
    }
}
