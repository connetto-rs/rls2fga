//! The request a session makes and the checks deciding one row, built from settings as
//! `PostgreSQL` reads them, refusing what `PostgreSQL` raises on or what names nothing.

use std::collections::BTreeMap;

use rls2fga::json_row::JsonRow;
use rls2fga::parser::sql_parser::SessionSetting;
use rls2fga::request::{JudgementError, Normalization, RequestError};
use rls2fga::translator::{Translation, TranslatorBuilder};
use rls2fga::types::{
    ActionAnswer, ActionJudgement, ActionStatement, ConfidenceLevel, RelationName,
    RequestNormalization, RowVersion, TableId, TypeName,
};
use serde_json::{json, Value};
use sql_values::postgres::{InputContext, PgTimeZone, PgTimestampTz};
use sqlparser::ast::DataType;

use crate::support::deployment::{
    caller_deployment_with, db, delimited, json_array, json_setting, text_row_set, typed_scalar,
    ACTING_ROLE,
};

const DOCS: &str = "
CREATE TABLE docs (id INTEGER PRIMARY KEY, owner TEXT NOT NULL,
  email TEXT NOT NULL CHECK (email = lower(email)));
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_owner ON docs FOR SELECT USING (owner = current_setting('app.user_id', true));
CREATE POLICY docs_invitee ON docs FOR SELECT
  USING (email = lower(NULLIF(current_setting('app.verified_email', true), '')));
CREATE POLICY docs_insert ON docs FOR INSERT
  WITH CHECK (owner = current_setting('app.user_id', true));
";

/// `DOCS` read for a deployment declaring a set and a set of rows as whole settings, and
/// both packings as fields of a token.
fn translation() -> Translation {
    let deployment = caller_deployment_with([
        typed_scalar("app.verified_email", DataType::Text).may_be_unset(),
        SessionSetting::value("app.teams", json_array()).expect("a custom setting name"),
        text_row_set("app.links", &["namespace_id", "id"]),
        json_setting(
            "request.jwt.claims",
            [(&["teams"], json_array()), (&["groups"], delimited(","))],
        ),
    ]);
    db(DOCS)
        .translate(
            &TranslatorBuilder::new(deployment)
                .with_min_confidence(ConfidenceLevel::B)
                .build(),
        )
        .expect("the schema translates")
}

/// The acting role's session, setting each of `entries`.
fn session(entries: &[(&str, &str)]) -> rlsish::Request {
    rlsish::Request {
        role: ACTING_ROLE.to_owned(),
        settings: entries
            .iter()
            .map(|(name, text)| ((*name).to_string(), (*text).to_string()))
            .collect(),
    }
}

fn request(
    translation: &Translation,
    session: &rlsish::Request,
    normalized: &BTreeMap<String, String>,
) -> Result<rls2fga::request::Request, RequestError> {
    let at = PgTimestampTz::parse("2026-03-29 12:00+02", InputContext::new()).expect("an instant");
    let zone = PgTimeZone::parse("UTC").expect("a time zone");
    translation.request(session, normalized, at, &zone)
}

fn docs() -> TableId {
    TableId::from_stored(None, "docs".into())
}

/// A set or a set of rows `PostgreSQL` raises reading, in a whole setting or a token's
/// field, fails the request rather than reading as no element.
#[test]
fn a_set_postgres_cannot_read_fails_the_request() {
    let translation = translation();
    for (setting, text, expected) in [
        ("app.teams", "a,b", "the set the deployment declares"),
        (
            "request.jwt.claims",
            r#"{"teams": 5}"#,
            "the set the deployment declares",
        ),
        ("app.links", "[1]", "a JSON array of objects"),
    ] {
        assert_eq!(
            request(&translation, &session(&[(setting, text)]), &BTreeMap::new()),
            Err(RequestError::Malformed {
                setting: setting.into(),
                expected,
            }),
            "{setting} = {text}"
        );
    }
}

/// The empty text is a set of no element, and a token's field holding a set as text is
/// read as the set that text packs.
#[test]
fn a_set_reads_from_text_and_from_a_token_field() {
    let translation = translation();
    let request = request(
        &translation,
        &session(&[
            ("app.teams", ""),
            (
                "request.jwt.claims",
                r#"{"teams": "[\"x\", null]", "groups": "a,b"}"#,
            ),
        ]),
        &BTreeMap::new(),
    )
    .expect("the request builds");
    let context: Vec<(&str, &Value)> = request
        .context
        .iter()
        .filter(|(parameter, _)| parameter.as_str() != "settings")
        .map(|(parameter, value)| (parameter.as_str(), value))
        .collect();
    assert_eq!(
        context,
        [
            ("app_links", &json!([])),
            ("app_teams", &json!([])),
            ("request_jwt_claims_groups", &json!(["a", "b"])),
            ("request_jwt_claims_teams", &json!(["x"])),
        ]
    );
}

/// A setting a policy lowers is lowered by the caller's database, so a request without
/// that value fails and one with it carries the value in place of the setting.
#[test]
fn a_lowered_setting_carries_the_value_the_database_computes() {
    let translation = translation();
    let session = session(&[("app.verified_email", "Grace@Example.COM")]);
    let normalizations = translation.request_normalizations(&session.settings);
    let [Normalization {
        parameter,
        function: RequestNormalization::Lower,
        text,
    }] = normalizations.as_slice()
    else {
        panic!("one lowered setting, got {normalizations:?}");
    };
    assert_eq!(text, "Grace@Example.COM");
    assert_eq!(
        request(&translation, &session, &BTreeMap::new()),
        Err(RequestError::MissingNormalization {
            parameter: parameter.clone(),
        })
    );
    let normalized = [(parameter.clone(), "grace@example.com".to_string())].into();
    let request = request(&translation, &session, &normalized).expect("the request builds");
    assert_eq!(
        request.context["settings"][parameter.as_str()],
        json!("grace@example.com")
    );
}

/// A table the translation does not name has no judgement.
#[test]
fn a_table_the_translation_does_not_name_has_no_judgement() {
    let translation = translation();
    let ghost = TableId::from_stored(None, "ghost".into());
    let columns = BTreeMap::new();
    assert!(matches!(
        translation.judgement(&ghost, ActionStatement::Select, &columns),
        Err(JudgementError::NoRowNaming(table)) if table.contains("ghost")
    ));
}

/// Only a statement one relation about the stored row decides is enumerated by listing
/// that relation's objects.
#[test]
fn only_a_statement_decided_on_the_stored_row_is_listed() {
    let translation = translation();
    let columns = BTreeMap::new();
    let listed = |action| {
        translation
            .judgement(&docs(), action, &columns)
            .expect("the statement is answered")
            .listed()
            .map(|(type_name, relation)| (type_name.to_string(), relation.to_string()))
    };
    assert_eq!(
        listed(ActionStatement::Select),
        Some(("docs".into(), "can_select".into()))
    );
    assert_eq!(listed(ActionStatement::Insert), None, "the produced row");
    assert_eq!(listed(ActionStatement::Delete), None, "a refused statement");
}

/// An answer substituted for the translation's is refused where it nests what no
/// statement answers, or names a produced row on a type the translation cannot name.
#[test]
fn a_substituted_answer_naming_nothing_is_refused() {
    let translation = translation();
    let columns = BTreeMap::new();
    let insert = translation
        .judgement(&docs(), ActionStatement::Insert, &columns)
        .expect("an insert is answered");
    let row = json!({"id": 1, "owner": "alice", "email": "a@example.com"});
    let row = JsonRow(&row);

    let nested = ActionAnswer::AnyOf(vec![ActionAnswer::AnyOf(Vec::new())]);
    assert!(matches!(
        insert.answered_by(&nested).checks(None, Some(&row)),
        Err(JudgementError::Unsupported(_))
    ));

    let ghost = TypeName::canonicalized("ghost");
    let unnamed = ActionAnswer::Judged(vec![ActionJudgement::new(
        RelationName::canonicalized("can_insert"),
        RowVersion::Resulting,
        ghost.clone(),
    )]);
    assert_eq!(
        insert.answered_by(&unnamed).checks(None, Some(&row)),
        Err(JudgementError::NoResultingNaming(ghost))
    );
}

/// A verdict needs exactly one answer per check.
#[test]
fn a_verdict_needs_one_answer_per_check() {
    let translation = translation();
    let columns = BTreeMap::new();
    let row = json!({"id": 1, "owner": "alice", "email": "a@example.com"});
    let checks = translation
        .judgement(&docs(), ActionStatement::Select, &columns)
        .expect("a read is answered")
        .checks(Some(&JsonRow(&row)), None)
        .expect("the row is named");
    assert_eq!(
        checks.verdict(&[]),
        Err(JudgementError::AnswerCount {
            expected: 1,
            given: 0,
        })
    );
}
