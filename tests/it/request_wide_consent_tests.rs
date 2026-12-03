//! A restrictive cap naming no column of the guarded row, admitting every row while one
//! consent row names the caller beside the installation the request acts through.

use rls2fga::translator::{Translator, TranslatorBuilder};
use rls2fga::types::{ConfidenceLevel, TranslationNote};
use sqlparser::ast::DataType;

use crate::support::deployment::{deployment, principal, typed_caller, typed_scalar};
use crate::support::footgun::{db_of, relation_definition};

const CALLER: &str = "NULLIF(current_setting('app.user_id', true), '')::UUID";
const NAMESPACE: &str = "NULLIF(current_setting('app.installation_namespace_id', true), '')::UUID";
const INSTALLATION: &str = "NULLIF(current_setting('app.installation_id', true), '')::UUID";
const OPEN_ENDED: &str = "AND (consent.expires_at IS NULL OR consent.expires_at > now())";

fn consent_translator() -> Translator {
    TranslatorBuilder::new(
        deployment([
            typed_caller("app.user_id", DataType::Uuid).may_be_unset(),
            typed_scalar("app.installation_namespace_id", DataType::Uuid).may_be_unset(),
            principal("app.installation_id", "installation", DataType::Uuid).may_be_unset(),
        ])
        .with_settings_set_together(["app.installation_namespace_id", "app.installation_id"])
        .expect("both installation settings are declared"),
    )
    .with_min_confidence(ConfidenceLevel::A)
    .build()
}

fn consent_exists(read: impl Fn(&str) -> String, expiry: &str) -> String {
    format!(
        "EXISTS (SELECT 1 FROM public.agent_consents consent
           WHERE consent.user_id = {}
             AND consent.installation_namespace_id = {}
             AND consent.installation_id = {} {expiry})",
        read(CALLER),
        read(NAMESPACE),
        read(INSTALLATION),
    )
}

fn consent_schema(cap: &str, helper: Option<&str>) -> String {
    let helper = helper.map_or_else(String::new, |body| {
        format!(
            "CREATE SCHEMA authz;
CREATE FUNCTION authz.has_live_consent() RETURNS BOOLEAN LANGUAGE sql STABLE AS $$
  SELECT {body}
$$;"
        )
    });
    format!(
        "
CREATE TABLE records (id UUID PRIMARY KEY);
CREATE TABLE agent_consents (
  user_id UUID,
  installation_namespace_id UUID,
  installation_id UUID,
  expires_at TIMESTAMPTZ,
  PRIMARY KEY (user_id, installation_namespace_id, installation_id)
);
{helper}
ALTER TABLE records ENABLE ROW LEVEL SECURITY;
CREATE POLICY records_allow ON records FOR ALL USING (TRUE) WITH CHECK (TRUE);
CREATE POLICY records_cap ON records AS RESTRICTIVE FOR ALL
  USING ({cap}) WITH CHECK ({cap});
"
    )
}

fn assert_translates(schema: &str) {
    let outputs = db_of(schema)
        .translate(&consent_translator())
        .expect("the schema should plan")
        .outputs()
        .unwrap_or_else(|gaps| panic!("every clause should translate at A: {gaps:?}\n{schema}"));
    let model = outputs.model();
    for relation in ["can_select", "can_insert"] {
        assert!(
            relation_definition(&model, "records", relation)
                .is_some_and(|definition| definition != "no_access"),
            "{relation} on records stays open to the consent:\n{model}"
        );
    }
}

#[test]
fn a_consent_read_directly_translates_at_a() {
    for expiry in ["", OPEN_ENDED, "AND consent.expires_at > now()"] {
        assert_translates(&consent_schema(
            &consent_exists(str::to_string, expiry),
            None,
        ));
    }
}

#[test]
fn a_consent_reading_each_value_through_a_scalar_subquery_translates_at_a() {
    assert_translates(&consent_schema(
        &consent_exists(|read| format!("(SELECT {read})"), OPEN_ENDED),
        None,
    ));
}

#[test]
fn a_consent_behind_one_scalar_helper_translates_at_a() {
    assert_translates(&consent_schema(
        "(SELECT authz.has_live_consent())",
        Some(&consent_exists(str::to_string, OPEN_ENDED)),
    ));
}

/// The notes refusing `schema`, which must not translate in full.
fn refusals(schema: &str) -> Vec<TranslationNote> {
    let Err(divergent) = db_of(schema)
        .translate(&consent_translator())
        .expect("the schema should plan")
        .outputs()
    else {
        panic!("the cap should be refused:\n{schema}");
    };
    divergent.notes().to_vec()
}

/// Consent rows nothing names apart cannot each carry the values compared with the
/// request, so the cap is refused and says why.
#[test]
fn a_consent_over_rows_without_identity_is_refused() {
    let schema = consent_schema(&consent_exists(str::to_string, OPEN_ENDED), None).replace(
        ",\n  PRIMARY KEY (user_id, installation_namespace_id, installation_id)",
        "",
    );
    let notes = refusals(&schema);
    assert!(
        notes.iter().any(|note| matches!(
            note,
            TranslationNote::ExpressionRefused { policy, reason }
                if policy == "records_cap" && reason.contains("no declared identity")
        )),
        "the refusal is named: {notes:?}"
    );
}

/// A consent refused for a comparison no setting declares stays refused however many
/// disjunctions sit beside it, and reading them all takes one pass each.
#[test]
fn a_refused_consent_with_many_disjunctions_stays_refused() {
    let clocks = " AND (consent.expires_at IS NULL OR consent.expires_at > now())".repeat(40);
    let cap = format!(
        "EXISTS (SELECT 1 FROM public.agent_consents consent
           WHERE consent.user_id = {CALLER}
             AND consent.installation_id = current_setting('app.undeclared')::UUID{clocks})"
    );
    let notes = refusals(&consent_schema(&cap, None));
    assert!(
        notes.iter().any(|note| matches!(
            note,
            TranslationNote::ClauseBelowThreshold { policy, confidence, .. }
                if policy == "records_cap" && *confidence == ConfidenceLevel::D
        )),
        "the cap keeps its refusal: {notes:?}"
    );
}
