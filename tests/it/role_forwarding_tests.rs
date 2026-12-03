//! Declared helpers forwarding the role a request selected to a private helper.

use rls2fga::classifier::patterns::{GrantRows, HelperSetArm, PatternClass};
use rls2fga::types::{AttributeLiteral, ConfidenceLevel};

use crate::support::deployment;
use crate::support::footgun::relation_definition;

const ACTING_ROLES: &str = "CREATE ROLE reader; CREATE ROLE writer;";

const GRANTS: &str = "GRANT SELECT ON docs TO reader, writer;
GRANT USAGE ON SCHEMA authz TO reader, writer;";

/// The schema, apart from the acting roles, which a parity run creates beside the logins.
const FORWARDED: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
CREATE SCHEMA authz_private;
CREATE TABLE docs (id TEXT PRIMARY KEY, title TEXT);
CREATE TABLE doc_grants (doc_id TEXT NOT NULL REFERENCES docs (id), principal_id TEXT NOT NULL,
  kind TEXT NOT NULL CHECK (kind IN ('reader', 'writer')), PRIMARY KEY (doc_id, principal_id, kind));
CREATE FUNCTION authz_private.docs_for(caller_kind TEXT) RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT g.doc_id FROM public.doc_grants g
  WHERE g.principal_id = current_setting('app.user_id', true) AND g.kind = caller_kind
$$;
CREATE FUNCTION authz.visible_docs() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT * FROM authz_private.docs_for(current_setting('role'))
$$;
ALTER FUNCTION authz_private.docs_for(TEXT) OWNER TO authz_owner;
ALTER FUNCTION authz.visible_docs() OWNER TO authz_owner;
GRANT USAGE ON SCHEMA authz, authz_private TO authz_owner;
GRANT SELECT ON doc_grants TO authz_owner;
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY docs_read ON docs FOR SELECT USING (id IN (SELECT authz.visible_docs()));
";

const HELPERS: &[&str] = &["authz.visible_docs", "authz_private.docs_for"];

fn forwarding_translator() -> rls2fga::translator::Translator {
    rls2fga::translator::TranslatorBuilder::new(deployment::caller_deployment_acting_as(
        &["reader", "writer"],
        [],
    ))
    .with_min_confidence(ConfidenceLevel::B)
    .with_declared_helpers(HELPERS)
    .build()
}

/// Each acting role reads the wrapper as the private helper's rows for its own name, the
/// value `current_setting('role')` holds in a request that ran `SET ROLE` to it.
#[test]
fn each_acting_role_reads_the_rows_forwarded_for_its_own_name() {
    let classified =
        deployment::db(&format!("{ACTING_ROLES}{FORWARDED}")).classify(&forwarding_translator());
    let kinds: Vec<(&str, ConfidenceLevel, &[String], &[AttributeLiteral])> = classified
        .iter()
        .map(|policy| {
            let using = policy
                .using_classification()
                .expect("the policy has a USING clause");
            let PatternClass::P20DeclaredHelper(helper) = &using.pattern else {
                panic!("the wrapper translates, got {:?}", using.pattern);
            };
            let [HelperSetArm::Called(called)] = helper.call.arms.as_slice() else {
                panic!("the wrapper forwards one call, got {:?}", helper.call.arms);
            };
            let [HelperSetArm::Grant(grant)] = called.arms.as_slice() else {
                panic!(
                    "the private helper has one grant arm, got {:?}",
                    called.arms
                );
            };
            let GrantRows::Roles { values, .. } = &grant.rows else {
                panic!("the grant rows are kept by kind, got {:?}", grant.rows);
            };
            (
                policy.acting_role().expect("classified for an acting role"),
                using.confidence,
                called.arguments.as_slice(),
                values.as_slice(),
            )
        })
        .collect();
    let reader = [AttributeLiteral::Text("reader".to_string())];
    let writer = [AttributeLiteral::Text("writer".to_string())];
    assert_eq!(
        kinds,
        [
            (
                "reader",
                ConfidenceLevel::A,
                ["'reader'".to_string()].as_slice(),
                reader.as_slice()
            ),
            (
                "writer",
                ConfidenceLevel::A,
                ["'writer'".to_string()].as_slice(),
                writer.as_slice()
            ),
        ]
    );
}

/// The model reads the forwarded rows of each role behind that role's branch.
#[test]
fn the_model_reads_each_role_through_its_own_rows() {
    let outputs = deployment::db(&format!("{ACTING_ROLES}{FORWARDED}{GRANTS}"))
        .translate(&forwarding_translator())
        .expect("translation should plan")
        .outputs()
        .expect("every clause should translate");
    let model = outputs.model();
    let can_select = relation_definition(&model, "docs", "can_select").expect("docs answers reads");
    let definition = |relation: &str| {
        relation_definition(&model, "docs", relation).unwrap_or_else(|| panic!("{model}"))
    };
    // Each branch names the wrapper's relation for its role, which reads that role's rows.
    let read_by = |role: &str| {
        let gate = format!(" and acting_{role} from request_gate)");
        let (before, _) = can_select
            .split_once(&gate)
            .unwrap_or_else(|| panic!("{model}"));
        let wrapper = before
            .rsplit('(')
            .next()
            .unwrap_or_else(|| panic!("{model}"));
        definition(wrapper)
    };
    assert_eq!(read_by("reader"), "docs_for_reader", "{model}");
    assert_eq!(read_by("writer"), "docs_for_writer", "{model}");
    assert_eq!(definition("docs_for_reader"), "reader", "{model}");
    assert_eq!(definition("docs_for_writer"), "writer", "{model}");
}

#[cfg(all(not(target_os = "windows"), feature = "client"))]
mod parity {
    use rls2fga::types::ActionStatement;

    use super::{ACTING_ROLES, FORWARDED, GRANTS, HELPERS};
    use crate::support;
    use crate::support::parity::{assert_agrees, assert_postgres, Cluster, ParityCase, Principal};

    /// One user granted one document as each kind reads, acting as either role, only the
    /// document granted to the role it selected, in `PostgreSQL` and in the model alike.
    #[tokio::test]
    #[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
    async fn a_forwarded_role_agrees_with_postgres() {
        let cluster = Cluster::start().await;
        let registry = HELPERS
            .iter()
            .map(|helper| format!(r#""{helper}": {{ "kind": "declared_helper" }}"#))
            .collect::<Vec<_>>()
            .join(", ");
        let caller = |subject: &str, role: &str| {
            Principal::with_setting(subject, role, "app.user_id", "alice").acting_for("alice")
        };
        let case = ParityCase::reading(
            "role-forwarding",
            FORWARDED,
            &[
                "INSERT INTO docs VALUES ('d_read', NULL), ('d_write', NULL), ('d_none', NULL);
                 INSERT INTO doc_grants VALUES ('d_read', 'alice', 'reader'),
                   ('d_write', 'alice', 'writer')",
                &format!(
                    "{ACTING_ROLES} {GRANTS}
                     REVOKE EXECUTE ON ALL FUNCTIONS IN SCHEMA authz, authz_private FROM PUBLIC;
                     GRANT EXECUTE ON ALL FUNCTIONS IN SCHEMA authz TO reader, writer;
                     GRANT EXECUTE ON ALL FUNCTIONS IN SCHEMA authz_private TO authz_owner"
                ),
            ],
            vec![
                caller("alice_reading", "reader"),
                caller("alice_writing", "writer"),
            ],
        )
        .with_registry(&format!("{{ {registry} }}"));
        let run = support::parity::run(&cluster, &case).await;
        for (subject, object, allowed) in [
            ("alice_reading", "docs:d_read", true),
            ("alice_reading", "docs:d_write", false),
            ("alice_writing", "docs:d_write", true),
            ("alice_writing", "docs:d_read", false),
            ("alice_writing", "docs:d_none", false),
        ] {
            assert_postgres(
                &case,
                &run,
                subject,
                object,
                ActionStatement::Select,
                allowed,
            );
        }
        assert_agrees(&case, &run);
    }
}
