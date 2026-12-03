//! The requests a deployment like connetto-schema's makes, each built by
//! [`Translation::request`](rls2fga::translator::Translation::request), its rows judged by
//! [`Translation::judgement`](rls2fga::translator::Translation::judgement), and both
//! answered by `OpenFGA` as `PostgreSQL` 18 answers them.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use core::time::Duration;

use std::collections::BTreeMap;

use rls2fga::parser::sql_parser::{RowField, SessionSetting, SettingValue};
use rls2fga::types::ActionStatement;
use sqlparser::ast::DataType;

use crate::support::deployment::{principal, typed_caller, typed_scalar};
use crate::support::parity::{
    assert_agrees, assert_postgres, planned_translation, principal_request, run_before, ClauseKind,
    Clock, Cluster, ParityCase, Principal, Side,
};

const DEADLINE: Duration = Duration::from_mins(3);

const ALICE: &str = "00000000-0000-4000-8000-0000000000a1";
const BOB: &str = "00000000-0000-4000-8000-0000000000b1";
const NAMESPACE: &str = "00000000-0000-4000-8000-000000000001";
const PUBLIC: &str = "00000000-0000-4000-8000-000000000011";
const PRIVATE: &str = "00000000-0000-4000-8000-000000000012";
const LINKED: &str = "00000000-0000-4000-8000-000000000013";
const REVOKED_LINKED: &str = "00000000-0000-4000-8000-000000000014";
const LINK: &str = "00000000-0000-4000-8000-000000000021";
const REVOKED_LINK: &str = "00000000-0000-4000-8000-000000000022";
const INSTALLATION: &str = "00000000-0000-4000-8000-000000000031";
const BLOCKED_INSTALLATION: &str = "00000000-0000-4000-8000-000000000032";
const KEPT: &str = "00000000-0000-4000-8000-000000000041";
const REVOKING: &str = "00000000-0000-4000-8000-000000000042";
const INVITATION: &str = "00000000-0000-4000-8000-000000000051";
const LIVE_INVITATION: &str = "00000000-0000-4000-8000-000000000052";

/// The settings of connetto-schema's deployment, every one of which a request may leave
/// unset.
fn connetto_settings() -> [SessionSetting; 5] {
    let uuid_field = |name: &str| RowField {
        name: name.to_string(),
        data_type: DataType::Uuid,
    };
    [
        typed_caller("app.user_id", DataType::Uuid).may_be_unset(),
        typed_scalar("app.installation_namespace_id", DataType::Uuid).may_be_unset(),
        principal("app.installation_id", "installation", DataType::Uuid).may_be_unset(),
        SessionSetting::value(
            "app.link_ids",
            SettingValue::RowSet {
                fields: vec![uuid_field("namespace_id"), uuid_field("id")],
            },
        )
        .expect("a custom setting name and distinct fields")
        .may_be_unset(),
        typed_scalar("app.verified_email", DataType::Text).may_be_unset(),
    ]
}

/// A caller acting as `app`, setting `settings`.
fn caller(subject: &str, settings: &[(&str, &str)]) -> Principal {
    let mut caller = Principal::as_role(subject, "app");
    caller.session.extend(
        settings
            .iter()
            .map(|(name, value)| ((*name).to_string(), (*value).to_string())),
    );
    caller
}

/// The one instant every request shape below is asked at.
fn clock() -> Clock {
    Clock::at("2026-12-02 12:00:00+00", "UTC")
}

const RESOURCES: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE TABLE share_links (namespace_id UUID NOT NULL, id UUID PRIMARY KEY,
  revoked_at TIMESTAMPTZ);
GRANT SELECT ON share_links TO authz_owner;
CREATE FUNCTION authz.presented_links() RETURNS SETOF UUID
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT link.id FROM public.share_links link
  WHERE (link.namespace_id, link.id) IN (SELECT * FROM
    jsonb_to_recordset(NULLIF(current_setting('app.link_ids', true), '')::jsonb)
    AS presented(namespace_id uuid, id uuid))
    AND link.revoked_at IS NULL
$$;
ALTER FUNCTION authz.presented_links() OWNER TO authz_owner;
CREATE TABLE resources (id UUID PRIMARY KEY, public BOOLEAN NOT NULL, owner_id UUID,
  link_id UUID REFERENCES share_links (id));
ALTER TABLE resources ENABLE ROW LEVEL SECURITY;
CREATE POLICY resources_public ON resources FOR SELECT USING (public);
CREATE POLICY resources_owned ON resources FOR SELECT
  USING (owner_id = NULLIF(current_setting('app.user_id', true), '')::uuid);
CREATE POLICY resources_linked ON resources FOR SELECT
  USING (link_id = ANY (ARRAY(SELECT authz.presented_links())));
";

const LINK_HELPERS: &str = r#"{
    "authz.presented_links": { "kind": "declared_helper" }
}"#;

/// An anonymous caller, the owner of the private resource and a link holder presenting a
/// live link and a revoked one, each reading a public resource, a private one and one
/// behind each link.
fn resources_case() -> ParityCase {
    let links = serde_json::json!([
        { "namespace_id": NAMESPACE, "id": LINK },
        { "namespace_id": NAMESPACE, "id": REVOKED_LINK },
    ]);
    ParityCase::reading(
        "request-api-resources",
        RESOURCES,
        &[
            &format!(
                "INSERT INTO share_links VALUES
                   ('{NAMESPACE}', '{LINK}', NULL), ('{NAMESPACE}', '{REVOKED_LINK}', now());
                 INSERT INTO resources VALUES
                   ('{PUBLIC}', TRUE, NULL, NULL), ('{PRIVATE}', FALSE, '{ALICE}', NULL),
                   ('{LINKED}', FALSE, NULL, '{LINK}'),
                   ('{REVOKED_LINKED}', FALSE, NULL, '{REVOKED_LINK}')"
            ),
            "CREATE ROLE app LOGIN;
             GRANT SELECT ON resources TO app;
             GRANT USAGE ON SCHEMA authz TO app;
             REVOKE EXECUTE ON ALL FUNCTIONS IN SCHEMA authz FROM PUBLIC;
             GRANT EXECUTE ON ALL FUNCTIONS IN SCHEMA authz TO app",
        ],
        vec![
            caller("anonymous", &[]),
            caller("alice", &[("app.user_id", ALICE)]),
            caller("link-holder", &[("app.link_ids", &links.to_string())]),
        ],
    )
    .with_settings(connetto_settings())
    .with_settings_set_together(&["app.installation_namespace_id", "app.installation_id"])
    .with_registry(LINK_HELPERS)
}

/// The first worked example and the third: an anonymous `SELECT` and a link holder's,
/// the revoked link reading nothing.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn anonymous_and_link_holding_requests_agree_with_postgres() {
    let case = resources_case();
    let translation = planned_translation(&case);
    let anonymous = principal_request(
        &translation,
        &case.principals[0],
        &BTreeMap::new(),
        &clock(),
    );
    assert_eq!(
        anonymous.contextual.len(),
        1,
        "an anonymous request carries the acting role alone: {:?}",
        anonymous.contextual
    );
    assert!(
        anonymous.contextual[0].object.ends_with(":app"),
        "{:?}",
        anonymous.contextual
    );
    let alice = principal_request(
        &translation,
        &case.principals[1],
        &BTreeMap::new(),
        &clock(),
    );
    assert_ne!(
        anonymous.user, alice.user,
        "the caller-less subject is nobody's"
    );
    assert_eq!(anonymous.context["settings"], serde_json::json!({}));

    let cluster = Cluster::start().await;
    let run = run_before(&cluster, &case, DEADLINE).await;
    for (subject, resource, allowed) in [
        ("anonymous", PUBLIC, true),
        ("anonymous", PRIVATE, false),
        ("anonymous", LINKED, false),
        ("alice", PRIVATE, true),
        ("alice", LINKED, false),
        ("link-holder", LINKED, true),
        ("link-holder", REVOKED_LINKED, false),
        ("link-holder", PRIVATE, false),
    ] {
        assert_postgres(
            &case,
            &run,
            subject,
            &format!("resources:{resource}"),
            ActionStatement::Select,
            allowed,
        );
    }
    assert_agrees(&case, &run);
}

const LINKS_BY_INSTALLATION: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE TABLE organizations (id UUID PRIMARY KEY);
CREATE TABLE organization_blocks (
  organization_id UUID NOT NULL REFERENCES organizations (id),
  principal_id UUID NOT NULL,
  PRIMARY KEY (organization_id, principal_id));
GRANT SELECT ON organization_blocks TO authz_owner;
CREATE FUNCTION authz.blocking_organizations() RETURNS SETOF UUID
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT b.organization_id FROM public.organization_blocks b
  WHERE b.principal_id IN (
    NULLIF(current_setting('app.user_id', true), '')::uuid,
    NULLIF(current_setting('app.installation_id', true), '')::uuid)
$$;
ALTER FUNCTION authz.blocking_organizations() OWNER TO authz_owner;
CREATE TABLE share_links (id UUID PRIMARY KEY,
  organization_id UUID NOT NULL REFERENCES organizations (id),
  revoked_at TIMESTAMPTZ);
ALTER TABLE share_links ENABLE ROW LEVEL SECURITY;
CREATE POLICY share_links_read ON share_links FOR SELECT USING (true);
CREATE POLICY share_links_update ON share_links FOR UPDATE USING (true)
  WITH CHECK (revoked_at IS NULL);
CREATE POLICY share_links_unblocked ON share_links AS RESTRICTIVE FOR ALL
  USING (NOT (organization_id = ANY (ARRAY(SELECT authz.blocking_organizations()))));
";

const BLOCK_HELPERS: &str = r#"{
    "authz.blocking_organizations": { "kind": "declared_helper" }
}"#;

/// The second worked example: callers updating links directly and through an
/// installation the organization blocks, revoking one link, which the check refuses.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn an_installation_update_agrees_with_postgres() {
    let installed = |subject: &str, installation: &str| {
        caller(
            subject,
            &[
                ("app.user_id", ALICE),
                ("app.installation_namespace_id", NAMESPACE),
                ("app.installation_id", installation),
            ],
        )
    };
    let case = ParityCase::reading(
        "request-api-installation",
        LINKS_BY_INSTALLATION,
        &[
            &format!(
                "INSERT INTO organizations VALUES ('{NAMESPACE}');
                 INSERT INTO organization_blocks VALUES ('{NAMESPACE}', '{BLOCKED_INSTALLATION}');
                 INSERT INTO share_links VALUES
                   ('{KEPT}', '{NAMESPACE}', NULL), ('{REVOKING}', '{NAMESPACE}', NULL)"
            ),
            "CREATE ROLE app LOGIN;
             GRANT SELECT, UPDATE ON share_links TO app;
             GRANT USAGE ON SCHEMA authz TO app;
             REVOKE EXECUTE ON ALL FUNCTIONS IN SCHEMA authz FROM PUBLIC;
             GRANT EXECUTE ON ALL FUNCTIONS IN SCHEMA authz TO app",
        ],
        vec![
            caller("alice", &[("app.user_id", ALICE)]),
            installed("via-installation", INSTALLATION),
            installed("via-blocked", BLOCKED_INSTALLATION),
            caller("bob", &[("app.user_id", BOB)]),
        ],
    )
    .with_settings(connetto_settings())
    .with_settings_set_together(&["app.installation_namespace_id", "app.installation_id"])
    .with_registry(BLOCK_HELPERS)
    .updating(
        "share_links",
        &format!("revoked_at = CASE WHEN id = '{REVOKING}' THEN now() ELSE revoked_at END"),
    )
    .unobservable(
        "share_links",
        "share_links_unblocked",
        ClauseKind::UsingAsCheck,
        Side::Denies,
        "reads only the link's organization, which the update leaves as stored",
    );

    let translation = planned_translation(&case);
    let request = principal_request(
        &translation,
        &case.principals[1],
        &BTreeMap::new(),
        &clock(),
    );
    assert!(
        request.contextual.iter().any(|record| {
            record.object == format!("installation:{INSTALLATION}")
                && record.subject == request.user
        }),
        "the installation acts for the caller: {:?}",
        request.contextual
    );

    let cluster = Cluster::start().await;
    let run = run_before(&cluster, &case, DEADLINE).await;
    for (subject, link, allowed) in [
        ("alice", KEPT, true),
        ("via-installation", KEPT, true),
        ("via-blocked", KEPT, false),
        // The stored row passes, and the row the update produces fails the check.
        ("alice", REVOKING, false),
        ("via-installation", REVOKING, false),
    ] {
        assert_postgres(
            &case,
            &run,
            subject,
            &format!("share_links:{link}"),
            ActionStatement::Update,
            allowed,
        );
    }
    assert_agrees(&case, &run);
}

const INVITATIONS: &str = "
CREATE TABLE invitations (id UUID PRIMARY KEY,
  email TEXT NOT NULL CHECK (email = lower(email)),
  expires_at TIMESTAMPTZ NOT NULL);
ALTER TABLE invitations ENABLE ROW LEVEL SECURITY;
CREATE POLICY invitations_invitee ON invitations FOR SELECT USING (
  email = lower(NULLIF(current_setting('app.verified_email', true), ''))
  AND expires_at > now());
";

/// The invitation, as the oracle at instant `$1` reads it.
const INVITEE_AT: &str = "SELECT 'grace'::text AS subject, 'invitations:' || id AS object
     FROM invitations WHERE email = 'grace@example.com' AND expires_at > $1::timestamptz";

/// The fourth worked example: an invitation that expired a second ago, asked by its
/// invitee in another case, now, one second after it expired and one second before, beside
/// one that expires tomorrow.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn an_expiring_invitation_agrees_with_postgres_at_every_instant() {
    let expiry = format!("(SELECT expires_at FROM invitations WHERE id = '{INVITATION}')");
    let case = ParityCase::reading(
        "request-api-invitation",
        INVITATIONS,
        &[
            &format!(
                "INSERT INTO invitations VALUES
                   ('{INVITATION}', 'grace@example.com', now() - interval '1 second'),
                   ('{LIVE_INVITATION}', 'grace@example.com', now() + interval '1 day')"
            ),
            "CREATE ROLE app LOGIN; GRANT SELECT ON invitations TO app",
        ],
        vec![caller(
            "grace",
            &[
                ("app.user_id", ALICE),
                ("app.verified_email", "Grace@Example.COM"),
            ],
        )],
    )
    .with_settings(connetto_settings())
    .with_settings_set_together(&["app.installation_namespace_id", "app.installation_id"])
    .also_when(&format!("{expiry} + interval '1 second'"), INVITEE_AT)
    .also_when(&format!("{expiry} - interval '1 second'"), INVITEE_AT);

    let translation = planned_translation(&case);
    let settings = case.principals[0].settings();
    let normalizations = translation.request_normalizations(&settings);
    assert_eq!(
        normalizations
            .iter()
            .map(|normalization| normalization.text.as_str())
            .collect::<Vec<_>>(),
        ["Grace@Example.COM"],
        "the invitee's address is lowered by the database"
    );

    let cluster = Cluster::start().await;
    let run = run_before(&cluster, &case, DEADLINE).await;
    assert_postgres(
        &case,
        &run,
        "grace",
        &format!("invitations:{INVITATION}"),
        ActionStatement::Select,
        false,
    );
    assert_postgres(
        &case,
        &run,
        "grace",
        &format!("invitations:{LIVE_INVITATION}"),
        ActionStatement::Select,
        true,
    );
    assert!(
        run.observations.iter().any(|observation| {
            observation.object == format!("invitations:{INVITATION}") && observation.postgres
        }),
        "a second before it expired, the invitation is the invitee's"
    );
    assert_agrees(&case, &run);
}
