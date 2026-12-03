//! A restrictive cap admitting every row while one consent row names the caller beside the
//! installation the request acts through, compared against `PostgreSQL`.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use core::time::Duration;

use rls2fga::types::ActionStatement;
use sqlparser::ast::DataType;

use crate::support;
use crate::support::parity::{assert_agrees, assert_postgres, Cluster, ParityCase, Principal};

fn consent_schema(expiry: &str) -> String {
    format!(
        "
CREATE TABLE records (id TEXT PRIMARY KEY);
CREATE TABLE agent_consents (
  user_id TEXT NOT NULL,
  installation_namespace_id TEXT,
  installation_id TEXT NOT NULL,
  expires_at TIMESTAMPTZ,
  revoked_at TIMESTAMPTZ,
  PRIMARY KEY (user_id, installation_id)
);
ALTER TABLE records ENABLE ROW LEVEL SECURITY;
CREATE POLICY records_all ON records FOR SELECT USING (true);
CREATE POLICY records_consent ON records AS RESTRICTIVE FOR SELECT USING (EXISTS (
  SELECT 1 FROM agent_consents consent
  WHERE consent.user_id = NULLIF(current_setting('app.user_id', true), '')
    AND consent.installation_namespace_id
      = NULLIF(current_setting('app.installation_namespace_id', true), '')
    AND consent.installation_id = NULLIF(current_setting('app.installation_id', true), '')
    {expiry}));
"
    )
}

/// A request for `caller` where it is set, through the installation `id` of `namespace`
/// where one is named.
fn acting(subject: &str, caller: Option<&str>, installation: Option<(&str, &str)>) -> Principal {
    let mut principal = Principal::as_role(subject, "app_reader").with_clock();
    if let Some(caller) = caller {
        principal
            .session
            .push(("app.user_id".into(), caller.into()));
        principal = principal.acting_for(caller);
    }
    if let Some((namespace, id)) = installation {
        principal
            .session
            .push(("app.installation_namespace_id".into(), namespace.into()));
        principal
            .session
            .push(("app.installation_id".into(), id.into()));
    }
    principal
}

fn consent_case(name: &str, expiry: &str, loading_from_rows: bool) -> ParityCase {
    let mut case = ParityCase::reading(
        &format!("{name}{}", if loading_from_rows { "-rows" } else { "" }),
        &consent_schema(expiry),
        &[
            "INSERT INTO records VALUES ('r1'), ('r2');
             INSERT INTO agent_consents VALUES
               ('alice', 'apps', 'i1', NULL, NULL),
               ('alice', 'apps', 'i2', now() - interval '1 day', NULL),
               ('bob', 'apps', 'i1', now() + interval '1 day', now() + interval '1 day'),
               ('carol', 'apps', 'i9', NULL, NULL),
               ('carol', 'others', 'i1', NULL, NULL),
               ('dave', NULL, 'i1', NULL, NULL),
               ('erin', 'apps', 'i1', NULL, now() - interval '1 day')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT ON records, agent_consents TO app_reader",
        ],
        vec![
            acting("alice_i1", Some("alice"), Some(("apps", "i1"))),
            acting("alice_i2", Some("alice"), Some(("apps", "i2"))),
            acting("alice_elsewhere", Some("alice"), Some(("others", "i1"))),
            acting("alice_direct", Some("alice"), None),
            acting("bob_i1", Some("bob"), Some(("apps", "i1"))),
            acting("bob_i2", Some("bob"), Some(("apps", "i2"))),
            acting("carol_i1", Some("carol"), Some(("apps", "i1"))),
            acting("dave_i1", Some("dave"), Some(("apps", "i1"))),
            acting("erin_i1", Some("erin"), Some(("apps", "i1"))),
            acting("installation_alone", None, Some(("apps", "i1"))),
            acting("anonymous", None, None),
        ],
    )
    .with_settings([
        support::deployment::caller("app.user_id").may_be_unset(),
        support::deployment::scalar("app.installation_namespace_id").may_be_unset(),
        support::deployment::principal("app.installation_id", "installation", DataType::Text)
            .may_be_unset(),
    ])
    .with_settings_set_together(&["app.installation_namespace_id", "app.installation_id"]);
    case.loading_from_rows = loading_from_rows;
    case
}

const NO_EXPIRY: &str = "";
const EXPIRING: &str = "AND consent.expires_at > now()";
const OPEN_ENDED: &str = "AND (consent.expires_at IS NULL OR consent.expires_at > now())";
const UNREVOKED: &str = "AND (consent.expires_at IS NULL OR consent.expires_at > now())
    AND (consent.revoked_at IS NULL OR consent.revoked_at > now())";

const READERS: &[(&str, &[&str])] = &[
    ("alice_i1", &[NO_EXPIRY, OPEN_ENDED, UNREVOKED]),
    ("alice_i2", &[NO_EXPIRY]),
    ("alice_elsewhere", &[]),
    ("alice_direct", &[]),
    ("bob_i1", &[NO_EXPIRY, EXPIRING, OPEN_ENDED, UNREVOKED]),
    ("bob_i2", &[]),
    ("carol_i1", &[]),
    ("dave_i1", &[]),
    ("erin_i1", &[NO_EXPIRY, OPEN_ENDED]),
    ("installation_alone", &[]),
    ("anonymous", &[]),
];

/// One consent row has to meet the caller, both installation values and every clock at
/// once, so a caller whose namespace and installation sit on two different rows reads
/// nothing, and neither does one whose namespace is missing.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn a_request_wide_consent_agrees_with_postgres() {
    let cluster = Cluster::start().await;
    let expiries = [
        ("consent-no-expiry", NO_EXPIRY),
        ("consent-expiring", EXPIRING),
        ("consent-open-ended", OPEN_ENDED),
        ("consent-unrevoked", UNREVOKED),
    ];
    for loading_from_rows in [false, true] {
        for (name, expiry) in expiries {
            let case = consent_case(name, expiry, loading_from_rows);
            let run = support::parity::run_before(&cluster, &case, Duration::from_secs(180)).await;
            for (subject, reading) in READERS {
                for record in ["records:r1", "records:r2"] {
                    assert_postgres(
                        &case,
                        &run,
                        subject,
                        record,
                        ActionStatement::Select,
                        reading.contains(&expiry),
                    );
                }
            }
            assert_agrees(&case, &run);
        }
    }
}
