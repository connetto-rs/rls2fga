//! A restrictive `NOT EXISTS` over the live blocks of the application a request names,
//! inline or through an invoker helper that also requires the application, over blocks
//! each application reads only its own of, compared against `PostgreSQL`.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use core::time::Duration;

use rls2fga::types::ActionStatement;

use crate::support;
use crate::support::parity::{assert_agrees, assert_postgres, Cluster, ParityCase, Principal};

const SCHEMA: &str = "
CREATE ROLE authz_owner NOLOGIN;
CREATE SCHEMA authz;
CREATE TABLE records (id TEXT PRIMARY KEY);
CREATE TABLE app_blocks (
  app_namespace_id TEXT NOT NULL,
  app_id TEXT NOT NULL,
  expires_at TIMESTAMPTZ,
  PRIMARY KEY (app_namespace_id, app_id)
);
CREATE FUNCTION authz.acting_app_namespace_id() RETURNS TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT NULLIF(current_setting('app.app_namespace_id', true), '')
$$;
CREATE FUNCTION authz.acting_app_id() RETURNS TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT NULLIF(current_setting('app.app_id', true), '')
$$;
CREATE FUNCTION authz.app_unblocked() RETURNS BOOLEAN
LANGUAGE sql STABLE SET search_path = pg_catalog, pg_temp AS $$
  SELECT authz.acting_app_namespace_id() IS NOT NULL
    AND authz.acting_app_id() IS NOT NULL
    AND NOT EXISTS (
      SELECT 1 FROM public.app_blocks block
      WHERE block.app_namespace_id = authz.acting_app_namespace_id()
        AND block.app_id = authz.acting_app_id()
        AND (block.expires_at IS NULL OR block.expires_at > now())
    )
$$;
ALTER FUNCTION authz.acting_app_namespace_id() OWNER TO authz_owner;
ALTER FUNCTION authz.acting_app_id() OWNER TO authz_owner;
ALTER FUNCTION authz.app_unblocked() OWNER TO authz_owner;
ALTER TABLE app_blocks ENABLE ROW LEVEL SECURITY;
ALTER TABLE app_blocks FORCE ROW LEVEL SECURITY;
CREATE POLICY app_blocks_own_select ON app_blocks FOR SELECT
  USING (app_namespace_id = (SELECT authz.acting_app_namespace_id())
    AND app_id = (SELECT authz.acting_app_id()));
ALTER TABLE records ENABLE ROW LEVEL SECURITY;
CREATE POLICY records_allow ON records FOR ALL USING (TRUE) WITH CHECK (TRUE);
";

const INLINE_CAP: &str = "NOT EXISTS (
  SELECT 1 FROM public.app_blocks block
  WHERE block.app_namespace_id = NULLIF(current_setting('app.app_namespace_id', true), '')
    AND block.app_id = NULLIF(current_setting('app.app_id', true), '')
    AND (block.expires_at IS NULL OR block.expires_at > now())
)";

const HELPER_CAP: &str = "(SELECT authz.app_unblocked())";

const CALLERS: &str = "('a1', 'apps', 'a1'), ('a2', 'apps', 'a2'), ('a3', 'apps', 'a3'),
  ('a4', 'apps', 'a4'), ('elsewhere', 'others', 'a1'), ('anonymous', NULL, NULL)";

/// A request acting as `subject` for the application `application` names, where it is set.
fn acting(subject: &str, application: Option<(&str, &str)>) -> Principal {
    let mut principal = Principal::as_role(subject, "app_reader").with_clock();
    if let Some((namespace, id)) = application {
        principal
            .session
            .push(("app.app_namespace_id".into(), namespace.into()));
        principal.session.push(("app.app_id".into(), id.into()));
    }
    principal
}

/// The case capping `records` with `cap`, whose callers see the records at an instant `$1`
/// where `requires_application` and the blocks live then let them, and their own blocks.
fn blocklist_case(
    name: &str,
    cap: &str,
    requires_application: bool,
    loading_from_rows: bool,
) -> ParityCase {
    let presence = if requires_application {
        "c.namespace IS NOT NULL AND c.id IS NOT NULL AND "
    } else {
        ""
    };
    let mut case = ParityCase::reading(
        &format!("{name}{}", if loading_from_rows { "-rows" } else { "" }),
        &format!(
            "{SCHEMA}CREATE POLICY records_cap ON records AS RESTRICTIVE FOR ALL \
             USING ({cap}) WITH CHECK ({cap});"
        ),
        &[
            "INSERT INTO records VALUES ('r1'), ('r2');
             INSERT INTO app_blocks VALUES ('apps', 'a1', NULL),
               ('apps', 'a2', now() - interval '1 day'),
               ('apps', 'a3', now() + interval '1 year')",
            "CREATE ROLE app_reader LOGIN;
             GRANT SELECT, INSERT, UPDATE, DELETE ON records TO app_reader;
             GRANT SELECT ON app_blocks TO app_reader;
             GRANT USAGE ON SCHEMA authz TO app_reader",
        ],
        vec![
            acting("a1", Some(("apps", "a1"))),
            acting("a2", Some(("apps", "a2"))),
            acting("a3", Some(("apps", "a3"))),
            acting("a4", Some(("apps", "a4"))),
            acting("elsewhere", Some(("others", "a1"))),
            acting("anonymous", None),
        ],
    )
    .with_settings([
        support::deployment::scalar("app.app_namespace_id").may_be_unset(),
        support::deployment::scalar("app.app_id").may_be_unset(),
    ])
    .with_settings_set_together(&["app.app_namespace_id", "app.app_id"])
    .also_at(
        "2 years",
        &format!(
            "SELECT c.subject, 'records:' || r.id AS object
             FROM records r
             CROSS JOIN (VALUES {CALLERS}) AS c(subject, namespace, id)
             WHERE {presence}NOT EXISTS (
               SELECT 1 FROM app_blocks b
               WHERE b.app_namespace_id = c.namespace AND b.app_id = c.id
                 AND (b.expires_at IS NULL OR b.expires_at > $1::timestamptz))
             UNION ALL
             SELECT c.subject, 'app_blocks:' || b.app_namespace_id || '|' || b.app_id
             FROM app_blocks b
             JOIN (VALUES {CALLERS}) AS c(subject, namespace, id)
               ON b.app_namespace_id = c.namespace AND b.app_id = c.id"
        ),
    );
    case.loading_from_rows = loading_from_rows;
    case
}

/// An application with a live block reads no record and every other request reads them
/// all, lapsed blocks included, and through the helper a request naming no application
/// reads none either.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn a_request_wide_blocklist_agrees_with_postgres() {
    let cluster = Cluster::start().await;
    for loading_from_rows in [false, true] {
        for (name, cap, requires_application) in [
            ("request-wide-blocklist-inline", INLINE_CAP, false),
            ("request-wide-blocklist-helper", HELPER_CAP, true),
        ] {
            let case = blocklist_case(name, cap, requires_application, loading_from_rows);
            let run = support::parity::run_before(&cluster, &case, Duration::from_secs(180)).await;
            for (subject, reads) in [
                ("a1", false),
                ("a2", true),
                ("a3", false),
                ("a4", true),
                ("elsewhere", true),
                ("anonymous", !requires_application),
            ] {
                for object in ["records:r1", "records:r2"] {
                    assert_postgres(&case, &run, subject, object, ActionStatement::Select, reads);
                }
            }
            assert_agrees(&case, &run);
        }
    }
}
