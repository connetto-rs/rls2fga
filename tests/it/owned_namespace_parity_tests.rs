//! A column compared with the namespace a definer accessor unites from one lookup per
//! owner table, the user's keyed by the caller and the installation's by the pair of
//! identifiers the request sets together outside the sets two declared helpers return,
//! compared against `PostgreSQL`.

#![cfg(all(not(target_os = "windows"), feature = "client"))]

use core::time::Duration;

use rls2fga::parser::sql_parser::SessionSetting;
use rls2fga::types::ActionStatement;
use sqlparser::ast::DataType;

use crate::support;
use crate::support::parity::{assert_agrees, assert_postgres, Cluster, ParityCase, Principal};

const OWNED_NAMESPACES: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE TABLE namespaces (id TEXT PRIMARY KEY);
CREATE TABLE users (
  namespace_id TEXT NOT NULL REFERENCES namespaces (id),
  id TEXT NOT NULL,
  owned_namespace_id TEXT NOT NULL UNIQUE REFERENCES namespaces (id),
  PRIMARY KEY (namespace_id, id)
);
CREATE TABLE app_installations (
  namespace_id TEXT NOT NULL REFERENCES namespaces (id),
  id TEXT NOT NULL,
  owned_namespace_id TEXT NOT NULL UNIQUE REFERENCES namespaces (id),
  PRIMARY KEY (namespace_id, id)
);
CREATE TABLE objects (id TEXT PRIMARY KEY, namespace_id TEXT NOT NULL REFERENCES namespaces (id));
CREATE TABLE namespace_blocks (namespace_id TEXT PRIMARY KEY REFERENCES namespaces (id));
CREATE TABLE installation_blocks (
  namespace_id TEXT NOT NULL,
  id TEXT NOT NULL,
  PRIMARY KEY (namespace_id, id),
  FOREIGN KEY (namespace_id, id) REFERENCES app_installations (namespace_id, id)
);
GRANT SELECT ON namespaces, users, app_installations, namespace_blocks, installation_blocks
  TO authz_owner;
CREATE FUNCTION authz.caller_id() RETURNS TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT NULLIF(current_setting('app.user_id', true), '')
$$;
CREATE FUNCTION authz.acting_installation(OUT namespace_id TEXT, OUT id TEXT) RETURNS RECORD
LANGUAGE plpgsql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
BEGIN
  namespace_id := NULLIF(current_setting('app.installation_namespace_id', true), '');
  id := NULLIF(current_setting('app.installation_id', true), '');
  IF (namespace_id IS NULL) <> (id IS NULL) THEN
    RAISE EXCEPTION 'incomplete installation identity' USING ERRCODE = '22023';
  END IF;
END
$$;
CREATE FUNCTION authz.acting_installation_id() RETURNS TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT id FROM authz.acting_installation()
$$;
CREATE FUNCTION authz.acting_installation_namespace_id() RETURNS TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT CASE WHEN id IS NOT NULL THEN namespace_id END FROM authz.acting_installation()
$$;
CREATE FUNCTION authz.blocked_namespaces() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT b.namespace_id FROM public.namespace_blocks b
$$;
CREATE FUNCTION authz.blocked_installations() RETURNS TABLE (namespace_id TEXT, id TEXT)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT b.namespace_id, b.id FROM public.installation_blocks b
$$;
ALTER FUNCTION authz.blocked_namespaces() OWNER TO authz_owner;
ALTER FUNCTION authz.blocked_installations() OWNER TO authz_owner;
CREATE FUNCTION authz.caller_namespace() RETURNS SETOF TEXT
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT u.owned_namespace_id FROM public.users u
  WHERE u.namespace_id = 'users' AND u.id = (SELECT authz.caller_id())
  UNION ALL
  SELECT i.owned_namespace_id FROM public.app_installations i
  WHERE i.namespace_id = (SELECT authz.acting_installation_namespace_id())
    AND i.id = (SELECT authz.acting_installation_id())
    AND (SELECT authz.caller_id()) IS NULL
    AND NOT (i.namespace_id IN (SELECT * FROM authz.blocked_namespaces()))
    AND NOT ((i.namespace_id, i.id) IN (SELECT * FROM authz.blocked_installations()))
$$;
ALTER FUNCTION authz.caller_id() OWNER TO authz_owner;
ALTER FUNCTION authz.acting_installation() OWNER TO authz_owner;
ALTER FUNCTION authz.acting_installation_id() OWNER TO authz_owner;
ALTER FUNCTION authz.acting_installation_namespace_id() OWNER TO authz_owner;
ALTER FUNCTION authz.caller_namespace() OWNER TO authz_owner;
ALTER TABLE objects ENABLE ROW LEVEL SECURITY;
CREATE POLICY objects_insert ON objects FOR INSERT
  WITH CHECK (namespace_id = (SELECT authz.caller_namespace()));
";

const HELPERS: &str = r#"{
    "authz.blocked_namespaces": { "kind": "declared_helper" },
    "authz.blocked_installations": { "kind": "declared_helper" }
}"#;

/// A request acting as `subject`, for the caller `caller` where it is set, through the
/// installation `installation` names.
fn acting(subject: &str, caller: Option<&str>, installation: &[(&str, &str)]) -> Principal {
    let mut principal = Principal::as_role(subject, "app_reader");
    if let Some(caller) = caller {
        principal
            .session
            .push(("app.user_id".into(), caller.into()));
    }
    for (setting, value) in installation {
        principal.session.push(((*setting).into(), (*value).into()));
    }
    principal
}

/// The installation `id` of the namespace `namespace`.
fn installation<'a>(namespace: &'a str, id: &'a str) -> [(&'a str, &'a str); 2] {
    [
        ("app.installation_namespace_id", namespace),
        ("app.installation_id", id),
    ]
}

/// The case declaring the installation's identifier as `installation_id`, named with
/// `declared` beside whether the tuples load from rows.
fn owned_case(
    loading_from_rows: bool,
    declared: &str,
    installation_id: SessionSetting,
) -> ParityCase {
    let mut case = ParityCase::reading(
        &format!(
            "owned-namespace-{declared}{}",
            if loading_from_rows { "-rows" } else { "" }
        ),
        OWNED_NAMESPACES,
        &[
            "INSERT INTO namespaces VALUES ('users'), ('others'), ('apps'), ('banned'),
               ('n_alice'), ('n_bob'), ('n_other'), ('n_i1'), ('n_i2'), ('n_i3'), ('n_i4');
             INSERT INTO users VALUES ('users', 'alice', 'n_alice'), ('users', 'bob', 'n_bob'),
               ('others', 'alice', 'n_other');
             INSERT INTO app_installations VALUES ('apps', 'i1', 'n_i1'), ('apps', 'i2', 'n_i2'),
               ('apps', 'i3', 'n_i3'), ('banned', 'i4', 'n_i4');
             INSERT INTO namespace_blocks VALUES ('banned');
             INSERT INTO installation_blocks VALUES ('apps', 'i3');
             INSERT INTO objects VALUES ('o_alice', 'n_alice'), ('o_bob', 'n_bob'),
               ('o_other', 'n_other'), ('o_i1', 'n_i1'), ('o_i2', 'n_i2'), ('o_i3', 'n_i3'),
               ('o_i4', 'n_i4')",
            "CREATE ROLE app_reader LOGIN;
             GRANT INSERT ON objects TO app_reader;
             GRANT USAGE ON SCHEMA authz TO app_reader",
        ],
        vec![
            acting("alice", Some("alice"), &[]),
            acting("alice_via_i1", Some("alice"), &installation("apps", "i1")).acting_for("alice"),
            acting("carol", Some("carol"), &installation("apps", "i1")),
            acting("i1", None, &installation("apps", "i1")),
            acting("i1_elsewhere", None, &installation("others", "i1")),
            acting("anonymous", None, &[]),
            acting("i3_blocked", None, &installation("apps", "i3")),
            acting("i4_in_blocked", None, &installation("banned", "i4")),
        ],
    )
    .with_settings([
        support::deployment::caller("app.user_id").may_be_unset(),
        support::deployment::scalar("app.installation_namespace_id").may_be_unset(),
        installation_id.may_be_unset(),
    ])
    .with_settings_set_together(&["app.installation_namespace_id", "app.installation_id"])
    .with_registry(HELPERS);
    case.loading_from_rows = loading_from_rows;
    case
}

/// The caller inserts into the namespace it owns only, an installation request into the
/// one its pair owns only where no caller is set and neither helper's set holds its row,
/// and a caller owning no namespace into none even through an installation, whether the
/// installation's identifier is a plain value or names the installation the request acts
/// for.
#[tokio::test]
#[ignore = "requires Docker, postgres:18, and openfga/openfga containers"]
async fn an_owned_namespace_lookup_agrees_with_postgres() {
    let cluster = Cluster::start().await;
    for (loading_from_rows, (declared, installation_id)) in
        [false, true].into_iter().flat_map(|loading_from_rows| {
            [
                ("scalar", support::deployment::scalar("app.installation_id")),
                (
                    "principal",
                    support::deployment::principal(
                        "app.installation_id",
                        "installation",
                        DataType::Text,
                    ),
                ),
            ]
            .map(|declaration| (loading_from_rows, declaration))
        })
    {
        let case = owned_case(loading_from_rows, declared, installation_id);
        let run = support::parity::run_before(&cluster, &case, Duration::from_secs(180)).await;
        for (subject, allowed) in [
            ("alice", "o_alice"),
            ("alice_via_i1", "o_alice"),
            ("carol", ""),
            ("i1", "o_i1"),
            ("i1_elsewhere", ""),
            ("anonymous", ""),
            ("i3_blocked", ""),
            ("i4_in_blocked", ""),
        ] {
            for object in [
                "o_alice", "o_bob", "o_other", "o_i1", "o_i2", "o_i3", "o_i4",
            ] {
                assert_postgres(
                    &case,
                    &run,
                    subject,
                    &format!("objects:{object}"),
                    ActionStatement::Insert,
                    object == allowed,
                );
            }
        }
        assert_agrees(&case, &run);
    }
}
