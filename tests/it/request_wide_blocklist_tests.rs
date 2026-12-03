//! A restrictive `NOT EXISTS` over a row of another table holding the values the request
//! carries, naming no row of the guarded table, read inline or through an invoker helper.

use rls2fga::parser::sql_parser::Deployment;
use rls2fga::translator::TranslatorBuilder;
use rls2fga::types::TranslationNote;
use sqlparser::ast::DataType;

use crate::support::deployment::{db, typed_scalar};

const SCHEMA: &str = "
CREATE ROLE app NOLOGIN;
CREATE ROLE authz_owner NOLOGIN;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO app;
CREATE TABLE records (id UUID PRIMARY KEY);
CREATE TABLE app_blocks (
  app_namespace_id UUID NOT NULL,
  app_id UUID NOT NULL,
  expires_at TIMESTAMPTZ,
  PRIMARY KEY (app_namespace_id, app_id)
);
GRANT SELECT, INSERT, UPDATE, DELETE ON records TO app;
GRANT SELECT ON app_blocks TO app;
CREATE FUNCTION authz.acting_app_namespace_id() RETURNS UUID
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT NULLIF(current_setting('app.app_namespace_id', true), '')::UUID
$$;
CREATE FUNCTION authz.acting_app_id() RETURNS UUID
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT NULLIF(current_setting('app.app_id', true), '')::UUID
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
ALTER TABLE records ENABLE ROW LEVEL SECURITY;
CREATE POLICY records_allow ON records FOR ALL TO app USING (TRUE) WITH CHECK (TRUE);
";

const INLINE_CAP: &str = "NOT EXISTS (
  SELECT 1 FROM public.app_blocks block
  WHERE block.app_namespace_id = NULLIF(current_setting('app.app_namespace_id', true), '')::UUID
    AND block.app_id = NULLIF(current_setting('app.app_id', true), '')::UUID
)";

const EXPIRING_CAP: &str = "NOT EXISTS (
  SELECT 1 FROM public.app_blocks block
  WHERE block.app_namespace_id = (SELECT authz.acting_app_namespace_id())
    AND block.app_id = (SELECT authz.acting_app_id())
    AND (block.expires_at IS NULL OR block.expires_at > now())
)";

const HELPER_CAP: &str = "(SELECT authz.app_unblocked())";

const OWN_BLOCKS: &str = "
ALTER TABLE app_blocks ENABLE ROW LEVEL SECURITY;
ALTER TABLE app_blocks FORCE ROW LEVEL SECURITY;
CREATE POLICY app_blocks_own_select ON app_blocks FOR SELECT TO app
  USING (app_namespace_id = (SELECT authz.acting_app_namespace_id())
    AND app_id = (SELECT authz.acting_app_id()));
";

/// The schema whose `records` every request reads unless `cap` refuses it, with
/// `app_blocks` read under `security`.
fn schema(cap: &str, security: &str) -> String {
    format!(
        "{SCHEMA}{security}
CREATE POLICY records_cap ON records AS RESTRICTIVE FOR ALL TO app
  USING ({cap}) WITH CHECK ({cap});
"
    )
}

fn deployment() -> Deployment {
    Deployment::new(
        "app",
        ["app"],
        [
            typed_scalar("app.app_namespace_id", DataType::Uuid).may_be_unset(),
            typed_scalar("app.app_id", DataType::Uuid).may_be_unset(),
        ],
    )
    .expect("a valid deployment")
    .with_settings_set_together(["app.app_namespace_id", "app.app_id"])
    .expect("both settings are declared")
}

/// The notes translating `sql` diverges from `PostgreSQL` by, empty where it agrees.
fn diverging_notes(sql: &str) -> Vec<TranslationNote> {
    db(sql)
        .translate(&TranslatorBuilder::new(deployment()).build())
        .expect("translation should plan")
        .outputs()
        .map_or_else(|divergent| divergent.notes().to_vec(), |_| Vec::new())
}

/// Every spelling of the cap, over a table read whole or kept to the request's own
/// application, translates without diverging from `PostgreSQL`.
#[test]
fn a_request_wide_blocklist_translates_without_divergence() {
    for (cap, security) in [
        (INLINE_CAP, ""),
        (EXPIRING_CAP, ""),
        (HELPER_CAP, ""),
        (INLINE_CAP, OWN_BLOCKS),
        (EXPIRING_CAP, OWN_BLOCKS),
        (HELPER_CAP, OWN_BLOCKS),
    ] {
        let notes = diverging_notes(&schema(cap, security));
        assert!(notes.is_empty(), "{cap} under {security:?}: {notes:?}");
    }
}

/// A block the caller's own read of `app_blocks` may hide keeps the rows it blocks
/// visible in `PostgreSQL`, so subtracting it would deny them, and the translation says so.
#[test]
fn a_blocklist_over_blocks_the_caller_may_not_read_diverges() {
    let hiding = "
ALTER TABLE app_blocks ENABLE ROW LEVEL SECURITY;
CREATE POLICY app_blocks_lasting ON app_blocks FOR SELECT TO app USING (expires_at IS NULL);
";
    for cap in [INLINE_CAP, HELPER_CAP] {
        let notes = diverging_notes(&schema(cap, hiding));
        assert!(
            !notes.is_empty(),
            "{cap} translated as if every block were read"
        );
    }
}
