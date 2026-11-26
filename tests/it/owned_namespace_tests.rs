//! A namespace owned by the row a request names, a user's by the caller and an
//! installation's by the pair of identifiers the request sets together, looked up by one
//! lookup per owner table and compared with a column.

use rls2fga::classifier::patterns::{
    BoolOp, ClassifiedExpr, Composite, DeclaredHelper, ExpandedFunction, MembershipOnRequestValues,
    OutsideSet, PatternClass, RequestValueAbsent, RowInHelperPairs, UnclassifiedExpr,
};
use rls2fga::generator::tuple_generator::format_tuples;
use rls2fga::parser::sql_parser::{Deployment, SessionSetting, SettingValue};
use rls2fga::translator::{Outputs, Translator, TranslatorBuilder};
use rls2fga::types::{ConfidenceLevel, TranslationNote};
use sqlparser::ast::DataType;

use crate::support::catalog::CatalogCase;
use crate::support::deployment::{db, json_setting, principal, typed_caller, typed_scalar, ROLES};

const RESERVED: &str = "'bc3cf2e2-768c-4af9-bf86-65f23378a212'";

/// The namespace schema with `lookup` as the body of `authz.caller_namespace()` and
/// `check` as the insert policy on `objects`. Each user and installation owns the
/// namespace its `owned_namespace_id` names.
fn schema(lookup: &str, check: &str) -> String {
    format!(
        "
CREATE ROLE app NOLOGIN;
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
CREATE TYPE grantee_kind AS ENUM ('user', 'installation');
CREATE TABLE namespaces (
  id UUID PRIMARY KEY,
  owner_kind grantee_kind,
  UNIQUE (id, owner_kind)
);
CREATE TABLE users (
  namespace_id UUID NOT NULL REFERENCES namespaces (id),
  id UUID NOT NULL,
  owned_namespace_id UUID NOT NULL UNIQUE,
  owned_namespace_kind grantee_kind NOT NULL DEFAULT 'user' CHECK (owned_namespace_kind = 'user'),
  PRIMARY KEY (namespace_id, id),
  FOREIGN KEY (owned_namespace_id, owned_namespace_kind) REFERENCES namespaces (id, owner_kind)
);
CREATE TABLE app_installations (
  namespace_id UUID NOT NULL REFERENCES namespaces (id),
  id UUID NOT NULL,
  owned_namespace_id UUID NOT NULL UNIQUE,
  owned_namespace_kind grantee_kind NOT NULL DEFAULT 'installation'
    CHECK (owned_namespace_kind = 'installation'),
  PRIMARY KEY (namespace_id, id),
  FOREIGN KEY (owned_namespace_id, owned_namespace_kind) REFERENCES namespaces (id, owner_kind)
);
CREATE TABLE objects (
  namespace_id UUID NOT NULL REFERENCES namespaces (id),
  id UUID NOT NULL,
  PRIMARY KEY (namespace_id, id)
);
GRANT SELECT ON namespaces, users, app_installations TO authz_owner;
GRANT USAGE ON SCHEMA authz TO app, authz_owner;
GRANT SELECT, INSERT ON objects TO app;
GRANT SELECT ON namespaces, users, app_installations TO app;
CREATE FUNCTION authz.caller_id() RETURNS UUID
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT NULLIF(current_setting('app.user_id', true), '')::uuid
$$;
CREATE FUNCTION authz.acting_installation(OUT namespace_id UUID, OUT id UUID) RETURNS RECORD
LANGUAGE plpgsql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
BEGIN
  namespace_id := NULLIF(current_setting('app.installation_namespace_id', true), '')::UUID;
  id := NULLIF(current_setting('app.installation_id', true), '')::UUID;
  IF (namespace_id IS NULL) <> (id IS NULL) THEN
    RAISE EXCEPTION 'incomplete installation identity' USING ERRCODE = '22023';
  END IF;
END
$$;
CREATE FUNCTION authz.acting_installation_id() RETURNS UUID
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT id FROM authz.acting_installation()
$$;
CREATE FUNCTION authz.acting_installation_namespace_id() RETURNS UUID
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  SELECT CASE WHEN id IS NOT NULL THEN namespace_id END FROM authz.acting_installation()
$$;
CREATE FUNCTION authz.caller_namespace() RETURNS SETOF UUID
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp AS $$
  {lookup}
$$;
ALTER FUNCTION authz.caller_id() OWNER TO authz_owner;
ALTER FUNCTION authz.acting_installation() OWNER TO authz_owner;
ALTER FUNCTION authz.acting_installation_id() OWNER TO authz_owner;
ALTER FUNCTION authz.acting_installation_namespace_id() OWNER TO authz_owner;
ALTER FUNCTION authz.caller_namespace() OWNER TO authz_owner;
ALTER TABLE objects ENABLE ROW LEVEL SECURITY;
CREATE POLICY objects_insert ON objects FOR INSERT TO app WITH CHECK ({check});
"
    )
}

/// The user lookup, keyed by the reserved users namespace and the caller.
fn users() -> String {
    format!(
        "SELECT u.owned_namespace_id FROM public.users u \
         WHERE u.namespace_id = {RESERVED} AND u.id = (SELECT authz.caller_id())"
    )
}

/// The installation lookup, keyed by the installation pair the request sets.
const INSTALLATIONS: &str = "SELECT i.owned_namespace_id FROM public.app_installations i \
     WHERE i.namespace_id = (SELECT authz.acting_installation_namespace_id()) \
     AND i.id = (SELECT authz.acting_installation_id())";

/// The installation lookup, read only where the request carries no caller.
fn installations_without_caller() -> String {
    format!("{INSTALLATIONS} AND (SELECT authz.caller_id()) IS NULL")
}

/// The caller's namespace, or the installation's where the request carries no caller.
fn owned_namespace() -> String {
    format!("{} UNION ALL {}", users(), installations_without_caller())
}

fn settings(installation_id: SessionSetting) -> Vec<SessionSetting> {
    vec![
        typed_caller("app.user_id", DataType::Uuid).may_be_unset(),
        typed_scalar("app.installation_namespace_id", DataType::Uuid).may_be_unset(),
        installation_id.may_be_unset(),
    ]
}

/// The installation pair set together, its identifier declared as `installation_id`.
fn pair_declaring(installation_id: SessionSetting) -> Deployment {
    Deployment::new("app", ["app"], settings(installation_id))
        .expect("a valid deployment")
        .with_settings_set_together(["app.installation_namespace_id", "app.installation_id"])
        .expect("both settings are declared")
}

fn installation_pair() -> Deployment {
    pair_declaring(typed_scalar("app.installation_id", DataType::Uuid))
}

/// The pair whose identifier names the installation the request acts for.
fn principal_pair() -> Deployment {
    pair_declaring(principal(
        "app.installation_id",
        "installation",
        DataType::Uuid,
    ))
}

/// The insert check on `objects`.
fn classified(sql: &str) -> ClassifiedExpr {
    classified_under(installation_pair(), sql)
}

fn translator(deployment: Deployment) -> Translator {
    TranslatorBuilder::new(deployment).build()
}

fn classified_under(deployment: Deployment, sql: &str) -> ClassifiedExpr {
    translator(deployment)
        .classify(&db(sql))
        .into_iter()
        .find(|policy| policy.table_name() == "objects")
        .and_then(|policy| policy.with_check_classification().cloned())
        .expect("the insert check classifies")
}

fn installation_lookups() -> [String; 2] {
    [
        INSTALLATIONS.to_string(),
        INSTALLATIONS.replace(
            "(SELECT authz.acting_installation_namespace_id())",
            "NULLIF(current_setting('app.installation_namespace_id', true), '')::uuid",
        ),
    ]
}

fn unkeyed_lookup() -> String {
    format!(
        "SELECT u.owned_namespace_id FROM public.users u WHERE u.id = (SELECT authz.caller_id()) \
         UNION ALL {}",
        installations_without_caller()
    )
}

fn document_deployment() -> Deployment {
    Deployment::new(
        "app",
        ["app"],
        [
            typed_scalar("app.installation_namespace_id", DataType::Uuid),
            json_setting(
                "request.jwt.claims",
                [(&["installation_id"], SettingValue::Scalar(DataType::Uuid))],
            ),
        ],
    )
    .expect("a valid deployment")
}

fn clock_deployment() -> Deployment {
    Deployment::new(
        "app",
        ["app"],
        [typed_scalar("app.installation_id", DataType::Text)],
    )
    .expect("a valid deployment")
}

fn variant_schema(variant: &str) -> String {
    match variant {
        "caller_beside_value" => schema(
            "SELECT NULL::uuid",
            "namespace_id IN (SELECT i.owned_namespace_id FROM public.app_installations i \
             WHERE i.namespace_id = (SELECT authz.acting_installation_namespace_id()) \
             AND i.id = (SELECT authz.caller_id()))",
        ),
        "accessor" => schema(&owned_namespace(), "namespace_id = (SELECT authz.caller_namespace())"),
        "inline" => schema("SELECT NULL::uuid", &format!("namespace_id = ({})", owned_namespace())),
        "unkeyed" => schema(&unkeyed_lookup(), "namespace_id = (SELECT authz.caller_namespace())"),
        "set_order" => schema(
            "SELECT NULL::uuid",
            &format!("namespace_id = ({} ORDER BY generate_series(1, 2))", users()),
        ),
        "document" => schema(
            "SELECT NULL::uuid",
            "namespace_id IN (SELECT i.owned_namespace_id FROM public.app_installations i \
             WHERE i.namespace_id = current_setting('app.installation_namespace_id')::uuid \
             AND i.id = (current_setting('request.jwt.claims')::jsonb ->> 'installation_id')::uuid)",
        ),
        "clock" => "
CREATE ROLE app NOLOGIN;
CREATE TABLE installs (
  id TEXT PRIMARY KEY,
  owned TEXT NOT NULL,
  kind TEXT NOT NULL,
  expires_at TIMESTAMPTZ NOT NULL
);
CREATE TABLE objects (id TEXT PRIMARY KEY, namespace_id TEXT NOT NULL);
GRANT SELECT ON installs, objects TO app;
ALTER TABLE objects ENABLE ROW LEVEL SECURITY;
CREATE POLICY objects_read ON objects FOR SELECT TO app USING (
  namespace_id IN (SELECT i.owned FROM installs i
    WHERE i.id = current_setting('app.installation_id')
      AND i.expires_at > now() AND lower(i.kind) = 'app'));
".to_string(),
        "duplicate" => schema(
            "SELECT NULL::uuid",
            &format!("namespace_id IN ({INSTALLATIONS} AND i.id = (SELECT authz.acting_installation_id()))"),
        ),
        "join" => schema(
            "SELECT NULL::uuid",
            "namespace_id IN (SELECT i.owned_namespace_id FROM public.app_installations i \
             JOIN public.namespaces ns ON ns.id = i.owned_namespace_id \
             AND i.id = (SELECT authz.acting_installation_id()) \
             WHERE i.namespace_id = (SELECT authz.acting_installation_namespace_id()))",
        ),
        "negated" => schema("SELECT NULL::uuid", &format!("NOT (namespace_id IN ({INSTALLATIONS}))")),
        "installation" => installation_check(),
        "no_reads" => format!(
            "{}ALTER TABLE app_installations ENABLE ROW LEVEL SECURITY;\n", installation_check()
        ),
        "no_bridge" => installation_check().replace(
            "  id UUID NOT NULL,\n  PRIMARY KEY (namespace_id, id)\n);",
            "  id UUID NOT NULL\n);",
        ),
        "no_share" => {
            let sql = installation_check();
            let (head, installations) = sql
                .split_once("CREATE TABLE app_installations")
                .expect("the schema declares app_installations");
            let installations = installations.replacen(" UNIQUE,", ",", 1).replacen(
                "  PRIMARY KEY (namespace_id, id),\n", "", 1,
            );
            format!("{head}CREATE TABLE app_installations{installations}")
        }
        "guarded_key" => format!(
            "{}ALTER TABLE namespaces ENABLE ROW LEVEL SECURITY;
CREATE POLICY namespaces_read ON namespaces FOR SELECT TO app USING (id IN ({INSTALLATIONS}));
",
            installation_check()
        ),
        _ => panic!("unknown owned namespace variant {variant}"),
    }
}

fn variant_deployment(variant: &str) -> Deployment {
    match variant {
        "document" => document_deployment(),
        "clock" => clock_deployment(),
        "unpaired" => Deployment::new(
            "app",
            ["app"],
            settings(typed_scalar("app.installation_id", DataType::Uuid)),
        )
        .expect("a valid deployment"),
        _ => installation_pair(),
    }
}

pub(crate) fn catalog_cases() -> Vec<CatalogCase> {
    let mut cases: Vec<_> = [
        "caller_beside_value",
        "accessor",
        "inline",
        "unkeyed",
        "set_order",
        "document",
        "clock",
        "duplicate",
        "join",
        "negated",
        "installation",
        "no_reads",
        "no_bridge",
        "no_share",
        "guarded_key",
    ]
    .into_iter()
    .map(|variant| CatalogCase {
        name: format!("owned_namespace/{variant}"),
        schema: format!("{ROLES}{}", variant_schema(variant)),
        translator: translator(variant_deployment(variant)),
        session_time_zone: None,
    })
    .collect();
    for (index, installation) in installation_lookups().into_iter().enumerate() {
        cases.push(CatalogCase {
            name: format!("owned_namespace/installation_lookup_{index}"),
            schema: format!(
                "{ROLES}{}",
                schema(
                    "SELECT NULL::uuid",
                    &format!("namespace_id IN ({installation})")
                )
            ),
            translator: translator(installation_pair()),
            session_time_zone: None,
        });
    }
    let both = format!("{} UNION ALL {INSTALLATIONS}", users());
    for (index, check) in [
        "namespace_id = (SELECT authz.caller_namespace())".to_string(),
        format!("namespace_id = ({both})"),
    ]
    .into_iter()
    .enumerate()
    {
        cases.push(CatalogCase {
            name: format!("owned_namespace/both_{index}"),
            schema: format!("{ROLES}{}", schema(&both, &check)),
            translator: translator(installation_pair()),
            session_time_zone: None,
        });
    }
    cases.push(CatalogCase {
        name: "owned_namespace/unpaired".into(),
        schema: format!("{ROLES}{}", variant_schema("accessor")),
        translator: translator(variant_deployment("unpaired")),
        session_time_zone: None,
    });
    cases
}

fn refusal(classified: &ClassifiedExpr) -> &str {
    match &classified.pattern {
        PatternClass::Unknown(UnclassifiedExpr { reason, .. }) => reason,
        other => panic!("expected a refusal, got {other:?}"),
    }
}

/// The installation membership a pattern is, with the columns it compares and the
/// settings they are compared with.
fn installation_membership(pattern: &PatternClass) -> Option<Vec<(&str, &str)>> {
    let PatternClass::P32MembershipOnRequestValues(MembershipOnRequestValues {
        join_table,
        pairs,
        compared,
        ..
    }) = pattern
    else {
        return None;
    };
    (join_table.name() == "app_installations"
        && pairs
            .iter()
            .map(|pair| (pair.join_column.as_str(), pair.outer_column.as_str()))
            .eq([("owned_namespace_id", "namespace_id")]))
    .then(|| {
        compared
            .iter()
            .flat_map(|compared| {
                compared
                    .value_columns
                    .iter()
                    .map(|column| (column.as_str(), compared.source.setting_key()))
            })
            .collect()
    })
}

/// A membership row keyed by values the request carries admits whoever presents them, so
/// the installation's namespace is the one whose owning row the request's pair names.
#[test]
fn a_membership_keyed_by_the_request_pair_reads_as_a_request_value_membership() {
    for installation in installation_lookups() {
        let classified = classified(&schema(
            "SELECT NULL::uuid",
            &format!("namespace_id IN ({installation})"),
        ));
        assert_eq!(classified.confidence, ConfidenceLevel::A, "{classified:?}");
        assert_eq!(
            installation_membership(&classified.pattern),
            Some(vec![
                ("namespace_id", "app.installation_namespace_id"),
                ("id", "app.installation_id"),
            ]),
            "{installation}: {classified:?}"
        );
    }
}

/// The installation the request acts for, compared beside its namespace, is the value the
/// request carries for it, so the pair keys the row as two plain values do.
#[test]
fn a_principal_beside_another_request_value_keys_a_request_value_membership() {
    let inline = classified_under(
        principal_pair(),
        &schema(
            "SELECT NULL::uuid",
            &format!("namespace_id IN ({INSTALLATIONS})"),
        ),
    );
    assert_eq!(inline.confidence, ConfidenceLevel::A, "{inline:?}");
    assert_eq!(
        installation_membership(&inline.pattern),
        Some(vec![
            ("namespace_id", "app.installation_namespace_id"),
            ("id", "app.installation_id"),
        ]),
        "{inline:?}"
    );
    let accessor = classified_under(
        principal_pair(),
        &schema(
            &owned_namespace(),
            "namespace_id = (SELECT authz.caller_namespace())",
        ),
    );
    assert_eq!(accessor.confidence, ConfidenceLevel::A, "{accessor:?}");
}

/// A principal compared alone is a subject a tuple names, which a row naming nobody does
/// not model, while the same comparison with a plain value keys the row.
#[test]
fn a_principal_compared_alone_is_no_request_value_membership() {
    let check = "namespace_id IN (SELECT i.owned_namespace_id FROM public.app_installations i \
                 WHERE i.id = (SELECT authz.acting_installation_id()))";
    let plain = classified(&schema("SELECT NULL::uuid", check));
    assert_eq!(
        installation_membership(&plain.pattern),
        Some(vec![("id", "app.installation_id")]),
        "{plain:?}"
    );
    let principal = classified_under(principal_pair(), &schema("SELECT NULL::uuid", check));
    assert_eq!(principal.confidence, ConfidenceLevel::D, "{principal:?}");
    // The accessor is registered under its schema, which the refusal looks it up by.
    let reason = refusal(&principal);
    assert!(
        reason.contains(
            "Function 'authz.acting_installation_id' did not match any recognized translation \
             pattern"
        ),
        "{reason}"
    );
}

/// The caller compared beside a request value is a subject a tuple names, which the
/// request values cannot sit beside in one membership.
#[test]
fn a_request_value_beside_the_caller_is_no_request_value_membership() {
    let classified = classified(&variant_schema("caller_beside_value"));
    assert!(
        installation_membership(&classified.pattern).is_none(),
        "{classified:?}"
    );
}

/// The accessor unites one lookup per owner table. Each selects at most one row, and the
/// installation's only where the request carries no caller, which the user's needs, so
/// the call is the one namespace the request owns.
#[test]
fn a_united_lookup_reads_as_either_membership() {
    let accessor = classified(&variant_schema("accessor"));
    assert_eq!(accessor.confidence, ConfidenceLevel::A, "{accessor:?}");
    let PatternClass::ExpandedFunction(ExpandedFunction {
        function, inner, ..
    }) = &accessor.pattern
    else {
        panic!("expected the expanded accessor, got {accessor:?}");
    };
    assert_eq!(function, "authz.caller_namespace");
    let inline = classified(&variant_schema("inline"));
    assert_eq!(&inline, inner.as_ref());

    let PatternClass::P8Composite(Composite {
        op: BoolOp::Or,
        parts,
    }) = &inner.pattern
    else {
        panic!("expected either membership, got {inner:?}");
    };
    let [user, installation] = parts.as_slice() else {
        panic!("expected two memberships, got {parts:?}");
    };
    assert!(
        matches!(&user.pattern, PatternClass::P4ExistsMembership(membership)
            if membership.join_table.name() == "users"),
        "{user:?}"
    );
    let PatternClass::P8Composite(Composite {
        op: BoolOp::And,
        parts,
    }) = &installation.pattern
    else {
        panic!("expected the gated installation membership, got {installation:?}");
    };
    assert!(
        parts.iter().any(|part| matches!(
            &part.pattern,
            PatternClass::P28RequestValueAbsent(RequestValueAbsent { source, negated: false })
                if source.setting_key() == "app.user_id"
        )),
        "{parts:?}"
    );
    assert!(
        parts
            .iter()
            .any(|part| installation_membership(&part.pattern).is_some()),
        "{parts:?}"
    );
}

const BLOCKED_NAMESPACES: &str = "
CREATE TABLE namespace_blocks (namespace_id UUID PRIMARY KEY REFERENCES namespaces (id));
GRANT SELECT ON namespace_blocks TO authz_owner;
CREATE FUNCTION authz.blocked_namespaces() RETURNS SETOF UUID
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT b.namespace_id FROM public.namespace_blocks b
$$;
ALTER FUNCTION authz.blocked_namespaces() OWNER TO authz_owner;
CREATE TABLE installation_blocks (
  namespace_id UUID NOT NULL,
  id UUID NOT NULL,
  PRIMARY KEY (namespace_id, id),
  FOREIGN KEY (namespace_id, id) REFERENCES app_installations (namespace_id, id)
);
GRANT SELECT ON installation_blocks TO authz_owner;
CREATE FUNCTION authz.blocked_installations() RETURNS TABLE (namespace_id UUID, id UUID)
LANGUAGE sql STABLE SECURITY DEFINER SET search_path = '' AS $$
  SELECT b.namespace_id, b.id FROM public.installation_blocks b
$$;
ALTER FUNCTION authz.blocked_installations() OWNER TO authz_owner;
";

const OUTSIDE_NAMESPACES: &str =
    "NOT (i.namespace_id IN (SELECT * FROM authz.blocked_namespaces()))";

const OUTSIDE_INSTALLATIONS: &str =
    "NOT ((i.namespace_id, i.id) IN (SELECT * FROM authz.blocked_installations()))";

/// The owned namespace with `exclusion` closing its installation arm.
fn blocked_lookup(exclusion: &str) -> String {
    format!("{} AND {exclusion}", owned_namespace())
}

/// `schema` with `caller_namespace` running `lookup` under `search_path`, and the blocks
/// helpers declared before it.
fn blocked_schema(lookup: &str, search_path: &str, check: &str) -> String {
    schema(lookup, check)
        .replacen(
            "CREATE FUNCTION authz.caller_namespace()",
            &format!("{BLOCKED_NAMESPACES}CREATE FUNCTION authz.caller_namespace()"),
            1,
        )
        .replacen(
            "SETOF UUID\nLANGUAGE sql STABLE SECURITY DEFINER SET search_path = pg_catalog, pg_temp",
            &format!("SETOF UUID\nLANGUAGE sql STABLE SECURITY DEFINER SET search_path = {search_path}"),
            1,
        )
}

/// `blocked_schema` with the owned namespace closed by `exclusion` as the insert check.
fn owned_outside(exclusion: &str) -> String {
    blocked_schema(
        &blocked_lookup(exclusion),
        "pg_catalog, pg_temp",
        "namespace_id = (SELECT authz.caller_namespace())",
    )
}

fn blocks_translator(deployment: Deployment) -> Translator {
    TranslatorBuilder::new(deployment)
        .with_declared_helpers(["authz.blocked_namespaces", "authz.blocked_installations"])
        .build()
}

fn classified_blocked_under(deployment: Deployment, sql: &str) -> ClassifiedExpr {
    blocks_translator(deployment)
        .classify(&db(sql))
        .into_iter()
        .find(|policy| policy.table_name() == "objects")
        .and_then(|policy| policy.with_check_classification().cloned())
        .expect("the insert check classifies")
}

fn classified_blocked(sql: &str) -> ClassifiedExpr {
    classified_blocked_under(installation_pair(), sql)
}

/// The helpers whose sets each request-value membership within `classified` stays outside.
fn outside_helpers(classified: &ClassifiedExpr) -> Vec<&str> {
    match &classified.pattern {
        PatternClass::ExpandedFunction(ExpandedFunction { inner, .. }) => outside_helpers(inner),
        PatternClass::P8Composite(Composite { parts, .. }) => {
            parts.iter().flat_map(outside_helpers).collect()
        }
        PatternClass::P32MembershipOnRequestValues(MembershipOnRequestValues {
            outside, ..
        }) => outside
            .iter()
            .map(|excluded| match excluded {
                OutsideSet::Helper(DeclaredHelper { call, .. }) => call.function.as_str(),
                OutsideSet::Pairs(RowInHelperPairs { pairs, .. }) => pairs.function.as_str(),
            })
            .collect(),
        _ => Vec::new(),
    }
}

/// A set a declared helper returns is read for each request, so the installation row
/// kept outside it stays a membership keyed by the request's values, whether one column
/// or the pair is kept outside and whether the identifier names a principal.
#[test]
fn a_membership_kept_outside_a_declared_helper_set_reads_as_a_request_value_membership() {
    for (exclusion, helper) in [
        (OUTSIDE_NAMESPACES, "authz.blocked_namespaces"),
        (OUTSIDE_INSTALLATIONS, "authz.blocked_installations"),
    ] {
        for deployment in [installation_pair(), principal_pair()] {
            let classified = classified_blocked_under(deployment, &owned_outside(exclusion));
            assert_eq!(outside_helpers(&classified), [helper], "{classified:?}");
            assert_eq!(classified.confidence, ConfidenceLevel::A, "{classified:?}");
        }
    }
}

/// The relation definitions of the installation share type in the model `sql` translates
/// to under the blocks helpers.
fn share_definitions(sql: &str) -> Vec<String> {
    let model = blocks_translator(installation_pair())
        .translate(&db(sql))
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .model();
    let (_, share) = model
        .split_once("type app_installations_share\n")
        .expect("the model declares the share type");
    share
        .lines()
        .take_while(|line| !line.starts_with("type "))
        .filter(|line| line.trim().starts_with("define "))
        .map(str::to_string)
        .collect()
}

/// The share gate admits only the rows outside each helper's set, read through the
/// columns the exclusion compares.
#[test]
fn a_membership_kept_outside_both_sets_subtracts_each_from_its_shares() {
    let definitions = share_definitions(&owned_outside(&format!(
        "{OUTSIDE_NAMESPACES} AND {OUTSIDE_INSTALLATIONS}"
    )));
    assert!(
        definitions.iter().any(|line| line.contains(" but not ")
            && line.contains("blocked_namespaces from")
            && line.contains("blocked_installations from")),
        "{definitions:#?}"
    );
}

/// `NOT (x IN (<no row>))` holds for every row, so a set whose call returns no row, here a
/// reason the `CHECK` never admits, takes nothing away from the shares.
#[test]
fn a_membership_kept_outside_sets_returning_no_row_keeps_every_share() {
    let reasoned = owned_outside(&format!(
        "{} AND {}",
        OUTSIDE_NAMESPACES.replace("blocked_namespaces()", "blocked_namespaces('ban')"),
        OUTSIDE_INSTALLATIONS.replace("blocked_installations()", "blocked_installations('ban')"),
    ))
    .replace(
        "namespace_id UUID PRIMARY KEY REFERENCES namespaces (id));",
        "namespace_id UUID PRIMARY KEY REFERENCES namespaces (id),\n  \
         reason TEXT NOT NULL CHECK (reason IN ('spam')));",
    )
    .replace(
        "  PRIMARY KEY (namespace_id, id),\n  FOREIGN KEY (namespace_id, id) REFERENCES",
        "  reason TEXT NOT NULL CHECK (reason IN ('spam')),\n  PRIMARY KEY (namespace_id, id),\n  \
         FOREIGN KEY (namespace_id, id) REFERENCES",
    )
    .replace(
        "blocked_namespaces() RETURNS",
        "blocked_namespaces(r TEXT) RETURNS",
    )
    .replace(
        "blocked_installations() RETURNS",
        "blocked_installations(r TEXT) RETURNS",
    )
    .replace(
        "public.namespace_blocks b\n",
        "public.namespace_blocks b WHERE b.reason = r\n",
    )
    .replace(
        "public.installation_blocks b\n",
        "public.installation_blocks b WHERE b.reason = r\n",
    )
    .replace(
        "FUNCTION authz.blocked_namespaces() OWNER",
        "FUNCTION authz.blocked_namespaces(TEXT) OWNER",
    )
    .replace(
        "FUNCTION authz.blocked_installations() OWNER",
        "FUNCTION authz.blocked_installations(TEXT) OWNER",
    );
    let unexcluded = blocked_schema(
        &owned_namespace(),
        "pg_catalog, pg_temp",
        "namespace_id = (SELECT authz.caller_namespace())",
    );
    let definitions = share_definitions(&unexcluded);
    assert_ne!(definitions, Vec::<String>::new());
    assert_eq!(share_definitions(&reasoned), definitions);
}

/// The report names each set the membership row stays outside.
#[test]
fn the_report_names_the_set_a_request_value_membership_stays_outside() {
    let sql = blocked_schema(
        "SELECT NULL::uuid",
        "pg_catalog, pg_temp",
        &format!(
            "namespace_id IN ({INSTALLATIONS} AND {OUTSIDE_NAMESPACES} AND {OUTSIDE_INSTALLATIONS})"
        ),
    );
    let report = blocks_translator(installation_pair())
        .translate(&db(&sql))
        .expect("translation should plan")
        .outputs_accepting_gaps()
        .report();
    assert!(
        report.contains(
            "app_installations on request values in namespace_id, id but not namespace_id in \
             authz.blocked_namespaces() but not (namespace_id, id) in \
             authz.blocked_installations())"
        ),
        "{report}"
    );
}

/// A call in the accessor's `FROM` is a function the body reads, as it is in a clause, so
/// the accessor reads as the lookup written in its place.
#[test]
fn a_function_called_in_the_accessor_from_reads_as_written_inline() {
    let lookup =
        blocked_lookup("NOT (i.namespace_id IN (SELECT * FROM authz.blocked_namespaces()))");
    let path = "pg_catalog, pg_temp";
    let accessor = classified_blocked(&blocked_schema(
        &lookup,
        path,
        "namespace_id = (SELECT authz.caller_namespace())",
    ));
    let PatternClass::ExpandedFunction(ExpandedFunction { inner, .. }) = &accessor.pattern else {
        panic!("expected the expanded accessor, got {accessor:?}");
    };
    let inline = classified_blocked(&blocked_schema(
        &lookup,
        path,
        &format!("namespace_id = ({lookup})"),
    ));
    assert_eq!(&inline, inner.as_ref());
}

/// The accessor's `search_path` picks the function an unqualified call in its `FROM`
/// runs, which the clause the call expands into does not carry.
#[test]
fn an_unqualified_function_called_in_the_accessor_from_is_refused_by_name() {
    let classified = classified_blocked(&blocked_schema(
        &blocked_lookup("NOT (i.namespace_id IN (SELECT * FROM blocked_namespaces()))"),
        "authz, pg_catalog, pg_temp",
        "namespace_id = (SELECT authz.caller_namespace())",
    ));
    let reason = refusal(&classified);
    assert!(
        reason.contains("calls 'blocked_namespaces' in FROM without a schema"),
        "{reason}"
    );
}

/// Without the caller test both lookups select a row for a request carrying a caller and
/// an installation, and the call hands over only the first.
#[test]
fn united_lookups_that_can_both_select_a_row_are_refused() {
    let both = format!("{} UNION ALL {INSTALLATIONS}", users());
    for check in [
        "namespace_id = (SELECT authz.caller_namespace())".to_string(),
        format!("namespace_id = ({both})"),
    ] {
        let classified = classified(&schema(&both, &check));
        assert_eq!(classified.confidence, ConfidenceLevel::D, "{check}");
        let reason = refusal(&classified);
        assert!(
            reason.contains("more than one row") && reason.contains("unites"),
            "{check}: {reason}"
        );
    }
}

/// Each united lookup has to select at most one row on its own.
#[test]
fn a_united_lookup_that_may_select_several_rows_is_refused() {
    let reason = refusal(&classified(&variant_schema("unkeyed"))).to_string();
    assert!(reason.contains("more than one row of 'users'"), "{reason}");
}

/// A pair the deployment does not declare set together may arrive half set, so the
/// accessor reading half of it is no declared read.
#[test]
fn a_pair_not_set_together_is_refused() {
    let schema = variant_schema("accessor");
    let classified = classified_under(variant_deployment("unpaired"), &schema);
    assert_eq!(classified.confidence, ConfidenceLevel::D, "{classified:?}");
    let quoted = schema.replace(
        "authz.acting_installation(",
        "\"authz\".\"acting_installation\"(",
    );
    let quoted = classified_under(variant_deployment("unpaired"), &quoted);
    assert_eq!(quoted.confidence, ConfidenceLevel::D, "{quoted:?}");
    assert_eq!(quoted, classified);
}

/// A set-returning call in what the lookup orders by returns several rows for the one its
/// key selects, which `PostgreSQL` refuses as a scalar subquery.
#[test]
fn a_lookup_ordered_by_a_set_returning_call_is_refused() {
    let classified = classified(&variant_schema("set_order"));
    assert!(refusal(&classified).contains("orders by"), "{classified:?}");
}

/// A field taken out of a declared document is indirection, so the membership compared
/// with one grades as such a read does elsewhere.
#[test]
fn a_membership_on_a_document_field_grades_b() {
    let classified = classified_under(document_deployment(), &variant_schema("document"));
    assert_eq!(classified.confidence, ConfidenceLevel::B, "{classified:?}");
    assert!(
        installation_membership(&classified.pattern).is_some(),
        "{classified:?}"
    );
}

/// A clock comparison beside a condition the row alone does not decide keeps no gate, so
/// the membership denies and says why.
#[test]
fn a_membership_on_request_values_whose_clock_no_gate_carries_is_disclosed() {
    let sql = variant_schema("clock");
    let outputs = translator(clock_deployment())
        .translate(&db(&sql))
        .expect("translation should plan")
        .outputs_accepting_gaps();
    assert!(
        outputs.notes().iter().any(|note| matches!(
            note,
            TranslationNote::ExpressionRefused { reason, .. } if reason.contains("clock comparison")
        )),
        "{:?}",
        outputs.notes()
    );
}

/// A comparison written twice compares one value once.
#[test]
fn a_request_comparison_written_twice_is_compared_once() {
    let classified = classified(&variant_schema("duplicate"));
    assert_eq!(
        installation_membership(&classified.pattern),
        Some(vec![
            ("namespace_id", "app.installation_namespace_id"),
            ("id", "app.installation_id"),
        ]),
        "{classified:?}"
    );
}

/// The rows a tuple query reads carry no `JOIN`, so a request value compared in one would
/// drop out of the gate.
#[test]
fn a_request_value_compared_in_a_join_is_refused() {
    let classified = classified(&variant_schema("join"));
    assert_eq!(classified.confidence, ConfidenceLevel::D, "{classified:?}");
}

/// Negation has no tuple to stand on, and the refusal names the membership it negates.
#[test]
fn a_negated_request_value_membership_is_refused_by_name() {
    let classified = classified(&variant_schema("negated"));
    assert!(
        refusal(&classified).contains("membership row holding values the request carries"),
        "{classified:?}"
    );
}

/// The schema translated under the installation pair, gaps kept.
fn translated(sql: &str) -> Outputs {
    translator(installation_pair())
        .translate(&db(sql))
        .expect("translation should plan")
        .outputs_accepting_gaps()
}

/// `schema` with the request-value membership as the insert check on `objects`.
fn installation_check() -> String {
    schema(
        "SELECT NULL::uuid",
        &format!("namespace_id IN ({INSTALLATIONS})"),
    )
}

/// The report names the scanned table and the columns the request's values key.
#[test]
fn the_report_names_a_request_value_membership() {
    let report = translated(&installation_check()).report();
    assert!(
        report.contains("P32 (EXISTS")
            && report.contains("app_installations on request values in namespace_id, id)"),
        "{report}"
    );
}

/// The subquery reads the membership table as the caller, so a table whose row security
/// shows the role no row admits nobody.
#[test]
fn a_request_value_membership_the_role_reads_no_row_of_admits_nobody() {
    let outputs = translated(&variant_schema("no_reads"));
    assert!(
        outputs.notes().iter().any(|note| matches!(
            note,
            TranslationNote::MembershipTableGrantsNoReads { join_table, .. }
                if join_table.name() == "app_installations"
        )),
        "{:?}",
        outputs.notes()
    );
}

/// A guarded row nothing identifies cannot be linked to the namespace its shares reach, so
/// the check admits nobody and says why.
#[test]
fn a_request_value_membership_over_rows_nothing_identifies_writes_no_bridge() {
    let sql = variant_schema("no_bridge");
    let outputs = translated(&sql);
    let tuples = format_tuples(outputs.tuple_queries());
    assert!(
        tuples.contains("skipped public.objects to namespaces bridge"),
        "{tuples}"
    );
    let model = outputs.model();
    assert_eq!(
        relation(&model, "objects", "can_insert"),
        "no_access",
        "{model}"
    );
}

/// The definition of `relation` on `type_name` in `model`.
fn relation<'m>(model: &'m str, type_name: &str, relation: &str) -> &'m str {
    let (_, declared) = model
        .split_once(&format!("type {type_name}\n"))
        .expect("the model declares the type");
    let prefix = format!("define {relation}: ");
    declared
        .lines()
        .take_while(|line| !line.starts_with("type "))
        .find_map(|line| line.trim().strip_prefix(prefix.as_str()))
        .expect("the type defines the relation")
}

/// Each share is a row of the membership table, so a table nothing identifies a row of
/// writes no share.
#[test]
fn a_request_value_membership_in_rows_nothing_identifies_writes_no_share() {
    let tuples = format_tuples(translated(&variant_schema("no_share")).tuple_queries());
    assert!(
        tuples.contains("skipped request value shares for"),
        "{tuples}"
    );
}

/// A membership naming the guarded row's own key reaches the shares from that row.
#[test]
fn a_request_value_membership_keyed_by_the_guarded_row_reaches_its_shares() {
    let sql = variant_schema("guarded_key");
    let model = translated(&sql).model();
    let can_select = relation(&model, "namespaces", "can_select");
    assert!(
        can_select.starts_with("gate_namespaces_read_")
            && can_select.contains(" from app_installations_share and "),
        "{model}"
    );
}
