use rls2fga::classifier::patterns::{
    BoolOp, ClassifiedExpr, Composite, PatternClass, RequestValueAbsent,
};
use rls2fga::parser::sql_parser::SessionSetting;
use rls2fga::translator::TranslatorBuilder;
use rls2fga::types::ConfidenceLevel;
use sqlparser::ast::DataType;

use crate::support::deployment::{db, deployment, typed_caller};

const DOCS: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE FUNCTION authz.caller_id() RETURNS UUID LANGUAGE sql STABLE SECURITY DEFINER
  SET search_path = '' AS $$ SELECT NULLIF(current_setting('app.user_id', true), '')::uuid $$;
ALTER FUNCTION authz.caller_id() OWNER TO authz_owner;
CREATE TABLE docs (id UUID PRIMARY KEY, owner_id UUID NOT NULL, editor_id UUID NOT NULL,
  shared BOOLEAN NOT NULL, title TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
";

/// The caller a request may leave unset.
fn unset_caller() -> SessionSetting {
    typed_caller("app.user_id", DataType::Uuid).may_be_unset()
}

/// The caller every request sets.
fn set_caller() -> SessionSetting {
    typed_caller("app.user_id", DataType::Uuid)
}

fn classify(caller: SessionSetting, clause: &str) -> ClassifiedExpr {
    let sql = format!("{DOCS} CREATE POLICY docs_read ON docs FOR SELECT USING ({clause});");
    TranslatorBuilder::new(deployment([caller]))
        .build()
        .classify(&db(&sql))
        .into_iter()
        .find(|policy| policy.name() == "docs_read")
        .and_then(|policy| policy.using_classification().cloned())
        .unwrap_or_else(|| panic!("`{clause}` should classify"))
}

/// Beside a grant holding for a request carrying no caller, the presence test keeps that
/// request out, so it stays a conjunct of its own.
#[test]
fn a_caller_presence_test_beside_a_caller_free_grant_gates_it() {
    for clause in [
        "shared AND NULLIF(current_setting('app.user_id', true), '') IS NOT NULL",
        "(SELECT authz.caller_id()) IS NOT NULL AND shared",
        "(owner_id = (SELECT authz.caller_id()) OR shared) \
         AND (SELECT authz.caller_id()) IS NOT NULL",
    ] {
        let classified = classify(unset_caller(), clause);
        let PatternClass::P8Composite(Composite {
            op: BoolOp::And,
            parts,
        }) = &classified.pattern
        else {
            panic!("`{clause}` should keep both conjuncts, got {classified:?}");
        };
        assert!(
            parts.iter().any(|part| matches!(
                part.pattern,
                PatternClass::P28RequestValueAbsent(RequestValueAbsent { negated: true, .. })
            )),
            "`{clause}`: {parts:?}"
        );
    }
}

/// A grant naming the caller holds for no request carrying none, so the presence test
/// beside it adds nothing.
#[test]
fn a_caller_presence_test_beside_a_grant_naming_the_caller_is_dropped() {
    for grant in [
        "owner_id = (SELECT authz.caller_id())",
        "(owner_id = (SELECT authz.caller_id()) OR editor_id = (SELECT authz.caller_id()))",
        "((owner_id = (SELECT authz.caller_id()) \
           AND editor_id IS DISTINCT FROM (SELECT authz.caller_id())) \
          OR (editor_id = (SELECT authz.caller_id()) \
           AND owner_id IS DISTINCT FROM (SELECT authz.caller_id())))",
        "(owner_id = (SELECT authz.caller_id()) AND title LIKE 'a%')",
    ] {
        let alone = classify(unset_caller(), grant);
        for clause in [
            format!("{grant} AND (SELECT authz.caller_id()) IS NOT NULL"),
            format!("authz.caller_id() IS NOT NULL AND {grant}"),
        ] {
            assert_eq!(classify(unset_caller(), &clause), alone, "`{clause}`");
        }
    }
}

/// A caller every request sets is never `NULL`, so testing it for presence keeps every
/// row whatever stands beside it.
#[test]
fn a_presence_test_of_a_caller_every_request_sets_is_dropped() {
    let shared = classify(set_caller(), "shared");
    assert_eq!(
        classify(
            set_caller(),
            "shared AND current_setting('app.user_id', true) IS NOT NULL"
        ),
        shared
    );
}

/// Read without `NULLIF(_, '')`, an unset caller reads as the `''` a pooled connection
/// holds, which `IS NOT NULL` keeps, so beside a caller-free grant the clause is refused.
#[test]
fn a_bare_presence_test_of_a_caller_a_request_may_leave_unset_is_refused() {
    let clause = "shared AND current_setting('app.user_id', true) IS NOT NULL";
    let classified = classify(unset_caller(), clause);
    assert_eq!(
        classified.confidence,
        ConfidenceLevel::D,
        "`{clause}`: {classified:?}"
    );
}
