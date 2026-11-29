use rls2fga::classifier::patterns::{
    BoolOp, ClassifiedExpr, Composite, DirectOwnership, ExcludedSet, MembershipExclusion,
    PatternClass, RequestValueAbsent, UnclassifiedExpr,
};
use rls2fga::parser::sql_parser::SessionSetting;
use rls2fga::translator::TranslatorBuilder;
use rls2fga::types::ColumnName;
use sqlparser::ast::DataType;

use crate::support::deployment::{db, deployment, typed_caller};

const GRANTS: &str = "
CREATE ROLE authz_owner NOLOGIN BYPASSRLS;
CREATE SCHEMA authz;
GRANT USAGE ON SCHEMA authz TO authz_owner;
CREATE FUNCTION authz.caller_id() RETURNS UUID LANGUAGE sql STABLE SECURITY DEFINER
  SET search_path = '' AS $$ SELECT NULLIF(current_setting('app.user_id', true), '')::uuid $$;
CREATE FUNCTION authz.bare_caller_id() RETURNS UUID LANGUAGE sql STABLE SECURITY DEFINER
  SET search_path = '' AS $$ SELECT current_setting('app.user_id', true)::uuid $$;
ALTER FUNCTION authz.caller_id() OWNER TO authz_owner;
ALTER FUNCTION authz.bare_caller_id() OWNER TO authz_owner;
CREATE TABLE grants (id UUID PRIMARY KEY, user_id UUID NOT NULL, nominee_id UUID,
  shared BOOLEAN NOT NULL);
ALTER TABLE grants ENABLE ROW LEVEL SECURITY;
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
    let sql = format!("{GRANTS} CREATE POLICY grants_read ON grants FOR SELECT USING ({clause});");
    TranslatorBuilder::new(deployment([caller]))
        .build()
        .classify(&db(&sql))
        .into_iter()
        .find(|policy| policy.name() == "grants_read")
        .and_then(|policy| policy.using_classification().cloned())
        .unwrap_or_else(|| panic!("`{clause}` should classify"))
}

/// The grant and the column whose rows `clause` removes from it, the removal keeping the
/// grant's grade.
fn excluded(caller: SessionSetting, clause: &str) -> (ClassifiedExpr, ColumnName) {
    let classified = classify(caller, clause);
    let PatternClass::MembershipExclusion(MembershipExclusion {
        base: Some(base),
        subtract,
    }) = classified.pattern
    else {
        panic!("`{clause}` should remove rows from a grant, got {classified:?}");
    };
    assert_eq!(classified.confidence, base.confidence, "`{clause}`");
    let [ExcludedSet::Owner(DirectOwnership { column })] = subtract.as_slice() else {
        panic!("`{clause}` should remove the rows naming the caller, got {subtract:?}");
    };
    (*base, column.clone())
}

fn refusal(caller: SessionSetting, clause: &str) -> String {
    match classify(caller, clause).pattern {
        PatternClass::Unknown(UnclassifiedExpr { reason, .. }) => reason,
        other => panic!("`{clause}` should be refused, got {other:?}"),
    }
}

/// Whether `base` is the flag alone, with no request test `AND`ed onto it.
fn is_ungated(base: &ClassifiedExpr) -> bool {
    !matches!(base.pattern, PatternClass::P8Composite(_))
}

#[test]
fn is_distinct_from_the_caller_removes_the_callers_rows_from_the_grant() {
    for clause in [
        "shared AND user_id IS DISTINCT FROM (SELECT authz.caller_id())",
        "shared AND (SELECT authz.caller_id()) IS DISTINCT FROM user_id",
        "shared AND user_id IS DISTINCT FROM NULLIF(current_setting('app.user_id', true), '')::uuid",
    ] {
        let (base, column) = excluded(unset_caller(), clause);
        assert_eq!(column, "user_id", "`{clause}`");
        assert!(is_ungated(&base), "`{clause}`: {base:?}");
    }
    let (base, _) = excluded(
        set_caller(),
        "shared AND user_id IS DISTINCT FROM current_setting('app.user_id', true)::uuid",
    );
    assert!(is_ungated(&base), "{base:?}");
}

/// Alone in a permissive clause the comparison grants everyone the rows not naming them.
#[test]
fn a_lone_caller_inequality_grants_everyone_else() {
    for (caller, clause) in [
        (
            unset_caller(),
            "user_id IS DISTINCT FROM (SELECT authz.caller_id())",
        ),
        (
            set_caller(),
            "user_id <> current_setting('app.user_id', true)::uuid",
        ),
    ] {
        let (base, _) = excluded(caller, clause);
        assert!(
            matches!(base.pattern, PatternClass::P10ConstantBool(_)),
            "`{clause}`: {base:?}"
        );
    }
}

/// `<>` compares `NULL` with a caller the request left unset, which keeps no row, so the
/// grant needs the request to carry the caller. A caller every request sets needs no test.
#[test]
fn unequal_to_a_caller_a_request_may_leave_unset_needs_the_caller_carried() {
    let (base, column) = excluded(
        unset_caller(),
        "shared AND user_id <> (SELECT authz.caller_id())",
    );
    assert_eq!(column, "user_id");
    let PatternClass::P8Composite(Composite {
        op: BoolOp::And,
        parts,
    }) = &base.pattern
    else {
        panic!("the grant should carry the presence test, got {base:?}");
    };
    assert!(
        parts.iter().any(|part| matches!(
            &part.pattern,
            PatternClass::P28RequestValueAbsent(RequestValueAbsent {
                negated: true,
                source,
            }) if source.setting_key() == "app.user_id"
        )),
        "{parts:?}"
    );
    let (base, _) = excluded(
        set_caller(),
        "shared AND user_id <> current_setting('app.user_id', true)::uuid",
    );
    assert!(is_ungated(&base), "{base:?}");
}

/// A `NULL` column is hidden by `<>` from every request and by `IS DISTINCT FROM` from a
/// request carrying no caller, while no tuple names that row.
#[test]
fn a_nullable_column_is_refused_where_its_null_hides_the_row() {
    for (caller, clause, reason) in [
        (
            unset_caller(),
            "shared AND nominee_id <> (SELECT authz.caller_id())",
            "nominee_id' compared with the caller through <> must be provably non-null",
        ),
        (
            set_caller(),
            "shared AND nominee_id <> current_setting('app.user_id', true)::uuid",
            "nominee_id' compared with the caller through <> must be provably non-null",
        ),
        (
            unset_caller(),
            "shared AND nominee_id IS DISTINCT FROM (SELECT authz.caller_id())",
            "nominee_id' compared with a caller a request may leave unset through IS DISTINCT \
             FROM must be provably non-null",
        ),
    ] {
        let refused = refusal(caller, clause);
        assert!(refused.contains(reason), "`{clause}`: {refused}");
    }
    let (_, column) = excluded(
        set_caller(),
        "shared AND nominee_id IS DISTINCT FROM current_setting('app.user_id', true)::uuid",
    );
    assert_eq!(column, "nominee_id");
}

/// Without `NULLIF(_, '')` an unset caller reads as the `''` a pooled connection holds,
/// which the cast to `uuid` raises on.
#[test]
fn a_bare_read_of_a_caller_a_request_may_leave_unset_is_refused() {
    for clause in [
        "shared AND user_id IS DISTINCT FROM (SELECT authz.bare_caller_id())",
        "shared AND user_id <> current_setting('app.user_id', true)::uuid",
    ] {
        let refused = refusal(unset_caller(), clause);
        assert!(
            refused.contains("reads a caller a request may leave unset without NULLIF"),
            "`{clause}`: {refused}"
        );
    }
}

/// A cast that can rename either side compares values the model does not, so the clause
/// is never read as the rows naming the caller.
#[test]
fn a_renaming_cast_on_either_side_is_not_read_as_the_callers_rows() {
    for clause in [
        "shared AND user_id::varchar(4) IS DISTINCT FROM (SELECT authz.caller_id())::varchar(4)",
        "shared AND user_id IS DISTINCT FROM (SELECT authz.caller_id())::varchar(4)::uuid",
    ] {
        let classified = classify(unset_caller(), clause);
        assert!(
            !matches!(
                classified.pattern,
                PatternClass::MembershipExclusion(MembershipExclusion { ref subtract, .. })
                    if matches!(subtract.as_slice(), [ExcludedSet::Owner(_)])
            ),
            "`{clause}`: {classified:?}"
        );
    }
}

/// The report names the column whose rows naming the caller the grant leaves out.
#[test]
fn the_report_names_the_column_compared_with_the_caller() {
    let sql = format!(
        "{GRANTS} CREATE POLICY grants_read ON grants FOR SELECT \
         USING (shared AND user_id IS DISTINCT FROM (SELECT authz.caller_id()));"
    );
    let report = TranslatorBuilder::new(deployment([unset_caller()]))
        .build()
        .translate(&db(&sql))
        .expect("the schema translates")
        .outputs()
        .expect("every clause should translate")
        .report();
    assert!(report.contains(" but not user_id = user"), "{report}");
}

/// `current_setting` without `missing_ok` raises `42704` for a request carrying no caller,
/// which `IS DISTINCT FROM` would keep every row for.
#[test]
fn a_read_of_an_unset_caller_without_missing_ok_is_refused() {
    for clause in [
        "shared AND user_id IS DISTINCT FROM NULLIF(current_setting('app.user_id'), '')::uuid",
        "shared AND user_id <> NULLIF(current_setting('app.user_id'), '')::uuid",
    ] {
        let refused = refusal(unset_caller(), clause);
        assert!(
            refused.contains("without missing_ok"),
            "`{clause}`: {refused}"
        );
    }
}
