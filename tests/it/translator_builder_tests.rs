use rls2fga::classifier::function_registry::FunctionRegistry;
use rls2fga::classifier::patterns::{
    CallerScalarEqualsConstant, ConstantInCallerSet, DirectOwnership, ExistsMembership,
    MembershipInCallerSet, PatternClass, RowValueEqualsCallerScalar, RowValueInCallerSet,
    UnclassifiedExpr,
};
use rls2fga::parser::function_analyzer::FunctionSemantic;
use rls2fga::parser::sql_parser::{SessionSetting, SettingPresence, SettingValue};
use rls2fga::translator::{PlanningError, Translator, TranslatorBuilder};
use rls2fga::types::ConfidenceLevel;
use sqlparser::ast::DataType;

use crate::support::catalog::Schema;
use crate::support::deployment::{
    caller, caller_deployment_with, delimited, delimited_set, deployment, json_array, json_setting,
    scalar, translator_builder, typed_caller, typed_scalar,
};

fn schema_translator(schema: &str, translator: Translator) -> (Schema, Translator) {
    (
        Schema::parse(schema).expect("schema should parse"),
        translator,
    )
}

fn settings_case(schema: &str, settings: Vec<SessionSetting>) -> (Schema, Translator) {
    schema_translator(
        schema,
        TranslatorBuilder::new(caller_deployment_with(settings)).build(),
    )
}

#[derive(Clone, Copy, Debug)]
enum SubjectDeclaration {
    Declared,
    Optional,
    Undeclared,
    WrongSeparator,
}

fn subject_set_case(declaration: SubjectDeclaration) -> (Schema, Translator) {
    let separator = match declaration {
        SubjectDeclaration::WrongSeparator => ";",
        _ => ",",
    };
    let settings = match declaration {
        SubjectDeclaration::Declared | SubjectDeclaration::WrongSeparator => {
            vec![delimited_set("app.subjects", ",")]
        }
        SubjectDeclaration::Optional => vec![delimited_set("app.subjects", ",").may_be_unset()],
        SubjectDeclaration::Undeclared => Vec::new(),
    };
    settings_case(
        &format!(
            "
CREATE TABLE notes(id INT PRIMARY KEY, owner TEXT);
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON notes FOR SELECT USING (
    owner = ANY(string_to_array(current_setting('app.subjects', true), '{separator}'))
);
"
        ),
        settings,
    )
}

fn membership_set_case(declared: bool) -> (Schema, Translator) {
    settings_case(
        r"
CREATE TABLE papers (id INT PRIMARY KEY, owner TEXT);
CREATE TABLE paper_shares (paper_id INT, viewer TEXT, PRIMARY KEY (paper_id, viewer));
ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON papers FOR SELECT USING (
    EXISTS (
        SELECT 1 FROM paper_shares s
        WHERE s.paper_id = papers.id
          AND s.viewer = ANY(string_to_array(current_setting('app.subjects', true), ','))
    )
);
",
        if declared {
            vec![delimited_set("app.subjects", ",")]
        } else {
            Vec::new()
        },
    )
}

fn classified_case(case: &(Schema, Translator)) -> Vec<(String, PatternClass, ConfidenceLevel)> {
    case.0
        .classify(&case.1)
        .into_iter()
        .filter_map(|policy| {
            let using = policy
                .using_classification()
                .or_else(|| policy.with_check_classification())?
                .clone();
            Some((policy.name().to_string(), using.pattern, using.confidence))
        })
        .collect()
}

#[test]
fn translator_builder_default_settings_reject_timezone_accessor_inference() {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION wrong_user_id() RETURNS UUID
  LANGUAGE sql STABLE
  AS 'SELECT current_setting(''timezone'')';
CREATE POLICY p ON docs FOR SELECT USING (owner_id = wrong_user_id());
";
    let db = Schema::parse(sql)
        .expect("schema should parse")
        .parser_only("UUID accessor returns TEXT without a cast");
    let translator = translator_builder().build();

    let classified = db.classify(&translator);
    let using = classified[0]
        .using_classification()
        .expect("expected USING classification");
    assert!(
        !matches!(
            &using.pattern,
            PatternClass::P3DirectOwnership(DirectOwnership { .. })
        ),
        "timezone-based current_setting must not infer direct ownership, got: {:?}",
        using.pattern
    );
}

/// A wrapper whose whole body reads a setting the deployment declares as the caller is
/// an accessor, whatever the setting is called.
#[test]
fn a_declared_caller_setting_enables_schema_inference() {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION who() RETURNS UUID
  LANGUAGE sql STABLE
  AS 'SELECT current_setting(''app.who'')';
CREATE POLICY p ON docs FOR SELECT USING (owner_id = who());
";
    let db = Schema::parse(sql)
        .expect("schema should parse")
        .parser_only("UUID accessor returns TEXT without a cast");
    let translator = TranslatorBuilder::new(deployment([caller("app.who")])).build();

    let classified = db.classify(&translator);
    let using = classified[0]
        .using_classification()
        .expect("expected USING classification");
    assert!(
        matches!(&using.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
        "a declared caller setting should infer direct ownership, got: {:?}",
        using.pattern
    );
    assert_eq!(
        using.confidence,
        ConfidenceLevel::A,
        "schema-inferred accessor should classify P3 at confidence A",
    );
}

#[test]
fn translator_builder_default_settings_rejects_uuid_array_accessor_inference() {
    let case = {
        schema_translator(
            &format!(
                "{}{}",
                crate::support::deployment::ROLES,
                r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID[]);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION listed_ids_accessor() RETURNS UUID[]
  LANGUAGE sql STABLE
  AS 'SELECT current_setting(''app.current_user_id'')::uuid[]';
CREATE POLICY p ON docs FOR SELECT USING (owner_id = listed_ids_accessor());
"
            ),
            translator_builder().build(),
        )
    };
    let db = case.0;
    let translator = case.1;

    let classified = db.classify(&translator);
    let using = classified[0]
        .using_classification()
        .expect("expected USING classification");
    assert!(
        !matches!(
            &using.pattern,
            PatternClass::P3DirectOwnership(DirectOwnership { .. })
        ),
        "UUID[] accessors must not infer direct ownership, got: {:?}",
        using.pattern
    );
}

#[test]
fn translator_builder_accepts_direct_accessor_with_keyword_substring_alias() {
    let sql = r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION current_user_id() RETURNS UUID
  LANGUAGE sql STABLE
  AS 'SELECT current_setting(''app.current_user_id'') AS from_id';
CREATE POLICY p ON docs FOR SELECT USING (owner_id = current_user_id());
";
    let db = Schema::parse(sql)
        .expect("schema should parse")
        .parser_only("UUID accessor returns TEXT without a cast");
    let translator = translator_builder().build();

    let classified = db.classify(&translator);
    let using = classified[0]
        .using_classification()
        .expect("expected USING classification");
    assert!(
        matches!(&using.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
        "direct accessor with alias substring should still infer P3 ownership, got: {:?}",
        using.pattern
    );
}

#[test]
fn translator_builder_registry_json_and_deployment_work_together() {
    let case = {
        schema_translator(
            &format!(
                "{}{}",
                crate::support::deployment::ROLES,
                r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION oauth_token() RETURNS UUID LANGUAGE plpgsql AS 'BEGIN RETURN NULL; END';
CREATE POLICY p ON docs FOR SELECT USING (owner_id = oauth_token());
"
            ),
            TranslatorBuilder::new(deployment([caller("tenant.current_user_uuid")]))
                .with_registry_json(
                    r#"{"oauth_token": {"kind":"current_user_accessor","returns":"uuid"}}"#,
                )
                .expect("registry json should parse")
                .build(),
        )
    };
    let db = case.0;
    let translator = case.1;

    let classified = db.classify(&translator);
    let using = classified[0]
        .using_classification()
        .expect("expected USING classification");
    assert!(
        matches!(&using.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
        "registry-provided accessor should classify as direct ownership, got: {:?}",
        using.pattern
    );
    assert_eq!(using.confidence, ConfidenceLevel::A);
}

/// A declared caller setting names the caller wherever the call sits. Nothing forces a
/// policy to route the read through a declared function, and a wrapper's return type
/// says nothing about whether its value identifies the caller.
#[test]
fn translator_builder_names_the_caller_from_an_inline_setting() {
    let case = {
        schema_translator(
            r"
CREATE TABLE notes(id INTEGER PRIMARY KEY, owner TEXT);
ALTER TABLE notes ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON notes FOR SELECT USING (owner = current_setting('app.user_id', true));
",
            TranslatorBuilder::new(deployment([caller("app.user_id")])).build(),
        )
    };
    let db = case.0;
    let translator = case.1;

    let classified = db.classify(&translator);
    let using = classified[0]
        .using_classification()
        .expect("expected USING classification");
    assert!(
        matches!(&using.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner"),
        "a declared setting read inline should infer direct ownership, got: {:?}",
        using.pattern
    );
    assert_eq!(
        using.confidence,
        ConfidenceLevel::A,
        "declaring the setting is the same statement a registered accessor makes",
    );
}

/// A wrapper resolves to the setting it reads, so its body has to be that read, bare or
/// through `NULLIF(_, '')`, and nothing else. With a `FROM` and a `WHERE` the function
/// yields no row once the guard is gone, so it returns NULL and `PostgreSQL` hides every
/// row, while resolving it to the setting would grant every row the request's value
/// matches.
///
/// The caller identity half of this door is guarded by `is_direct_accessor_body`. This
/// covers the declared value half, which reaches the setting through `SettingReader`
/// instead and so never meets that guard.
#[test]
fn a_wrapper_whose_body_can_return_no_row_does_not_resolve_to_its_key() {
    const TENANT_WRAPPER_BODIES: [&str; 2] = [
        "SELECT current_setting(''app.tenant_id'')::uuid FROM kill_switch WHERE enabled",
        "SELECT current_setting(''app.tenant_id'')::uuid",
    ];

    fn tenant_wrapper_case(body: &str) -> (Schema, Translator) {
        settings_case(
            &format!(
                "CREATE TABLE documents(id UUID PRIMARY KEY, tenant_id UUID);\n\
             CREATE TABLE kill_switch(enabled BOOLEAN);\n\
             ALTER TABLE documents ENABLE ROW LEVEL SECURITY;\n\
             CREATE FUNCTION gated_tenant() RETURNS UUID LANGUAGE sql STABLE AS '{body}';\n\
             CREATE POLICY p ON documents FOR SELECT USING (tenant_id = gated_tenant());\n"
            ),
            vec![typed_scalar("app.tenant_id", DataType::Uuid)],
        )
    }

    let classify = |body: &str| classified_case(&tenant_wrapper_case(body)).remove(0).1;

    let gated = classify(TENANT_WRAPPER_BODIES[0]);
    assert!(
        matches!(gated, PatternClass::Unknown(UnclassifiedExpr { .. })),
        "a body that can return no row does not resolve to its key, got: {gated:?}"
    );

    // The companion half, so the guard is known to be narrow rather than blanket: the
    // same read with nothing around it still resolves to the declared key.
    let plain = classify(TENANT_WRAPPER_BODIES[1]);
    assert!(
        matches!(&plain, PatternClass::P15RowValueEqualsCallerScalar(RowValueEqualsCallerScalar { column, .. }) if column == "tenant_id"),
        "a body that is only the read still resolves to its key, got: {plain:?}"
    );
}

/// The same hole on the caller identity door, reached by a clause the token scan in
/// `is_direct_accessor_body` does not look at. `LIMIT 0` yields no row, so the function
/// returns NULL and `PostgreSQL` hides every row, while naming the caller grants owners.
#[test]
fn an_accessor_body_that_can_return_no_row_does_not_name_the_caller() {
    const CALLER_WRAPPER_BODIES: [&str; 2] = [
        "SELECT current_setting(''app.user_id'', true) LIMIT 0",
        "SELECT current_setting(''app.user_id'', true)",
    ];

    fn caller_wrapper_case(body: &str) -> (Schema, Translator) {
        schema_translator(
            &format!(
                "CREATE TABLE notes(id INTEGER PRIMARY KEY, owner TEXT);\n\
             ALTER TABLE notes ENABLE ROW LEVEL SECURITY;\n\
             CREATE FUNCTION who() RETURNS TEXT LANGUAGE sql STABLE AS '{body}';\n\
             CREATE POLICY p ON notes FOR SELECT USING (owner = who());\n"
            ),
            translator_builder().build(),
        )
    }

    let classify = |body: &str| classified_case(&caller_wrapper_case(body)).remove(0).1;

    let limited = classify(CALLER_WRAPPER_BODIES[0]);
    assert!(
        matches!(limited, PatternClass::Unknown(UnclassifiedExpr { .. })),
        "a body limited to no row does not name the caller, got: {limited:?}"
    );

    let plain = classify(CALLER_WRAPPER_BODIES[1]);
    assert!(
        matches!(&plain, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner"),
        "a body that is only the read still names the caller, got: {plain:?}"
    );
}

/// A helper naming the columns one translator classifies as owned, so a test asserting
/// what is refused also asserts what is admitted under the same deployment.
fn owned_columns(translator: &Translator, db: &Schema) -> Vec<String> {
    let mut owned: Vec<String> = db
        .classify(translator)
        .iter()
        .filter_map(|policy| match policy.using_classification()?.pattern {
            PatternClass::P3DirectOwnership(DirectOwnership { ref column }) => {
                Some(column.to_string())
            }
            _ => None,
        })
        .collect();
    owned.sort();
    owned
}

/// Only what the deployment declares is read, so a setting it does not declare names
/// nobody. Trusting every setting would read a tenant identifier as a user and grant one
/// tuple per tenant. The declared setting beside it is the control, since refusing
/// everything would satisfy the refusal alone.
#[test]
fn translator_builder_does_not_name_the_caller_from_an_undeclared_setting() {
    let case = {
        schema_translator(
            r"
CREATE TABLE rows_(id INTEGER PRIMARY KEY, tenant_id TEXT, owner_id TEXT);
ALTER TABLE rows_ ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_tenant ON rows_ FOR SELECT USING (tenant_id = current_setting('app.tenant_id', true));
CREATE POLICY p_owner ON rows_ FOR UPDATE USING (owner_id = current_setting('app.user_id', true));
",
            TranslatorBuilder::new(deployment([caller("app.user_id")])).build(),
        )
    };

    assert_eq!(
        owned_columns(&case.1, &case.0),
        ["owner_id"],
        "the declared setting names the caller and the undeclared one names nobody"
    );
}

/// Every recognizer asks one predicate who the caller is, so a declared setting reaches
/// the membership subquery too.
#[test]
fn translator_builder_names_the_caller_from_an_inline_setting_inside_a_membership_subquery() {
    let case = {
        schema_translator(
            r"
CREATE TABLE docs(id UUID PRIMARY KEY);
CREATE TABLE doc_members(doc_id UUID REFERENCES docs(id), user_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (EXISTS (
  SELECT 1 FROM doc_members m
  WHERE m.doc_id = docs.id AND m.user_id = current_setting('app.user_id', true)
));
",
            TranslatorBuilder::new(deployment([caller("app.user_id")])).build(),
        )
    };
    let db = case.0;
    let translator = case.1;

    let classified = db.classify(&translator);
    let using = classified[0]
        .using_classification()
        .expect("expected USING classification");
    assert!(
        matches!(
            &using.pattern,
            PatternClass::P4ExistsMembership(ExistsMembership { join_table, user_column, .. })
                if join_table.name() == "doc_members" && user_column == "user_id"
        ),
        "a declared setting read inline should carry the membership too, got: {:?}",
        using.pattern
    );
}

/// A text identity is at least as common as a UUID one, and the declared return type
/// says nothing about whether the body's value identifies the caller.
#[test]
fn translator_builder_infers_a_text_returning_accessor_from_its_body() {
    let case = {
        schema_translator(
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE FUNCTION app_user_id() RETURNS TEXT
  LANGUAGE sql STABLE
  AS 'SELECT current_setting(''app.user_id'', true)';
CREATE POLICY p ON docs FOR SELECT USING (owner_id = app_user_id());
",
            translator_builder().build(),
        )
    };
    let db = case.0;
    let translator = case.1;

    let classified = db.classify(&translator);
    let using = classified[0]
        .using_classification()
        .expect("expected USING classification");
    assert!(
        matches!(&using.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
        "a TEXT accessor body should infer direct ownership, got: {:?}",
        using.pattern
    );
}

/// A cast to the type the deployment declares the caller in changes the type, not who
/// the value belongs to, so it must not decide whether the setting names the caller.
/// Declared as text, the cast can rename the caller and the clause is refused.
#[test]
fn translator_builder_names_the_caller_through_a_cast_to_its_declared_type() {
    fn cast_caller_case(declared_uuid: bool) -> (Schema, Translator) {
        let setting = if declared_uuid {
            typed_caller("app.user_id", DataType::Uuid)
        } else {
            caller("app.user_id")
        };
        schema_translator(
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = current_setting('app.user_id', true)::uuid);
",
            TranslatorBuilder::new(deployment([setting])).build(),
        )
    }

    let classify = |declared_uuid: bool| {
        let case = cast_caller_case(declared_uuid);
        case.0
            .classify(&case.1)
            .remove(0)
            .using_classification()
            .cloned()
            .expect("expected USING classification")
    };

    let declared = classify(true);
    assert!(
        matches!(&declared.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
        "a cast to the declared type should infer direct ownership, got: {:?}",
        declared.pattern
    );
    assert_eq!(
        declared.confidence,
        ConfidenceLevel::A,
        "a cast is not indirection",
    );
    let undeclared = classify(false);
    assert!(
        matches!(
            &undeclared.pattern,
            PatternClass::Unknown(UnclassifiedExpr { .. })
        ),
        "a cast to another type can rename the caller, got: {:?}",
        undeclared.pattern
    );
}

/// A login token holds the identity in a field, and only the deployment says which field
/// that is. Declaring the whole token as the caller names none of its fields, and
/// declaring the `sub` field names that field alone.
#[test]
fn a_token_names_the_caller_only_through_the_field_declared_as_the_caller() {
    fn token_caller_case(field: bool) -> (Schema, Translator) {
        let setting = if field {
            json_setting(
                "request.jwt.claims",
                [(&["sub"], SettingValue::Caller(DataType::Text))],
            )
        } else {
            caller("request.jwt.claims")
        };
        schema_translator(
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT, tenant_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p_owner ON docs FOR SELECT
  USING (owner_id = current_setting('request.jwt.claims', true)::json->>'sub');
CREATE POLICY p_tenant ON docs FOR UPDATE
  USING (tenant_id = current_setting('request.jwt.claims', true)::json->>'tenant');
",
            TranslatorBuilder::new(deployment([setting])).build(),
        )
    }

    let whole = token_caller_case(false);
    assert!(
        owned_columns(&whole.1, &whole.0).is_empty(),
        "a field of the token is not the token's value"
    );

    let field = token_caller_case(true);
    assert_eq!(
        owned_columns(&field.1, &field.0),
        ["owner_id"],
        "the field declared as the caller names the caller, its sibling does not"
    );
}

/// Which setting holds the caller is the deployment's to say, so any custom setting works
/// the moment the deployment declares it.
#[test]
fn translator_builder_names_the_caller_from_any_setting_declared_as_the_caller() {
    let case = {
        schema_translator(
            r"
CREATE TABLE rows_(id INTEGER PRIMARY KEY, tenant_id TEXT);
ALTER TABLE rows_ ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON rows_ FOR SELECT USING (tenant_id = current_setting('app.tenant_id', true));
",
            TranslatorBuilder::new(deployment([caller("app.tenant_id")])).build(),
        )
    };
    let db = case.0;
    let translator = case.1;

    let classified = db.classify(&translator);
    let using = classified[0]
        .using_classification()
        .expect("expected USING classification");
    assert!(
        matches!(&using.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "tenant_id"),
        "the declared setting decides, whatever it is called, got: {:?}",
        using.pattern
    );
}

/// `PostgreSQL` folds a setting name when it looks it up, so two spellings of one setting
/// name one setting and have to name one caller.
#[test]
fn translator_builder_folds_the_case_of_a_setting_name() {
    let case = {
        schema_translator(
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = current_setting('APP.User_Id', true));
",
            TranslatorBuilder::new(deployment([caller("app.USER_ID")])).build(),
        )
    };
    let db = case.0;
    let translator = case.1;

    let classified = db.classify(&translator);
    let using = classified[0]
        .using_classification()
        .expect("expected USING classification");
    assert!(
        matches!(&using.pattern, PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "owner_id"),
        "one setting under two spellings is one caller, got: {:?}",
        using.pattern
    );
}

#[test]
fn function_and_setting_names_use_separate_namespaces() {
    let case = {
        let mut registry = FunctionRegistry::new();
        registry.register_if_absent(
            "app.tenant_id",
            &FunctionSemantic::CurrentUserAccessor {
                returns: "uuid".to_string(),
            },
        );
        schema_translator(
            r"
CREATE TABLE docs(id UUID PRIMARY KEY, tenant_id TEXT);
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (
    tenant_id = current_setting('app.tenant_id', true)
);
",
            TranslatorBuilder::new(deployment([scalar("app.tenant_id")]))
                .with_registry(registry)
                .build(),
        )
    };
    let classified = case.0.classify(&case.1);
    let using = classified[0]
        .using_classification()
        .expect("the policy has a USING clause");

    assert!(matches!(
        &using.pattern,
        PatternClass::P15RowValueEqualsCallerScalar(RowValueEqualsCallerScalar { column, .. })
            if column == "tenant_id"
    ));
}

/// The deployment names roles the schema has to declare, so a schema that does not is
/// refused before anything is planned, naming the missing role.
#[test]
fn a_schema_without_the_deployments_roles_is_refused() {
    fn deployment_roles_case(with_roles: bool) -> (Schema, Translator) {
        let roles = if with_roles {
            crate::support::deployment::ROLES
        } else {
            ""
        };
        schema_translator(
            &format!("{roles}CREATE TABLE docs(id UUID PRIMARY KEY);"),
            translator_builder().build(),
        )
    }

    let case = deployment_roles_case(false);
    let refused = case
        .0
        .translate(&case.1)
        .expect_err("the schema declares no role");
    assert!(
        matches!(refused, PlanningError::Deployment(_)),
        "the refusal is the deployment's, got: {refused:?}"
    );
    assert!(
        refused.to_string().contains("app_login"),
        "the refusal names the login role first, got: {refused}"
    );

    let case = deployment_roles_case(true);
    let translator = &case.1;
    assert_eq!(translator.deployment().login_role(), "app_login");
    case.0
        .translate(translator)
        .expect("the same schema with the roles declared translates");
}

// ── The session setting vocabulary ──────────────────────────────────

/// Inventory row 1 and `shares_read`: the caller's held set against a row column.
#[test]
fn a_declared_set_holds_the_rows_value() {
    let classified = classified_case(&subject_set_case(SubjectDeclaration::Declared));
    assert!(
        matches!(
            &classified[0].1,
            PatternClass::P14RowValueInCallerSet(RowValueInCallerSet { column, source, .. })
                if column == "owner" && source.request_parameter() == "app_subjects"
        ),
        "a declared set holding the row's value is the whole grant, got {:?}",
        classified[0].1
    );
}

/// The source a pattern carries is the deployment's declaration, what it holds and
/// whether a request may leave it unset included.
#[test]
fn a_read_carries_the_declaration_it_resolved_to() {
    let classified = classified_case(&subject_set_case(SubjectDeclaration::Optional));
    let PatternClass::P14RowValueInCallerSet(RowValueInCallerSet { source, .. }) = &classified[0].1
    else {
        panic!("a declared set, got {:?}", classified[0].1);
    };
    assert_eq!(source.value(), &delimited(","));
    assert_eq!(source.presence(), SettingPresence::MayBeUnset);
    assert_eq!(source.setting_key(), "app.subjects");
    assert_eq!(source.path(), &[] as &[String]);
}

/// A set the policy splits on another delimiter than the deployment joins it with names
/// elements no request sends, so the read is refused and the refusal names both
/// delimiters.
#[test]
fn a_split_on_another_separator_than_declared_is_refused() {
    let classified = classified_case(&subject_set_case(SubjectDeclaration::WrongSeparator));
    let PatternClass::Unknown(UnclassifiedExpr { reason, .. }) = &classified[0].1 else {
        panic!(
            "a split on ';' of a set joined by ',' is refused, got {:?}",
            classified[0].1
        );
    };
    assert!(
        reason.contains(
            "current_setting('app.subjects') is split on ';' and the deployment declares it \
             as a set joined by ',' of text"
        ),
        "the refusal names both delimiters, got: {reason}"
    );
}

/// Inventory row 6: the caller's set arrives as a real list inside the token rather than
/// as a delimited string. Both spellings are the same database, so both must land alike.
#[test]
fn a_declared_set_inside_the_token_holds_the_rows_value() {
    for (label, case) in {
        const CLAIM: &str = "jsonb_array_elements_text(\
                         current_setting('request.jwt.claims')::jsonb -> 'teams')";
        [
            ("6a", format!("team_id IN (SELECT {CLAIM})")),
            ("6c", format!("team_id = ANY (ARRAY(SELECT {CLAIM}))")),
        ]
        .into_iter()
        .map(|(label, clause)| {
            (
                format!("translator_builder/{label}"),
                settings_case(
                    &format!(
                        "CREATE TABLE documents(id UUID PRIMARY KEY, team_id TEXT);\n\
                 ALTER TABLE documents ENABLE ROW LEVEL SECURITY;\n\
                 CREATE POLICY p ON documents FOR SELECT USING ({clause});\n"
                    ),
                    vec![json_setting(
                        "request.jwt.claims",
                        [(&["teams"], json_array())],
                    )],
                ),
            )
        })
        .collect::<Vec<_>>()
    } {
        let classified = classified_case(&case);
        assert!(
            matches!(
                &classified[0].1,
                PatternClass::P14RowValueInCallerSet(RowValueInCallerSet { column, source, separator })
                    if column == "team_id"
                    && source.request_parameter() == "request_jwt_claims_teams"
                    && separator.is_none()
            ),
            "{label}: a real list has no separator to send, got {:?}",
            classified[0].1
        );
        assert_eq!(
            classified[0].2,
            ConfidenceLevel::B,
            "{label}: a claim path is indirection and caps at B"
        );
    }
}

/// Inventory row 8: the caller's set arrives from a set returning function, admitted
/// only because that function's whole body expands a declared setting. Both spellings
/// are the same database, so both must land alike.
#[test]
fn a_set_returning_wrapper_over_a_declared_setting_holds_the_rows_value() {
    for (label, case) in {
        [
        ("8b", "team_id IN (SELECT user_teams())"),
        ("8a", "team_id = ANY (ARRAY(SELECT user_teams()))"),
    ]
    .into_iter()
    .map(|(label, clause)| {
        (format!("translator_builder/{label}"), settings_case(
            &format!(
                "CREATE TABLE documents(id UUID PRIMARY KEY, team_id TEXT);\n\
                 CREATE FUNCTION user_teams() RETURNS SETOF TEXT LANGUAGE sql STABLE\n\
                   AS 'SELECT unnest(string_to_array(current_setting(''app.teams'', true), '','')) ';\n\
                 ALTER TABLE documents ENABLE ROW LEVEL SECURITY;\n\
                 CREATE POLICY p ON documents FOR SELECT USING ({clause});\n"
            ),
            vec![delimited_set("app.teams", ",")],
        ))
    })
    .collect::<Vec<_>>()
    } {
        let classified = classified_case(&case);
        assert!(
            matches!(
                &classified[0].1,
                PatternClass::P14RowValueInCallerSet(RowValueInCallerSet { column, source, separator })
                    if column == "team_id"
                    && source.request_parameter() == "app_teams"
                    && separator.as_deref() == Some(",")
            ),
            "{label}: the wrapper carries the split its body performs, got {:?}",
            classified[0].1
        );
    }
}

/// Inventory row 5: one request value against a row column.
#[test]
fn a_declared_scalar_equals_the_rows_value() {
    let classified = classified_case(&{
        settings_case(
            r"
CREATE TABLE tenants(id UUID PRIMARY KEY);
CREATE TABLE documents(id UUID PRIMARY KEY, tenant_id UUID NOT NULL REFERENCES tenants(id));
ALTER TABLE documents ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON documents FOR SELECT USING (tenant_id = current_setting('app.tenant_id')::uuid);
",
            vec![typed_scalar("app.tenant_id", DataType::Uuid)],
        )
    });
    assert!(
        matches!(
            &classified[0].1,
            PatternClass::P15RowValueEqualsCallerScalar(RowValueEqualsCallerScalar { column, source })
                if column == "tenant_id" && source.request_parameter() == "app_tenant_id"
        ),
        "a declared scalar equal to the row's value is the grant, got {:?}",
        classified[0].1
    );
}

/// Inventory row 10: a constant against the caller's held set, no row column at all.
#[test]
fn a_declared_set_holds_a_constant() {
    let classified = classified_case(&{
        settings_case(
            r"
CREATE TABLE audit_log(id UUID PRIMARY KEY, actor TEXT);
ALTER TABLE audit_log ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON audit_log FOR SELECT USING (
    'admin' = ANY(string_to_array(current_setting('app.roles', true), ','))
);
",
            vec![delimited_set("app.roles", ",")],
        )
    });
    assert!(
        matches!(
            &classified[0].1,
            PatternClass::P16ConstantInCallerSet(ConstantInCallerSet { value, source, .. })
                if value == "admin" && source.request_parameter() == "app_roles"
        ),
        "the request alone decides this grant, got {:?}",
        classified[0].1
    );
}

/// The token's `aal` field, declared as one text value.
fn aal_claim() -> SessionSetting {
    json_setting(
        "request.jwt.claims",
        [(&["aal"], SettingValue::Scalar(DataType::Text))],
    )
}

/// A declared field of the caller's token reached through its helper function.
#[test]
fn a_declared_claim_field_equals_a_constant_through_its_wrapper() {
    let classified = classified_case(&{
        settings_case(
            r"
CREATE TABLE users(id UUID PRIMARY KEY);
CREATE TABLE documents(id UUID PRIMARY KEY, owner_id UUID NOT NULL REFERENCES users(id));
CREATE FUNCTION jwt() RETURNS JSONB LANGUAGE sql STABLE
    AS 'SELECT current_setting(''request.jwt.claims'')::jsonb';
ALTER TABLE documents ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON documents AS RESTRICTIVE FOR SELECT
    USING ((SELECT jwt() ->> 'aal') = 'aal2');
",
            vec![aal_claim()],
        )
    });
    assert!(
        matches!(
            &classified[0].1,
            PatternClass::P17CallerScalarEqualsConstant(CallerScalarEqualsConstant { value, source })
                if value == "aal2" && source.request_parameter() == "request_jwt_claims_aal"
        ),
        "a declared token field is a request value, got {:?}",
        classified[0].1
    );
}

/// The same field written against the setting itself, so the two spellings are one
/// declaration and cannot disagree.
#[test]
fn a_declared_claim_field_is_reached_through_either_spelling() {
    let classified = classified_case(&{
        settings_case(
            r"
CREATE TABLE documents(id UUID PRIMARY KEY, owner_id UUID);
ALTER TABLE documents ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON documents FOR SELECT
    USING (current_setting('request.jwt.claims')::jsonb ->> 'aal' = 'aal2');
",
            vec![aal_claim()],
        )
    });
    assert!(
        matches!(
            &classified[0].1,
            PatternClass::P17CallerScalarEqualsConstant(CallerScalarEqualsConstant { value, .. }) if value == "aal2"
        ),
        "the inline spelling and the wrapper spelling are one declaration, got {:?}",
        classified[0].1
    );
}

/// An undeclared setting stays unreadable, so the door opens only where a deployment said
/// so.
#[test]
fn an_undeclared_key_still_yields_unknown() {
    let classified = classified_case(&subject_set_case(SubjectDeclaration::Undeclared));
    assert!(
        matches!(
            &classified[0].1,
            PatternClass::Unknown(UnclassifiedExpr { .. })
        ),
        "nothing declared this setting, so nothing may read it, got {:?}",
        classified[0].1
    );
}

/// Inventory row 3: the caller's held set tested inside a membership subquery. The
/// sharing row is the table's authority and the held set is the request's, so the grant
/// is a request-completed gate on the parent, keyed by the sharing row's parent column.
#[test]
fn a_declared_set_inside_a_membership_subquery_grants_through_the_parent() {
    let classified = classified_case(&membership_set_case(true));
    assert!(
        matches!(
            &classified[0].1,
            PatternClass::P18MembershipInCallerSet(MembershipInCallerSet {
                membership: ExistsMembership {
                    join_table,
                    pairs,
                    user_column,
                    ..
                },
                source,
                ..
            }) if join_table.name() == "paper_shares"
                && matches!(pairs.as_slice(), [pair] if pair.join_column == "paper_id")
                && user_column == "viewer"
                && source.request_parameter() == "app_subjects"
        ),
        "a share row naming a key the caller holds is the grant, got {:?}",
        classified[0].1
    );
}

/// The same subquery with nothing declared stays unreadable, so the door opens only
/// where a deployment said so.
#[test]
fn an_undeclared_set_inside_a_membership_subquery_yields_unknown() {
    let classified = classified_case(&membership_set_case(false));
    assert!(
        matches!(
            &classified[0].1,
            PatternClass::Unknown(UnclassifiedExpr { .. })
        ),
        "nothing declared this setting, so nothing may read it, got {:?}",
        classified[0].1
    );
}

/// The uncorrelated shape, where the subquery names no column of the guarded table, is
/// the widest grant the crate emits: whoever appears in the member table gets the whole
/// table. A column holding a grant the caller carries names no person, so reading it
/// that way would declare grant keys to be users and hand them every row.
#[test]
fn an_uncorrelated_subquery_testing_a_declared_set_is_refused() {
    let classified = classified_case(&{
        settings_case(
            r"
CREATE TABLE papers (id INT PRIMARY KEY, owner TEXT);
CREATE TABLE grants_table (grant_key TEXT);
ALTER TABLE papers ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON papers FOR SELECT USING (
    EXISTS (
        SELECT 1 FROM grants_table g
        WHERE g.grant_key = ANY(string_to_array(current_setting('app.subjects', true), ','))
    )
);
",
            vec![delimited_set("app.subjects", ",")],
        )
    });
    assert!(
        matches!(
            &classified[0].1,
            PatternClass::Unknown(UnclassifiedExpr { .. })
        ),
        "a grant key is not a person, so it cannot hold the whole table open, got {:?}",
        classified[0].1
    );
}

/// Inventory row 9, from the Supabase documentation: "the caller is known, and the
/// caller owns this row". A fact exists only for a row that has an owner and a caller
/// with no identifier matches none, so the first half is already enforced by how facts
/// are produced and contributes nothing. Refusing the pair is pure over-denial.
#[test]
fn a_redundant_caller_is_known_check_leaves_the_ownership_half() {
    let classified = classified_case(&{
        settings_case(
            r"
CREATE TABLE users(id UUID PRIMARY KEY);
CREATE TABLE docs(id UUID PRIMARY KEY, user_id UUID NOT NULL REFERENCES users(id));
CREATE FUNCTION uid() RETURNS UUID LANGUAGE sql STABLE
    AS 'SELECT current_setting(''request.jwt.claim.sub'')::uuid';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (uid() IS NOT NULL AND uid() = user_id);
",
            vec![claim_sub_declared_uuid()],
        )
    });
    assert!(
        matches!(
            &classified[0].1,
            PatternClass::P3DirectOwnership(DirectOwnership { column }) if column == "user_id"
        ),
        "the ownership half is the whole rule, got {:?}",
        classified[0].1
    );
    assert_eq!(
        classified[0].2,
        ConfidenceLevel::A,
        "dropping a conjunct that says nothing costs no confidence"
    );
}

/// The same test on a row column is a real filter and must survive: dropping it would
/// grant rows the policy refuses.
#[test]
fn a_not_null_check_on_a_row_column_is_never_dropped() {
    let sql = r"
CREATE TABLE users(id UUID PRIMARY KEY);
CREATE TABLE docs(id UUID PRIMARY KEY, user_id UUID NOT NULL REFERENCES users(id), approved_at TIMESTAMPTZ);
CREATE FUNCTION auth.uid() RETURNS UUID LANGUAGE sql STABLE
    AS 'SELECT current_setting(''request.jwt.claim.sub'')::uuid';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (approved_at IS NOT NULL AND auth.uid() = user_id);
";
    let (schema, translator) = settings_case(sql, vec![claim_sub_declared_uuid()]);
    let classified = classified_case(&(
        schema.parser_only("Function is declared in absent schema auth"),
        translator,
    ));
    assert!(
        !matches!(
            &classified[0].1,
            PatternClass::P3DirectOwnership(DirectOwnership { .. })
        ),
        "the row's own guard decides which rows are granted, got {:?}",
        classified[0].1
    );
}

/// The subject setting `PostgREST` sets, declared to hold a `uuid`.
fn claim_sub_declared_uuid() -> SessionSetting {
    typed_caller("request.jwt.claim.sub", DataType::Uuid)
}

/// The output types serialize and come back equal, so a consumer can store a
/// translation's results and reload them without re-planning.
#[test]
fn output_types_round_trip_through_serde() {
    let case = {
        let schema = r"
CREATE TABLE users(id UUID PRIMARY KEY);
CREATE TABLE docs(id UUID PRIMARY KEY, owner_id UUID NOT NULL REFERENCES users(id));
CREATE FUNCTION auth_uid() RETURNS UUID LANGUAGE sql STABLE
    AS 'SELECT current_setting(''app.user_id'')::uuid';
ALTER TABLE docs ENABLE ROW LEVEL SECURITY;
CREATE POLICY p ON docs FOR SELECT USING (owner_id = auth_uid());
";
        schema_translator(
            &format!("{}{schema}", crate::support::deployment::ROLES),
            TranslatorBuilder::new(deployment([typed_caller("app.user_id", DataType::Uuid)]))
                .build(),
        )
    };
    let translation = case.0.translate(&case.1).expect("translation should plan");

    let notes = translation.notes().to_vec();
    let json = serde_json::to_string(&notes).expect("notes serialize");
    let reloaded: Vec<rls2fga::types::TranslationNote> =
        serde_json::from_str(&json).expect("notes deserialize");
    assert_eq!(reloaded, notes);

    let outputs = translation.outputs().expect("nothing goes unhandled");
    let description = outputs
        .tuple_queries()
        .iter()
        .find_map(|query| query.description.as_ref())
        .expect("a query describes its records");
    let json = serde_json::to_string(&description).expect("description serializes");
    let reloaded: rls2fga::types::RecordDescription =
        serde_json::from_str(&json).expect("description deserializes");
    assert_eq!(&reloaded, description);
}

#[test]
fn the_request_time_parameter_rejects_names_cel_cannot_read() {
    // `settings` is refused for its own sake, the generator's map, not for `CEL`.
    for name in ["", "tenant-id", "1tenant", "in", "settings"] {
        assert!(
            translator_builder()
                .with_request_time_parameter(name)
                .is_err(),
            "{name:?} must be rejected for request time"
        );
    }
}
