//! Catalog-proved residual expressions in their executable scope.

#[cfg(not(feature = "std"))]
use crate::no_std_prelude::*;
use alloc::borrow::Cow;
use core::ops::ControlFlow;
use sql_traits::prelude::*;
use sql_traits::utils::identifier_resolution::stored_identifier;
use sqlparser::{
    ast::{BinaryOperator, DataType, Expr, Function, Ident, ObjectName, Query, SetExpr, Visitor},
    dialect::PostgreSqlDialect,
};
use sqlparser_canonicalize::{CanonicalizeError, Canonicalizer, SemanticContext, Site};
use sqlparser_expr_eval::{
    CallResolution, Callee, CastDescription, CastResolution, Coercion, CommonType, CommonTypeKind,
    Context, Evaluation, Guarantees, MembershipCoercions, OperatorCoercions, OperatorDescription,
    PatternCoercions, Planning, QuantifiedCoercions, QueryEvaluation, RangeCoercions, Resolved,
    TextRules, Type,
};

pub(crate) fn canonical_expression<Database: DatabaseLike>(
    expression: &Expr,
    table: &Database::Table,
    database: &Database,
) -> Result<String, CanonicalizeError> {
    let mut proofs = SemanticProofs::for_expression(
        expression,
        &ExpressionScope::Table(table),
        database,
        IdentifierCase::AsWritten,
    )
    .map_err(|error| CanonicalizeError::Unsupported(error.to_string()))?;
    let mut references = ReferenceNames {
        expression,
        table,
        database,
        context: None,
        factors: Vec::new(),
        query_boundaries: Vec::new(),
        columns: Vec::new(),
    };
    if let ControlFlow::Break(error) = crate::visit::walk(expression, &mut references) {
        return Err(error);
    }
    references
        .columns
        .sort_unstable_by_key(|(address, _)| *address);
    let mut context = OutputReferences {
        proofs: proofs.view(),
        columns: references.columns,
    };
    Canonicalizer::normalize_with_context(
        &PostgreSqlDialect {},
        expression,
        &mut context,
        Site::Value,
    )
    .map(|canonical| canonical.to_string())
}

struct ReferenceNames<'expression, 'database, Database: DatabaseLike> {
    expression: &'expression Expr,
    table: &'database Database::Table,
    database: &'database Database,
    context: Option<ExpressionContext<'expression, 'database, Database>>,
    factors: Vec<usize>,
    query_boundaries: Vec<usize>,
    columns: Vec<(usize, [Ident; 2])>,
}

impl<Database: DatabaseLike> Visitor for ReferenceNames<'_, '_, Database> {
    type Break = CanonicalizeError;

    fn pre_visit_query(&mut self, query: &Query) -> ControlFlow<Self::Break> {
        if self.context.is_none() {
            match ExpressionContext::for_expression(
                self.expression,
                &ExpressionScope::Table(self.table),
                self.database,
                IdentifierCase::AsWritten,
            ) {
                Ok(context) => self.context = Some(context),
                Err(error) => {
                    return ControlFlow::Break(CanonicalizeError::Unsupported(error.to_string()));
                }
            }
        }
        self.query_boundaries.push(self.factors.len());
        if let SetExpr::Select(select) = query.body.as_ref() {
            for table in &select.from {
                self.factors
                    .push(core::ptr::from_ref(&table.relation).addr());
                self.factors.extend(
                    table
                        .joins
                        .iter()
                        .map(|join| core::ptr::from_ref(&join.relation).addr()),
                );
            }
        }
        ControlFlow::Continue(())
    }

    fn post_visit_query(&mut self, _: &Query) -> ControlFlow<Self::Break> {
        let Some(boundary) = self.query_boundaries.pop() else {
            return ControlFlow::Break(CanonicalizeError::Unsupported(
                "query exit has no matching entry".to_string(),
            ));
        };
        self.factors.truncate(boundary);
        ControlFlow::Continue(())
    }

    fn pre_visit_expr(&mut self, expression: &Expr) -> ControlFlow<Self::Break> {
        if !matches!(
            expression,
            Expr::Identifier(_) | Expr::CompoundIdentifier(_)
        ) {
            return ControlFlow::Continue(());
        }
        let (Some(context), Some(boundary)) = (&self.context, self.query_boundaries.last()) else {
            return ControlFlow::Continue(());
        };
        let binding = match context.reference(expression) {
            Ok(Some((_, binding))) => binding,
            Ok(None) => return ControlFlow::Continue(()),
            Err(error) => {
                return ControlFlow::Break(CanonicalizeError::Unsupported(error.to_string()));
            }
        };
        let (Some(entry), Some(relation), Some(column)) =
            (binding.entry(), binding.relation(), binding.exposed())
        else {
            return ControlFlow::Continue(());
        };
        if self
            .factors
            .iter()
            .skip(*boundary)
            .any(|factor| *factor == core::ptr::from_ref(entry.factor()).addr())
        {
            let stored = |(name, quoted)| {
                Ident::with_quote('"', stored_identifier(name, quoted).into_owned())
            };
            self.columns.push((
                core::ptr::from_ref(expression).addr(),
                [stored(relation), stored(column)],
            ));
        }
        ControlFlow::Continue(())
    }
}

struct OutputReferences<Proofs> {
    proofs: Proofs,
    columns: Vec<(usize, [Ident; 2])>,
}

impl<Proofs: SemanticContext> SemanticContext for OutputReferences<Proofs> {
    fn column_reference(&self, occurrence: &Expr) -> Result<Option<&[Ident]>, CanonicalizeError> {
        let upstream = self.proofs.column_reference(occurrence)?;
        Ok(self
            .columns
            .binary_search_by_key(&core::ptr::from_ref(occurrence).addr(), |(address, _)| {
                *address
            })
            .ok()
            .and_then(|position| self.columns.get(position))
            .map(|(_, columns)| columns.as_slice())
            .or(upstream))
    }

    fn operator_spelling(
        &self,
        identity: &Self::Operator,
    ) -> Result<Option<Cow<'_, BinaryOperator>>, CanonicalizeError> {
        self.proofs.operator_spelling(identity)
    }

    fn type_spelling(
        &self,
        identity: &Type<Self::Type>,
    ) -> Result<Option<Cow<'_, DataType>>, CanonicalizeError> {
        self.proofs.type_spelling(identity)
    }

    fn stores_constant(&self, occurrence: &Expr) -> Result<bool, CanonicalizeError> {
        self.proofs.stores_constant(occurrence)
    }
}

impl<Proofs: Context> Context for OutputReferences<Proofs> {
    type Reference = Proofs::Reference;
    type Type = Proofs::Type;
    type Operator = Proofs::Operator;
    type Function = Proofs::Function;
    type Cast = Proofs::Cast;
    type OperatorFamily = Proofs::OperatorFamily;
    type Error = Proofs::Error;

    fn has_catalog(&self) -> bool {
        self.proofs.has_catalog()
    }

    fn operator(
        &mut self,
        handle: &Self::Operator,
    ) -> Result<
        Option<
            OperatorDescription<Self::Operator, Self::Function, Self::OperatorFamily, Self::Type>,
        >,
        Self::Error,
    > {
        self.proofs.operator(handle)
    }

    fn function(
        &mut self,
        handle: &Self::Function,
    ) -> Result<Option<Callee<Self::Type>>, Self::Error> {
        self.proofs.function(handle)
    }

    fn cast(
        &mut self,
        handle: &Self::Cast,
        typmod: Option<i32>,
    ) -> Result<Option<CastDescription<Self::Function>>, Self::Error> {
        self.proofs.cast(handle, typmod)
    }

    fn explicit_cast(
        &mut self,
        cast: &Expr,
        source: &Type<Self::Type>,
    ) -> Result<CastResolution<Self::Cast, Self::Type>, Self::Error> {
        self.proofs.explicit_cast(cast, source)
    }

    fn explicit_coercion(
        &mut self,
        source: &Type<Self::Type>,
        target: &Type<Self::Type>,
    ) -> Result<CastResolution<Self::Cast, Self::Type>, Self::Error> {
        self.proofs.explicit_coercion(source, target)
    }

    fn operator_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        self.proofs.operator_coercions(expression)
    }

    fn case_comparison(
        &mut self,
        expression: &Expr,
        position: usize,
    ) -> Result<Option<OperatorCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        self.proofs.case_comparison(expression, position)
    }

    fn root_conversion(
        &mut self,
        root: &Expr,
    ) -> Result<Option<Coercion<Self::Cast, Self::Type>>, Self::Error> {
        self.proofs.root_conversion(root)
    }

    fn call_resolution(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<CallResolution<Self::Function, Self::Cast, Self::Type>>, Self::Error> {
        self.proofs.call_resolution(expression)
    }

    fn membership_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<MembershipCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        self.proofs.membership_coercions(expression)
    }

    fn quantified_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<QuantifiedCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error>
    {
        self.proofs.quantified_coercions(expression)
    }

    fn range_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<RangeCoercions<Self::Operator, Self::Cast, Self::Type>>, Self::Error> {
        self.proofs.range_coercions(expression)
    }

    fn pattern_coercions(
        &mut self,
        expression: &Expr,
    ) -> Result<
        Option<PatternCoercions<Self::Operator, Self::Function, Self::Cast, Self::Type>>,
        Self::Error,
    > {
        self.proofs.pattern_coercions(expression)
    }

    fn common_type(
        &mut self,
        kind: CommonTypeKind,
        inputs: &[&Expr],
    ) -> Result<Option<CommonType<Self::Cast, Self::Type>>, Self::Error> {
        self.proofs.common_type(kind, inputs)
    }

    fn reference(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Resolved<Self::Reference, Self::Type>>, Self::Error> {
        self.proofs.reference(expression)
    }

    fn callees(&mut self, call: &Function) -> Result<Vec<Callee<Self::Type>>, Self::Error> {
        self.proofs.callees(call)
    }

    fn evaluate_body(
        &mut self,
        callee: &Callee<Self::Type>,
        arguments: &[Evaluation<Self::Type>],
    ) -> Result<Option<Evaluation<Self::Type>>, Self::Error> {
        self.proofs.evaluate_body(callee, arguments)
    }

    fn expression(
        &mut self,
        expression: &Expr,
    ) -> Result<Option<Evaluation<Self::Type>>, Self::Error> {
        self.proofs.expression(expression)
    }

    fn query(
        &mut self,
        query: &Query,
        guarantees: &Guarantees<Self::Reference, Self::Type>,
    ) -> Result<QueryEvaluation<Self::Type>, Self::Error> {
        self.proofs.query(query, guarantees)
    }

    fn data_type(&self, data_type: &DataType) -> Option<Type<Self::Type>> {
        self.proofs.data_type(data_type)
    }

    fn enum_labels(&self, handle: &Self::Type) -> Option<&[String]> {
        self.proofs.enum_labels(handle)
    }

    fn domain_base(&self, handle: &Self::Type) -> Option<Type<Self::Type>> {
        self.proofs.domain_base(handle)
    }

    fn composite_fields(&self, handle: &Self::Type) -> Option<&[(String, Type<Self::Type>)]> {
        self.proofs.composite_fields(handle)
    }

    fn array_element(&self, handle: &Self::Type) -> Option<Type<Self::Type>> {
        self.proofs.array_element(handle)
    }

    fn array_type(&self, element: &Type<Self::Type>) -> Option<Type<Self::Type>> {
        self.proofs.array_type(element)
    }

    fn cast_checks(&mut self, handle: &Self::Type) -> Result<bool, Self::Error> {
        self.proofs.cast_checks(handle)
    }

    fn checked_cast(
        &mut self,
        handle: &Self::Type,
        converted: Evaluation<Self::Type>,
    ) -> Result<Evaluation<Self::Type>, Self::Error> {
        self.proofs.checked_cast(handle, converted)
    }

    fn collation(&mut self, name: &ObjectName) -> Result<TextRules, Self::Error> {
        self.proofs.collation(name)
    }

    fn planning(&mut self, expression: &Expr) -> Result<Planning, Self::Error> {
        self.proofs.planning(expression)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sqlparser::parser::Parser;

    #[test]
    fn catalog_scalar_subquery_references_have_one_executable_spelling() {
        let database = ParserDB::parse(
            &PostgreSqlDialect {},
            r#"CREATE TABLE paper_shares (weight INT, "Weight" TEXT);"#,
        )
        .unwrap();
        let table = database
            .table_by_target(
                TargetName::new("paper_shares", false),
                IdentifierCase::AsWritten,
            )
            .unwrap()
            .unwrap();
        let canonical = |source| {
            let expression = Parser::new(&PostgreSqlDialect {})
                .try_with_sql(source)
                .unwrap()
                .parse_expr()
                .unwrap();
            canonical_expression(&expression, table, &database).unwrap()
        };
        assert_eq!(
            canonical("weight > (SELECT avg(weight) FROM paper_shares)"),
            canonical(
                "CAST(weight AS NUMERIC) > (SELECT avg(paper_shares.weight) AS avg FROM paper_shares)"
            ),
        );
    }

    #[test]
    fn shadowing_query_aliases_preserve_correlated_column_bindings() {
        let database = ParserDB::parse(
            &PostgreSqlDialect {},
            "CREATE TABLE paper_shares (weight INT); CREATE TABLE other_rows (id INT);",
        )
        .unwrap();
        let table = database
            .table_by_target(
                TargetName::new("paper_shares", false),
                IdentifierCase::AsWritten,
            )
            .unwrap()
            .unwrap();
        let parse = |source| {
            Parser::new(&PostgreSqlDialect {})
                .try_with_sql(source)
                .unwrap()
                .parse_expr()
                .unwrap()
        };
        let original = parse(
            "weight > (SELECT max(id) FROM other_rows AS paper_shares WHERE id < weight)
             AND weight < (SELECT max(weight) FROM paper_shares)",
        );
        let rendered = parse(&canonical_expression(&original, table, &database).unwrap());
        let bindings = |expression: &Expr| {
            let context = ExpressionContext::for_expression(
                expression,
                &ExpressionScope::Table(table),
                &database,
                IdentifierCase::AsWritten,
            )
            .unwrap();
            let mut bindings = Vec::new();
            let walked = crate::visit::visit_expressions(expression, |occurrence| {
                if matches!(
                    occurrence,
                    Expr::Identifier(_) | Expr::CompoundIdentifier(_)
                ) {
                    let Some((ColumnDefinition::Base { table, column, .. }, binding)) =
                        context.reference(occurrence).unwrap()
                    else {
                        panic!("column reference must retain its binding");
                    };
                    bindings.push((
                        table.stored_table_name().into_owned(),
                        column.column_name().to_owned(),
                        binding.entry().map(|entry| entry.ordinal()),
                    ));
                }
                ControlFlow::<()>::Continue(())
            });
            assert!(walked.is_continue());
            bindings
        };
        assert_eq!(bindings(&original), bindings(&rendered));
    }
}
