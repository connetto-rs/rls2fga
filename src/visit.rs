//! Walks the `sqlparser` AST through trait objects, so the generic walk compiles once per break type.

use core::ops::ControlFlow;

use sqlparser::ast::{
    Expr, GroupByExpr, Ident, ObjectName, OrderBy, OrderByExpr, Query, Select, Statement,
    TableFactor, ValueWithSpan, Visit, VisitMut, Visitor, VisitorMut,
};

/// Walks `node` with `visitor`.
pub(crate) fn walk<T: Visit + ?Sized, B>(
    node: &T,
    visitor: &mut dyn Visitor<Break = B>,
) -> ControlFlow<B> {
    node.visit(&mut Erased(visitor))
}

/// Walks `node` with `visitor`, which may rewrite it.
pub(crate) fn walk_mut<T: VisitMut + ?Sized, B>(
    node: &mut T,
    visitor: &mut dyn VisitorMut<Break = B>,
) -> ControlFlow<B> {
    node.visit(&mut ErasedMut(visitor))
}

/// Calls `f` on every expression of `node` before its children, as
/// `sqlparser::ast::visit_expressions` does.
pub(crate) fn visit_expressions<T: Visit + ?Sized, B>(
    node: &T,
    mut f: impl FnMut(&Expr) -> ControlFlow<B>,
) -> ControlFlow<B> {
    walk(node, &mut Expressions(&mut f))
}

/// Calls `f` on every expression of `node` after its children, as
/// `sqlparser::ast::visit_expressions_mut` does.
pub(crate) fn visit_expressions_mut<T: VisitMut + ?Sized, B>(
    node: &mut T,
    mut f: impl FnMut(&mut Expr) -> ControlFlow<B>,
) -> ControlFlow<B> {
    walk_mut(node, &mut ExpressionsMut(&mut f))
}

/// Calls `f` on every relation name of `node`, as `sqlparser::ast::visit_relations` does.
pub(crate) fn visit_relations<T: Visit + ?Sized, B>(
    node: &T,
    mut f: impl FnMut(&ObjectName) -> ControlFlow<B>,
) -> ControlFlow<B> {
    walk(node, &mut Relations(&mut f))
}

struct Expressions<'a, B>(&'a mut dyn FnMut(&Expr) -> ControlFlow<B>);

impl<B> Visitor for Expressions<'_, B> {
    type Break = B;

    fn pre_visit_expr(&mut self, expr: &Expr) -> ControlFlow<B> {
        (self.0)(expr)
    }
}

struct ExpressionsMut<'a, B>(&'a mut dyn FnMut(&mut Expr) -> ControlFlow<B>);

impl<B> VisitorMut for ExpressionsMut<'_, B> {
    type Break = B;

    fn post_visit_expr(&mut self, expr: &mut Expr) -> ControlFlow<B> {
        (self.0)(expr)
    }
}

struct Relations<'a, B>(&'a mut dyn FnMut(&ObjectName) -> ControlFlow<B>);

impl<B> Visitor for Relations<'_, B> {
    type Break = B;

    fn pre_visit_relation(&mut self, relation: &ObjectName) -> ControlFlow<B> {
        (self.0)(relation)
    }
}

/// Forwards every hook to a borrowed visitor, since `Visit::visit` takes only sized ones.
macro_rules! forward {
    ($($hook:ident($node:ident: $ty:ty)),* $(,)?) => {
        $(
            fn $hook(&mut self, $node: $ty) -> ControlFlow<B> {
                self.0.$hook($node)
            }
        )*
    };
}

struct Erased<'a, B>(&'a mut dyn Visitor<Break = B>);

impl<B> Visitor for Erased<'_, B> {
    type Break = B;

    forward! {
        pre_visit_query(query: &Query),
        post_visit_query(query: &Query),
        pre_visit_select(select: &Select),
        post_visit_select(select: &Select),
        pre_visit_relation(relation: &ObjectName),
        post_visit_relation(relation: &ObjectName),
        pre_visit_table_factor(table_factor: &TableFactor),
        post_visit_table_factor(table_factor: &TableFactor),
        pre_visit_expr(expr: &Expr),
        post_visit_expr(expr: &Expr),
        pre_visit_statement(statement: &Statement),
        post_visit_statement(statement: &Statement),
        pre_visit_value(value: &ValueWithSpan),
        post_visit_value(value: &ValueWithSpan),
        pre_visit_ident(ident: &Ident),
        post_visit_ident(ident: &Ident),
        pre_visit_order_by(order_by: &OrderBy),
        post_visit_order_by(order_by: &OrderBy),
        pre_visit_order_by_expr(order_by_expr: &OrderByExpr),
        post_visit_order_by_expr(order_by_expr: &OrderByExpr),
        pre_visit_group_by(group_by: &GroupByExpr),
        post_visit_group_by(group_by: &GroupByExpr),
    }
}

struct ErasedMut<'a, B>(&'a mut dyn VisitorMut<Break = B>);

impl<B> VisitorMut for ErasedMut<'_, B> {
    type Break = B;

    forward! {
        pre_visit_query(query: &mut Query),
        post_visit_query(query: &mut Query),
        pre_visit_select(select: &mut Select),
        post_visit_select(select: &mut Select),
        pre_visit_relation(relation: &mut ObjectName),
        post_visit_relation(relation: &mut ObjectName),
        pre_visit_table_factor(table_factor: &mut TableFactor),
        post_visit_table_factor(table_factor: &mut TableFactor),
        pre_visit_expr(expr: &mut Expr),
        post_visit_expr(expr: &mut Expr),
        pre_visit_statement(statement: &mut Statement),
        post_visit_statement(statement: &mut Statement),
        pre_visit_value(value: &mut ValueWithSpan),
        post_visit_value(value: &mut ValueWithSpan),
        pre_visit_ident(ident: &mut Ident),
        post_visit_ident(ident: &mut Ident),
        pre_visit_order_by(order_by: &mut OrderBy),
        post_visit_order_by(order_by: &mut OrderBy),
        pre_visit_order_by_expr(order_by_expr: &mut OrderByExpr),
        post_visit_order_by_expr(order_by_expr: &mut OrderByExpr),
        pre_visit_group_by(group_by: &mut GroupByExpr),
        post_visit_group_by(group_by: &mut GroupByExpr),
    }
}
