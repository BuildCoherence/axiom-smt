//! The lowered problem's printer: the frozen real nodes back to SMT-LIB.
//!
//! Test side. Real constants are printed exactly: a numeral when integral,
//! else `(/ p q)` (a negative numerator as `(- (/ p q))`) — a finite decimal
//! would lose value, and the division of literals is the logic's own constant
//! form, exact in both solvers.

use std::cmp::Ordering;
use std::collections::HashMap;

use super::Failure;
use crate::check_control::CheckControl;
use crate::engine::ir::{RealComparison, RealKind, RealProblem};
use crate::exact::{ExactInteger, ExactRational};
use crate::term::{Context, Operator as Ground};

const POLL_INTERVAL: usize = 256;

/// The exact SMT-LIB form of a real rational, with a leading `(- ...)` when
/// negative.
fn rational_form(value: &ExactRational) -> String {
    let zero = ExactRational::from_integer(ExactInteger::from(0));
    let magnitude = value.abs();
    let numerator = magnitude.numerator();
    let denominator = magnitude.denominator();
    let text = if denominator.cmp(&ExactInteger::from(1)) == Ordering::Equal {
        format!("{numerator}")
    } else {
        format!("(/ {numerator} {denominator})")
    };
    if value.cmp(&zero) == Ordering::Less {
        format!("(- {text})")
    } else {
        text
    }
}

/// One frozen node's SMT-LIB form, with its arguments' names.
fn node_form(
    node: &crate::engine::ir::RealSourceNode,
    index: &HashMap<crate::engine::ir::IrId, usize>,
    context: &Context,
) -> String {
    let name = |position: usize| format!("|n{position}|");
    let refer = |argument: crate::engine::ir::IrId| name(index[&argument]);
    match node.kind {
        crate::engine::ir::IrKind::Real(RealKind::Constant(_)) => {
            rational_form(&node.constant.clone().expect("a constant carries its value"))
        }
        crate::engine::ir::IrKind::Real(RealKind::Add) => {
            let arguments: Vec<String> = node
                .arguments
                .iter()
                .map(|&argument| refer(argument))
                .collect();
            format!("(+ {})", arguments.join(" "))
        }
        crate::engine::ir::IrKind::Real(RealKind::Subtract) => {
            format!(
                "(- {} {})",
                refer(node.arguments[0]),
                refer(node.arguments[1])
            )
        }
        crate::engine::ir::IrKind::Real(RealKind::Negate) => {
            format!("(- {})", refer(node.arguments[0]))
        }
        crate::engine::ir::IrKind::Real(RealKind::Scale(_)) => {
            let factor = node.factor.clone().expect("a scale carries its factor");
            format!(
                "(* {} {})",
                rational_form(&factor),
                refer(node.arguments[0])
            )
        }
        crate::engine::ir::IrKind::Real(RealKind::Compare(comparison)) => {
            let spelling = match comparison {
                RealComparison::Le => "<=",
                RealComparison::Lt => "<",
                RealComparison::Ge => ">=",
                RealComparison::Gt => ">",
            };
            format!(
                "({} {} {})",
                spelling,
                refer(node.arguments[0]),
                refer(node.arguments[1])
            )
        }
        crate::engine::ir::IrKind::Ground(Ground::BoolConst(value)) => value.to_string(),
        crate::engine::ir::IrKind::Ground(Ground::Apply(declaration)) => context
            .declaration(declaration)
            .expect("the declaration is live")
            .name
            .to_string(),
        crate::engine::ir::IrKind::Ground(operator) => {
            let spelling = match operator {
                Ground::Not => "not",
                Ground::And => "and",
                Ground::Or => "or",
                Ground::Xor => "xor",
                Ground::Implies => "=>",
                Ground::Equal => "=",
                Ground::Distinct => "distinct",
                Ground::Ite => "ite",
                _ => unreachable!("the lowering only makes real and ground nodes"),
            };
            let arguments: Vec<String> = node
                .arguments
                .iter()
                .map(|&argument| refer(argument))
                .collect();
            format!("({} {})", spelling, arguments.join(" "))
        }
        _ => unreachable!("the lowering only makes real and ground nodes"),
    }
}

/// The frozen problem as one SMT-LIB term: every node a let binding, the
/// root the innermost body. Each binding is nested in its own `let`: a
/// binding body may not reference a sibling binding (the reader and both
/// reference solvers scope only the outer bindings), and the nodes'
/// dependency order puts every argument in an outer binding.
pub(super) fn print(
    problem: &RealProblem,
    context: &Context,
    control: &CheckControl,
) -> Result<String, Failure> {
    if problem.nodes().is_empty() {
        return Ok("true".into());
    }
    let index: HashMap<crate::engine::ir::IrId, usize> = problem
        .nodes()
        .iter()
        .enumerate()
        .map(|(position, node)| (node.id, position))
        .collect();
    let root = problem.roots()[0].node;
    let mut output = format!("|n{}|", index[&root]);
    for (position, node) in problem.nodes().iter().enumerate().rev() {
        if position.is_multiple_of(POLL_INTERVAL) {
            control.poll().map_err(Failure::Stopped)?;
        }
        output = format!(
            "(let ((|n{position}| {})) {output})",
            node_form(node, &index, context)
        );
    }
    Ok(output)
}
