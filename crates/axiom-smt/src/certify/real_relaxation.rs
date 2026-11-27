//! The binding of a relaxed arithmetic graph to the original graph it relaxes.
//!
//! A relaxed graph is the original with some products and divisions replaced
//! by fresh variables. Every model of the originals extends to a model of the
//! relaxation when each fresh variable takes its term's value, so a refutation
//! of the relaxation refutes the originals. That holds only if every other node
//! is the original node, the assertions are the original assertions in order,
//! each original symbol has one relaxed symbol of its own, and a fresh variable
//! stands for one term: a variable shared by two different terms, or by a term
//! and an original symbol, equates values the originals leave free.
//!
//! The checker walks both graphs from the paired roots and keys each replaced
//! term by its structure in the original graph; it trusts no producer map.
//!
//! A Real term built from numerals alone has one value in every model. The
//! checker computes that value itself on both sides: a Real constant pairs with
//! any relaxed constant of the same exact value, and two original Real
//! constants of one value share a class.

use std::collections::{HashMap, HashSet};

use rug::{Integer, Rational};

use super::real_eval::{RealNode, RealNodeKind, RealRoot, RealSort, RealSymbol};
use crate::check_control::{CheckControl, StopReason};

/// One side of the binding: post-order nodes, assertion roots and symbols.
pub(crate) struct RealGraph<'a> {
    pub nodes: &'a [RealNode],
    pub roots: &'a [RealRoot],
    pub symbols: &'a [RealSymbol],
}

/// Why a relaxed graph is not bound to the originals.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RelaxationRefusal {
    /// The relaxation asserts another number of roots.
    RootCount {
        original: usize,
        relaxed: usize,
    },
    /// A node or symbol index outside its table, or a child not earlier than its parent.
    Index,
    /// The relaxed node is neither the original node nor a fresh variable in its place, or is a
    /// function application.
    Mismatch {
        original: u32,
        relaxed: u32,
    },
    /// An original symbol meets two relaxed symbols, or two original symbols meet one.
    SymbolMap {
        original: u32,
        relaxed: u32,
    },
    /// A fresh variable stands for two terms of different structure.
    SharedFresh {
        symbol: u32,
    },
    /// A fresh variable is also the relaxed image of an original symbol.
    FreshOriginalSymbol {
        symbol: u32,
    },
    /// The walk exceeded its node-pair bound.
    Bound(usize),
    Stopped(StopReason),
}

#[derive(Debug, Eq, Hash, PartialEq)]
enum ClassKey {
    /// A node by its kind, sort, numeral and child classes.
    Structure(
        RealNodeKind,
        RealSort,
        Option<(Integer, Integer)>,
        Box<[u32]>,
    ),
    /// A Real node by its exact value alone.
    Ground(Rational),
}

/// Classes of the original nodes: equal classes are equal terms. A Real constant is keyed by its value, any other
/// node by its structure.
fn classes(
    nodes: &[RealNode],
    values: &[Option<Rational>],
    control: &CheckControl,
) -> Result<Vec<u32>, RelaxationRefusal> {
    let mut table: HashMap<ClassKey, u32> = HashMap::new();
    let mut classes = Vec::with_capacity(nodes.len());
    for (id, node) in nodes.iter().enumerate() {
        control.poll().map_err(RelaxationRefusal::Stopped)?;
        let mut children = Vec::with_capacity(node.args.len());
        for &child in node.args.iter() {
            let child = usize::try_from(child).map_err(|_| RelaxationRefusal::Index)?;
            if child >= id {
                return Err(RelaxationRefusal::Index);
            }
            children.push(classes[child]);
        }
        let key = match &values[id] {
            Some(value) => ClassKey::Ground(value.clone()),
            None => ClassKey::Structure(
                node.kind,
                node.sort,
                node.constant
                    .as_ref()
                    .map(|value| (value.numerator().clone(), value.denominator().clone())),
                children.into(),
            ),
        };
        let next = u32::try_from(table.len()).map_err(|_| RelaxationRefusal::Index)?;
        classes.push(*table.entry(key).or_insert(next));
    }
    Ok(classes)
}

/// Whether neither part of `value` exceeds `bits`.
fn within(value: &Rational, bits: usize) -> bool {
    [value.numer(), value.denom()]
        .iter()
        .all(|part| usize::try_from(part.significant_bits()).is_ok_and(|size| size <= bits))
}

/// The exact value of a Real node built from numerals alone, from its children's values: `+` and `*` of any arity,
/// `-` folded left and one-argument `-` as negation, `/` of two with a nonzero divisor, and a numeral only as a reduced
/// pair over a positive denominator. Every other node, and any value past `bits`, has none.
fn ground_value(
    node: &RealNode,
    id: usize,
    values: &[Option<Rational>],
    bits: usize,
) -> Result<Option<Rational>, RelaxationRefusal> {
    if node.sort != RealSort::Real {
        return Ok(None);
    }
    let mut operands = Vec::with_capacity(node.args.len());
    for &child in node.args.iter() {
        let child = usize::try_from(child).map_err(|_| RelaxationRefusal::Index)?;
        if child >= id {
            return Err(RelaxationRefusal::Index);
        }
        match &values[child] {
            Some(value) => operands.push(value),
            None => return Ok(None),
        }
    }
    let fold = |operands: &[&Rational], step: fn(Rational, &Rational) -> Rational| {
        let (head, rest) = operands.split_first()?;
        let mut total = Rational::clone(head);
        for operand in rest {
            total = step(total, operand);
            if !within(&total, bits) {
                return None;
            }
        }
        Some(total)
    };
    let value = match (node.kind, operands.as_slice()) {
        (RealNodeKind::RealNumeral, []) => node.constant.as_ref().and_then(|constant| {
            let (numerator, denominator) = (constant.numerator(), constant.denominator());
            (*denominator > 0 && Integer::from(numerator.gcd_ref(denominator)) == 1)
                .then(|| Rational::from((numerator.clone(), denominator.clone())))
        }),
        (RealNodeKind::Add, operands) if operands.len() >= 2 => fold(operands, |a, b| a + b),
        (RealNodeKind::Mul, operands) if operands.len() >= 2 => fold(operands, |a, b| a * b),
        (RealNodeKind::Sub, operands) if operands.len() >= 2 => fold(operands, |a, b| a - b),
        (RealNodeKind::UnaryMinus, [operand]) => Some(-Rational::clone(operand)),
        (RealNodeKind::Div, [dividend, divisor]) if **divisor != 0 => {
            Some(Rational::clone(dividend) / *divisor)
        }
        _ => None,
    };
    Ok(value.filter(|value| within(value, bits)))
}

/// `ground_value` of every node of `nodes`, in order.
fn ground_values(
    nodes: &[RealNode],
    bits: usize,
    control: &CheckControl,
) -> Result<Vec<Option<Rational>>, RelaxationRefusal> {
    let mut values = Vec::with_capacity(nodes.len());
    for (id, node) in nodes.iter().enumerate() {
        control.poll().map_err(RelaxationRefusal::Stopped)?;
        let value = ground_value(node, id, &values, bits)?;
        values.push(value);
    }
    Ok(values)
}

/// Whether a division's divisor is the constant zero: its value is free per dividend, so no pair of such divisions
/// binds, whatever both graphs say.
fn divides_by_zero(node: &RealNode, values: &[Option<Rational>]) -> bool {
    node.kind == RealNodeKind::Div
        && node.args.iter().skip(1).any(|&divisor| {
            usize::try_from(divisor)
                .ok()
                .and_then(|divisor| values.get(divisor))
                .is_some_and(|value| value.as_ref().is_some_and(|value| *value == 0))
        })
}

/// Kinds outside the relaxation's language: a function identity is local to its graph's symbol table, and the
/// conversions and the evaluator's unbuilt kinds have no meaning the abstraction may keep.
fn refused(kind: RealNodeKind) -> bool {
    matches!(
        kind,
        RealNodeKind::Function(_)
            | RealNodeKind::ToReal
            | RealNodeKind::ToInt
            | RealNodeKind::IsInt
            | RealNodeKind::Power
            | RealNodeKind::AbsoluteValue
            | RealNodeKind::Floor
            | RealNodeKind::Ceiling
            | RealNodeKind::Round
    )
}

fn value(values: &[Option<Rational>], id: u32) -> Option<&Rational> {
    usize::try_from(id)
        .ok()
        .and_then(|id| values.get(id))
        .and_then(Option::as_ref)
}

fn node<'a>(graph: &RealGraph<'a>, id: u32) -> Result<&'a RealNode, RelaxationRefusal> {
    usize::try_from(id)
        .ok()
        .and_then(|id| graph.nodes.get(id))
        .ok_or(RelaxationRefusal::Index)
}

fn symbol_sort(graph: &RealGraph<'_>, id: u32) -> Result<RealSort, RelaxationRefusal> {
    let symbol = usize::try_from(id)
        .ok()
        .and_then(|id| graph.symbols.get(id))
        .ok_or(RelaxationRefusal::Index)?;
    if !symbol.argument_sorts.is_empty() {
        return Err(RelaxationRefusal::Index);
    }
    Ok(symbol.result_sort)
}

fn same_constant(original: &RealNode, relaxed: &RealNode) -> bool {
    match (&original.constant, &relaxed.constant) {
        (None, None) => true,
        (Some(a), Some(b)) => a.numerator() == b.numerator() && a.denominator() == b.denominator(),
        _ => false,
    }
}

/// Accepts `relaxed` only as a relaxation of `original`; `bound` caps the node pairs walked, `bits` every part of a
/// constant's value.
pub(crate) fn check_relaxation(
    original: &RealGraph<'_>,
    relaxed: &RealGraph<'_>,
    bound: usize,
    bits: usize,
    control: &CheckControl,
) -> Result<(), RelaxationRefusal> {
    if original.roots.len() != relaxed.roots.len() {
        return Err(RelaxationRefusal::RootCount {
            original: original.roots.len(),
            relaxed: relaxed.roots.len(),
        });
    }
    check_pairs(original, relaxed, &[], bound, bits, control)
}

fn check_pairs(
    original: &RealGraph<'_>,
    relaxed: &RealGraph<'_>,
    additional: &[(u32, u32)],
    bound: usize,
    bits: usize,
    control: &CheckControl,
) -> Result<(), RelaxationRefusal> {
    let original_values = ground_values(original.nodes, bits, control)?;
    let relaxed_values = ground_values(relaxed.nodes, bits, control)?;
    let classes = classes(original.nodes, &original_values, control)?;
    let mut symbols: HashMap<u32, u32> = HashMap::new();
    let mut images: HashMap<u32, u32> = HashMap::new();
    let mut fresh: HashMap<u32, u32> = HashMap::new();
    let mut seen: HashSet<(u32, u32)> = HashSet::new();
    let mut work: Vec<(u32, u32)> = original
        .roots
        .iter()
        .zip(relaxed.roots.iter())
        .map(|(a, b)| (a.node, b.node))
        .collect();
    work.extend_from_slice(additional);
    while let Some((o, r)) = work.pop() {
        control.poll().map_err(RelaxationRefusal::Stopped)?;
        if !seen.insert((o, r)) {
            continue;
        }
        if seen.len() > bound {
            return Err(RelaxationRefusal::Bound(bound));
        }
        let (on, rn) = (node(original, o)?, node(relaxed, r)?);
        let mismatch = RelaxationRefusal::Mismatch {
            original: o,
            relaxed: r,
        };
        if on.sort != rn.sort {
            return Err(mismatch);
        }
        // A Real constant pairs only with a relaxed constant of its exact value, and is never descended.
        let (ov, rv) = (value(&original_values, o), value(&relaxed_values, r));
        if on.sort == RealSort::Real && (ov.is_some() || rv.is_some()) {
            if ov.is_some() && ov == rv {
                continue;
            }
            return Err(mismatch);
        }
        match (on.kind, rn.kind) {
            (a, b) if refused(a) || refused(b) => return Err(mismatch),
            _ if divides_by_zero(on, &original_values) || divides_by_zero(rn, &relaxed_values) => {
                return Err(mismatch)
            }
            (RealNodeKind::Variable(a), RealNodeKind::Variable(b)) => {
                if symbol_sort(original, a)? != symbol_sort(relaxed, b)? {
                    return Err(mismatch);
                }
                let refusal = RelaxationRefusal::SymbolMap {
                    original: a,
                    relaxed: b,
                };
                if *symbols.entry(a).or_insert(b) != b || *images.entry(b).or_insert(a) != a {
                    return Err(refusal);
                }
            }
            (
                RealNodeKind::Mul | RealNodeKind::Div | RealNodeKind::IntDiv | RealNodeKind::IntMod,
                RealNodeKind::Variable(b),
            ) => {
                if symbol_sort(relaxed, b)? != on.sort {
                    return Err(mismatch);
                }
                let class = classes[usize::try_from(o).map_err(|_| RelaxationRefusal::Index)?];
                if *fresh.entry(b).or_insert(class) != class {
                    return Err(RelaxationRefusal::SharedFresh { symbol: b });
                }
            }
            (a, b) if a == b && on.args.len() == rn.args.len() && same_constant(on, rn) => {
                work.extend(on.args.iter().copied().zip(rn.args.iter().copied()));
            }
            _ => return Err(mismatch),
        }
    }
    if let Some(&symbol) = fresh.keys().find(|symbol| images.contains_key(symbol)) {
        return Err(RelaxationRefusal::FreshOriginalSymbol { symbol });
    }
    Ok(())
}

#[path = "real_refinement.rs"]
pub(crate) mod refinement;

#[cfg(test)]
#[path = "real_relaxation_tests.rs"]
mod tests;
