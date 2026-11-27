//! Original-expression witness checks through the independent position-relation evaluator.

use crate::certify::regex_membership::{Node, Re, RegexBudget, RegexError};
use crate::certify::strings::Word;
use crate::check_control::CheckControl;
use crate::engine::nfa::{NfaBound, NfaBudget, NfaError, NfaInvalid, NfaOperation};
use crate::exact::ExactInteger;
use crate::regular_language::CodePoint;

use super::stab_lazy::Meter;
use super::RegExpr;

fn map_error(error: RegexError) -> NfaError {
    match error {
        RegexError::Stopped(reason) => NfaError::Stopped(reason),
        RegexError::Incomplete { .. } => NfaError::Incomplete {
            operation: NfaOperation::Membership,
            bound: NfaBound::Work,
        },
        RegexError::Invalid(_) => NfaError::Invalid(NfaInvalid::DestinationOutOfRange),
    }
}

fn concrete(points: &[CodePoint]) -> Word {
    Word::try_from_codepoints(points.iter().map(|c| c.as_u32()))
        .expect("typed code points are in the string alphabet")
}

/// This adapter preserves the original syntax; it shares no residual or normalization code.
fn lower(expr: &RegExpr, re: &mut Re, meter: &mut Meter<'_>) -> Result<u32, NfaError> {
    let mut pending = vec![(expr, false)];
    let mut values = Vec::new();
    while let Some((expr, ready)) = pending.pop() {
        meter.charge()?;
        if !ready {
            pending.push((expr, true));
            match expr {
                RegExpr::Comp(a)
                | RegExpr::Star(a)
                | RegExpr::Plus(a)
                | RegExpr::Opt(a)
                | RegExpr::Pow { base: a, .. }
                | RegExpr::Loop { base: a, .. } => pending.push((a, false)),
                RegExpr::Diff { e0, e1 }
                | RegExpr::Union { e0, e1 }
                | RegExpr::Inter { e0, e1 }
                | RegExpr::Concat { e0, e1 } => {
                    pending.push((e1, false));
                    pending.push((e0, false));
                }
                _ => {}
            }
            continue;
        }
        let node = match expr {
            RegExpr::None => Node::None,
            RegExpr::All => Node::All,
            RegExpr::AllChar => Node::AllChar,
            RegExpr::ToRe { word } => {
                for _ in word {
                    meter.charge()?;
                }
                Node::ToRe(concrete(word))
            }
            RegExpr::Range { lo, hi } => Node::Range(concrete(&[*lo]), concrete(&[*hi])),
            RegExpr::Comp(_)
            | RegExpr::Star(_)
            | RegExpr::Plus(_)
            | RegExpr::Opt(_)
            | RegExpr::Pow { .. }
            | RegExpr::Loop { .. } => {
                let a = values
                    .pop()
                    .expect("the original unary child precedes its parent");
                match expr {
                    RegExpr::Comp(_) => Node::Comp(a),
                    RegExpr::Star(_) => Node::Star(a),
                    RegExpr::Plus(_) => Node::Plus(a),
                    RegExpr::Opt(_) => Node::Opt(a),
                    RegExpr::Pow { exponent, .. } => {
                        Node::Pow(a, ExactInteger::from(i64::from(*exponent)))
                    }
                    RegExpr::Loop { lower, upper, .. } => Node::Loop(
                        a,
                        ExactInteger::from(i64::from(*lower)),
                        ExactInteger::from(i64::from(*upper)),
                    ),
                    _ => unreachable!(),
                }
            }
            RegExpr::Diff { .. }
            | RegExpr::Union { .. }
            | RegExpr::Inter { .. }
            | RegExpr::Concat { .. } => {
                let b = values
                    .pop()
                    .expect("the original right child precedes its parent");
                let a = values
                    .pop()
                    .expect("the original left child precedes its parent");
                match expr {
                    RegExpr::Diff { .. } => Node::Diff(a, b),
                    RegExpr::Union { .. } => Node::Union(vec![a, b]),
                    RegExpr::Inter { .. } => Node::Inter(vec![a, b]),
                    RegExpr::Concat { .. } => Node::Concat(vec![a, b]),
                    _ => unreachable!(),
                }
            }
        };
        values.push(re.intern(node).map_err(map_error)?);
    }
    Ok(values[0])
}

/// Checks the original expression, using position relations whenever a complement occurs.
pub(super) fn membership(
    expr: &RegExpr,
    word: &[CodePoint],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<bool, NfaError> {
    let mut meter = Meter::new(budget, control)?;
    if let RegExpr::ToRe { word: expected } = expr {
        for _ in expected.iter().chain(word) {
            meter.charge()?;
        }
        return Ok(expected == word);
    }
    let mut pending = vec![expr];
    let mut boolean = false;
    while let Some(part) = pending.pop() {
        meter.charge()?;
        match part {
            RegExpr::Comp(_) | RegExpr::Diff { .. } => {
                boolean = true;
                break;
            }
            RegExpr::Star(a)
            | RegExpr::Plus(a)
            | RegExpr::Opt(a)
            | RegExpr::Pow { base: a, .. }
            | RegExpr::Loop { base: a, .. } => pending.push(a),
            RegExpr::Union { e0, e1 } | RegExpr::Inter { e0, e1 } | RegExpr::Concat { e0, e1 } => {
                pending.push(e1);
                pending.push(e0);
            }
            _ => {}
        }
    }
    if !boolean {
        let mut builder = super::Builder::new(budget);
        let first = builder.build(expr, control).and_then(|nfa| {
            crate::engine::nfa::operations::membership(nfa.nfa(), word, &budget, control)
        });
        match first {
            Err(NfaError::Incomplete { .. }) => {}
            other => return other,
        }
    }
    membership_with_meter(expr, word, &mut meter)
}

/// Whole-word checking uses position relations without invoking the automaton builder.
pub(super) fn membership_independent(
    expr: &RegExpr,
    word: &[CodePoint],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<bool, NfaError> {
    let mut meter = Meter::new(budget, control)?;
    membership_with_meter(expr, word, &mut meter)
}

fn membership_with_meter(
    expr: &RegExpr,
    word: &[CodePoint],
    meter: &mut Meter<'_>,
) -> Result<bool, NfaError> {
    let control = meter.control;
    let mut re = Re::new();
    let root = lower(expr, &mut re, meter)?;
    for _ in word {
        meter.charge()?;
    }
    let word = concrete(word);
    let work = re
        .membership_work(root, word.len(), control)
        .map_err(map_error)?;
    // Reserve the evaluator's complete work allowance before it allocates relations.
    for _ in 0..work {
        meter.charge()?;
    }
    re.membership(root, &word, &RegexBudget::new(work), control)
        .map_err(map_error)
}
