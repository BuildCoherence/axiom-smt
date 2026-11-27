//! The builder (one automaton per distinct expression, memoized) and the
//! decision procedure over one variable's constraints.

use std::collections::HashMap;

use crate::check_control::CheckControl;
use crate::engine::nfa::boolean::{complement, difference, emptiness, intersection};
use crate::engine::nfa::operations::{concat, loop_, membership, option, plus, power, star, union};
use crate::engine::nfa::provenance::Provenanced;
use crate::engine::nfa::{NfaBudget, NfaError};
use crate::regular_language::{CodePoint, Nfa};

use super::{Constraint, ConstraintKind, CoreQuality, KernelError, RegExpr, Verdict};

/// Builds automata for expressions under a caller-supplied budget, remembering
/// one automaton per distinct expression. The memo is correct: two equal
/// expressions have the same structure, so they denote the same language.
pub struct Builder {
    budget: NfaBudget,
    memo: HashMap<RegExpr, Provenanced>,
    build_count: u64,
}

impl Builder {
    /// A fresh builder under the caller's budget.
    pub fn new(budget: NfaBudget) -> Self {
        Self {
            budget,
            memo: HashMap::new(),
            build_count: 0,
        }
    }

    /// The number of automata actually built (cache misses); a repeated
    /// expression is built once, not once per occurrence.
    pub fn builds(&self) -> u64 {
        self.build_count
    }

    /// Builds the automaton for an expression under the budget and the
    /// caller's control, memoized by the expression. A cache miss builds and
    /// records it; a hit reuses it.
    pub fn build(&mut self, e: &RegExpr, control: &CheckControl) -> Result<Provenanced, NfaError> {
        if let Some(p) = self.memo.get(e) {
            return Ok(p.clone());
        }
        let p = self.build_core(e, control)?;
        self.build_count += 1;
        self.memo.insert(e.clone(), p.clone());
        Ok(p)
    }

    /// Builds the expression bottom-up on an explicit stack: each open
    /// expression is one frame, so the expression's depth costs heap frames,
    /// not call-stack frames. A stop seen at any node refuses the build.
    fn build_core(&mut self, e: &RegExpr, control: &CheckControl) -> Result<Provenanced, NfaError> {
        let budget = self.budget;
        let mut stack: Vec<(usize, &RegExpr)> = vec![(0, e)];
        let mut results: Vec<Provenanced> = Vec::new();
        while let Some((stage, expr)) = stack.pop() {
            let one: [&RegExpr; 1];
            let two: [&RegExpr; 2];
            let children: &[&RegExpr] = match expr {
                RegExpr::None
                | RegExpr::All
                | RegExpr::AllChar
                | RegExpr::ToRe { .. }
                | RegExpr::Range { .. } => &[],
                RegExpr::Comp(c) | RegExpr::Star(c) | RegExpr::Plus(c) | RegExpr::Opt(c) => {
                    one = [c];
                    one.as_slice()
                }
                RegExpr::Diff { e0, e1 }
                | RegExpr::Union { e0, e1 }
                | RegExpr::Inter { e0, e1 }
                | RegExpr::Concat { e0, e1 } => {
                    two = [e0, e1];
                    two.as_slice()
                }
                RegExpr::Pow { base, .. } | RegExpr::Loop { base, .. } => {
                    one = [base];
                    one.as_slice()
                }
            };
            if stage < children.len() {
                // Open this node again after its `stage`-th child is done.
                stack.push((stage + 1, expr));
                stack.push((0, children[stage]));
            } else {
                // All children are built; their results are the next entries,
                // rightmost first (the stack's order). A leaf pops nothing.
                let right = (children.len() == 2).then(|| results.pop()).flatten();
                let left = (!children.is_empty()).then(|| results.pop()).flatten();
                control.poll().map_err(NfaError::Stopped)?;
                let done = match expr {
                    RegExpr::None => Nfa::empty(),
                    RegExpr::All => Nfa::universal(),
                    RegExpr::AllChar => Nfa::allchar(),
                    RegExpr::ToRe { word } => Nfa::literal(word),
                    RegExpr::Range { lo, hi } => Nfa::range(*lo, *hi),
                    RegExpr::Comp(_) => complement(left.unwrap().nfa(), &budget, control)?,
                    RegExpr::Star(_) => star(left.unwrap().nfa(), &budget, control)?,
                    RegExpr::Plus(_) => plus(left.unwrap().nfa(), &budget, control)?,
                    RegExpr::Opt(_) => option(left.unwrap().nfa(), &budget, control)?,
                    RegExpr::Diff { .. } => {
                        difference(left.unwrap().nfa(), right.unwrap().nfa(), &budget, control)?
                    }
                    RegExpr::Union { .. } => {
                        union(left.unwrap().nfa(), right.unwrap().nfa(), &budget, control)?
                    }
                    RegExpr::Inter { .. } => {
                        intersection(left.unwrap().nfa(), right.unwrap().nfa(), &budget, control)?
                    }
                    RegExpr::Concat { .. } => {
                        concat(left.unwrap().nfa(), right.unwrap().nfa(), &budget, control)?
                    }
                    RegExpr::Pow { exponent, .. } => {
                        power(left.unwrap().nfa(), *exponent, &budget, control)?
                    }
                    RegExpr::Loop { lower, upper, .. } => {
                        loop_(left.unwrap().nfa(), *lower, *upper, &budget, control)?
                    }
                };
                results.push(done);
            }
        }
        Ok(results
            .pop()
            .expect("the root expression always yields one result"))
    }
}

/// The decision procedure for one variable's constraints, under the caller's
/// budget and control. A budget exhaustion surfaces as `Incomplete`; a stopped
/// control as `Stopped`; a structurally invalid library result as the typed
/// `KernelError::Invalid`. A candidate witness that fails its re-check is a
/// `KernelError`, never a returned witness.
pub fn decide(
    constraints: &[Constraint],
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Verdict, KernelError> {
    let mut builder = Builder::new(budget);

    // A positive equality pins the word; every other constraint is then a
    // membership test of that word, no automaton product required.
    if let Some(pinned) = constraints.iter().find_map(|c| match &c.kind {
        ConstraintKind::Equal { word } => Some(word.as_slice()),
        _ => None,
    }) {
        for c in constraints {
            match constraint_holds(c, pinned, &mut builder, budget, control) {
                Ok(true) => {}
                Ok(false) => {
                    let (core, quality) =
                        reduced_outcome(reduced_core(constraints, &mut builder, budget, control))?;
                    return Ok(Verdict::Empty { core, quality });
                }
                Err(e) => return nfa_to_outcome(e),
            }
        }
        return Ok(Verdict::Witness(pinned.to_vec()));
    }

    // No pin: intersect the positive constraints into one product, subtract the
    // negative ones by difference against the running product (cheaper than
    // determinizing each complement), then test emptiness with a witness.
    let product = match build_product(constraints, &mut builder, budget, control) {
        Ok(p) => p,
        Err(e) => return nfa_to_outcome(e),
    };
    let product = product.unwrap_or_else(Nfa::universal);

    match emptiness(&product, &budget, control) {
        Ok(Some(w)) => {
            // Re-check the witness against every constraint's own automaton; a
            // witness that fails its re-check is an internal error, never
            // returned. A stop or a bound met during the re-check is a verdict,
            // not an internal error.
            for c in constraints {
                match constraint_holds(c, &w, &mut builder, budget, control) {
                    Ok(true) => {}
                    Ok(false) => return Err(KernelError::WitnessRecheck),
                    Err(e) => return nfa_to_outcome(e),
                }
            }
            Ok(Verdict::Witness(w))
        }
        Ok(None) => {
            let (core, quality) =
                reduced_outcome(reduced_core(constraints, &mut builder, budget, control))?;
            Ok(Verdict::Empty { core, quality })
        }
        Err(e) => nfa_to_outcome(e),
    }
}

/// Whether the product of the constraints' positive languages, minus the
/// negative ones, is built. `None` means the constraint set is empty (in which
/// case the product is the universal language).
fn build_product(
    constraints: &[Constraint],
    builder: &mut Builder,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<Option<Provenanced>, NfaError> {
    let mut product: Option<Provenanced> = None;
    for c in constraints {
        match &c.kind {
            ConstraintKind::In { expr } => {
                let a = builder.build(expr, control)?;
                product = Some(match product {
                    None => a,
                    Some(p) => intersection(&p, &a, &budget, control)?,
                });
            }
            ConstraintKind::Equal { word } => {
                let a = Nfa::literal(word);
                product = Some(match product {
                    None => a,
                    Some(p) => intersection(&p, &a, &budget, control)?,
                });
            }
            _ => {}
        }
    }
    for c in constraints {
        match &c.kind {
            ConstraintKind::NotIn { expr } => {
                let a = builder.build(expr, control)?;
                product = Some(match product {
                    // No running product to subtract from: the complement is the
                    // only way to express the language.
                    None => complement(&a, &budget, control)?,
                    Some(p) => difference(&p, &a, &budget, control)?,
                });
            }
            ConstraintKind::NotEqual { word } => {
                let a = Nfa::literal(word);
                product = Some(match product {
                    None => complement(&a, &budget, control)?,
                    Some(p) => difference(&p, &a, &budget, control)?,
                });
            }
            _ => {}
        }
    }
    Ok(product)
}

/// Whether one constraint holds of the word, tested against the constraint's
/// own automaton (not the product).
fn constraint_holds(
    c: &Constraint,
    w: &[CodePoint],
    builder: &mut Builder,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<bool, NfaError> {
    match &c.kind {
        ConstraintKind::In { expr } => {
            let a = builder.build(expr, control)?;
            membership(&a, w, &budget, control)
        }
        ConstraintKind::NotIn { expr } => {
            let a = builder.build(expr, control)?;
            Ok(!membership(&a, w, &budget, control)?)
        }
        ConstraintKind::Equal { word } => Ok(word.as_slice() == w),
        ConstraintKind::NotEqual { word } => Ok(word.as_slice() != w),
    }
}

/// Greedily reduce the empty set to a core: try dropping each constraint; keep
/// it dropped only while the remainder is still empty. Returns the core and
/// how reduced it is. A stop or a bound halts the reduction and returns the
/// core found so far (still an empty subset): `PartlyReduced` if at least one
/// constraint was already dropped, `Whole` if none was. A structurally
/// invalid library result halts the decision instead.
fn reduced_core(
    constraints: &[Constraint],
    builder: &mut Builder,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<(Vec<u32>, CoreQuality), NfaError> {
    let mut core: Vec<u32> = constraints.iter().map(|c| c.index).collect();
    let mut dropped = 0usize;
    let mut i = 0;
    while i < core.len() {
        let idx = core[i];
        let subset: Vec<Constraint> = core
            .iter()
            .filter(|&&kept| kept != idx)
            .filter_map(|&kept| constraints.iter().find(|c| c.index == kept).cloned())
            .collect();
        match build_product(&subset, builder, budget, control) {
            Ok(Some(p)) => match emptiness(&p, &budget, control) {
                Ok(None) => {
                    // Dropping idx keeps the set empty: idx is not needed.
                    core.remove(i);
                    dropped += 1;
                }
                Ok(Some(_)) => i += 1,
                Err(e) => return finish_reduced(core, dropped, e),
            },
            // An empty subset is the universal language: sat, so idx is needed.
            Ok(None) => i += 1,
            Err(e) => return finish_reduced(core, dropped, e),
        }
    }
    Ok((core, CoreQuality::Reduced))
}

/// The quality label for a reduction halted by one library error: a
/// structurally invalid result fails the decision; a stop or a bound returns
/// the core found so far, labelled by whether anything was dropped.
fn finish_reduced(
    core: Vec<u32>,
    dropped: usize,
    e: NfaError,
) -> Result<(Vec<u32>, CoreQuality), NfaError> {
    match e {
        NfaError::Invalid(_) => Err(e),
        _ => Ok((
            core,
            if dropped > 0 {
                CoreQuality::PartlyReduced
            } else {
                CoreQuality::Whole
            },
        )),
    }
}

/// Maps a reduction's library error to the caller's outcome: a structurally
/// invalid result is the typed kernel error; a stop or a bound was already
/// labelled by the reduction itself and is never an error here.
fn reduced_outcome(
    r: Result<(Vec<u32>, CoreQuality), NfaError>,
) -> Result<(Vec<u32>, CoreQuality), KernelError> {
    match r {
        Ok(x) => Ok(x),
        Err(NfaError::Invalid(reason)) => Err(KernelError::Invalid(reason)),
        Err(_) => unreachable!("a reduction halts only on an invalid result"),
    }
}

/// Maps one library error to the outcome the caller expects: a budget
/// exhaustion is `Incomplete`, a stopped control is `Stopped`, and a
/// structurally invalid input is the typed kernel error naming the library's
/// reason, never a verdict.
fn nfa_to_outcome(e: NfaError) -> Result<Verdict, KernelError> {
    match e {
        NfaError::Incomplete { operation, bound } => Ok(Verdict::Incomplete { bound, operation }),
        NfaError::Stopped(_) => Ok(Verdict::Stopped),
        NfaError::Invalid(reason) => Err(KernelError::Invalid(reason)),
    }
}

#[cfg(test)]
mod mapping_tests {
    use super::*;
    use crate::engine::nfa::NfaInvalid;

    /// A structurally invalid library result is the typed kernel error naming
    /// the reason, never a stopped verdict.
    #[test]
    fn an_invalid_library_result_is_a_kernel_error_naming_the_reason() {
        let outcome = nfa_to_outcome(NfaError::Invalid(NfaInvalid::OutOfAlphabet));
        assert_eq!(
            outcome,
            Err(KernelError::Invalid(NfaInvalid::OutOfAlphabet))
        );
        assert_eq!(
            nfa_to_outcome(NfaError::Invalid(NfaInvalid::UnorderedInterval)),
            Err(KernelError::Invalid(NfaInvalid::UnorderedInterval))
        );
    }
}
