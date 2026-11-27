//! Replays the sample membership files: each file is read by the replay
//! reader, decided by the kernel at the configured budget, and its answer is
//! written to a TSV row, compared against the file's declared status and the
//! two reference solver runs. A file that was not read completely is never
//! answered. Every sat answer is confirmed outside this code by the two
//! solvers on the original file with one added assertion per variable.
//!
//! The two tests are ignored: they need the corpus and the reference runs,
//! passed in by environment.

use std::collections::HashMap;

use crate::check_control::CheckControl;
use crate::engine::nfa::boolean::{complement, difference, intersection};
use crate::engine::nfa::operations::membership;
use crate::engine::nfa::provenance::Provenanced;
use crate::engine::nfa::{NfaBudget, NfaError};
use crate::engine::strings::replay_classify::{balance_inter, balance_union};
use crate::engine::strings::replay_reader::{Atom, AtomKind, Bterm, FileModel};
use crate::engine::strings::replay_term::bterm_vars;
use crate::engine::strings::{
    decide, Builder, Constraint, ConstraintKind, CoreQuality, RegExpr, Verdict,
};
use crate::query::CheckLimits;
use crate::regular_language::{CodePoint, Nfa};

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

pub(crate) fn budget_of(states: u32) -> NfaBudget {
    NfaBudget::new(states, states.saturating_mul(4), states as u64 * 1_000_000)
}

// --- The decision for one file ---------------------------------------------

/// The verdict of one file, with its witnesses, its unsat core (assert
/// indices), and the largest product measured in states.
pub(crate) struct Decision {
    pub(crate) verdict: &'static str,
    pub(crate) witnesses: Vec<(usize, Vec<CodePoint>)>,
    pub(crate) core: Vec<usize>,
    pub(crate) quality: String,
    pub(crate) max_states: u32,
    pub(crate) over_budget: bool,
}

fn quality_str(q: CoreQuality) -> String {
    match q {
        CoreQuality::Minimal => "minimal".to_owned(),
        CoreQuality::Reduced => "reduced".to_owned(),
        CoreQuality::PartlyReduced => "partly-reduced".to_owned(),
        CoreQuality::Whole => "whole".to_owned(),
    }
}

fn is_single_atom(t: &Bterm) -> bool {
    match t {
        Bterm::Atom(_) | Bterm::True | Bterm::False => true,
        Bterm::Not(b) => matches!(**b, Bterm::Atom(_)),
        _ => false,
    }
}

fn atom_of_assert(t: &Bterm) -> Option<(&Atom, bool)> {
    match t {
        Bterm::Atom(a) => Some((a, false)),
        Bterm::Not(b) => match &**b {
            Bterm::Atom(a) => Some((a, true)),
            _ => None,
        },
        _ => None,
    }
}

/// The single string variable a case-shape assert term is over, checked at
/// read time to be at most one.
fn single_var(t: &Bterm) -> Option<usize> {
    let mut vars = Vec::new();
    bterm_vars(t, &mut vars);
    vars.sort();
    vars.dedup();
    vars.into_iter().next()
}

fn atom_truth(
    model: &FileModel,
    a: &Atom,
    builder: &mut Builder,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<bool, NfaError> {
    assert!(a.var.is_none(), "a closed atom names no variable");
    match &a.kind {
        AtomKind::InRe { exp, positive } => {
            let w = a.word.clone().expect("a closed InRe atom carries its word");
            let nfa = builder.build(&model.exps[*exp], control)?;
            let m = membership(&nfa, &w, &budget, control)?;
            Ok(if *positive { m } else { !m })
        }
        AtomKind::Eq { word, positive } => {
            let w = a.word.clone().expect("a closed Eq atom carries its word");
            let t = w == *word;
            Ok(if *positive { t } else { !t })
        }
        AtomKind::EqVar => unreachable!("EqVar atoms are closed or refused"),
    }
}

/// The truth of a Boolean term under the assignment and the closed atoms:
/// `Some` for a constant term, `None` for a term that still names a live
/// variable's predicate.
fn eval_const(
    model: &FileModel,
    builder: &mut Builder,
    budget: NfaBudget,
    control: &CheckControl,
    assignment: &[bool],
    t: &Bterm,
) -> Result<Option<bool>, NfaError> {
    Ok(match t {
        Bterm::True => Some(true),
        Bterm::False => Some(false),
        Bterm::BoolVar(j) => Some(assignment[*j]),
        Bterm::Atom(a) => {
            if a.var.is_some() {
                None
            } else {
                Some(atom_truth(model, a, builder, budget, control)?)
            }
        }
        Bterm::Not(b) => eval_const(model, builder, budget, control, assignment, b)?.map(|b| !b),
        Bterm::And(v) => {
            let mut saw_unknown = false;
            for b in v {
                match eval_const(model, builder, budget, control, assignment, b)? {
                    Some(false) => return Ok(Some(false)),
                    Some(true) => {}
                    None => saw_unknown = true,
                }
            }
            if saw_unknown {
                None
            } else {
                Some(true)
            }
        }
        Bterm::Or(v) => {
            let mut saw_unknown = false;
            for b in v {
                match eval_const(model, builder, budget, control, assignment, b)? {
                    Some(true) => return Ok(Some(true)),
                    Some(false) => {}
                    None => saw_unknown = true,
                }
            }
            if saw_unknown {
                None
            } else {
                Some(false)
            }
        }
        Bterm::Xor(v) => {
            let mut parity = false;
            for b in v {
                match eval_const(model, builder, budget, control, assignment, b)? {
                    Some(true) => parity = !parity,
                    Some(false) => {}
                    None => return Ok(None),
                }
            }
            Some(parity)
        }
        Bterm::Itt(a, b, c) => match eval_const(model, builder, budget, control, assignment, a)? {
            Some(true) => eval_const(model, builder, budget, control, assignment, b)?,
            Some(false) => eval_const(model, builder, budget, control, assignment, c)?,
            None => None,
        },
        Bterm::Imp(a, b) => match (
            eval_const(model, builder, budget, control, assignment, a)?,
            eval_const(model, builder, budget, control, assignment, b)?,
        ) {
            (Some(false), _) => Some(true),
            (_, Some(true)) => Some(true),
            (Some(true), Some(false)) => Some(false),
            _ => None,
        },
        Bterm::Eq(a, b) => match (
            eval_const(model, builder, budget, control, assignment, a)?,
            eval_const(model, builder, budget, control, assignment, b)?,
        ) {
            (Some(x), Some(y)) => Some(x == y),
            _ => None,
        },
    })
}

fn complement_re(e: RegExpr) -> RegExpr {
    RegExpr::Diff {
        e0: Box::new(RegExpr::All),
        e1: Box::new(e),
    }
}

/// The language over one variable's predicates that a case-shape assert
/// term denotes, under the assignment and the closed atoms.
fn eval_lang(
    model: &FileModel,
    assignment: &[bool],
    t: &Bterm,
    v: usize,
) -> Result<RegExpr, NfaError> {
    Ok(match t {
        Bterm::True => RegExpr::All,
        Bterm::False => RegExpr::None,
        Bterm::BoolVar(j) => {
            if assignment[*j] {
                RegExpr::All
            } else {
                RegExpr::None
            }
        }
        Bterm::Atom(a) => {
            let av = a.var.expect("a live atom names its variable");
            assert_eq!(av, v, "separability was checked at read time");
            match &a.kind {
                AtomKind::InRe { exp, positive } => {
                    let e = model.exps[*exp].clone();
                    if *positive {
                        e
                    } else {
                        complement_re(e)
                    }
                }
                AtomKind::Eq { word, positive } => {
                    let e = RegExpr::ToRe { word: word.clone() };
                    if *positive {
                        e
                    } else {
                        complement_re(e)
                    }
                }
                AtomKind::EqVar => unreachable!("EqVar atoms are closed or refused"),
            }
        }
        Bterm::Not(b) => complement_re(eval_lang(model, assignment, b, v)?),
        Bterm::And(vec) => {
            let langs: Vec<RegExpr> = vec
                .iter()
                .map(|b| eval_lang(model, assignment, b, v))
                .collect::<Result<_, _>>()?;
            balance_inter(langs)
        }
        Bterm::Or(vec) => {
            let langs: Vec<RegExpr> = vec
                .iter()
                .map(|b| eval_lang(model, assignment, b, v))
                .collect::<Result<_, _>>()?;
            balance_union(langs)
        }
        Bterm::Xor(vec) => {
            let mut it = vec
                .iter()
                .map(|b| eval_lang(model, assignment, b, v))
                .collect::<Result<Vec<_>, _>>()?
                .into_iter();
            let mut acc = it.next().expect("an xor has operands");
            for l in it {
                acc = balance_union(vec![
                    RegExpr::Diff {
                        e0: Box::new(acc.clone()),
                        e1: Box::new(l.clone()),
                    },
                    RegExpr::Diff {
                        e0: Box::new(l),
                        e1: Box::new(acc),
                    },
                ]);
            }
            acc
        }
        Bterm::Itt(a, b, c) => {
            let a = eval_lang(model, assignment, a, v)?;
            let b = eval_lang(model, assignment, b, v)?;
            let c = eval_lang(model, assignment, c, v)?;
            balance_union(vec![
                RegExpr::Inter {
                    e0: Box::new(a.clone()),
                    e1: Box::new(b),
                },
                RegExpr::Inter {
                    e0: Box::new(complement_re(a)),
                    e1: Box::new(c),
                },
            ])
        }
        Bterm::Imp(a, b) => {
            let a = eval_lang(model, assignment, a, v)?;
            let b = eval_lang(model, assignment, b, v)?;
            balance_union(vec![b, complement_re(a)])
        }
        Bterm::Eq(a, b) => {
            let a = eval_lang(model, assignment, a, v)?;
            let b = eval_lang(model, assignment, b, v)?;
            balance_union(vec![
                RegExpr::Inter {
                    e0: Box::new(a.clone()),
                    e1: Box::new(b.clone()),
                },
                RegExpr::Inter {
                    e0: Box::new(complement_re(a)),
                    e1: Box::new(complement_re(b)),
                },
            ])
        }
    })
}

/// One variable's constraints in a pure-conjunction file, each with the
/// assert index of the atom that produced it.
fn var_constraints(model: &FileModel, v: usize) -> Vec<(Constraint, usize)> {
    let mut out = Vec::new();
    for t in model.asserts.iter() {
        let Some((a, neg)) = atom_of_assert(t) else {
            continue;
        };
        if a.var != Some(v) {
            continue;
        }
        let kind = match &a.kind {
            AtomKind::InRe { exp, positive } => {
                if neg ^ !*positive {
                    ConstraintKind::NotIn {
                        expr: Box::new(model.exps[*exp].clone()),
                    }
                } else {
                    ConstraintKind::In {
                        expr: Box::new(model.exps[*exp].clone()),
                    }
                }
            }
            AtomKind::Eq { word, positive } => {
                if neg ^ !*positive {
                    ConstraintKind::NotEqual { word: word.clone() }
                } else {
                    ConstraintKind::Equal { word: word.clone() }
                }
            }
            AtomKind::EqVar => unreachable!("EqVar atoms are closed or refused"),
        };
        out.push((
            Constraint {
                index: out.len() as u32,
                kind,
            },
            a.assert_idx,
        ));
    }
    out
}

/// A faithful re-run of the kernel's product construction for one
/// variable's constraint list, under the same budget and order, reporting
/// the largest product in states. A measurement twin: it changes if the
/// kernel's product logic changes.
fn decision_states(
    cons: &[Constraint],
    builder: &mut Builder,
    budget: NfaBudget,
    control: &CheckControl,
) -> Result<u32, NfaError> {
    let mut product: Option<Provenanced> = None;
    let mut max_states = 0u32;
    let bump = |p: &Provenanced, max_states: &mut u32| {
        *max_states = (*max_states).max(p.contents().state_count());
    };
    if cons
        .iter()
        .any(|c| matches!(c.kind, ConstraintKind::Equal { .. }))
    {
        // The kernel's pin shortcut builds no product: it builds each
        // positive expression and tests the pinned word against it.
        for c in cons {
            if let ConstraintKind::In { expr } = &c.kind {
                let a = builder.build(expr, control)?;
                bump(&a, &mut max_states);
            }
        }
        return Ok(max_states);
    }
    for c in cons {
        if let ConstraintKind::In { expr } = &c.kind {
            let a = builder.build(expr, control)?;
            product = Some(match product {
                None => a,
                Some(p) => intersection(&p, &a, &budget, control)?,
            });
            bump(
                product.as_ref().expect("the product is set"),
                &mut max_states,
            );
        }
    }
    for c in cons {
        match &c.kind {
            ConstraintKind::NotIn { expr } => {
                let a = builder.build(expr, control)?;
                product = Some(match product {
                    None => complement(&a, &budget, control)?,
                    Some(p) => difference(&p, &a, &budget, control)?,
                });
                bump(
                    product.as_ref().expect("the product is set"),
                    &mut max_states,
                );
            }
            ConstraintKind::NotEqual { word } => {
                let a = Nfa::literal(word);
                product = Some(match product {
                    None => complement(&a, &budget, control)?,
                    Some(p) => difference(&p, &a, &budget, control)?,
                });
                bump(
                    product.as_ref().expect("the product is set"),
                    &mut max_states,
                );
            }
            _ => {}
        }
    }
    Ok(max_states)
}

fn pin_word(model: &FileModel, v: usize) -> Option<Vec<CodePoint>> {
    model
        .pins
        .iter()
        .find(|(u, _, _)| *u == v)
        .map(|(_, _, w)| w.clone())
}

/// The pure-conjunction decision: each variable is decided alone; all
/// witness words together are the file's witness.
fn decide_pure(
    model: &FileModel,
    budget: NfaBudget,
    control: &CheckControl,
    builder: &mut Builder,
    max_states: &mut u32,
) -> Decision {
    // A closed atom that is a standalone assert and is false makes the file
    // unsat by itself.
    let mut closed_fail: Vec<usize> = Vec::new();
    for t in model.asserts.iter() {
        let Some((a, _neg)) = atom_of_assert(t) else {
            continue;
        };
        if a.var.is_some() {
            continue;
        }
        match atom_truth(model, a, builder, budget, control) {
            Ok(true) => {}
            Ok(false) => closed_fail.push(a.assert_idx),
            Err(_) => {
                return Decision {
                    verdict: "unknown",
                    witnesses: Vec::new(),
                    core: Vec::new(),
                    quality: "-".to_owned(),
                    max_states: 0,
                    over_budget: true,
                }
            }
        }
    }
    if !closed_fail.is_empty() {
        closed_fail.sort();
        closed_fail.dedup();
        let closed = closed_fail.clone();
        return Decision {
            verdict: "unsat",
            witnesses: Vec::new(),
            core: closed,
            quality: if closed_fail.len() == 1 {
                "reduced".to_owned()
            } else {
                "whole".to_owned()
            },
            max_states: 0,
            over_budget: false,
        };
    }
    let mut per_var: Vec<Vec<Constraint>> = Vec::new();
    let mut witnesses: Vec<(usize, Vec<CodePoint>)> = Vec::new();
    for v in 0..model.string_vars.len() {
        if let Some(w) = pin_word(model, v) {
            witnesses.push((v, w));
            per_var.push(Vec::new());
            continue;
        }
        let vc = var_constraints(model, v);
        per_var.push(vc.iter().map(|(c, _)| c.clone()).collect());
        if vc.is_empty() {
            witnesses.push((v, Vec::new()));
            continue;
        }
        let cons: Vec<Constraint> = vc.iter().map(|(c, _)| c.clone()).collect();
        match decide(&cons, budget, control) {
            Ok(Verdict::Witness(w)) => {
                *max_states = (*max_states)
                    .max(decision_states(&cons, builder, budget, control).unwrap_or(*max_states));
                witnesses.push((v, w))
            }
            Ok(Verdict::Empty { core, quality }) => {
                let mut asserts: Vec<usize> = Vec::new();
                for &ci in &core {
                    let ai = vc
                        .iter()
                        .find(|(c, _)| c.index == ci)
                        .expect("a core index names a constraint")
                        .1;
                    if !asserts.contains(&ai) {
                        asserts.push(ai);
                    }
                }
                asserts.sort();
                return Decision {
                    verdict: "unsat",
                    witnesses: Vec::new(),
                    core: asserts,
                    quality: quality_str(quality),
                    max_states: 0,
                    over_budget: false,
                };
            }
            Ok(Verdict::Incomplete { .. }) | Ok(Verdict::Stopped) => {
                return Decision {
                    verdict: "unknown",
                    witnesses: Vec::new(),
                    core: Vec::new(),
                    quality: "-".to_owned(),
                    max_states: 0,
                    over_budget: true,
                }
            }
            Err(crate::engine::strings::KernelError::WitnessRecheck) => {
                panic!("a kernel witness failed its re-check")
            }
            Err(crate::engine::strings::KernelError::Invalid(_)) => {
                return Decision {
                    verdict: "unknown",
                    witnesses: Vec::new(),
                    core: Vec::new(),
                    quality: "-".to_owned(),
                    max_states: 0,
                    over_budget: false,
                }
            }
        }
    }
    Decision {
        verdict: "sat",
        witnesses,
        core: Vec::new(),
        quality: "-".to_owned(),
        max_states: 0,
        over_budget: false,
    }
}

/// The case-shape decision: the Boolean structure is evaluated per
/// assignment over the free and cyclic Booleans; per variable the surviving
/// assert languages are intersected and decided.
fn decide_cases(
    model: &FileModel,
    budget: NfaBudget,
    control: &CheckControl,
    builder: &mut Builder,
    max_states: &mut u32,
) -> Decision {
    let n = model.enum_bools.len();
    let mut core_union: Vec<usize> = Vec::new();
    for mask in 0..(1u64 << n) {
        let assignment: Vec<bool> = (0..model.bool_vars.len())
            .map(|j| {
                model
                    .enum_bools
                    .iter()
                    .position(|&e| e == j)
                    .map(|k| (mask >> k) & 1 != 0)
                    .unwrap_or(false)
            })
            .collect();
        let mut fixed_fail: Vec<usize> = Vec::new();
        let mut per_var: HashMap<usize, Vec<(usize, RegExpr)>> = HashMap::new();
        let mut incomplete = false;
        for (i, t) in model.asserts.iter().enumerate() {
            match eval_const(model, builder, budget, control, &assignment, t) {
                Ok(Some(true)) => {}
                Ok(Some(false)) => fixed_fail.push(i),
                Ok(None) => {
                    let Some(v) = single_var(t) else {
                        unreachable!("separability was checked at read time");
                    };
                    match eval_lang(model, &assignment, t, v) {
                        Ok(r) => {
                            if !matches!(r, RegExpr::All) {
                                per_var.entry(v).or_default().push((i, r));
                            }
                        }
                        Err(_) => {
                            incomplete = true;
                            break;
                        }
                    }
                }
                Err(_) => {
                    incomplete = true;
                    break;
                }
            }
        }
        if incomplete {
            return Decision {
                verdict: "unknown",
                witnesses: Vec::new(),
                core: Vec::new(),
                quality: "-".to_owned(),
                max_states: 0,
                over_budget: true,
            };
        }
        if !fixed_fail.is_empty() {
            for i in fixed_fail {
                if !core_union.contains(&i) {
                    core_union.push(i);
                }
            }
            continue;
        }
        let mut all_ok = true;
        let mut witnesses: Vec<(usize, Vec<CodePoint>)> = Vec::new();
        for v in 0..model.string_vars.len() {
            if let Some(w) = pin_word(model, v) {
                witnesses.push((v, w));
                continue;
            }
            match per_var.get(&v) {
                None => witnesses.push((v, Vec::new())),
                Some(langs) => {
                    let r = balance_inter(langs.iter().map(|(_, r)| r.clone()).collect());
                    if matches!(r, RegExpr::None) {
                        for (i, _) in langs {
                            if !core_union.contains(i) {
                                core_union.push(*i);
                            }
                        }
                        all_ok = false;
                    } else if matches!(r, RegExpr::All) {
                        witnesses.push((v, Vec::new()));
                    } else {
                        let cons = vec![Constraint {
                            index: 0,
                            kind: ConstraintKind::In { expr: Box::new(r) },
                        }];
                        match decide(&cons, budget, control) {
                            Ok(Verdict::Witness(w)) => {
                                *max_states = (*max_states).max(
                                    decision_states(&cons, builder, budget, control)
                                        .unwrap_or(*max_states),
                                );
                                witnesses.push((v, w))
                            }
                            Ok(Verdict::Empty { .. }) => {
                                for (i, _) in langs {
                                    if !core_union.contains(i) {
                                        core_union.push(*i);
                                    }
                                }
                                all_ok = false;
                            }
                            Ok(Verdict::Incomplete { .. }) | Ok(Verdict::Stopped) => {
                                return Decision {
                                    verdict: "unknown",
                                    witnesses: Vec::new(),
                                    core: Vec::new(),
                                    quality: "-".to_owned(),
                                    max_states: 0,
                                    over_budget: true,
                                }
                            }
                            Err(crate::engine::strings::KernelError::Invalid(_)) => {
                                return Decision {
                                    verdict: "unknown",
                                    witnesses: Vec::new(),
                                    core: Vec::new(),
                                    quality: "-".to_owned(),
                                    max_states: 0,
                                    over_budget: false,
                                }
                            }
                            Err(crate::engine::strings::KernelError::WitnessRecheck) => {
                                panic!("a kernel witness failed its re-check")
                            }
                        }
                    }
                }
            }
        }
        if all_ok {
            return Decision {
                verdict: "sat",
                witnesses,
                core: Vec::new(),
                quality: "-".to_owned(),
                max_states: 0,
                over_budget: false,
            };
        }
    }
    core_union.sort();
    core_union.dedup();
    let core = core_union.clone();
    Decision {
        verdict: "unsat",
        witnesses: Vec::new(),
        core,
        quality: if core_union.len() == 1 {
            "reduced".to_owned()
        } else {
            "whole".to_owned()
        },
        max_states: 0,
        over_budget: false,
    }
}

/// Decides one read file: the pure-conjunction fast path when every assert
/// is a single atom, the case split otherwise. The largest product the
/// kernel built, in states, is measured at the decision points.
pub(crate) fn decide_file(model: &FileModel, budget: NfaBudget) -> (Decision, u32) {
    let control = live();
    let mut builder = Builder::new(budget);
    let pure = model.asserts.iter().all(is_single_atom);
    let mut max_states = 0u32;
    let mut decision = if pure {
        decide_pure(model, budget, &control, &mut builder, &mut max_states)
    } else {
        decide_cases(model, budget, &control, &mut builder, &mut max_states)
    };
    decision.max_states = max_states;
    (decision, max_states)
}
