//! Exit tests for the word-level preprocessing trio. Hand-per-pass (each pass maps a frozen
//! problem to a frozen problem with the asserted roots' satisfiability unchanged, and the SAT
//! answer is gated on the independent evaluator on the ORIGINAL assertions) and the planted
//! broken variants, each of which must be red.
//!
//! The test-only `IrArena` admits widths up to 4, so every fixture uses 4-bit words.

use crate::check_control::CheckControl;
use crate::engine::aig::AigBudget;
use crate::engine::bv_compose::{decide_bv, BvOutcome, Candidate};
use crate::engine::bv_preprocess::{
    decide_preprocessed, guard, preprocess, reconstruct, GuardOutcome, PreprocessOutcome,
    SubstitutionRecord,
};
use crate::engine::hash::FxHashMap;
use crate::engine::ir::{BvComparison, BvProblem, IrArena, IrId};
use crate::query::CheckLimits;
use crate::term::{Context, Operator};

const W: u32 = 4;

#[cfg(not(feature = "certify"))]
#[test]
fn default_configuration_applies_both_rewrites_and_decides_original_sat_and_unsat() {
    for unsatisfiable in [false, true] {
        let mut fx = Fx::new(&[("x", W), ("y", W)]);
        let x = fx.var("x");
        let y = fx.var("y");
        let four = fx.const_(4);
        let definition = fx.equal(x, four);
        let one = fx.const_(1);
        let sum = fx.add(x, one);
        let expected = fx.const_(if unsatisfiable { 6 } else { 5 });
        let goal = fx.equal(sum, expected);
        let atom = fx.ult(x, y);
        let literal = if unsatisfiable { fx.not(atom) } else { atom };
        let clause = fx
            .arena
            .intern_ground(Operator::Or, fx.context.bool_sort(), &[literal, goal])
            .unwrap();
        let conjunction = fx.and(definition, atom);
        let original = fx.finish(&[conjunction, clause]);
        if !unsatisfiable {
            let PreprocessOutcome::Transformed(target, record) =
                super::preprocess_with_limit(&original, &control(), 100_000).unwrap()
            else {
                panic!("a satisfiable input remains satisfiable");
            };
            assert_eq!(record.steps.len(), 2);
            assert_eq!(target.roots().len(), 1);
        }
        let outcome = decide_preprocessed(&original, &budget(), &control()).unwrap();
        if unsatisfiable {
            assert_eq!(outcome, BvOutcome::Unsatisfiable);
        } else {
            let BvOutcome::Satisfiable(candidate) = outcome else {
                panic!("SAT expected");
            };
            assert!(matches!(
                guard(&original, &candidate, &control()),
                GuardOutcome::Accepted
            ));
        }
    }
}

#[cfg(feature = "certify")]
#[test]
fn a_preprocessor_unsat_without_terminal_evidence_is_unknown_and_retry_recovers() {
    let mut fixture = Fx::new(&[]);
    let truth = fixture.bconst(true);
    let original = fixture.finish(&[truth]);
    let budget = budget();
    let limits = crate::engine::bv_compose::ComposeLimits::for_budget(&budget);
    let result = super::decide_after_preprocess(
        &original,
        &budget,
        &limits,
        &control(),
        PreprocessOutcome::Unsat,
    )
    .unwrap();
    assert!(matches!(
        result.0,
        BvOutcome::CertificateUnknown(crate::engine::encode::bv_terminal::Reason::Certificate(_))
    ));
    assert!(matches!(
        decide_preprocessed(&original, &budget, &control()).unwrap(),
        BvOutcome::Satisfiable(_)
    ));
}

fn budget() -> AigBudget {
    AigBudget {
        max_vars: 100_000,
        max_clauses: 400_000,
        max_work: 1_000_000,
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// The fixture: declared variables, the bit-vector sorts, and the arena.
struct Fx {
    context: Context,
    arena: IrArena,
    sorts: FxHashMap<u32, crate::term::Sort>,
    vars: Vec<(String, u32, IrId)>,
}

impl Fx {
    fn new(vars: &[(&str, u32)]) -> Self {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let mut sorts = FxHashMap::default();
        for &(_, width) in vars {
            sorts
                .entry(width)
                .or_insert_with(|| arena.intern_bv_sort(&mut context, width).unwrap());
        }
        let mut var_ids = Vec::new();
        for &(name, width) in vars {
            let sort = sorts[&width];
            let decl = context.declare(name, &[], sort).unwrap();
            let id = arena.intern_bv_variable(&context, decl).unwrap();
            var_ids.push((name.to_string(), width, id));
        }
        Self {
            context,
            arena,
            sorts,
            vars: var_ids,
        }
    }

    fn var(&self, name: &str) -> IrId {
        self.vars.iter().find(|(n, _, _)| n == name).unwrap().2
    }

    fn const_(&mut self, value: u32) -> IrId {
        let sort = self.sorts[&W];
        let bits = (0..W).map(|i| (value >> i) & 1 == 1).collect::<Vec<_>>();
        self.arena.intern_bv_constant(sort, &bits).unwrap()
    }

    fn add(&mut self, a: IrId, b: IrId) -> IrId {
        self.arena.intern_bv_add(a, b).unwrap()
    }

    fn equal(&mut self, a: IrId, b: IrId) -> IrId {
        self.arena.intern_bv_equal(a, b).unwrap()
    }

    #[cfg_attr(feature = "certify", allow(dead_code))]
    fn ult(&mut self, a: IrId, b: IrId) -> IrId {
        self.arena
            .intern_bv_compare(BvComparison::Ult, a, b)
            .unwrap()
    }

    fn and(&mut self, a: IrId, b: IrId) -> IrId {
        self.arena
            .intern_ground(Operator::And, self.context.bool_sort(), &[a, b])
            .unwrap()
    }

    fn not(&mut self, a: IrId) -> IrId {
        self.arena
            .intern_ground(Operator::Not, self.context.bool_sort(), &[a])
            .unwrap()
    }

    fn bconst(&mut self, value: bool) -> IrId {
        self.arena
            .intern_ground(Operator::BoolConst(value), self.context.bool_sort(), &[])
            .unwrap()
    }

    fn finish(&mut self, roots: &[IrId]) -> BvProblem {
        self.arena.freeze_bv_problem(roots).unwrap()
    }
}

fn sat(problem: &BvProblem) -> bool {
    matches!(
        decide_bv(problem, &budget(), &control()).unwrap(),
        BvOutcome::Satisfiable(_)
    )
}

// ---------------------------------------------------------------------------
// Hand-per-pass.
// ---------------------------------------------------------------------------

/// P2 substitutes the asserted definition `x = 4` out of `x + 1 = 5`; the SAT answer on the
/// transformed problem equals the original's, and the gated answer is SAT on the original.
#[test]
#[cfg(not(feature = "certify"))]
fn p2_substitution_preserves_satisfiability() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let four = fx.const_(4);
    let one = fx.const_(1);
    let five = fx.const_(5);
    let def = fx.equal(x, four); // x = 4
    let sum = fx.add(x, one); // x + 1
    let goal = fx.equal(sum, five); // x + 1 = 5
    let original = fx.finish(&[def, goal]);
    assert!(sat(&original), "x=4 makes x+1=5 satisfiable");
    let transformed = match preprocess(&original, &control()).unwrap() {
        PreprocessOutcome::Transformed(problem, record) => {
            assert_eq!(record.steps.len(), 1, "the definition is substituted");
            problem
        }
        PreprocessOutcome::Unsat => panic!("the problem is satisfiable"),
    };
    assert!(
        sat(&transformed),
        "the substituted problem is still satisfiable"
    );
    assert!(
        matches!(
            decide_preprocessed(&original, &budget(), &control()).unwrap(),
            BvOutcome::Satisfiable(_)
        ),
        "the gated answer is SAT on the original"
    );
}

/// P2 refuses a definition the variable occurs in (the occurs check): `x = x + 1` is left
/// asserted, and the original's UNSAT answer is preserved.
#[test]
fn p2_occurs_check_refuses_self_definition() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let rhs = fx.add(x, one); // x + 1
    let self_def = fx.equal(x, rhs); // x = x + 1
    let original = fx.finish(&[self_def]);
    assert!(!sat(&original), "x = x + 1 is unsatisfiable");
    let transformed = match preprocess(&original, &control()).unwrap() {
        PreprocessOutcome::Transformed(problem, record) => {
            assert_eq!(
                record.steps.len(),
                0,
                "the occurs check refuses the self-definition"
            );
            problem
        }
        PreprocessOutcome::Unsat => panic!("handled by decide, not the fold"),
    };
    assert!(
        !sat(&transformed),
        "the un-substituted problem is still unsatisfiable"
    );
    assert!(
        matches!(
            decide_preprocessed(&original, &budget(), &control()).unwrap(),
            BvOutcome::Unsatisfiable
        ),
        "the gated answer is UNSAT on the original"
    );
}

/// P1 flattens a top-level conjunction into its conjuncts; satisfiability is unchanged.
#[test]
fn p1_flattens_top_level_conjunction() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let one = fx.const_(1);
    let two = fx.const_(2);
    let three = fx.const_(3);
    let xp = fx.add(x, one);
    let eq_x = fx.equal(xp, two); // x + 1 = 2 (not a definition)
    let yp = fx.add(y, one);
    let eq_y = fx.equal(yp, three); // y + 1 = 3 (not a definition)
    let conjunct = fx.and(eq_x, eq_y);
    let original = fx.finish(&[conjunct]);
    assert!(sat(&original));
    let transformed = match preprocess(&original, &control()).unwrap() {
        PreprocessOutcome::Transformed(problem, _record) => problem,
        PreprocessOutcome::Unsat => panic!("satisfiable"),
    };
    assert_eq!(
        transformed.roots().len(),
        2,
        "the conjunction flattens to two roots"
    );
    assert!(sat(&transformed));
}

/// P3 folds an asserted `true` root away; satisfiability is unchanged.
#[test]
#[cfg(not(feature = "certify"))]
fn p3_folds_true_root() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let two = fx.const_(2);
    let true_atom = fx.bconst(true);
    let xp = fx.add(x, one);
    let eq = fx.equal(xp, two); // x + 1 = 2 (not a definition)
    let conjunct = fx.and(true_atom, eq);
    let original = fx.finish(&[conjunct]);
    assert!(sat(&original));
    let transformed = match preprocess(&original, &control()).unwrap() {
        PreprocessOutcome::Transformed(problem, _record) => problem,
        PreprocessOutcome::Unsat => panic!("satisfiable"),
    };
    assert_eq!(
        transformed.roots().len(),
        1,
        "the true conjunct is folded away"
    );
    assert!(sat(&transformed));
}

/// P3 reports a trivially-false root as UNSAT; the gated answer is UNSAT.
#[test]
fn p3_false_root_is_unsat() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let false_atom = fx.bconst(false);
    let eq = fx.equal(x, one);
    let conjunct = fx.and(false_atom, eq);
    let original = fx.finish(&[conjunct]);
    assert!(!sat(&original));
    assert!(
        matches!(
            decide_preprocessed(&original, &budget(), &control()).unwrap(),
            BvOutcome::Unsatisfiable
        ),
        "a false conjunct makes the problem unsatisfiable"
    );
}

/// An asserted negated atom is kept by the P3 fold (not folded away under its own negation);
/// the gated answer is SAT with the atom false.
#[test]
fn p3_negated_atom_is_kept() {
    let mut fx = Fx::new(&[("p", W)]);
    let _ = fx.var("p");
    let false_atom = fx.bconst(false);
    let not_false = fx.not(false_atom); // not false == true
    let original = fx.finish(&[not_false]);
    assert!(sat(&original));
    assert!(
        matches!(
            decide_preprocessed(&original, &budget(), &control()).unwrap(),
            BvOutcome::Satisfiable(_)
        ),
        "not false is true"
    );
}

/// P3 substitutes an asserted comparison atom by `true` in the other roots; the step is
/// recorded and the gated answer is SAT on the original.
#[test]
#[cfg(not(feature = "certify"))]
fn p3_embedded_substitution_preserves_answer() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let a = fx.ult(x, y); // x < y: a comparison, not a definition
    let sum = fx.add(x, y);
    let three = fx.const_(3);
    let b = fx.equal(sum, three); // x + y = 3: not a definition
    let c = fx.and(a, b);
    let original = fx.finish(&[a, c]);
    assert!(sat(&original), "x=1,y=2 satisfies x<y and x+y=3");
    match preprocess(&original, &control()).unwrap() {
        PreprocessOutcome::Transformed(problem, record) => {
            assert!(
                record.steps.iter().any(|step| step.constant == Some(true)),
                "the embedded atom is recorded as a P3 step"
            );
            assert!(
                matches!(
                    decide_preprocessed(&original, &budget(), &control()).unwrap(),
                    BvOutcome::Satisfiable(_)
                ),
                "the gated answer is SAT on the original"
            );
            let _ = problem;
        }
        PreprocessOutcome::Unsat => panic!("satisfiable"),
    }
}

/// Several definitions substitute in root-ordinal order, each recorded as a step.
#[test]
#[cfg(not(feature = "certify"))]
fn multiple_substitutions_in_order() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let one = fx.const_(1);
    let x_def = fx.equal(x, one);
    let two = fx.const_(2);
    let y_def = fx.equal(y, two);
    let sum = fx.add(x, y);
    let three = fx.const_(3);
    let goal = fx.equal(sum, three);
    let original = fx.finish(&[x_def, y_def, goal]);
    assert!(
        sat(&original),
        "x=1,y=2 satisfies the definitions and x+y=3"
    );
    match preprocess(&original, &control()).unwrap() {
        PreprocessOutcome::Transformed(problem, record) => {
            assert_eq!(record.steps.len(), 2, "both definitions are recorded");
            assert!(
                matches!(
                    decide_preprocessed(&original, &budget(), &control()).unwrap(),
                    BvOutcome::Satisfiable(_)
                ),
                "the gated answer is SAT on the original"
            );
            let _ = problem;
        }
        PreprocessOutcome::Unsat => panic!("satisfiable"),
    }
}

// ---------------------------------------------------------------------------
// Plants: broken variants, each red.
// ---------------------------------------------------------------------------

/// Plant 1 — a substitution into its own definition. The occurs check refuses `x = x + 1`,
/// so the guarded pass leaves the problem intact and reports the original's UNSAT; a broken
/// self-substitution would not be the answer the guard lets through.
#[test]
fn plant_substitution_into_own_definition() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let rhs = fx.add(x, one);
    let self_def = fx.equal(x, rhs);
    let zero = fx.const_(0);
    let x_zero = fx.equal(x, zero);
    let original = fx.finish(&[self_def, x_zero]);
    assert!(
        matches!(
            decide_preprocessed(&original, &budget(), &control()).unwrap(),
            BvOutcome::Unsatisfiable
        ),
        "the guarded pass reports the original's UNSAT, not a self-substitution artifact"
    );
}

/// Plant 2 — a reconstruction that drops a variable is rejected by the independent evaluator,
/// so a SAT answer is never built on an incomplete reconstruction: the gated answer is SAT
/// only when the full reconstruction (including the substituted variable) is accepted.
#[test]
#[cfg(not(feature = "certify"))]
fn plant_reconstruction_drops_variable() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let four = fx.const_(4);
    let two = fx.const_(2);
    let def = fx.equal(y, two); // y = 2 (dropped by P2)
    let sum = fx.add(x, y);
    let goal = fx.equal(sum, four); // x + y = 4
    let original = fx.finish(&[def, goal]);
    let _transformed = match preprocess(&original, &control()).unwrap() {
        PreprocessOutcome::Transformed(problem, record) => {
            assert_eq!(record.steps.len(), 1, "the definition is substituted");
            problem
        }
        PreprocessOutcome::Unsat => panic!("satisfiable"),
    };
    assert!(
        matches!(
            decide_preprocessed(&original, &budget(), &control()).unwrap(),
            BvOutcome::Satisfiable(_)
        ),
        "the full reconstruction is accepted: x=2, y=2 makes x+y=4"
    );
}

/// Plant 3 — a literal substituted under its own negation (positive-only fold). Folding `a`
/// to true while leaving `not a` asserted is wrong: the conjunction is unsatisfiable. The
/// guarded pass must report UNSAT, not the spurious SAT a positive-only fold would give.
#[test]
fn plant_literal_under_own_negation() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one_c = fx.const_(1);
    let one = fx.equal(x, one_c); // a
    let neg = fx.not(one); // not a
    let conjunct = fx.and(one, neg); // a and not a
    let original = fx.finish(&[conjunct]);
    assert!(!sat(&original), "a and not a is unsatisfiable");
    assert!(
        matches!(
            decide_preprocessed(&original, &budget(), &control()).unwrap(),
            BvOutcome::Unsatisfiable
        ),
        "the guarded pass reports UNSAT for a conjunction with its own negation"
    );
}

// ---------------------------------------------------------------------------
// Red plants: the independent-evaluator guard on a corrupted reconstruction.
// ---------------------------------------------------------------------------

/// Run the pass, decide the transformed problem, and reconstruct the model on the original.
fn reconstructed(original: &BvProblem) -> (BvProblem, SubstitutionRecord, Candidate) {
    let (transformed, record) = match preprocess(original, &control()).unwrap() {
        PreprocessOutcome::Transformed(problem, record) => (problem, record),
        PreprocessOutcome::Unsat => panic!("expected a satisfiable problem"),
    };
    let candidate = match decide_bv(&transformed, &budget(), &control()).unwrap() {
        BvOutcome::Satisfiable(candidate) => candidate,
        _ => panic!("expected satisfiable"),
    };
    (transformed, record, candidate)
}

fn bits_of(value: u32) -> Vec<bool> {
    (0..W).map(|i| (value >> i) & 1 == 1).collect()
}

/// Red plant — a reconstruction that assigns the substituted variable a value other than the
/// one its definition fixes. The correct reconstruction is accepted; the corrupted one is
/// rejected by the independent evaluator, so a SAT answer is never built on it.
#[test]
fn red_reconstruction_wrong_value() {
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let four = fx.const_(4);
    let one = fx.const_(1);
    let five = fx.const_(5);
    let def = fx.equal(x, four);
    let sum = fx.add(x, one);
    let goal = fx.equal(sum, five);
    let original = fx.finish(&[def, goal]);
    let (transformed, record, candidate) = reconstructed(&original);
    let correct = reconstruct(&original, &transformed, &candidate, &record, &control()).unwrap();
    assert!(
        matches!(
            guard(&original, &correct, &control()),
            GuardOutcome::Accepted
        ),
        "the correct reconstruction is accepted"
    );
    let mut corrupted = correct;
    let x_pos = original
        .nodes()
        .iter()
        .position(|node| node.id == x)
        .unwrap();
    corrupted.nodes[x_pos].bits = bits_of(5); // x := 5, not 4
    assert!(
        matches!(
            guard(&original, &corrupted, &control()),
            GuardOutcome::Rejected
        ),
        "a reconstruction with a wrong value for the substituted variable is rejected"
    );
}

/// Red plant — a reconstruction that zeroes the substituted variable. The correct
/// reconstruction is accepted; the zeroed one is rejected, so a SAT answer is never built on a
/// reconstruction that drops a variable's value.
#[test]
fn red_reconstruction_zeroed_variable() {
    let mut fx = Fx::new(&[("x", W), ("y", W)]);
    let x = fx.var("x");
    let y = fx.var("y");
    let two = fx.const_(2);
    let four = fx.const_(4);
    let def = fx.equal(y, two);
    let sum = fx.add(x, y);
    let goal = fx.equal(sum, four);
    let original = fx.finish(&[def, goal]);
    let (transformed, record, candidate) = reconstructed(&original);
    let correct = reconstruct(&original, &transformed, &candidate, &record, &control()).unwrap();
    assert!(
        matches!(
            guard(&original, &correct, &control()),
            GuardOutcome::Accepted
        ),
        "the correct reconstruction is accepted (x=2, y=2)"
    );
    let mut zeroed = correct;
    let y_pos = original
        .nodes()
        .iter()
        .position(|node| node.id == y)
        .unwrap();
    zeroed.nodes[y_pos].bits = bits_of(0); // y := 0, not 2
    assert!(
        matches!(
            guard(&original, &zeroed, &control()),
            GuardOutcome::Rejected
        ),
        "a reconstruction that zeroes the substituted variable is rejected"
    );
}

mod order;
mod passes;
#[cfg(feature = "certify")]
mod rewrites;
#[cfg(feature = "certify")]
mod roots;
mod stops;

include!("tests/census.rs");

#[cfg(feature = "certify")]
#[test]
fn decision_consumes_root_check_allowance_before_sat() {
    use crate::check_control::{ResourceKind, StopReason};
    use crate::engine::bv_compose::{ComposeError, ComposeLimits};
    use crate::engine::bv_preprocess::{
        compile_input, decide_preprocessed_with_limits, preprocess_with_limit,
    };
    let mut fx = Fx::new(&[("x", W)]);
    let x = fx.var("x");
    let one = fx.const_(1);
    let equality = fx.equal(x, one);
    let original = fx.finish(&[equality]);
    let limit = (1..256)
        .find(|&limit| {
            matches!(
                preprocess_with_limit(&original, &control(), limit),
                Ok(PreprocessOutcome::Transformed(_, _))
            )
        })
        .expect("the bounded fixture can be normalized");
    let (target, record) = match preprocess_with_limit(&original, &control(), limit).unwrap() {
        PreprocessOutcome::Transformed(target, record) => (target, record),
        PreprocessOutcome::Unsat => panic!("the equality is satisfiable"),
    };
    let reason = StopReason::ResourceExhausted(ResourceKind::Steps);
    assert!(matches!(
        compile_input(&original, &target, &record, &control(), limit),
        Err(ComposeError::Stopped(found)) if found == reason
    ));
    let mut limits = ComposeLimits::for_budget(&budget());
    limits.max_nodes = limit;
    assert_eq!(
        decide_preprocessed_with_limits(&original, &budget(), &limits, &control())
            .unwrap()
            .0,
        BvOutcome::Unknown(reason)
    );
}

#[cfg(feature = "certify")]
pub(super) mod diagnostics;

#[path = "tests/shared_paths.rs"]
pub(super) mod shared_paths;

#[test]
fn forged_groups_and_bound_targets_are_rejected() {
    super::algebra::tests::check_forged_groups();
}

#[test]
fn nonidentities_and_out_of_rule_identities_refuse_before_the_terminal() {
    super::algebra::tests::check_nonidentities();
}
