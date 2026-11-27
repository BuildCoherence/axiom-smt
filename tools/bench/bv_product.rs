include!("../../crates/axiom-smt/src/lib.rs");

use check_control::CheckControl;
use engine::aig::AigBudget;
use engine::bv_compose::{BvOutcome, Candidate, ComposeError, ComposeLimits};
use engine::ir::{BvProblem, IrArena, IrId};
use query::CheckLimits;
use term::{Context, Operator, Sort};

struct Fixture {
    context: Context,
    arena: IrArena,
    sort: Sort,
    width: u32,
    variable: IrId,
}

impl Fixture {
    fn new(width: u32) -> Self {
        let mut context = Context::new();
        let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
        let sort = arena.intern_bv_sort(&mut context, width).unwrap();
        let declaration = context.declare("x", &[], sort).unwrap();
        let variable = arena.intern_bv_variable(&context, declaration).unwrap();
        Self {
            context,
            arena,
            sort,
            width,
            variable,
        }
    }

    fn constant(&mut self, value: u64) -> IrId {
        let bits = (0..self.width)
            .map(|bit| value & (1 << bit) != 0)
            .collect::<Vec<_>>();
        self.arena.intern_bv_constant(self.sort, &bits).unwrap()
    }

    fn truth(&mut self) -> IrId {
        self.arena
            .intern_ground(Operator::BoolConst(true), self.context.bool_sort(), &[])
            .unwrap()
    }

    fn and(&mut self, left: IrId, right: IrId) -> IrId {
        self.arena
            .intern_ground(Operator::And, self.context.bool_sort(), &[left, right])
            .unwrap()
    }

    fn equal(&mut self, left: IrId, right: IrId) -> IrId {
        self.arena.intern_bv_equal(left, right).unwrap()
    }

    fn freeze(&mut self, roots: &[IrId]) -> BvProblem {
        self.arena.freeze_bv_problem(roots).unwrap()
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn budget() -> AigBudget {
    AigBudget {
        max_vars: 10_000,
        max_clauses: 40_000,
        max_work: 100_000,
    }
}

fn word(candidate: &Candidate, source: IrId) -> u64 {
    let node = candidate
        .nodes
        .iter()
        .find(|node| node.source == source)
        .unwrap();
    assert!(node.bits.len() <= 64);
    node.bits
        .iter()
        .enumerate()
        .fold(0, |value, (bit, set)| value | (u64::from(*set) << bit))
}

fn nested_shared_sat() {
    let mut fixture = Fixture::new(4);
    let x = fixture.variable;
    let three = fixture.constant(3);
    let one = fixture.constant(1);
    let four = fixture.constant(4);
    let definition = fixture.equal(x, three);
    let sum = fixture.arena.intern_bv_add(x, one).unwrap();
    let goal = fixture.equal(sum, four);
    let truth = fixture.truth();
    let inner = fixture.and(truth, goal);
    let outer = fixture.and(inner, definition);
    let root = fixture.and(outer, goal);
    let problem = fixture.freeze(&[truth, root, goal]);
    let budget = budget();
    let limits = ComposeLimits::for_budget(&budget);
    let (answer, _) = engine::bv_preprocess::decide_preprocessed_with_limits(
        &problem,
        &budget,
        &limits,
        &control(),
    )
    .unwrap();
    let BvOutcome::Satisfiable(candidate) = answer else {
        panic!("nested/shared SAT: {answer:?}")
    };
    assert_eq!(word(&candidate, x), 3);
    assert_eq!(word(&candidate, sum), 4);
}

fn wide_sat_and_model_guard() {
    let mut fixture = Fixture::new(8);
    let x = fixture.variable;
    let one = fixture.constant(1);
    let zero = fixture.constant(0);
    let sum = fixture.arena.intern_bv_add(x, one).unwrap();
    let goal = fixture.equal(sum, zero);
    let problem = fixture.freeze(&[goal]);
    let budget = budget();
    let limits = ComposeLimits::for_budget(&budget);
    let mut limited = limits;
    limited.model_nodes = 0;
    let rejected =
        engine::bv_compose::decide_bv_with_limits(&problem, &budget, &limited, &control());
    assert!(
        matches!(rejected, Err(ComposeError::ModelNodeBudget { limit: 0 })),
        "{rejected:?}"
    );
    let (answer, _) =
        engine::bv_compose::decide_bv_with_limits(&problem, &budget, &limits, &control()).unwrap();
    let BvOutcome::Satisfiable(candidate) = answer else {
        panic!("8-bit carry SAT: {answer:?}")
    };
    assert_eq!(word(&candidate, x), 255);
    assert_eq!(word(&candidate, sum), 0);
}

fn conflicting_wide_unsat() {
    let mut fixture = Fixture::new(8);
    let x = fixture.variable;
    let one = fixture.constant(1);
    let zero = fixture.constant(0);
    let sum = fixture.arena.intern_bv_add(x, one).unwrap();
    let left = fixture.equal(sum, zero);
    let right = fixture.equal(sum, one);
    let problem = fixture.freeze(&[left, right]);
    let budget = budget();
    let limits = ComposeLimits::for_budget(&budget);
    let (answer, metrics) =
        engine::bv_compose::decide_bv_with_limits(&problem, &budget, &limits, &control()).unwrap();
    assert_eq!(answer, BvOutcome::Unsatisfiable);
    #[cfg(feature = "certify")]
    assert!(
        metrics.certificate_ns > 0,
        "UNSAT bypassed the checked terminal"
    );
    #[cfg(not(feature = "certify"))]
    {
        assert_eq!(metrics.compare_accepted, 0);
        assert_eq!(metrics.compare_ns, 0);
    }
}

fn qf_bv_is_checked_and_rejects_proofs() {
    let mut reader = reader::SExprReader::new("product-guard.smt2");
    reader.feed(b"(set-logic QF_BV)").unwrap();
    reader.finish();
    let reader::ReadOutcome::Item(form) = reader.next_form().unwrap() else {
        panic!("missing set-logic form")
    };
    let mut session = session::Session::new();
    command::execute(&mut session, form, CheckLimits::default()).unwrap();
    assert_eq!(
        session.check(&[], CheckLimits::default()).unwrap(),
        session::CheckStatus::Sat,
    );
    assert!(matches!(
        session::Session::try_with_config(query::SessionConfig {
            logic: query::Logic::QfBv,
            proof_mode: query::ProofMode::Enabled,
        }),
        Err(session::SessionError::UnsupportedProofLogic(
            query::Logic::QfBv
        ))
    ));
}

fn distinct_arity_stays_refused() {
    let mut fixture = Fixture::new(2);
    let zero = fixture.constant(0);
    let one = fixture.constant(1);
    let two = fixture.constant(2);
    let x = fixture.variable;
    let three = fixture.arena.intern_bv_distinct(&[x, zero, one]).unwrap();
    let accepted = fixture.freeze(&[three]);
    let four = fixture
        .arena
        .intern_bv_distinct(&[x, zero, one, two])
        .unwrap();
    let refused = fixture.freeze(&[four]);
    let budget = budget();
    let limits = ComposeLimits::for_budget(&budget);
    assert!(matches!(
        engine::bv_compose::decide_bv_with_limits(&accepted, &budget, &limits, &control()),
        Ok((BvOutcome::Satisfiable(_), _))
    ));
    assert!(matches!(
        engine::bv_compose::decide_bv_with_limits(&refused, &budget, &limits, &control()),
        Err(ComposeError::ArityMismatch {
            node,
            expected: 2,
            got: 4,
        }) if node == four
    ));
    assert!(matches!(
        engine::bv_compose::decide_bv_with_limits(&accepted, &budget, &limits, &control()),
        Ok((BvOutcome::Satisfiable(_), _))
    ));
}

fn main() {
    nested_shared_sat();
    wide_sat_and_model_guard();
    conflicting_wide_unsat();
    distinct_arity_stays_refused();
    qf_bv_is_checked_and_rejects_proofs();
    println!(
        "{{\"cfg_test\":{},\"proofs\":{},\"certify\":{},\"nested_shared\":\"sat\",\"wide\":\"sat\",\"conflicting\":\"unsat\",\"model_guard\":\"rejected\",\"distinct_arity\":\"refused\",\"qf_bv\":\"sat\",\"qf_bv_proofs\":\"rejected\"}}",
        cfg!(test),
        cfg!(feature = "proofs"),
        cfg!(feature = "certify"),
    );
}
