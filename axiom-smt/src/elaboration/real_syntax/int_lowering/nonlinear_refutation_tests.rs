use super::*;
use crate::query::{CancellationToken, CheckLimits};

const FALSE: &str = "(set-logic QF_NIA)(assert false)(check-sat)";
const TRUE: &str = "(set-logic QF_NIA)(assert true)(check-sat)";

fn control() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn preparation(script: &str, control: &CheckControl) -> (Rc<Prepared>, Problem) {
    let limits = Limits::corpus();
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let prepared = prepare(
        &mut script.replace("QF_NIA", "QF_LIA").as_bytes(),
        "test",
        RealSyntaxLogic::QfLia,
        &mut meter,
    )
    .map_err(|(reason, _, _)| reason)
    .unwrap();
    let problem = super::super::super::backend::problem(&prepared.lowered, &mut meter).unwrap();
    (Rc::new(prepared), problem)
}

#[test]
fn nonlinear_receipts_reject_foreign_preparation_even_with_reused_token() {
    for reuse in [false, true] {
        let control = control();
        let (first, first_problem) = preparation(FALSE, &control);
        let (second, second_problem) = preparation(TRUE, &control);
        let original_preparation = Rc::clone(&second);
        let first = Owner::new(first, first_problem);
        let mut second = Owner::new(second, second_problem);
        if reuse {
            second.binding = Rc::clone(&first.binding);
        }
        let integer = first.search(control.clone(), Limits::corpus()).unwrap();
        let original = &original_preparation.originals;
        let mut source =
            NonlinearSource::read(TRUE, RealSyntaxLogic::QfNia, &original.symbols, &control)
                .unwrap();
        let result = second.accept(
            integer,
            Request {
                source: &mut source,
                original,
                claims: &[],
            },
            &control,
            Limits::corpus(),
        );
        assert!(matches!(result, Err(Outcome::Defect(_))));
    }
}

#[test]
fn nonlinear_same_preparation_requires_its_own_integer_receipt() {
    let control = control();
    let (prepared, problem) = preparation(TRUE, &control);
    let owner = Owner::new(prepared, problem);
    let (foreign, foreign_problem) = preparation(FALSE, &control);
    let foreign = Owner::new(foreign, foreign_problem);
    let mut integer = foreign.search(control.clone(), Limits::corpus()).unwrap();
    integer.prepared = Rc::clone(&owner.prepared);
    let original = &integer.prepared.originals;
    let mut source =
        NonlinearSource::read(TRUE, RealSyntaxLogic::QfNia, &original.symbols, &control).unwrap();
    let original_preparation = Rc::clone(&integer.prepared);
    let result = owner.accept(
        integer,
        Request {
            source: &mut source,
            original: &original_preparation.originals,
            claims: &[],
        },
        &control,
        Limits::corpus(),
    );
    assert!(matches!(result, Err(Outcome::Defect(_))));
}

fn run_script(script: &str, control: Rc<CheckControl>) -> ResultRow {
    let (original, _) = preparation(script, &control);
    let mut source = NonlinearSource::read(
        script,
        RealSyntaxLogic::QfNia,
        &original.originals.symbols,
        &control,
    )
    .unwrap();
    run_nonlinear_refinement(
        &mut script.replace("QF_NIA", "QF_LIA").as_bytes(),
        &mut source,
        &original.originals,
        &[],
        control,
        Limits::corpus(),
    )
}

#[test]
fn nonlinear_refutation_runs_the_full_path_in_both_builds() {
    assert_eq!(run_script(FALSE, control()).outcome, Outcome::Unsat);
    faults::NATIVE_ONLY.with(|fault| fault.set(true));
    let row = run_script("(set-logic QF_NIA)(assert true)(check-sat)", control());
    faults::NATIVE_ONLY.with(|fault| fault.set(false));
    assert!(matches!(row.outcome, Outcome::Defect(_)));
}

#[test]
fn nonlinear_publication_observes_stop_between_receipts() {
    let token = CancellationToken::new();
    let control = Rc::new(CheckControl::new(&CheckLimits {
        cancellation: Some(token),
        ..CheckLimits::default()
    }));
    faults::STOP_AFTER_INTEGER.with(|fault| fault.set(true));
    let row = run_script(FALSE, control);
    faults::STOP_AFTER_INTEGER.with(|fault| fault.set(false));
    assert_eq!(row.outcome, Outcome::Stopped(StopReason::Cancelled));
}

#[test]
fn nonlinear_accepted_support_excludes_lemma_positions() {
    let control = control();
    let source_script = "(set-logic QF_NIA)(declare-const x Int)(assert (< (* x x) 0))(check-sat)";
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let mut original = Originals::new();
    let events = read_events(
        &mut source_script.as_bytes(),
        "test",
        RealSyntaxLogic::QfNia,
        &control,
        limits.work,
        |event, env, definitions| {
            if let PreparedEvent::Assertion { ordinal, graph } = event {
                original.append(&graph, &definitions.graph, env, ordinal, &mut meter)?;
            }
            Ok::<(), Failure>(())
        },
    );
    assert!(events.result.is_ok());
    let node = original
        .nodes
        .iter()
        .position(|node| node.kind == crate::certify::real_eval::RealNodeKind::Mul)
        .unwrap() as u32;
    let claims = [refinement::Claim {
        node,
        schema: refinement::Schema::ProductPlane {
            lower: true,
            a: 0.into(),
            b: 0.into(),
        },
    }];
    let mut source = NonlinearSource::read(
        source_script,
        RealSyntaxLogic::QfNia,
        &original.symbols,
        &control,
    )
    .unwrap();
    let (prepared, problem) = preparation(
        "(set-logic QF_LIA)(declare-const x Int)(declare-const t Int)(assert (< t 0))(assert (=> (or (and (>= x 0) (>= x 0)) (and (<= x 0) (<= x 0))) (>= t (- (+ (* 0 x) (* 0 x)) 0))))(check-sat)",
        &control,
    );
    let owner = Owner::new(prepared, problem);
    let integer = owner.search(control.clone(), Limits::corpus()).unwrap();
    let result = owner.accept(
        integer,
        Request {
            source: &mut source,
            original: &original,
            claims: &claims,
        },
        &control,
        Limits::corpus(),
    );
    let accepted = result.expect("both receipts");
    assert_eq!(accepted.support, vec![0]);
    assert!(accepted
        .integer
        .receipt
        .support()
        .iter()
        .any(|&row| row >= 1));
    assert_eq!(accepted.publish(&control), Outcome::Unsat);
}

#[test]
fn nonlinear_source_root_count_blocks_forged_original_roots() {
    let control = control();
    let raw = "(set-logic QF_NIA)(assert true)(check-sat)";
    let forged = "(set-logic QF_NIA)(assert true)(assert false)(check-sat)";
    let (original, _) = preparation(forged, &control);
    let mut source = NonlinearSource::read(
        raw,
        RealSyntaxLogic::QfNia,
        &original.originals.symbols,
        &control,
    )
    .unwrap();
    source.originals = NonlinearSource::read(
        forged,
        RealSyntaxLogic::QfNia,
        &original.originals.symbols,
        &control,
    )
    .unwrap()
    .originals;
    let refined = forged.replace("QF_NIA", "QF_LIA");
    let row = run_nonlinear_refinement(
        &mut refined.as_bytes(),
        &mut source,
        &original.originals,
        &[],
        control,
        Limits::corpus(),
    );
    assert!(
        matches!(
            row.outcome,
            Outcome::Refused(Refusal::RelaxationBinding { .. })
        ),
        "{:?}",
        row.outcome
    );
}
