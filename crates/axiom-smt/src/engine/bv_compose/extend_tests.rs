use super::*;
use crate::engine::ir::IrArena;
use crate::query::CheckLimits;
use crate::term::Context;

struct Rounds {
    arena: IrArena,
    first: Vec<IrId>,
    second: Vec<IrId>,
}

/// Round one asserts `x * y = 6`; round two adds `x udiv y = 1` and `x urem y = 2`, whose circuits
/// share gates with each other.
fn rounds() -> Rounds {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let word = arena.intern_bv_sort(&mut context, 4).unwrap();
    let [x, y] = ["x", "y"].map(|name| {
        let declaration = context.declare(name, &[], word).unwrap();
        arena.intern_bv_variable(&context, declaration).unwrap()
    });
    let mut constant = |value: u64| {
        let bits: Vec<_> = (0..4).map(|bit| value >> bit & 1 == 1).collect();
        arena.intern_bv_constant(word, &bits).unwrap()
    };
    let [six, one, two] = [6, 1, 2].map(&mut constant);
    let product = arena.intern_bv_multiply(x, y).unwrap();
    let quotient = arena.intern_bv_udiv(x, y).unwrap();
    let remainder = arena.intern_bv_urem(x, y).unwrap();
    let first = vec![arena.intern_bv_equal(product, six).unwrap()];
    let mut second = first.clone();
    second.push(arena.intern_bv_equal(quotient, one).unwrap());
    second.push(arena.intern_bv_equal(remainder, two).unwrap());
    Rounds {
        arena,
        first,
        second,
    }
}

fn control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

#[test]
fn appended_clauses_share_one_work_counter() {
    let mut rounds = rounds();
    let parent = control();
    let limits = ComposeLimits::for_budget(&AigBudget::CONTROLLED);
    let first = rounds.arena.freeze_bv_problem(&rounds.first).unwrap();
    let mut expected = ExtendingBv::new(limits, &parent);
    expected.append(&first, &parent).unwrap();
    let mut bounded = ExtendingBv::new(limits, &parent);
    bounded.append(&first, &parent.within_work(128)).unwrap();
    assert!(bounded.payload == expected.payload);
    assert!(check_bit_blast(&bounded.payload).is_ok());
}

#[test]
fn appended_rounds_keep_their_prefix_and_pass_the_payload_check() {
    let mut rounds = rounds();
    let control = control();
    let limits = ComposeLimits::for_budget(&AigBudget::CONTROLLED);
    let mut extending = ExtendingBv::new(limits, &control);
    let first = rounds.arena.freeze_bv_problem(&rounds.first).unwrap();
    extending.append(&first, &control).unwrap();
    assert!(matches!(
        extending.search(&control).unwrap(),
        Searched::Satisfiable(_)
    ));
    assert!(check_bit_blast(&extending.payload).is_ok());
    let prefix = extending.payload.clone();
    let second = rounds.arena.freeze_bv_problem(&rounds.second).unwrap();
    extending.append(&second, &control).unwrap();
    assert!(check_bit_blast(&extending.payload).is_ok());
    let [earlier, later] = [&extending.appends[0], &extending.appends[1]];
    assert_eq!(later.wires.start, earlier.wires.end);
    assert_eq!(later.clauses.start, earlier.clauses.end);
    assert_eq!(later.roots, 1..3);
    assert!(!later.wires.is_empty());
    let payload = &extending.payload;
    assert_eq!(payload.wires[..prefix.wires.len()], prefix.wires[..]);
    assert_eq!(payload.var_of[..prefix.var_of.len()], prefix.var_of[..]);
    assert_eq!(
        payload.clauses.to_vec()[..prefix.clauses.len()],
        prefix.clauses.to_vec()[..]
    );
    assert_eq!(payload.roots[..prefix.roots.len()], prefix.roots[..]);
    // No 4-bit x and y have x * y = 6, x udiv y = 1 and x urem y = 2.
    assert!(matches!(
        extending.search(&control).unwrap(),
        Searched::Unsatisfiable
    ));
}

#[test]
fn an_append_that_reuses_an_earlier_variable_is_refused() {
    let mut rounds = rounds();
    let control = control();
    let limits = ComposeLimits::for_budget(&AigBudget::CONTROLLED);
    let mut extending = ExtendingBv::new(limits, &control);
    let first = rounds.arena.freeze_bv_problem(&rounds.first).unwrap();
    extending.append(&first, &control).unwrap();
    extending.payload.num_vars -= 1;
    let second = rounds.arena.freeze_bv_problem(&rounds.second).unwrap();
    assert!(matches!(
        extending.append(&second, &control),
        Err(ComposeError::PayloadChanged)
    ));
}

#[test]
fn a_problem_that_drops_an_appended_root_is_refused() {
    let mut rounds = rounds();
    let control = control();
    let limits = ComposeLimits::for_budget(&AigBudget::CONTROLLED);
    let mut extending = ExtendingBv::new(limits, &control);
    let second = rounds.arena.freeze_bv_problem(&rounds.second).unwrap();
    extending.append(&second, &control).unwrap();
    let first = rounds.arena.freeze_bv_problem(&rounds.first).unwrap();
    assert!(matches!(
        extending.append(&first, &control),
        Err(ComposeError::SourceChanged)
    ));
}

#[test]
fn the_core_names_the_roots_a_refutation_needs() {
    let mut context = Context::new();
    let mut arena = IrArena::try_new(context.bool_sort()).unwrap();
    let word = arena.intern_bv_sort(&mut context, 4).unwrap();
    let [x, y] = ["x", "y"].map(|name| {
        let declaration = context.declare(name, &[], word).unwrap();
        arena.intern_bv_variable(&context, declaration).unwrap()
    });
    let mut constant = |value: u64| {
        let bits: Vec<_> = (0..4).map(|bit| value >> bit & 1 == 1).collect();
        arena.intern_bv_constant(word, &bits).unwrap()
    };
    let [one, two, three] = [1, 2, 3].map(&mut constant);
    let free = arena.intern_bv_equal(y, three).unwrap();
    let first = arena.intern_bv_equal(x, one).unwrap();
    let second = arena.intern_bv_equal(x, two).unwrap();
    let control = control();
    let limits = ComposeLimits::for_budget(&AigBudget::CONTROLLED);
    let mut extending = ExtendingBv::new(limits, &control);
    let satisfiable = arena.freeze_bv_problem(&[free, first]).unwrap();
    extending.append(&satisfiable, &control).unwrap();
    assert_eq!(extending.core(&control, usize::MAX).unwrap(), None);
    assert!(matches!(
        extending.search(&control).unwrap(),
        Searched::Satisfiable(_)
    ));
    let refuted = arena.freeze_bv_problem(&[free, first, second]).unwrap();
    extending.append(&refuted, &control).unwrap();
    let mut core = extending.core(&control, usize::MAX).unwrap().unwrap();
    core.sort();
    let mut expected = vec![first, second];
    expected.sort();
    assert_eq!(core, expected);
    // The core leaves the kept search itself unchanged.
    assert!(matches!(
        extending.search(&control).unwrap(),
        Searched::Unsatisfiable
    ));
}
