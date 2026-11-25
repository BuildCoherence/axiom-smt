use super::*;
use crate::query::{CancellationToken, CheckLimits};
use crate::reader::{FormReader, ReadOutcome};

#[test]
fn reserved_heads_never_resolve_as_declared_functions() {
    for name in [
        "as",
        "_",
        "!",
        "let",
        "forall",
        "exists",
        "match",
        "par",
        "NUMERAL",
        "DECIMAL",
        "BINARY",
        "HEXADECIMAL",
        "STRING",
    ] {
        let declaration = format!("(declare-fun |{name}| (Int Int) Int)");
        let source = format!("{declaration}(assert (= ({name} 1 2) 3))");
        if let Ok(script) = ReadCache::new(false).read(&levels(&source)) {
            assert!(
                !(0..script.arena.len()).any(
                    |id| matches!(script.arena.node(id as Id), Node::App(head, _) if head == name)
                ),
                "{source}"
            );
        }
        let source = format!("{declaration}(assert (= (|{name}| 1 2) 3))");
        assert!(
            ReadCache::new(false).read(&levels(&source)).is_ok(),
            "{source}"
        );
    }
}

#[test]
fn indexed_looking_function_names_keep_symbol_identity() {
    for real in [false, true] {
        for (name, sort) in [
            ("(_ bv0 1)", "(_ BitVec 1)"),
            ("(_ int2bv 1)", "Int"),
            ("(_ extract 0 0)", "(_ BitVec 1)"),
        ] {
            let sort = if real && sort == "Int" { "Real" } else { sort };
            let source = format!("(declare-fun |{name}| ({sort}) (_ BitVec 1))(declare-const x {sort})(assert (= (|{name}| x) #b1))");
            derive(frozen(&source, real)).unwrap_or_else(|reason| panic!("{source}: {reason}"));
        }
    }
}

#[test]
fn indexed_symbols_cannot_absorb_an_index() {
    let source = "(declare-const x (_ BitVec 2))(assert (= ((_ |extract 1| 0) x) x))";
    assert!(ReadCache::mixed(false).read(&levels(source)).is_err());
}

#[test]
fn false_expansion_keeps_token_kinds_and_reserved_function_names() {
    let control = CheckControl::new(&CheckLimits::default());
    for name in ["let", "!", "as", "_", "0", ":named"] {
        let source = format!(
            "(define-fun |{name}| ((x Bool) (y Bool)) Bool false)(assert (|{name}| true false))"
        );
        assert_eq!(
            super::expansion::false_root(&levels(&source), &control).unwrap(),
            Some(0),
            "{source}"
        );
    }
    assert_eq!(
        super::expansion::false_root(
            &levels("(define-fun |0| () Bool false)(assert (= 0 0))"),
            &control
        )
        .unwrap(),
        None
    );
    assert_eq!(
        super::expansion::false_root(
            &levels("(assert (let ((x false)) (! x :named n)))"),
            &control
        )
        .unwrap(),
        Some(0)
    );
}

pub(super) fn levels(source: &str) -> Vec<Vec<SExpr>> {
    let mut reader = FormReader::new("mixed-binding");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut commands = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
        commands.push(form.to_sexpr());
    }
    vec![commands]
}

pub(super) fn frozen(source: &str, real: bool) -> FrozenLive {
    let levels = levels(source);
    let original = ReadCache::mixed(real).read(&levels).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let initial = super::super::lower(&original, &levels, real, &control).unwrap();
    FrozenLive::capture(&levels, &original, real, &initial)
}

pub(super) fn derive(frozen: FrozenLive) -> Result<PendingComposite, String> {
    frozen.derive(&CheckControl::new(&CheckLimits::default()))
}

const WORDS: &str = "(declare-const x (_ BitVec 16))
    (declare-const y (_ BitVec 16))(declare-const z (_ BitVec 16))
    (declare-const p Bool)(declare-const r Real)
    (assert (= x y z))(assert (distinct x y z))
    (assert (= (ite p x y) z))
    (assert (= r (ite (= x y) (/ 1 3) (- (/ 2 7)))))";

const NUMERIC: &str = "(declare-const x (_ BitVec 3))
    (declare-const y (_ BitVec 3))(declare-const r Real)
    (assert (bvult x y))(assert (= r (ite (= x #b101) 1 2)))";

#[test]
fn derives_width_sixteen_equality_distinct_ite_and_rational_guards() {
    let frozen = frozen(WORDS, true);
    assert!(frozen.initial.boolean_words);
    let live = frozen.levels.clone();
    let original = frozen.original.clone();
    let pending = derive(frozen).unwrap();
    assert!(pending.current(
        &live,
        &original,
        &CheckControl::new(&CheckLimits::default())
    ));
}

#[test]
fn derives_literal_bits_weights_ranges_and_shared_numeric_guards() {
    for source in [
        NUMERIC,
        "(declare-const x (_ BitVec 1))(assert (bvule x #b1))",
        "(declare-const x (_ BitVec 4))(assert (= x (_ bv31 4)))(assert (bvule x #xf))",
        "(declare-const x (_ BitVec 4))(assert (= x (ite (bvult x #x8) #x1 #x2)))",
        "(declare-fun f (Real) (_ BitVec 3))(declare-const r Real)(assert (bvult (f r) #b111))",
        "(declare-const a (Array (_ BitVec 2) Real))(assert (= (select a #b01) 2))",
    ] {
        derive(frozen(source, true)).unwrap_or_else(|reason| panic!("{source}: {reason}"));
    }
}

#[test]
fn derives_expanded_definitions_aliases_and_simultaneous_let_scope() {
    let source = "(define-sort R () Real)(declare-const r R)(declare-const p Bool)
        (declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))
        (define-fun choose ((a (_ BitVec 4)) (b (_ BitVec 4))) (_ BitVec 4) (ite p a b))
        (define-fun saved () (_ BitVec 4) (choose x y))
        (assert (let ((x y) (y x)) (= (choose x y) (ite p y x))))
        (assert (= saved (choose x y)))";
    derive(frozen(source, true)).unwrap();
}

#[test]
fn derives_every_supported_word_operator_from_original_kind_and_operands() {
    for real in [false, true] {
        for width in [1, 4] {
            for expression in [
                "(bvneg x)",
                "(bvadd x y)",
                "(bvsub x y)",
                "(bvmul x y)",
                "(bvnot x)",
                "(bvand x y)",
                "(bvor x y)",
                "(bvxor x y)",
                "(bvnand x y)",
                "(bvnor x y)",
                "(bvxnor x y)",
                "(bvshl x y)",
                "(bvlshr x y)",
                "(bvashr x y)",
                "(bvudiv x y)",
                "(bvurem x y)",
                "(bvsdiv x y)",
                "(bvsrem x y)",
                "(bvsmod x y)",
                "((_ rotate_left 2) x)",
                "((_ rotate_right 2) x)",
            ] {
                let source = format!("(declare-const x (_ BitVec {width}))(declare-const y (_ BitVec {width}))(assert (= {expression} x))");
                derive(frozen(&source, real))
                    .unwrap_or_else(|reason| panic!("{real} {source}: {reason}"));
            }
            for predicate in [
                "bvult", "bvule", "bvugt", "bvuge", "bvslt", "bvsle", "bvsgt", "bvsge",
            ] {
                let source = format!("(declare-const x (_ BitVec {width}))(declare-const y (_ BitVec {width}))(assert ({predicate} x y))");
                derive(frozen(&source, real))
                    .unwrap_or_else(|reason| panic!("{real} {source}: {reason}"));
            }
        }
        for (expression, value) in [
            ("(concat x y)", "#b11110000"),
            ("((_ zero_extend 2) x)", "#b001111"),
            ("((_ sign_extend 2) x)", "#b111111"),
            ("((_ extract 2 1) x)", "#b11"),
            ("((_ repeat 2) x)", "#b11111111"),
            ("(bvcomp x y)", "#b0"),
        ] {
            let source = format!("(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (= {expression} {value}))");
            derive(frozen(&source, real))
                .unwrap_or_else(|reason| panic!("{real} {source}: {reason}"));
        }
    }
    derive(frozen(
        "(declare-const x (_ BitVec 4))(declare-const i Int)
        (assert (= (bv2nat x) i))(assert (= (ubv_to_int x) i))
        (assert (= ((_ int2bv 4) i) x))(assert (= ((_ nat2bv 4) i) x))",
        false,
    ))
    .unwrap();
}

fn rewrite(initial: &mut Candidate, mut change: impl FnMut(&Node, &Sort) -> Option<Node>) {
    let old = initial.script.arena.clone();
    let mut arena = Arena::new();
    let mut ids = Vec::new();
    for index in 0..old.len() {
        let id = index as Id;
        let mut node = change(old.node(id), old.sort(id)).unwrap_or_else(|| old.node(id).clone());
        if let Node::App(_, args) = &mut node {
            for arg in args {
                *arg = ids[*arg as usize];
            }
        }
        ids.push(arena.intern(node, old.sort(id).clone()));
    }
    initial.script.arena = arena;
    for root in &mut initial.script.roots {
        *root = ids[*root as usize];
    }
    for id in &mut initial.mapped {
        *id = ids[*id as usize];
    }
    initial.bits = initial
        .bits
        .iter()
        .map(|(&(id, width), bits)| {
            (
                (ids[id as usize], width),
                bits.iter().map(|&id| ids[id as usize]).collect(),
            )
        })
        .collect();
}

#[test]
fn rejects_wrong_literal_bits_weights_and_range_endpoints() {
    for alteration in 0..5 {
        let mut frozen = frozen(
            "(declare-const x (_ BitVec 3))(assert (bvult x #b101))",
            true,
        );
        match alteration {
            0 => {
                let literal = frozen
                    .initial
                    .script
                    .arena
                    .intern(Node::Number(Integer::from(5).into()), Sort::Real);
                frozen
                    .initial
                    .bits
                    .get_mut(&(literal, 3))
                    .unwrap()
                    .swap(0, 1);
            }
            1 => rewrite(&mut frozen.initial, |node, _| match node {
                Node::Number(n) if n == &2 => Some(Node::Number(Integer::from(3).into())),
                _ => None,
            }),
            2 => rewrite(&mut frozen.initial, |node, _| match node {
                Node::App(head, args) if head == "<" => Some(Node::App("<=".into(), args.clone())),
                _ => None,
            }),
            3 => rewrite(&mut frozen.initial, |node, _| match node {
                Node::Number(n) if n == &8 => Some(Node::Number(Integer::from(7).into())),
                _ => None,
            }),
            _ => {
                frozen.initial.bits.values_mut().next().unwrap().pop();
            }
        }
        assert!(derive(frozen).is_err(), "alteration {alteration}");
    }
}

#[test]
fn rejects_wrong_auxiliary_sort_even_when_its_node_identity_matches() {
    let mut frozen = frozen(NUMERIC, true);
    let old = &frozen.initial.script.arena;
    let target = (0..old.len())
        .map(|id| id as Id)
        .find(|&id| {
            matches!(old.node(id), Node::App(head, _) if head == "ite")
                && old.sort(id) == &Sort::Real
                && !frozen.initial.mapped.contains(&id)
        })
        .unwrap();
    let mut arena = Arena::new();
    for index in 0..old.len() {
        let id = index as Id;
        let sort = if id == target {
            Sort::Bool
        } else {
            old.sort(id).clone()
        };
        assert_eq!(arena.intern(old.node(id).clone(), sort), id);
    }
    frozen.initial.script.arena = arena;
    assert!(derive(frozen).is_err());
}

#[test]
fn derives_unused_definitions_and_rejects_empty_or_unread_live_commands() {
    derive(frozen(
        "(declare-const x (_ BitVec 4))
        (define-fun unused ((x (_ BitVec 4))) (_ BitVec 4) (bvnot x))
        (assert (= x #b0000))",
        true,
    ))
    .unwrap();
    let mut empty = frozen(WORDS, true);
    empty.levels.clear();
    assert!(derive(empty).is_err());
    let mut unread = frozen(WORDS, true);
    unread.levels[0].extend(levels("(assert missing)").pop().unwrap());
    assert!(derive(unread).is_err());
}

#[test]
fn rejects_missing_equality_pairs_distinct_pairs_and_swapped_word_ite() {
    for alteration in 0..3 {
        let mut frozen = frozen(WORDS, true);
        let mut changed = false;
        rewrite(&mut frozen.initial, |node, sort| match node {
            Node::App(head, args)
                if alteration < 2
                    && head == "and"
                    && !changed
                    && args.len() == if alteration == 0 { 2 } else { 3 } =>
            {
                changed = true;
                Some(Node::App(head.clone(), args[..args.len() - 1].to_vec()))
            }
            Node::App(head, args)
                if alteration == 2 && head == "ite" && sort == &Sort::Bool && !changed =>
            {
                changed = true;
                Some(Node::App(head.clone(), vec![args[0], args[2], args[1]]))
            }
            _ => None,
        });
        assert!(changed);
        assert!(derive(frozen).is_err(), "alteration {alteration}");
    }
}

#[test]
fn rejects_missing_extra_reordered_roots_and_mappings() {
    for alteration in 0..5 {
        let mut frozen = frozen(NUMERIC, true);
        match alteration {
            0 => {
                frozen.initial.script.roots.pop();
            }
            1 => {
                frozen
                    .initial
                    .script
                    .roots
                    .push(frozen.initial.script.roots[0]);
            }
            2 => frozen.initial.script.roots.swap(0, 1),
            3 => {
                frozen.initial.mapped.pop();
            }
            _ => frozen.initial.mapped[0] = Id::MAX,
        }
        assert!(derive(frozen).is_err(), "alteration {alteration}");
    }
}

#[test]
fn rejects_shared_fresh_bits_user_name_collisions_and_model_word_changes() {
    for alteration in 0..4 {
        let mut frozen = frozen(WORDS, true);
        let bits = frozen.initial.bits.values_mut().next().unwrap();
        match alteration {
            0 => bits[0] = bits[1],
            1 => {
                bits[0] = frozen
                    .initial
                    .script
                    .arena
                    .intern(Node::Var("p".into()), Sort::Bool)
            }
            2 => frozen.initial.word_constants[0].1 = 15,
            _ => frozen.initial.word_constants[0].2.swap(0, 1),
        }
        assert!(derive(frozen).is_err(), "alteration {alteration}");
    }
    derive(frozen("(define-fun __bv_bit_2 () Bool true)(declare-const __bv_bit_0 Bool)(declare-const __bv_bit_1 (_ BitVec 4))
        (assert (= __bv_bit_1 #b0001))", true)).unwrap();
}

#[test]
fn rejects_false_specialization_for_functions_arrays_and_numeric_consumers() {
    for source in [
        NUMERIC,
        "(declare-fun f (Real) Real)(declare-const x (_ BitVec 4))(assert (= x #xf))",
        "(declare-const a (Array (_ BitVec 1) Real))",
        "(declare-const x (_ BitVec 4))(assert (= (bvadd x x) x))",
    ] {
        let mut frozen = frozen(source, true);
        assert!(!frozen.initial.boolean_words);
        frozen.initial.boolean_words = true;
        assert!(derive(frozen).is_err());
    }
    let mut frozen = frozen(WORDS, true);
    frozen.initial.boolean_words = false;
    assert!(derive(frozen).is_err());
}

#[test]
fn rejects_changed_candidate_declarations_and_original_definition_bodies() {
    for alteration in 0..4 {
        let mut frozen = frozen(
            "(declare-fun f (Real) (_ BitVec 2))(declare-const r Real)
            (define-fun chosen () (_ BitVec 2) (f r))(assert (= chosen #b00))",
            true,
        );
        match alteration {
            0 => frozen.initial.script.functions.get_mut("f").unwrap().result = Sort::Bool,
            1 => frozen.initial.script.function_order.clear(),
            2 => frozen
                .initial
                .script
                .constants
                .push(("extra".into(), Sort::Bool)),
            _ => {
                frozen.levels = levels(
                    "(declare-fun f (Real) (_ BitVec 2))(declare-const r Real)
                (define-fun chosen () (_ BitVec 2) #b01)(assert (= chosen #b00))",
                )
            }
        }
        assert!(derive(frozen).is_err(), "alteration {alteration}");
    }
}

#[test]
fn binds_scope_boundaries_assertion_occurrences_and_declaration_incarnations() {
    let frozen = frozen(WORDS, true);
    let live = frozen.levels.clone();
    let original = frozen.original.clone();
    let pending = derive(frozen).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut changed = live.clone();
    changed.push(Vec::new());
    assert!(!pending.current(&changed, &original, &control));
    let mut changed = live.clone();
    let last = changed[0].last().unwrap().clone();
    changed[0].push(last);
    assert!(!pending.current(&changed, &original, &control));
    let mut changed = live.clone();
    changed[0][0].span.start += 1;
    assert!(!pending.current(&changed, &original, &control));
    let mut changed = original.clone();
    changed.roots.reverse();
    assert!(!pending.current(&live, &changed, &control));
    let mut changed = original.clone();
    changed.constants[0].1 = Sort::BitVec(8);
    assert!(!pending.current(&live, &changed, &control));
    assert!(!pending.current(&[Vec::new()], &original, &control));
}

#[test]
fn frozen_initial_candidate_survives_search_mutation_and_rejects_cancellation() {
    let live = levels(WORDS);
    let original = ReadCache::mixed(true).read(&live).unwrap();
    let control = CheckControl::new(&CheckLimits::default());
    let mut initial = super::super::lower(&original, &live, true, &control).unwrap();
    let frozen = FrozenLive::capture(&live, &original, true, &initial);
    initial.script.roots.clear();
    initial.mapped.clear();
    let pending = derive(frozen).unwrap();
    assert!(pending.current(&live, &original, &control));
    let token = CancellationToken::new();
    token.cancel();
    let stopped = CheckControl::new(&CheckLimits {
        timeout: None,
        cancellation: Some(token),
    });
    assert!(!pending.current(&live, &original, &stopped));
    assert!(self::frozen(WORDS, true).derive(&stopped).is_err());
}

#[test]
fn mixed_refutation_publishes_only_after_checked_derivation_and_replay() {
    let live = levels(
        "(declare-const x (_ BitVec 1))(declare-const r Real)
        (assert (= x #b0))(assert (> r 0))(assert (< r 0))",
    );
    let original = ReadCache::mixed(true).read(&live).unwrap();
    let control = std::rc::Rc::new(CheckControl::new(&CheckLimits::default()));
    let receipt = super::super::solve(&original, &live, true, &control)
        .unwrap()
        .err()
        .unwrap();
    assert_eq!(
        receipt.level(&live, &control),
        Some(crate::certify::UnsatEvidenceLevel::Lemma)
    );
}

#[test]
fn uncertified_arithmetic_refutation_never_publishes() {
    let live = levels(
        "(declare-const r Real)(declare-const x (_ BitVec 2))
        (assert (= x #b00))(assert (= x #b01))(assert (> r 0))",
    );
    let original = ReadCache::mixed(true).read(&live).unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    crate::script_route::arithmetic::ArithmeticScript::with_uncertified_refinement(|| {
        assert!(super::super::solve(&original, &live, true, &control).is_err());
    });
    assert!(matches!(
        super::super::solve(&original, &live, true, &control),
        Ok(Err(_))
    ));
}

#[test]
fn word_weakening_requires_absent_numeric_nodes_and_live_parameter_refusal() {
    let frozen = frozen(WORDS, true);
    let mut pending = derive(frozen).unwrap();
    assert!(pending
        .word_nodes_absent(&CheckControl::new(&CheckLimits::default()))
        .unwrap());
    pending
        .live
        .initial
        .script
        .roots
        .push(*pending.binding.words.iter().next().unwrap());
    assert!(!pending
        .word_nodes_absent(&CheckControl::new(&CheckLimits::default()))
        .unwrap());
    let live =
        levels("(define-fun f ((p (_ BitVec 4))) Bool (! (= p #x0) :named L))(assert (not L))");
    let original = ReadCache::mixed(true).read(&live).unwrap();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(super::super::solve(&original, &live, true, &control).is_err());
}

#[test]
fn sat_replay_stale_scope_and_unapproved_fragments_never_publish() {
    let frozen = frozen("(declare-const x (_ BitVec 2))(assert (= x #b01))", true);
    let live = frozen.levels.clone();
    let original = frozen.original.clone();
    let control = Rc::new(CheckControl::new(&CheckLimits::default()));
    assert!(derive(frozen)
        .unwrap()
        .replay(&live, &original, &control)
        .is_err());
    let frozen = self::frozen(WORDS, true);
    let original = frozen.original.clone();
    assert!(derive(frozen)
        .unwrap()
        .replay(&[Vec::new()], &original, &control)
        .is_err());
    for (source, real) in [
        (
            "(declare-const x (_ BitVec 2))(assert (= (bvadd x x) x))",
            true,
        ),
        ("(declare-const x (_ BitVec 2))(assert (bvult x x))", true),
        (
            "(declare-const x (_ BitVec 2))(assert (= ((_ extract 0 0) x) #b0))",
            true,
        ),
        (
            "(declare-fun f (Real) (_ BitVec 2))(assert (= (f 0) #b01))",
            true,
        ),
        (
            "(declare-const a (Array (_ BitVec 2) Real))(assert (= (select a #b01) 0))",
            true,
        ),
        ("(declare-const x (_ BitVec 2))(assert (= x #b01))", false),
    ] {
        let frozen = self::frozen(source, real);
        let live = frozen.levels.clone();
        let original = frozen.original.clone();
        assert!(
            derive(frozen)
                .unwrap()
                .replay(&live, &original, &control)
                .is_err(),
            "{source}"
        );
    }
}

#[test]
fn independently_expanded_false_root_earns_a_current_full_terminal() {
    for source in [
        "(declare-const x (_ BitVec 2))(assert false)",
        "(define-fun f ((x Bool)) Bool x)(assert (f false))",
        "(define-fun saved () Bool false)(assert (let ((x saved)) x))",
        "(declare-const false Bool)(assert false)",
    ] {
        let live = levels(source);
        let original = ReadCache::mixed(true).read(&live).unwrap();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let result = false_refutation(&live, &original, true, &control).unwrap();
        if source.contains("declare-const false") {
            assert!(result.is_none());
            continue;
        }
        let accepted = result.unwrap();
        assert!(accepted.current(&live, &original, &control));
        assert!(!accepted.current(&[Vec::new()], &original, &control));
        let receipt = super::super::solve(&original, &live, true, &control)
            .unwrap()
            .err()
            .unwrap();
        assert_eq!(
            receipt.level(&live, &control),
            Some(crate::certify::UnsatEvidenceLevel::Full)
        );
    }
}

#[test]
fn false_expansion_respects_shadowing_simultaneous_let_labels_and_root_position() {
    for source in [
        "(assert (let ((false true)) false))",
        "(define-fun g ((false Bool)) Bool false)(assert (g true))",
        "(assert (let ((x false)(y true)) (let ((x y)(y x)) x)))",
        "(assert (or true false))",
        "(define-fun saved () Bool false)(assert (or true saved))",
        "(assert (! true :named false))(assert false)",
        "(declare-const false Bool)(assert false)",
        "(define-fun saved () Bool true)(assert saved)",
    ] {
        let live = levels(source);
        let original = ReadCache::mixed(false).read(&live).unwrap();
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(
            false_refutation(&live, &original, false, &control)
                .unwrap()
                .is_none(),
            "{source}"
        );
        assert!(
            expansion::false_root(&live, &control).unwrap().is_none(),
            "{source}"
        );
    }
    let source = "(define-fun saved () Bool false)(assert (or true saved))(assert saved)";
    let live = levels(source);
    assert_eq!(
        expansion::false_root(&live, &CheckControl::new(&CheckLimits::default())).unwrap(),
        Some(1)
    );
    let live =
        levels("(define-fun saved () Bool false)(define-fun saved () Bool true)(assert saved)");
    let original = frozen("(assert false)", false).original;
    assert!(false_refutation(
        &live,
        &original,
        false,
        &Rc::new(CheckControl::new(&CheckLimits::default()))
    )
    .is_err());
}
