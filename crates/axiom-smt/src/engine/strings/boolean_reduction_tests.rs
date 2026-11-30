use super::*;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn live() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

fn encoded(assertions: &str) -> (Lowered, Skeleton) {
    let lowered = lowered_text(&format!("(declare-const b Bool)(declare-const x String)(declare-const y String)(declare-const n Int)(declare-const m Int){assertions}(check-sat)")).unwrap();
    let skeleton = super::super::extended_skeleton(&lowered).unwrap();
    assert_eq!(check(&lowered, &skeleton, &live()), Ok(()), "{assertions}");
    (lowered, skeleton)
}

#[test]
fn empty_length_bounds_are_checked_once_without_splitting_other_lengths() {
    let (_, skeleton) = encoded(
        "(assert (<= (str.len x) 0))(assert (<= (str.len x) 0))\
         (assert (= (str.len x) (str.len y)))",
    );
    assert_eq!(skeleton.evidence.empty_bounds.len(), 1);
    assert_eq!(skeleton.evidence.empty_bounds[0].0, "x");
    for assertions in [
        "(assert (= (str.len x) 0))",
        "(assert (= (str.len x) (str.len y)))",
        "(assert (> (str.len x) (- (str.len x) 1)))",
        "(assert (= (str.len x) 2))",
    ] {
        let (_, skeleton) = encoded(assertions);
        assert!(skeleton.evidence.empty_bounds.is_empty());
    }
    encoded("(assert (>= 0 (str.len x)))");
}

#[test]
fn empty_length_schemas_reject_missing_wrong_and_duplicate_evidence() {
    let (source, skeleton) = encoded("(assert (<= (str.len x) 0))");
    let mut missing = skeleton.clone();
    missing.evidence.empty_bounds.clear();
    refused(&source, &missing);
    for name in ["y", "n", "b", "undeclared"] {
        let mut wrong = skeleton.clone();
        wrong.evidence.empty_bounds[0].0 = name.into();
        refused(&source, &wrong);
    }
    let mut duplicate = skeleton.clone();
    duplicate
        .evidence
        .empty_bounds
        .push(duplicate.evidence.empty_bounds[0].clone());
    refused(&source, &duplicate);
    let mut flipped = skeleton.clone();
    flipped.evidence.empty_bounds[0].1 = !flipped.evidence.empty_bounds[0].1;
    refused(&source, &flipped);
    let empty = skeleton
        .atoms
        .iter()
        .find(|atom| atom.positive == eq(s("x"), Form::Str(Vec::new())))
        .unwrap()
        .var
        .pos();
    let mut unguarded = skeleton;
    unguarded.lemmas.push(vec![empty]);
    refused(&source, &unguarded);
}

#[test]
fn equivalent_integer_indices_share_one_checked_definition() {
    let (_, skeleton) = encoded(
        "(assert (= (str.at x (+ 1 n)) (str.at x (- (+ n 2) 1))))\
         (assert (= (str.substr x (+ n 1) (- (+ m 2) 1))\
                    (str.substr x (+ 1 n) (+ 1 m))))",
    );
    for head in ["str.at", "str.substr"] {
        assert_eq!(
            skeleton
                .evidence
                .definitions
                .iter()
                .filter(|definition| definition.term.head() == Some(head))
                .count(),
            1
        );
    }
}

#[test]
fn unequal_indices_cannot_reuse_a_checked_definition() {
    let (mut lowered, skeleton) = encoded("(assert (= (str.at x (+ 1 n)) (str.at x (+ n 1))))");
    lowered.assertions[0] = eq(
        app("str.at", [s("x"), app("+", [s("n"), n(2)])]),
        app("str.at", [s("x"), app("+", [n(1), s("n")])]),
    );
    refused(&lowered, &skeleton);
    let (_, distinct) = encoded("(assert (= (str.at x (+ 1 n)) (str.at x (+ n 2))))");
    assert_eq!(
        distinct
            .evidence
            .definitions
            .iter()
            .filter(|definition| definition.term.head() == Some("str.at"))
            .count(),
        2
    );
}

#[test]
fn literal_memberships_after_definition_expansion_match_ground_predicates() {
    encoded(r#"(assert (ite (str.prefixof "-" (str.at "0" (+ (- 1) (str.len "0")))) false true))"#);
    encoded(r#"(assert (not (str.contains (str.at "a" (- (str.len "a") 1)) "b")))"#);
}

#[test]
fn evaluated_memberships_do_not_admit_a_changed_ground_predicate() {
    let (mut lowered, skeleton) = encoded(
        r#"(assert (ite (str.prefixof "-" (str.at "0" (+ (- 1) (str.len "0")))) false true))"#,
    );
    lowered.assertions[0] = neg(lowered.assertions[0].clone());
    refused(&lowered, &skeleton);
}
fn refused(lowered: &Lowered, skeleton: &Skeleton) {
    assert!(check(lowered, skeleton, &live()).is_err());
}
fn change_atom(skeleton: &mut Skeleton, index: usize, form: Form) {
    skeleton.atoms[index].positive = form;
    skeleton.atoms[index].negative = None;
}

#[test]
fn check_source_cnf_rejects_omitted_root_and_wrong_polarity() {
    let (lowered, skeleton) = encoded("(assert (or b (= n 0)))(assert (not b))(assert (= n 0))");
    let mut missing = skeleton.clone();
    missing.evidence.roots.pop();
    refused(&lowered, &missing);
    let mut source = lowered.clone();
    source.assertions[0] = neg(source.assertions[0].clone());
    refused(&source, &skeleton);
    let mut changed = skeleton;
    changed.clauses[1][0] = !changed.clauses[1][0];
    refused(&lowered, &changed);
}

#[test]
fn check_fresh_definition_rejects_collision_and_changed_origin() {
    let (lowered, skeleton) = encoded("(assert (= (str.at x 0) y))");
    let mut collision = skeleton.clone();
    collision.fresh_strings[0] = "x".into();
    refused(&lowered, &collision);
    let mut source = lowered.clone();
    source.assertions[0] = eq(app("str.at", [s("x"), n(1)]), s("y"));
    refused(&source, &skeleton);
    let mut changed = skeleton;
    changed.evidence.definitions[0].term = app("str.at", [s("x"), n(1)]);
    refused(&lowered, &changed);
}

#[test]
fn check_ground_eval_rejects_truncated_index_and_byte_length() {
    for (assertion, wrong) in [
        ("(assert (= (str.at \"\\u{e9}\" 0) x))", Form::Str(vec![])),
        (
            "(assert (= (str.at \"a\" 184467440737095516160) x))",
            Form::Str(vec![CodePoint::new(97).unwrap()]),
        ),
    ] {
        let (lowered, mut skeleton) = encoded(assertion);
        let index = skeleton
            .atoms
            .iter()
            .position(|atom| atom.positive.head() == Some("=") && atom.positive.contains_sym("x"))
            .unwrap();
        change_atom(&mut skeleton, index, eq(wrong, s("x")));
        refused(&lowered, &skeleton);
    }
}

#[test]
fn check_value_lemma_rejects_other_unknown_and_wrong_sign() {
    let (lowered, mut skeleton) = encoded("(assert (= n 0))(assert (< n 1))(assert (< m 1))");
    let fixed = skeleton
        .atoms
        .iter()
        .find(|atom| atom.positive == eq(s("n"), n(0)))
        .unwrap()
        .var;
    let target = skeleton
        .atoms
        .iter()
        .find(|atom| atom.positive.head() == Some("<") && atom.positive.contains_sym("n"))
        .unwrap()
        .var;
    let index = skeleton
        .lemmas
        .iter()
        .position(|clause| clause == &[fixed.neg(), target.pos()])
        .unwrap();
    skeleton.lemmas[index][1] = target.neg();
    refused(&lowered, &skeleton);
    skeleton.lemmas[index][1] = skeleton
        .atoms
        .iter()
        .find(|atom| atom.positive.contains_sym("m"))
        .unwrap()
        .var
        .pos();
    refused(&lowered, &skeleton);
}

#[test]
fn check_substr_rejects_changed_guard_and_prefix() {
    let (lowered, mut skeleton) = encoded("(assert (= (str.substr x n 2) y))");
    let prefix = match &skeleton.evidence.reductions[0] {
        Reduction::Substring { prefix, .. } => prefix.clone(),
        _ => unreachable!(),
    };
    let index = skeleton
        .atoms
        .iter()
        .position(|atom| atom.positive == eq(len(prefix.clone()), s("n")))
        .unwrap();
    change_atom(
        &mut skeleton,
        index,
        eq(len(prefix), app("+", [s("n"), n(1)])),
    );
    refused(&lowered, &skeleton);
}

#[test]
fn check_at_requires_count_one() {
    let (lowered, mut skeleton) = encoded("(assert (= (str.at x n) y))");
    let result = match &skeleton.evidence.reductions[0] {
        Reduction::Substring { result, .. } => result.clone(),
        _ => unreachable!(),
    };
    let index = skeleton
        .atoms
        .iter()
        .position(|atom| atom.positive == relation("<=", len(result.clone()), n(1)))
        .unwrap();
    change_atom(&mut skeleton, index, relation("<=", len(result), n(2)));
    refused(&lowered, &skeleton);
}

#[test]
fn check_ite_rejects_swapped_branches() {
    let (lowered, mut skeleton) = encoded("(assert (= (ite b x y) x))");
    let first = skeleton.lemmas[0].clone();
    skeleton.lemmas[0][0] = !first[0];
    refused(&lowered, &skeleton);
}

#[test]
fn check_contains_rejects_wrong_proxy_and_split() {
    let (lowered, mut skeleton) = encoded("(assert (str.contains x \"ab\"))");
    let (proxy, member, _) = skeleton.evidence.proxies[0];
    let index = skeleton
        .lemmas
        .iter()
        .position(|clause| clause == &[proxy.pos(), !member])
        .unwrap();
    skeleton.lemmas[index] = vec![proxy.neg(), member];
    refused(&lowered, &skeleton);
}

#[test]
fn check_prefix_rejects_argument_order() {
    let (lowered, mut skeleton) = encoded("(assert (str.prefixof \"a\" x))");
    let suffix = match &skeleton.evidence.reductions[0] {
        Reduction::Predicate { suffix, .. } => suffix.clone(),
        _ => unreachable!(),
    };
    let index = skeleton
        .atoms
        .iter()
        .position(|atom| atom.positive.head() == Some("="))
        .unwrap();
    change_atom(
        &mut skeleton,
        index,
        eq(
            s("x"),
            app(
                "str.++",
                [suffix, Form::Str(vec![CodePoint::new(97).unwrap()])],
            ),
        ),
    );
    refused(&lowered, &skeleton);
}

#[test]
fn check_index_bounds_allow_missing_result() {
    let (lowered, mut skeleton) = encoded("(assert (= (str.indexof x \"a\" n) m))");
    let result = match &skeleton.evidence.reductions[0] {
        Reduction::Index(result) => result.clone(),
        _ => unreachable!(),
    };
    let index = skeleton
        .atoms
        .iter()
        .position(|atom| atom.positive == relation(">=", result.clone(), n(-1)))
        .unwrap();
    change_atom(&mut skeleton, index, relation(">=", result, n(0)));
    refused(&lowered, &skeleton);
}

#[test]
fn check_length_projection_preserves_multiplicity_and_constants() {
    let (lowered, mut skeleton) = encoded("(assert (= (str.len (str.++ x x \"a\")) n))");
    change_atom(&mut skeleton, 0, eq(app("+", [len(s("x")), n(1)]), s("n")));
    refused(&lowered, &skeleton);
}

#[test]
fn check_integer_normalize_rejects_wrong_complement_and_offset() {
    let (lowered, mut skeleton) = encoded("(assert (< (+ n 1) (+ n 2)))");
    let last = skeleton.clauses.len() - 1;
    skeleton.evidence.roots[0] = Var(0).neg();
    skeleton.clauses[last] = vec![Var(0).neg()];
    refused(&lowered, &skeleton);
}

#[test]
fn reduction_checker_refuses_unbound_extra_and_cyclic_evidence() {
    let (lowered, skeleton) = encoded("(assert (= (str.at x n) y))");
    let mut extra = skeleton.clone();
    extra.lemmas.push(vec![]);
    refused(&lowered, &extra);
    let mut reused = skeleton.clone();
    reused
        .evidence
        .gates
        .push(Gate::And(Var(0), vec![Var(0).pos(), Var(0).pos()]));
    refused(&lowered, &reused);
    let mut cyclic = skeleton.clone();
    let name = cyclic.evidence.definitions[0].name.clone();
    cyclic.evidence.definitions[0].term = s(&name);
    refused(&lowered, &cyclic);
    let mut sharing = skeleton.clone();
    if let Reduction::Substring { prefix, suffix, .. } = &mut sharing.evidence.reductions[0] {
        *suffix = prefix.clone();
    }
    refused(&lowered, &sharing);
    let mut missing = skeleton.clone();
    missing.lemmas.remove(0);
    refused(&lowered, &missing);
    let mut flag = skeleton.clone();
    flag.atoms[0].integer = !flag.atoms[0].integer;
    refused(&lowered, &flag);
    let mut negative = skeleton;
    negative.atoms[0].negative = Some(s("false"));
    refused(&lowered, &negative);
}

#[test]
fn stopped_reduction_check_has_no_acceptance() {
    let (lowered, skeleton) = encoded("(assert (> n 0))");
    let limits = CheckLimits {
        timeout: Some(std::time::Duration::ZERO),
        ..CheckLimits::default()
    };
    assert!(check(&lowered, &skeleton, &CheckControl::new(&limits)).is_err());
}

#[test]
fn disconnected_cyclic_and_unbound_gates_are_refused() {
    let (lowered, skeleton) = encoded("(assert (= n 0))");
    for cyclic in [true, false] {
        let mut changed = skeleton.clone();
        let unbound = Var(changed.variables);
        let variable = Var(changed.variables + 1);
        changed.variables += 2;
        let a = if cyclic {
            variable.pos()
        } else {
            unbound.pos()
        };
        let b = Var(0).pos();
        changed.evidence.gates.push(Gate::Xor(variable, a, b));
        changed.clauses.extend([
            vec![variable.neg(), a, b],
            vec![variable.neg(), !a, !b],
            vec![variable.pos(), !a, b],
            vec![variable.pos(), a, !b],
        ]);
        refused(&lowered, &changed);
    }
}

#[test]
fn each_eager_rule_keeps_its_satisfiable_original() {
    for assertions in [
        "(assert (or b (= n 0)))(assert (not b))(assert (= n 0))",
        "(assert (= x \"ab\"))(assert (= y (str.at x 0)))(assert (not (= y (str.at x 1))))",
        "(assert (= y (str.at \"\\u{e9}\" 0)))",
        "(assert (= n 0))(assert (= m 1))(assert (< n 1))(assert (not (< m 1)))",
        "(assert (= x \"ab\"))(assert (= (str.substr x 1 2) \"b\"))",
        "(assert (= x \"ab\"))(assert (= (str.at x 0) \"a\"))",
        "(assert b)(assert (= x (ite b \"a\" \"b\")))",
        "(assert (= x \"zabz\"))(assert (str.contains x \"ab\"))",
        "(assert (= x \"ab\"))(assert (str.prefixof \"a\" x))",
        "(assert (= x \"a\"))(assert (= n (str.indexof x \"b\" 0)))(assert (= n (- 1)))",
        "(assert (= x \"a\"))(assert (= (str.len (str.++ x x \"\\u{e9}\")) 3))",
        "(assert (= n 0))(assert (not (< n 0)))(assert (> n (- 1)))",
    ] {
        let (lowered, _) = encoded(assertions);
        let answer =
            crate::engine::strings::driver::decide_lowered(&lowered, &std::rc::Rc::new(live()))
                .unwrap();
        assert!(
            matches!(answer, crate::engine::strings::driver::ScriptAnswer::Sat),
            "{assertions}: {answer:?}"
        );
    }
}

#[test]
fn allchar_outside_the_basic_plane_keeps_length_one() {
    let (lowered, _) = encoded("(assert (str.in_re x re.allchar))(assert (not (str.in_re x (re.range \"\\u{0}\" \"\\u{ffff}\"))))(assert (= (str.len x) 1))");
    let answer =
        crate::engine::strings::driver::decide_lowered(&lowered, &std::rc::Rc::new(live()))
            .unwrap();
    assert!(matches!(
        answer,
        crate::engine::strings::driver::ScriptAnswer::Sat
    ));
}

#[test]
fn rejected_initial_binding_cannot_publish_a_refutation() {
    let (lowered, mut skeleton) = encoded("(assert (= n 0))");
    skeleton.clauses.push(vec![Var(0).neg()]);
    let answer = super::super::search(&lowered, &skeleton, &std::rc::Rc::new(live())).unwrap();
    assert!(matches!(
        answer,
        crate::engine::strings::driver::ScriptAnswer::Unknown(_)
    ));
}

fn renamed(form: &Form, from: &str, to: &str) -> Form {
    match form {
        Form::Sym(name) if name == from => s(to),
        Form::List(items) => Form::List(items.iter().map(|item| renamed(item, from, to)).collect()),
        _ => form.clone(),
    }
}

/// Numeric names remain variables; global Boolean constant names stay unavailable.
#[test]
fn numeric_declaration_names_remain_distinct_from_boolean_constants() {
    for (assertions, from, constant) in [
        ("(assert (= (str.len x) n))(assert (not (= n 5)))", "n", "5"),
        ("(assert (> (str.len x) n))(assert (< n 1))", "n", "1"),
        (
            "(assert (or (= x \"a\") (= x \"b\")))(assert (not b))",
            "b",
            "true",
        ),
    ] {
        let (mut lowered, _) = encoded(assertions);
        for declaration in &mut lowered.declarations {
            if declaration.name == from {
                declaration.name = constant.into();
            }
        }
        for assertion in &mut lowered.assertions {
            *assertion = renamed(assertion, from, constant);
        }
        let skeleton = super::super::extended_skeleton(&lowered).unwrap();
        assert_eq!(
            check(&lowered, &skeleton, &live()),
            if constant == "true" {
                Err("declaration named as a constant")
            } else {
                Ok(())
            },
            "{assertions}"
        );
        let answer = super::super::search(&lowered, &skeleton, &std::rc::Rc::new(live())).unwrap();
        assert_ne!(
            answer,
            crate::engine::strings::driver::ScriptAnswer::Unsat,
            "{assertions}"
        );
    }
}

/// Satisfiable scripts whose quoted names spell constants never answer `unsat`.
#[test]
fn quoted_constant_names_never_answer_unsat() {
    for script in [
        "(set-logic QF_SLIA)(declare-fun |5| () Int)(declare-fun x () String)\
         (assert (= (str.len x) |5|))(assert (not (= |5| 5)))(check-sat)",
        "(set-logic QF_SLIA)(declare-const |1| Int)(declare-const s String)\
         (assert (> (str.len s) |1|))(assert (< |1| 1))(check-sat)",
        "(set-logic QF_SLIA)(declare-fun |true| () Bool)(declare-fun x () String)\
         (declare-fun n () Int)(assert (= (str.len x) n))(assert (not |true|))(check-sat)",
        "(set-logic QF_S)(declare-fun |true| () Bool)(declare-fun x () String)\
         (assert (or (= x \"a\") (= x \"b\")))(assert (not |true|))(check-sat)",
    ] {
        let Ok(lowered) = lowered_text(script) else {
            continue;
        };
        let answer =
            crate::engine::strings::driver::decide_lowered(&lowered, &std::rc::Rc::new(live()))
                .unwrap();
        assert_ne!(
            answer,
            crate::engine::strings::driver::ScriptAnswer::Unsat,
            "{script}"
        );
    }
}

#[test]
fn independently_bound_extended_closures_require_a_checked_basis() {
    for (assertions, refutes) in [
        (
            "(assert (or (str.in_re x (str.to_re \"a\")) (str.in_re x (str.to_re \"b\"))))\
         (assert (str.in_re x (str.to_re \"c\")))(assert (or b (str.contains y \"d\")))",
            true,
        ),
        (
            "(assert (str.in_re x re.none))(assert (str.prefixof \"d\" y))",
            false,
        ),
    ] {
        let (lowered, skeleton) = encoded(assertions);
        super::super::pin::TRACE
            .with_borrow_mut(|trace| *trace = super::super::pin::Trace::default());
        let answer = super::super::search(&lowered, &skeleton, &std::rc::Rc::new(live())).unwrap();
        if !refutes {
            assert!(
                matches!(
                    answer,
                    crate::engine::strings::driver::ScriptAnswer::Unknown(_)
                ),
                "{assertions}: {answer:?}"
            );
            continue;
        }
        assert_eq!(
            answer,
            crate::engine::strings::driver::ScriptAnswer::Unsat,
            "{assertions}"
        );
        assert!(!super::super::pin::TRACE.with_borrow(|trace| trace.folded_terminal));
        super::super::pin::FOLDS_ENABLED.set(false);
        let disabled =
            super::super::search(&lowered, &skeleton, &std::rc::Rc::new(live())).unwrap();
        super::super::pin::FOLDS_ENABLED.set(true);
        assert!(
            matches!(
                disabled,
                crate::engine::strings::driver::ScriptAnswer::Unknown(_)
            ),
            "{assertions}: {disabled:?}"
        );
    }
}

#[test]
#[ignore = "reads an explicit local corpus list"]
fn eager_reduction_corpus_binding() {
    std::thread::Builder::new()
        .stack_size(256 * 1024 * 1024)
        .spawn(|| {
            let selection = std::env::var("AXIOM_STRINGS_CASES").unwrap();
            let selection = std::fs::read_to_string(selection).unwrap();
            let mut accepted = 0;
            let mut refused = 0;
            for path in selection.lines().filter(|path| !path.is_empty()) {
                let text = std::fs::read_to_string(path).unwrap();
                eprintln!("LOWERING {path}");
                let lowered = lowered_text(&text).unwrap();
                eprintln!("ENCODING {path}");
                let skeleton = super::super::extended_skeleton(&lowered).unwrap();
                eprintln!("CHECKING {path}");
                match check(&lowered, &skeleton, &live()) {
                    Ok(()) => accepted += 1,
                    Err(reason) => {
                        refused += 1;
                        eprintln!("REFUSED {path}: {reason}");
                    }
                }
            }
            eprintln!("CORPUS accepted={accepted} refused={refused}");
            assert_eq!(refused, 0);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn source_binding_checks_the_admitted_boolean_and_term_shapes() {
    for assertions in [
        "(assert (and b))(assert (or b))(assert (=> b b b))(assert (xor b false false))",
        "(assert (= b true true))(assert (distinct b false))(assert (ite b (= x y) (= y x)))",
        "(assert (= x y \"a\"))(assert (distinct x y \"a\"))",
        "(assert (= n m 0))(assert (distinct n m 1))(assert (<= n m 2))(assert (>= n m 0))",
        "(assert (= (+ n (* 2 m) (- 3) (- m n)) 0))",
        "(assert (= (ite b (+ n 1) (- m)) 2))",
        "(assert (= (str.++ \"a\" \"\" x \"b\") (str.++ \"a\" x \"b\")))",
        "(assert (= (str.substr \"abc\" 1 99) \"bc\"))(assert (= (str.indexof \"ab\" \"\" 2) 2))",
        "(assert (= (str.replace \"aa\" \"a\" \"b\") \"ba\"))(assert (str.contains \"ab\" \"\"))",
        "(assert (str.prefixof \"a\" \"ab\"))(assert (str.suffixof \"b\" \"ab\"))",
        "(assert (str.in_re x ((_ re.loop 0 2) (str.to_re \"a\"))))",
        "(assert (str.in_re x ((_ re.^ 2) re.allchar)))",
    ] {
        encoded(assertions);
    }
}

#[test]
fn an_unadmitted_eager_schema_blocks_a_terminal_refutation() {
    let lowered = lowered_text("(declare-const x String)(declare-const n Int)(assert (str.suffixof \"a\" x))(assert (> n 0))(assert (not (> n 0)))(check-sat)").unwrap();
    let skeleton = super::super::extended_skeleton(&lowered).unwrap();
    assert!(check(&lowered, &skeleton, &live()).is_err());
    let answer = super::super::search(&lowered, &skeleton, &std::rc::Rc::new(live())).unwrap();
    assert!(matches!(
        answer,
        crate::engine::strings::driver::ScriptAnswer::Unknown(_)
    ));
}

#[test]
fn check_lazy_index_and_replace_groups_are_admitted_whole() {
    for assertions in [
        "(assert (= (str.indexof x \"ab\" n) m))",
        "(assert (= (str.indexof x \"ab\" 0) m))",
        "(assert (= (str.indexof (str.++ x \"a\") \"a\" 0) m))",
        "(assert (= (str.indexof x \"\" n) m))",
        "(assert (= (str.replace x \"ab\" y) x))",
        "(assert (= (str.replace (str.++ x \"a\") \"a\" \"\") y))",
        "(assert (= (str.replace x \"\" \"c\") y))",
    ] {
        let (lowered, skeleton) = encoded(assertions);
        assert_eq!(skeleton.lazy.len(), 1, "{assertions}");
        for (index, clause) in skeleton.lazy[0].clauses.iter().enumerate() {
            let mut dropped = skeleton.clone();
            dropped.lazy[0].clauses.remove(index);
            refused(&lowered, &dropped);
            let mut doubled = skeleton.clone();
            doubled.lazy[0].clauses.push(clause.clone());
            refused(&lowered, &doubled);
            for literal in 0..clause.len() {
                let mut negated = skeleton.clone();
                let flipped = &mut negated.lazy[0].clauses[index][literal];
                *flipped = !*flipped;
                refused(&lowered, &negated);
            }
        }
    }
}

#[test]
fn check_lazy_evidence_rejects_missing_swapped_and_shared_witnesses() {
    let (lowered, skeleton) = encoded("(assert (= (str.indexof x \"ab\" n) m))");
    let mut missing = skeleton.clone();
    missing.evidence.lazy.clear();
    refused(&lowered, &missing);
    let occurrence = |skeleton: &mut Skeleton| match &mut skeleton.evidence.lazy[0] {
        LazyBundle::Index {
            occurrence: Some(occurrence),
            ..
        } => occurrence.clone(),
        other => panic!("{other:?}"),
    };
    let set = |skeleton: &mut Skeleton, changed: Occurrence| {
        if let LazyBundle::Index { occurrence, .. } = &mut skeleton.evidence.lazy[0] {
            *occurrence = Some(changed);
        }
    };
    let mut swapped = skeleton.clone();
    let mut changed = occurrence(&mut swapped);
    std::mem::swap(&mut changed.prefix, &mut changed.suffix);
    set(&mut swapped, changed);
    refused(&lowered, &swapped);
    let mut shared = skeleton.clone();
    let mut changed = occurrence(&mut shared);
    changed.before = changed.prefix.clone();
    set(&mut shared, changed);
    refused(&lowered, &shared);
    let mut started = skeleton.clone();
    if let LazyBundle::Index { start, .. } = &mut started.evidence.lazy[0] {
        *start = None;
    }
    refused(&lowered, &started);
}

#[test]
fn check_conversion_groups_are_admitted_whole() {
    for assertions in [
        "(assert (= (str.to_int x) n))",
        "(assert (= (str.to_int (str.at x 0)) n))",
        "(assert (= (str.to_int (str.substr x 0 2)) n))",
        "(assert (= (str.to_int (str.++ x \"1\")) n))",
        "(assert (= (str.from_int n) x))",
    ] {
        let (lowered, skeleton) = encoded(assertions);
        assert_eq!(skeleton.lazy.len(), 1, "{assertions}");
        for (index, clause) in skeleton.lazy[0].clauses.iter().enumerate() {
            let mut dropped = skeleton.clone();
            dropped.lazy[0].clauses.remove(index);
            refused(&lowered, &dropped);
            for literal in 0..clause.len() {
                let mut negated = skeleton.clone();
                let flipped = &mut negated.lazy[0].clauses[index][literal];
                *flipped = !*flipped;
                refused(&lowered, &negated);
            }
        }
    }
}

fn reading(skeleton: &mut Skeleton, group: usize) -> &mut Reading {
    match &mut skeleton.evidence.lazy[group] {
        LazyBundle::ToInt {
            reading: Some(reading),
            ..
        }
        | LazyBundle::FromInt { reading, .. } => reading,
        other => panic!("{other:?}"),
    }
}

#[test]
fn check_conversion_evidence_rejects_the_letter_schema_off_str_at() {
    let (lowered, skeleton) = encoded("(assert (= (str.to_int x) n))");
    let mut letter = skeleton.clone();
    if let LazyBundle::ToInt { reading, .. } = &mut letter.evidence.lazy[0] {
        *reading = None;
    }
    refused(&lowered, &letter);
    let (lowered, skeleton) = encoded("(assert (= (str.to_int (str.at x 0)) n))");
    let mut positions = skeleton.clone();
    let rest = positions.fresh_strings[0].clone();
    if let LazyBundle::ToInt { reading, .. } = &mut positions.evidence.lazy[0] {
        *reading = Some(Reading {
            positions: Vec::new(),
            rest: Form::Sym(rest),
        });
    }
    refused(&lowered, &positions);
}

#[test]
fn check_conversion_evidence_rejects_shared_swapped_and_original_witnesses() {
    let (lowered, skeleton) = encoded("(assert (= (str.to_int x) n))(assert (= (str.to_int y) m))");
    assert_eq!(skeleton.lazy.len(), 2);
    for part in 0..3 {
        let mut shared = skeleton.clone();
        let (letter, digit, read) = reading(&mut shared, 0).positions[0].clone();
        let witness = &mut reading(&mut shared, 1).positions[0];
        match part {
            0 => witness.0 = letter,
            1 => witness.1 = digit,
            _ => witness.2 = read,
        }
        refused(&lowered, &shared);
    }
    let mut swapped = skeleton.clone();
    let first = reading(&mut swapped, 0).clone();
    let second = reading(&mut swapped, 1).clone();
    *reading(&mut swapped, 0) = second;
    *reading(&mut swapped, 1) = first;
    refused(&lowered, &swapped);
    let mut original = skeleton.clone();
    reading(&mut original, 0).positions[0].1 = Form::Sym("m".into());
    refused(&lowered, &original);
    let (lowered, skeleton) = encoded("(assert (= (str.from_int n) x))");
    let mut read_back = skeleton.clone();
    if let LazyBundle::FromInt { read, .. } = &mut read_back.evidence.lazy[0] {
        *read = Form::Sym("m".into());
    }
    refused(&lowered, &read_back);
}

#[test]
fn check_ground_conversions_bind_by_the_independent_evaluator() {
    for assertions in [
        "(assert (= n (str.to_int \"+5\")))",
        "(assert (= n (str.to_int \"\\u{ff15}\")))",
        "(assert (= n (str.to_int \"18446744073709551616\")))",
        "(assert (= n (str.to_int \"007\")))",
        "(assert (= n (str.to_int \"\")))",
        "(assert (= x (str.from_int (- 3))))",
        "(assert (= x (str.from_int 120)))",
    ] {
        let (_, skeleton) = encoded(assertions);
        assert!(skeleton.lazy.is_empty(), "{assertions}");
    }
}

#[test]
fn check_conversion_readings_require_typed_bounded_registered_witnesses() {
    let (lowered, skeleton) = encoded("(assert (= (str.to_int x) n))");
    let mut empty = skeleton.clone();
    reading(&mut empty, 0).positions.clear();
    refused(&lowered, &empty);
    let mut oversized = skeleton.clone();
    let first = reading(&mut oversized, 0).positions[0].clone();
    reading(&mut oversized, 0).positions = vec![first; READING_POSITIONS + 1];
    refused(&lowered, &oversized);
    let mut wrong_sort = skeleton.clone();
    let letter = reading(&mut wrong_sort, 0).positions[0].0.clone();
    reading(&mut wrong_sort, 0).positions[0].1 = letter;
    refused(&lowered, &wrong_sort);
    let mut unregistered = skeleton.clone();
    reading(&mut unregistered, 0).rest = Form::Sym("unregistered".into());
    refused(&lowered, &unregistered);
    let mut non_variable = skeleton;
    reading(&mut non_variable, 0).rest = Form::Str(Vec::new());
    refused(&lowered, &non_variable);
}

#[test]
fn replacement_abstractions_bind_the_exact_original_terms() {
    for term in [
        r#"(str.replace_all x "a" "bc")"#,
        r#"(str.replace_re x (re.union (str.to_re "a") (str.to_re "bb")) y)"#,
        r#"(str.replace_re_all x (re.* (str.to_re "a")) "\u{3bb}")"#,
    ] {
        let (source, skeleton) = encoded(&format!("(assert (= y {term}))"));
        let mut changed = source.clone();
        changed.assertions = lowered_text("(assert false)").unwrap().assertions;
        refused(&changed, &skeleton);
        let mut changed = skeleton.clone();
        let definition = changed
            .evidence
            .definitions
            .iter_mut()
            .find(|definition| {
                definition
                    .term
                    .head()
                    .is_some_and(|head| head.starts_with("str.replace"))
            })
            .unwrap();
        definition.term = s("x");
        refused(&source, &changed);
        let mut changed = skeleton.clone();
        changed.lemmas.push(vec![Var(0).neg()]);
        refused(&source, &changed);
    }
}

#[test]
fn pinned_nonconstant_predicates_check_every_fixing_premise_and_truth() {
    let (source, skeleton) = encoded(
        r#"(assert (= x "a\u{3bb}a\u{3bb}"))(assert (= y "\u{3bb}a"))
        (assert (str.contains (str.++ x "b") y))"#,
    );
    assert!(skeleton
        .evidence
        .reductions
        .iter()
        .any(|reduction| matches!(reduction, Reduction::GroundPredicate { .. })));
    for mutation in 0..3 {
        let mut changed = skeleton.clone();
        let reduction = changed
            .evidence
            .reductions
            .iter_mut()
            .find(|reduction| matches!(reduction, Reduction::GroundPredicate { .. }))
            .unwrap();
        if let Reduction::GroundPredicate { fixing, truth, .. } = reduction {
            match mutation {
                0 => {
                    fixing.pop();
                }
                1 => *truth = !*truth,
                _ => fixing[0] = !fixing[0],
            }
        }
        refused(&source, &changed);
    }
    let mut changed = source.clone();
    changed.assertions =
        lowered_text(r#"(assert (= x "b"))(assert (= y "a"))(assert (str.contains x y))"#)
            .unwrap()
            .assertions;
    refused(&changed, &skeleton);
}

#[test]
fn unary_subject_predicates_bind_the_alphabet_and_argument_order() {
    let assertions = r#"(assert (not (= (str.prefixof x (str.replace "B" y "B"))
        (str.contains (str.replace "B" y "B") x))))"#;
    let (source, skeleton) = encoded(assertions);
    for changed in [
        assertions.replace("y \"B\"", "y \"C\""),
        assertions.replace("(str.prefixof x", "(str.prefixof y"),
    ] {
        let mut modified = source.clone();
        modified.assertions = lowered_text(&changed).unwrap().assertions;
        refused(&modified, &skeleton);
    }
}

#[test]
fn replacement_absence_requires_the_exact_regex_and_guard() {
    let (source, skeleton) = encoded(r#"(assert (= y (str.replace_re x (str.to_re ".") "_")))"#);
    for mutation in 0..3 {
        let mut changed = skeleton.clone();
        let reduction = changed
            .evidence
            .reductions
            .iter_mut()
            .find(|reduction| matches!(reduction, Reduction::ReplacementAbsence { .. }))
            .unwrap();
        if let Reduction::ReplacementAbsence { occurs, result } = reduction {
            match mutation {
                0 => *occurs = !*occurs,
                1 => *result = s("y"),
                _ => changed.lemmas.clear(),
            }
        }
        refused(&source, &changed);
    }
}

#[test]
fn substring_first_character_source_binding_rejects_changed_offsets_and_counts() {
    let text = r#"(assert (= y (str.at (str.substr x 0 n) 0)))"#;
    let (source, skeleton) = encoded(text);
    for altered in [
        text.replace("x 0 n", "x 1 n"),
        text.replace("x 0 n", "x 0 0"),
    ] {
        let mut changed = source.clone();
        changed.assertions = lowered_text(&altered).unwrap().assertions;
        refused(&changed, &skeleton);
    }
}
