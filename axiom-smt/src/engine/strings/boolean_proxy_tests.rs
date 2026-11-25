use super::*;
use crate::engine::strings::stab_reader::lowered_text;
use crate::query::CheckLimits;

fn live() -> Rc<CheckControl> {
    Rc::new(CheckControl::new(&CheckLimits::default()))
}

fn source(assertions: &str) -> Lowered {
    lowered_text(&format!(
        "(declare-const x String)(declare-const y String){assertions}(check-sat)"
    ))
    .unwrap()
}

fn shared(skeleton: &Skeleton) -> Vec<(Var, Lit)> {
    skeleton
        .evidence
        .proxies
        .iter()
        .filter_map(|&(proxy, member, eager)| {
            (!eager
                && skeleton
                    .evidence
                    .proxies
                    .iter()
                    .any(|&(_, other, eager)| eager && other == member))
            .then_some((proxy, member))
        })
        .collect()
}

fn eager_proxy(skeleton: &Skeleton, member: Lit) -> Var {
    skeleton
        .evidence
        .proxies
        .iter()
        .find_map(|&(proxy, other, eager)| (eager && member == other).then_some(proxy))
        .unwrap()
}

#[test]
fn shared_membership_proxies_are_linked_and_admitted_in_either_source_order() {
    let contains = "(assert (not (str.contains x \"=\")))";
    let index = "(assert (>= (str.indexof x \"=\" 0) 0))";
    for assertions in [format!("{contains}{index}"), format!("{index}{contains}")] {
        let lowered = source(&assertions);
        assert_eq!(
            super::super::driver::decide_lowered(&lowered, &live()).unwrap(),
            ScriptAnswer::Unsat
        );
        let skeleton = extended_skeleton(&lowered).unwrap();
        let pairs = shared(&skeleton);
        assert_eq!(pairs.len(), 1);
        for (proxy, member) in pairs {
            assert!(skeleton
                .lemmas
                .contains(&vec![proxy.neg(), eager_proxy(&skeleton, member).pos()]));
        }
        assert_eq!(reductions::check(&lowered, &skeleton, &live()), Ok(()));
    }
}

#[test]
fn shared_membership_completion_keeps_lazy_clause_bundles() {
    let lowered = source("(assert (str.contains x \"=\"))(assert (= (str.indexof x \"=\" 0) 1))");
    let mut skeleton = extended_skeleton(&lowered).unwrap();
    let pairs = shared(&skeleton);
    assert_eq!(pairs.len(), 1);
    for &(proxy, member) in &pairs {
        let predicate = eager_proxy(&skeleton, member);
        skeleton
            .lemmas
            .retain(|clause| clause != &[proxy.neg(), predicate.pos()]);
    }
    let lazy: Vec<_> = skeleton
        .lazy
        .iter()
        .map(|group| group.clauses.clone())
        .collect();
    link_shared_memberships(&mut skeleton);
    assert_eq!(
        skeleton
            .lazy
            .iter()
            .map(|group| group.clauses.clone())
            .collect::<Vec<_>>(),
        lazy
    );
    assert_eq!(reductions::check(&lowered, &skeleton, &live()), Ok(()));
}

#[test]
fn unrelated_subjects_patterns_and_suffixes_have_no_shared_link() {
    for assertions in [
        "(assert (str.contains x \"=\"))(assert (>= (str.indexof y \"=\" 0) 0))",
        "(assert (str.contains x \"=\"))(assert (>= (str.indexof x \"a\" 0) 0))",
        "(assert (str.contains x \"=\"))(assert (= (str.indexof x \"=\" 1) (- 1)))",
        "(assert (= (str.indexof x \"=\" 0) 0))",
        "(assert (str.contains x \"=\"))",
    ] {
        let lowered = source(assertions);
        let skeleton = extended_skeleton(&lowered).unwrap();
        assert!(shared(&skeleton).is_empty(), "{assertions}");
        assert_eq!(reductions::check(&lowered, &skeleton, &live()), Ok(()));
    }
}

#[test]
fn an_unrelated_membership_cannot_replace_a_shared_link() {
    let lowered = source(
        "(assert (str.contains x \"=\"))(assert (str.contains y \"a\"))\
         (assert (>= (str.indexof x \"=\" 0) 0))",
    );
    let mut skeleton = extended_skeleton(&lowered).unwrap();
    let pairs = shared(&skeleton);
    assert_eq!(pairs.len(), 1);
    let (proxy, member) = pairs[0];
    let unrelated = skeleton
        .evidence
        .proxies
        .iter()
        .find_map(|&(other_proxy, other, eager)| {
            (eager && other != member).then_some(other_proxy.pos())
        })
        .unwrap();
    let predicate = eager_proxy(&skeleton, member);
    let clause = skeleton
        .lemmas
        .iter_mut()
        .find(|clause| **clause == vec![proxy.neg(), predicate.pos()])
        .unwrap();
    clause[1] = unrelated;
    assert!(reductions::check(&lowered, &skeleton, &live()).is_err());
}

#[test]
fn shared_membership_completion_preserves_satisfiable_missing_and_suffix_cases() {
    for assertions in [
        "(assert (= x \"a\"))(assert (not (str.contains x \"=\")))\
         (assert (= (str.indexof x \"=\" 0) (- 1)))",
        "(assert (= x \"a=b\"))(assert (str.contains x \"=\"))\
         (assert (= (str.indexof x \"=\" 0) 1))",
        "(assert (= x \"=a\"))(assert (str.contains x \"=\"))\
         (assert (= (str.indexof x \"=\" 1) (- 1)))",
        "(assert (= x \"\"))(assert (not (str.contains x \"=\")))\
         (assert (= (str.indexof x \"=\" 0) (- 1)))",
        "(assert (= x \"a\"))(assert (str.contains x \"\"))\
         (assert (= (str.indexof x \"\" 0) 0))",
    ] {
        assert_eq!(
            super::super::driver::decide_lowered(&source(assertions), &live()).unwrap(),
            ScriptAnswer::Sat,
            "{assertions}"
        );
    }
}

#[test]
fn shared_memberships_choose_the_first_eager_proxy_without_new_membership_demands() {
    let lowered = source(
        "(assert (str.contains x \"=\"))(assert (str.contains x \"=\"))\
         (assert (= (str.indexof x \"=\" 0) 1))",
    );
    let skeleton = extended_skeleton(&lowered).unwrap();
    let pairs = shared(&skeleton);
    assert_eq!(pairs.len(), 1);
    let (proxy, member) = pairs[0];
    let eager: Vec<_> = skeleton
        .evidence
        .proxies
        .iter()
        .filter_map(|&(other, language, ready)| (ready && language == member).then_some(other))
        .collect();
    assert_eq!(eager.len(), 2);
    assert!(skeleton.lemmas.contains(&vec![proxy.neg(), eager[0].pos()]));
    assert!(!skeleton.lemmas.contains(&vec![proxy.neg(), eager[1].pos()]));
    assert!(!skeleton.lemmas.contains(&vec![proxy.neg(), member]));
    assert_eq!(reductions::check(&lowered, &skeleton, &live()), Ok(()));
}

#[test]
fn shared_replace_memberships_close_a_missing_occurrence() {
    let lowered = source(
        "(assert (not (str.contains x \"=\")))\n\
         (assert (distinct (str.replace x \"=\" \"b\") x))",
    );
    let skeleton = extended_skeleton(&lowered).unwrap();
    assert_eq!(shared(&skeleton).len(), 1);
    assert_eq!(reductions::check(&lowered, &skeleton, &live()), Ok(()));
    assert_eq!(
        super::super::driver::decide_lowered(&lowered, &live()).unwrap(),
        ScriptAnswer::Unsat
    );
}

#[test]
fn shared_replace_memberships_keep_a_present_occurrence_satisfiable() {
    for pin in ["", "(assert (= x \"a=\"))"] {
        let lowered = source(&format!(
            "(assert (str.contains x \"=\"))\n\
             (assert (= (str.replace x \"=\" \"b\") \"ab\")){pin}",
        ));
        let skeleton = extended_skeleton(&lowered).unwrap();
        assert_eq!(shared(&skeleton).len(), 1);
        assert_eq!(reductions::check(&lowered, &skeleton, &live()), Ok(()));
        assert_eq!(
            super::super::driver::decide_lowered(&lowered, &live()).unwrap(),
            ScriptAnswer::Sat
        );
    }
}
