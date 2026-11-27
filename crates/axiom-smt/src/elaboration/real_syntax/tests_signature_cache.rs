use super::*;
use crate::reader::{ReadOutcome, SExprReader};

fn body() -> SExpr {
    let mut reader = SExprReader::new("definition.smt2");
    reader.feed(b"0").unwrap();
    reader.finish();
    match reader.next_form().unwrap() {
        ReadOutcome::Item(form) => form,
        other => panic!("{other:?}"),
    }
}

fn define(
    env: &mut RealSyntaxEnvironment,
    name: &str,
    params: &[(&str, RealSyntaxSort)],
    result: RealSyntaxSort,
) {
    env.add_definition(
        Arc::from(name),
        params
            .iter()
            .map(|(name, sort)| (Arc::from(*name), *sort))
            .collect(),
        result,
        body(),
    );
}

fn compare(env: &RealSyntaxEnvironment) -> Result<(), RealSyntaxErrorKind> {
    let expected = env.check_real_signature_full();
    assert_eq!(env.validate_real_signature(), expected);
    assert_eq!(env.validate_real_signature(), expected);
    expected
}

fn cached(env: &RealSyntaxEnvironment) {
    let mut result = None;
    let allocations = crate::engine::sat::tests::measured_allocations(|| {
        result = Some(env.validate_real_signature());
    });
    assert_eq!(result, Some(Ok(())));
    assert_eq!(env.check_real_signature_full(), Ok(()));
    assert_eq!(allocations, 0);
}

fn duplicate(namespace: &'static str, name: &str) -> RealSyntaxErrorKind {
    RealSyntaxErrorKind::DuplicateDeclaration {
        namespace,
        name: Arc::from(name),
    }
}

fn outside(name: &str) -> RealSyntaxErrorKind {
    RealSyntaxErrorKind::OutsideLogic {
        name: Arc::from(name),
    }
}

#[test]
fn compatible_signature_extensions_validate_without_allocations() {
    use RealSyntaxSort::{Boolean, Real, Uninterpreted};
    for logic in [
        RealSyntaxLogic::QfLra,
        RealSyntaxLogic::QfNra,
        RealSyntaxLogic::QfRdl,
        RealSyntaxLogic::QfUflra,
    ] {
        let mut env = RealSyntaxEnvironment::new(logic);
        assert_eq!(compare(&env), Ok(()));
        env.add_symbol(Arc::from("x"), vec![], Real);
        cached(&env);
        env.add_symbol(Arc::from("flag"), vec![], Boolean);
        cached(&env);
        env.add_symbol(Arc::from("opaque"), vec![], Uninterpreted(99));
        cached(&env);
        define(&mut env, "value", &[], Real);
        cached(&env);
        define(&mut env, "choice", &[("a", Boolean), ("b", Real)], Real);
        cached(&env);
        define(&mut env, "predicate", &[("+", Real)], Boolean);
        cached(&env);
        if logic.has_uf() {
            env.add_sort(Arc::from("S"));
            cached(&env);
            env.add_symbol(
                Arc::from("S"),
                vec![Real, Boolean, Uninterpreted(0)],
                Uninterpreted(99),
            );
            cached(&env);
            env.add_sort(Arc::from("="));
            cached(&env);
            define(
                &mut env,
                "identity",
                &[("a", Uninterpreted(99))],
                Uninterpreted(99),
            );
            cached(&env);
        }
        let mut clone = env.clone();
        clone.add_symbol(Arc::from("cloned"), vec![], Real);
        cached(&clone);
        cached(&env);
    }
}

#[test]
fn duplicate_functions_and_binders_match_the_full_check() {
    use RealSyntaxSort::{Boolean, Integer, Real};
    for kind in 0..5 {
        let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
        assert_eq!(compare(&env), Ok(()));
        if kind < 2 {
            env.add_symbol(Arc::from("x"), vec![], Real);
        } else {
            define(&mut env, "x", &[], Real);
        }
        assert_eq!(compare(&env), Ok(()));
        match kind {
            0 | 2 => {
                env.add_symbol(Arc::from("x"), vec![], Real);
            }
            1 | 3 => define(&mut env, "x", &[], Real),
            _ => {
                env.add_symbol(Arc::from("+"), vec![], Real);
            }
        }
        assert_eq!(
            compare(&env),
            Err(duplicate("function", if kind == 4 { "+" } else { "x" }))
        );
        env.add_symbol(Arc::from("later"), vec![], Real);
        assert!(compare(&env).is_err());
    }
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    assert_eq!(compare(&env), Ok(()));
    define(&mut env, "f", &[("a", Real), ("a", Boolean)], Integer);
    assert_eq!(
        compare(&env),
        Err(RealSyntaxErrorKind::DuplicateBinder {
            name: Arc::from("a")
        })
    );
}

#[test]
fn sort_and_uf_admission_errors_match_the_full_check() {
    use RealSyntaxSort::{Integer, Real};
    for name in ["Int", "Bool", "Real"] {
        let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflra);
        assert_eq!(compare(&env), Ok(()));
        env.add_sort(Arc::from(name));
        assert_eq!(compare(&env), Err(duplicate("sort", name)));
    }
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflra);
    env.add_sort(Arc::from("S"));
    assert_eq!(compare(&env), Ok(()));
    env.add_sort(Arc::from("S"));
    assert_eq!(compare(&env), Err(duplicate("sort", "S")));
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    assert_eq!(compare(&env), Ok(()));
    env.add_symbol(Arc::from("f"), vec![Real], Real);
    assert_eq!(compare(&env), Err(outside("f")));
    env.add_sort(Arc::from("S"));
    assert_eq!(compare(&env), Err(outside("S")));
    for kind in 0..4 {
        let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflra);
        assert_eq!(compare(&env), Ok(()));
        match kind {
            0 => {
                env.add_symbol(Arc::from("i"), vec![], Integer);
            }
            1 => {
                env.add_symbol(Arc::from("f"), vec![Integer], Real);
            }
            2 => define(&mut env, "f", &[("a", Integer)], Real),
            _ => define(&mut env, "f", &[], Integer),
        }
        assert_eq!(compare(&env), Err(outside("Int")));
    }
}

#[test]
fn appended_errors_keep_full_check_precedence() {
    use RealSyntaxSort::{Integer, Real};
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfLra);
    env.add_sort(Arc::from("S"));
    assert_eq!(compare(&env), Err(outside("S")));
    env.add_symbol(Arc::from("+"), vec![], Real);
    assert_eq!(compare(&env), Err(duplicate("function", "+")));
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflra);
    env.add_symbol(Arc::from("x"), vec![], Integer);
    assert_eq!(compare(&env), Err(outside("Int")));
    define(&mut env, "f", &[("a", Real), ("a", Real)], Real);
    assert_eq!(
        compare(&env),
        Err(RealSyntaxErrorKind::DuplicateBinder {
            name: Arc::from("a")
        })
    );
    env.add_symbol(Arc::from("x"), vec![], Real);
    assert_eq!(compare(&env), Err(duplicate("function", "x")));
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflra);
    env.add_sort(Arc::from("S"));
    env.add_sort(Arc::from("S"));
    assert_eq!(compare(&env), Err(duplicate("sort", "S")));
    define(&mut env, "f", &[("a", Real), ("a", Real)], Real);
    assert_eq!(
        compare(&env),
        Err(RealSyntaxErrorKind::DuplicateBinder {
            name: Arc::from("a")
        })
    );
}

#[test]
fn logic_changes_and_discarded_bodies_match_the_full_check() {
    use RealSyntaxSort::{Integer, Real};
    let mut env = RealSyntaxEnvironment::new(RealSyntaxLogic::QfUflra);
    env.add_symbol(Arc::from("f"), vec![Real], Real);
    assert_eq!(compare(&env), Ok(()));
    env.logic = RealSyntaxLogic::QfLra;
    assert_eq!(compare(&env), Err(outside("f")));
    env.logic = RealSyntaxLogic::QfUflra;
    assert_eq!(compare(&env), Ok(()));
    env.logic = RealSyntaxLogic::QfLra;
    env.add_symbol(Arc::from("i"), vec![], Integer);
    assert_eq!(compare(&env), Err(outside("f")));
    env.logic = RealSyntaxLogic::QfUflra;
    assert_eq!(compare(&env), Err(outside("Int")));
    for logic in [RealSyntaxLogic::QfLra, RealSyntaxLogic::QfUflra] {
        let mut env = RealSyntaxEnvironment::new(logic);
        define(&mut env, "d", &[("a", Real)], Real);
        assert_eq!(compare(&env), Ok(()));
        env.discard_definition_bodies();
        let expected = if logic.has_uf() {
            Ok(())
        } else {
            Err(outside("d"))
        };
        assert_eq!(compare(&env), expected);
    }
}
