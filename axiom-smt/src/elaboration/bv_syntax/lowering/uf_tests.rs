use std::fmt::Write;

fn query(body: &str, status: &'static str) -> String {
    format!("(set-logic QF_UFBV)(set-info :status {status}){body}(check-sat)")
}

pub(super) fn hand_cases() -> Vec<(String, &'static str)> {
    let mut cases = Vec::new();
    for width in [
        1, 2, 3, 4, 7, 8, 9, 16, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255, 256, 257, 384, 512,
        768, 832, 1024, 1152,
    ] {
        let body = format!("(declare-const x (_ BitVec {width}))(declare-fun f ((_ BitVec {width})) (_ BitVec {width}))(assert (= x (_ bv0 {width})))(assert (distinct (f x) (f (_ bv0 {width}))))");
        cases.push((query(&body, "unsat"), "unsat"));
    }
    for arity in 1..=13 {
        let width = arity % 7 + 1;
        let mut sorts = String::new();
        let mut variables = String::new();
        let mut constants = String::new();
        let mut body = String::new();
        for argument in 0..arity {
            let sort = if argument % 2 == 0 {
                "Bool".into()
            } else {
                format!("(_ BitVec {width})")
            };
            let constant = if argument % 2 == 0 {
                "false".into()
            } else {
                format!("(_ bv0 {width})")
            };
            write!(sorts, " {sort}").unwrap();
            write!(variables, " a{argument}").unwrap();
            write!(constants, " {constant}").unwrap();
            write!(
                body,
                "(declare-const a{argument} {sort})(assert (= a{argument} {constant}))"
            )
            .unwrap();
        }
        let result = if arity % 2 == 0 {
            "Bool".into()
        } else {
            format!("(_ BitVec {width})")
        };
        write!(
            body,
            "(declare-fun f ({sorts}) {result})(assert (distinct (f{variables}) (f{constants})))"
        )
        .unwrap();
        cases.push((query(&body, "unsat"), "unsat"));
    }
    for (body, status) in [
        ("(declare-fun f ((_ BitVec 1)) Bool)(assert (= (f #b0) (f #b0)))", "sat"),
        ("(declare-fun f ((_ BitVec 1)) Bool)(assert (distinct (f #b0) (f #b0)))", "unsat"),
        ("(declare-fun f ((_ BitVec 1)) Bool)(assert (f #b0))(assert (not (f #b1)))", "sat"),
        ("(declare-fun f (Bool) (_ BitVec 2))(assert (= (f true) #b10))(assert (= (f false) #b01))", "sat"),
        ("(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) (_ BitVec 2))(assert (= p q))(assert (distinct (f p) (f q)))", "unsat"),
        ("(declare-const p Bool)(declare-const q Bool)(declare-fun f (Bool) (_ BitVec 2))(assert (distinct p q))(assert (= (f p) (f q)))", "sat"),
        ("(declare-const x (_ BitVec 3))(declare-fun f ((_ BitVec 3)) (_ BitVec 4))(assert (distinct (f x) (f (bvadd x #b000))))", "unsat"),
        ("(declare-const x (_ BitVec 3))(declare-fun f ((_ BitVec 3)) (_ BitVec 4))(assert (distinct (f x) (f (bvxor x x))))(assert (distinct x #b000))", "sat"),
        ("(declare-const x (_ BitVec 3))(declare-fun f ((_ BitVec 3)) (_ BitVec 4))(assert (distinct (f x) (f (bvand x #b111))))", "unsat"),
        ("(declare-const x (_ BitVec 3))(declare-fun f ((_ BitVec 3)) (_ BitVec 4))(assert (distinct (f x) (f (bvsub x #b000))))", "unsat"),
        ("(declare-const x (_ BitVec 4))(declare-fun f ((_ BitVec 4)) Bool)(assert (= x #b1010))(assert (distinct (f x) (f (concat #b10 #b10))))", "unsat"),
        ("(declare-const x (_ BitVec 4))(declare-fun f ((_ BitVec 2)) Bool)(assert (distinct (f ((_ extract 1 0) x)) (f ((_ extract 1 0) x))))", "unsat"),
        ("(declare-fun f ((_ BitVec 2)) (_ BitVec 2))(declare-fun g ((_ BitVec 2)) (_ BitVec 2))(assert (distinct (f (g #b00)) (g (f #b00))))", "sat"),
        ("(declare-const x (_ BitVec 2))(declare-const y (_ BitVec 2))(declare-fun f ((_ BitVec 2)) (_ BitVec 2))(declare-fun g ((_ BitVec 2)) (_ BitVec 2))(assert (= x y))(assert (distinct (f (g x)) (f (g y))))", "unsat"),
        ("(declare-fun f ((_ BitVec 2)) (_ BitVec 2))(assert (= (f #b00) #b01))(assert (= (f #b01) #b10))(assert (= (f (f #b00)) #b10))", "sat"),
        ("(declare-fun f ((_ BitVec 2)) (_ BitVec 2))(assert (= (f #b00) #b01))(assert (distinct (f (f #b00)) (f #b01)))", "unsat"),
        ("(declare-const x (_ BitVec 2))(declare-const y (_ BitVec 2))(declare-fun f ((_ BitVec 2)) Bool)(assert (= x y))(assert (=> (f x) (not (f y))))(assert (f x))", "unsat"),
        ("(declare-fun f ((_ BitVec 2)) Bool)(assert (=> (f #b00) (f #b01)))(assert (not (f #b00)))(assert (f #b01))", "sat"),
        ("(declare-const x (_ BitVec 3))(declare-fun f ((_ BitVec 3)) (_ BitVec 3))(define-fun h ((p (_ BitVec 3))) (_ BitVec 3) (f (bvadd p #b000)))(assert (distinct (h x) (f x)))", "unsat"),
        ("(declare-const x (_ BitVec 3))(declare-fun f ((_ BitVec 3)) Bool)(assert (let ((a x) (b (bvadd x #b000))) (distinct (f a) (f b))))", "unsat"),
        ("(declare-fun f ((_ BitVec 1)) (_ BitVec 2))(assert (let ((x #b0)) (let ((x #b1) (y x)) (distinct (f x) (f y)))))", "sat"),
        ("(declare-fun f (Bool (_ BitVec 2)) Bool)(assert (f true #b00))(assert (not (f false #b00)))", "sat"),
        ("(declare-const p Bool)(declare-const x (_ BitVec 2))(declare-fun f (Bool (_ BitVec 2)) Bool)(assert p)(assert (= x #b00))(assert (f p x))(assert (not (f true #b00)))", "unsat"),
        ("(declare-fun f ((_ BitVec 1)) Bool)(declare-fun g ((_ BitVec 1)) Bool)(assert (f #b0))(assert (not (g #b0)))", "sat"),
        ("(declare-fun |f with spaces| ((_ BitVec 3)) (_ BitVec 4))(declare-const |x with spaces| (_ BitVec 3))(assert (= |x with spaces| #b001))(assert (distinct (|f with spaces| |x with spaces|) (|f with spaces| #b001)))", "unsat"),
        ("(declare-fun |_prepared function| (Bool) Bool)(assert (|_prepared function| true))", "sat"),
        ("(declare-fun unused ((_ BitVec 129) Bool) (_ BitVec 257))(declare-fun f ((_ BitVec 3)) (_ BitVec 4))(assert (= (f #b000) #b1010))", "sat"),
        ("(declare-fun unused (Bool) Bool)(assert true)", "sat"),
        ("(declare-fun f (Bool) Bool)(define-fun k () Bool (f true))(assert k)(assert (f true))", "sat"),
        ("(declare-fun f ((_ BitVec 4)) (_ BitVec 3))(declare-const x (_ BitVec 4))(assert (distinct (f (ite true x #b0000)) (f x)))", "unsat"),
        ("(declare-fun f ((_ BitVec 3)) (_ BitVec 3))(assert (= (bvadd (f #b001) #b001) #b010))", "sat"),
        ("(declare-fun f ((_ BitVec 1)) (_ BitVec 3))(assert (= (f #b0) #b111))(assert (= (bvadd (f #b0) #b001) #b000))", "sat"),
        ("(declare-fun f ((_ BitVec 1)) (_ BitVec 3))(assert (= (f #b0) #b111))(assert (distinct (bvadd (f #b0) #b001) #b000))", "unsat"),
        ("(declare-fun f ((_ BitVec 1)) (_ BitVec 3))(assert (= (f #b0) #b100))(assert (bvslt (f #b0) #b000))", "sat"),
        ("(declare-const x (_ BitVec 3))(declare-fun f ((_ BitVec 3)) (_ BitVec 3))(assert (= x (f x)))(assert (= x #b010))", "sat"),
        ("(declare-const x (_ BitVec 3))(declare-fun f ((_ BitVec 3)) (_ BitVec 3))(assert (= x (f x)))(assert (distinct (f (f x)) x))", "unsat"),
    ] {
        cases.push((query(body, status), status));
    }
    cases
}

#[test]
fn hand_function_bit_vector_problems_decide_the_original_queries() {
    let cases = hand_cases();
    assert!(cases.len() >= 32);
    for (index, (text, expected)) in cases.iter().enumerate() {
        let result =
            super::uf::run(text, 4096).unwrap_or_else(|error| panic!("case {index}: {error:?}"));
        assert_eq!(result.state, *expected, "case {index}: {text}");
        if *expected == "sat" {
            assert!(
                result.model.contains("define-fun"),
                "case {index}: missing function interpretations"
            );
        }
    }
}

#[test]
fn a_lazy_congruence_conflict_requires_a_second_round() {
    let text = query("(declare-const x (_ BitVec 3))(declare-fun f ((_ BitVec 3)) (_ BitVec 4))(assert (= x #b000))(assert (distinct (f x) (f #b000)))", "unsat");
    let result = super::uf::run(&text, 0).unwrap();
    assert_eq!(result.state, "unsat");
    assert!(result.stats.rounds >= 2);
    assert!(result.stats.lemmas >= 1);
    for (index, (text, expected)) in hand_cases()
        .into_iter()
        .enumerate()
        .filter(|(index, _)| index % 7 == 0)
    {
        let result =
            super::uf::run(&text, 0).unwrap_or_else(|error| panic!("lazy case {index}: {error:?}"));
        assert_eq!(result.state, expected, "lazy case {index}");
    }
}

#[test]
fn unsupported_theory_and_session_forms_return_named_refusals() {
    for (body, name) in [
        (
            "(declare-const a (Array (_ BitVec 3) (_ BitVec 5)))",
            "Array",
        ),
        ("(assert (= (select a #b000) #b0))", "Array"),
        ("(declare-sort U 0)(declare-const x U)", "declare-sort"),
        ("(declare-datatype D ((a) (b)))", "declare-datatype"),
        (
            "(declare-datatypes ((D 0)) (((a) (b))))",
            "declare-datatypes",
        ),
        ("(assert (forall ((x (_ BitVec 3))) (= x x)))", "forall"),
        (
            "(define-fun-rec f ((x (_ BitVec 1))) (_ BitVec 1) (f x))",
            "define-fun-rec",
        ),
        ("(push 1)(assert true)", "push"),
        ("(pop 1)(assert true)", "pop"),
    ] {
        let text = query(body, "unknown");
        let error = match super::uf::run(&text, 4096) {
            Err(error) => error,
            Ok(report) => panic!("unsupported {name} produced {}", report.state),
        };
        let reason = format!("{error:?}");
        assert!(reason.contains(name), "expected {name}, got {reason}");
    }
}

#[test]
fn scalar_array_operator_names_decide_without_enabling_arrays() {
    for name in ["select", "|select|", "store", "|store|"] {
        let text = query(
            &format!(
                "(declare-fun {name} ((_ BitVec 2)) (_ BitVec 2))(assert (= ({name} #b01) #b10))"
            ),
            "sat",
        );
        assert_eq!(super::uf::run(&text, 4096).unwrap().state, "sat", "{name}");
    }
    for name in ["select", "store"] {
        let text = query(&format!("(declare-const x (_ BitVec 2))(define-fun {name} ((v (_ BitVec 2))) (_ BitVec 2) (bvnot v))(assert (= x #b01))(assert (= ({name} x) #b10))"), "sat");
        assert_eq!(super::uf::run(&text, 4096).unwrap().state, "sat", "{name}");
    }
    for declaration in [
        "(declare-fun select (Bool) Bool)",
        "(define-fun select ((x Bool)) Bool x)",
    ] {
        let text = query(
            &format!("{declaration}(assert (let ((select true)) (select false)))"),
            "unknown",
        );
        let error = super::uf::run(&text, 4096).unwrap_err();
        assert!(format!("{error:?}").contains("application of bound variable select"));
    }
}

#[test]
#[ignore]
fn export_hand_function_problems() {
    let output = std::path::PathBuf::from(std::env::var("UF_HAND_OUTPUT").expect("output path"));
    assert!(output.is_absolute());
    let mut output = std::io::BufWriter::new(std::fs::File::create(output).unwrap());
    for (index, (text, expected)) in hand_cases().into_iter().enumerate() {
        std::io::Write::write_fmt(
            &mut output,
            format_args!("{{\"index\":{index},\"expected\":\"{expected}\",\"text\":{text:?}}}\n"),
        )
        .unwrap();
    }
    std::io::Write::flush(&mut output).unwrap();
}
