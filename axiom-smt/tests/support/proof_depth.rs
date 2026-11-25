pub const DEPTH: usize = 50_000;
pub const TEST_STACK_BYTES: usize = 8 * 1024 * 1024;

pub fn nested_not(leaf: &str) -> String {
    format!("{}{}{}", "(not ".repeat(DEPTH), leaf, ")".repeat(DEPTH))
}

pub fn sat_script() -> String {
    let term = nested_not("p");
    format!(
        "(set-option :produce-models true)(set-logic QF_UF)\
         (declare-const p Bool)(define-fun q () Bool {term})\
         (assert {term})(assert q)(check-sat)(get-model)(get-value ({term} q))"
    )
}

pub fn unsat_script() -> String {
    let term = nested_not("p");
    format!(
        "(set-logic QF_UF)(declare-const p Bool)\
         (assert {term})(assert (not p))(check-sat)"
    )
}

pub fn assert_sat_output(output: &[u8]) {
    let output = std::str::from_utf8(output).unwrap();
    assert!(output.starts_with("sat\n"));
    assert_eq!(output.matches("(define-fun |p| () Bool true)").count(), 1);
    assert_eq!(
        output.lines().last().unwrap(),
        format!("(({} true) (q true))", nested_not("p"))
    );
}
