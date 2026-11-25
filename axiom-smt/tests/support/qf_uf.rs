#![allow(
    dead_code,
    reason = "Shared QF_UF fixtures are consumed in different subsets by integration suites."
)]

use axiom_smt::reader::{ReadOutcome, SExpr, SExprReader};

pub const DECLARATIONS: &str = r#"
    (declare-sort U 0)(declare-sort V 0)(declare-sort W 0)
    (declare-const a U)(declare-const b U)(declare-const c U)(declare-const x U)
    (declare-const d V)(declare-const e V)(declare-const y V)(declare-const z V)
    (declare-const u0 W)(declare-const u1 W)
    (declare-const guard Bool)(declare-const aux Bool)
    (declare-fun h (Bool) W)(declare-fun unused (U) V)
    (define-fun chosen () Bool (= x c))
"#;

pub const ASSERTIONS: &[&str] = &[
    "(distinct a b c)",
    "(or (= x a) (= x b) (= x c))",
    "(or (and (= d y) (= y e)) (and (= d z) (= z e)))",
    "(= (h (and guard aux)) (ite (and guard aux) u0 u1))",
    "(distinct a b c)",
    "(or (= x c) (= a a))",
];

pub const MODEL_TERMS: &str = "a b c x d e y z u0 u1 guard aux (h true) (h false) (h (and guard aux)) (ite (and guard aux) u0 u1) (unused a) (unused b) (unused c) (unused x)";

pub fn assertions_script(assertions: &[&str]) -> String {
    assertions
        .iter()
        .map(|assertion| format!("(assert {assertion})"))
        .collect()
}

pub struct Transition {
    pub mutation: String,
    pub assertions: Vec<&'static str>,
    pub assumptions: &'static [&'static str],
    pub status: &'static str,
    pub symmetry: bool,
    pub learned: bool,
}

impl Transition {
    pub fn check(&self) -> String {
        format!("(check-sat-assuming ({}))", self.assumptions.join(" "))
    }

    pub fn fresh_script(&self) -> String {
        format!("{DECLARATIONS}{}", assertions_script(&self.assertions))
    }
}

pub fn transitions() -> Vec<Transition> {
    let base = |mutation: String, assumptions, status, symmetry| Transition {
        mutation,
        assertions: ASSERTIONS.to_vec(),
        assumptions,
        status,
        symmetry,
        learned: true,
    };
    let mut transitions = vec![
        base(
            format!("{DECLARATIONS}{}", assertions_script(ASSERTIONS)),
            &[][..],
            "sat",
            true,
        ),
        base(String::new(), &["guard", "aux"], "sat", true),
        base(String::new(), &["chosen", "guard", "aux"], "sat", false),
        base(
            String::new(),
            &["aux", "chosen", "guard", "chosen"],
            "sat",
            false,
        ),
        base(
            String::new(),
            &["(not chosen)", "guard", "(not aux)"],
            "sat",
            false,
        ),
        base(String::new(), &[], "sat", true),
        base(String::new(), &["guard", "(not guard)"], "unsat", true),
    ];
    let mut scoped = base(
        "(push 1)(assert (= x c))".into(),
        &["(not guard)"],
        "sat",
        false,
    );
    scoped.assertions.push("(= x c)");
    transitions.push(scoped);
    let mut conflict = base("(push 1)(assert (not (= d e)))".into(), &[], "unsat", false);
    conflict.assertions.extend(["(= x c)", "(not (= d e))"]);
    transitions.push(conflict);
    let mut popped = base("(pop 1)".into(), &[], "sat", false);
    popped.assertions.push("(= x c)");
    transitions.push(popped);
    transitions.push(base("(pop 1)".into(), &[], "sat", true));
    transitions.push(Transition {
        mutation: format!("(reset-assertions){DECLARATIONS}(assert (distinct d e))"),
        assertions: vec!["(distinct d e)"],
        assumptions: &["chosen", "(not guard)"],
        status: "sat",
        symmetry: false,
        learned: false,
    });
    let mut permuted = ASSERTIONS.to_vec();
    permuted.reverse();
    transitions.push(Transition {
        mutation: format!(
            "(reset-assertions){DECLARATIONS}{}",
            assertions_script(&permuted)
        ),
        assertions: permuted.clone(),
        assumptions: &[],
        status: "sat",
        symmetry: true,
        learned: true,
    });
    transitions.push(Transition {
        mutation: format!("(reset){DECLARATIONS}{}", assertions_script(&permuted)),
        assertions: permuted,
        assumptions: &["aux", "guard"],
        status: "sat",
        symmetry: true,
        learned: true,
    });
    transitions
}

pub fn forms(source: &str) -> Vec<SExpr> {
    let mut reader = SExprReader::new("qf-uf-transitions");
    reader.feed(source.as_bytes()).unwrap();
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader.next_form().unwrap() {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => return forms,
            ReadOutcome::NeedMore => panic!("finished reader needs input"),
        }
    }
}

pub fn stat(stats: &str, name: &str) -> u64 {
    let key = format!(":{name}");
    let mut fields = stats.split_whitespace();
    while let Some(field) = fields.next() {
        if field == key {
            return fields
                .next()
                .unwrap()
                .trim_end_matches(')')
                .parse()
                .unwrap();
        }
    }
    panic!("missing statistic {name}: {stats}");
}

pub fn assert_passes(stats: &str, transition: &Transition) {
    // BIND-INCUF-1: default now takes the checked route; symmetry follows the certify build.
    assert_eq!(stat(stats, "symmetry-clauses"), 0, "{stats}");
    assert_eq!(
        stat(stats, "learned-equalities") > 0,
        transition.learned,
        "{stats}"
    );
}
