//! Random formulas over the operators an orbit restriction supports, printed with the spellings
//! that the solver's symmetry detection folds.

pub(crate) struct Rng(u64);

impl Rng {
    pub(crate) fn new(seed: u64) -> Self {
        Rng(seed)
    }

    /// SplitMix64.
    pub(crate) fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub(crate) fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }

    pub(crate) fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }

    pub(crate) fn shuffle<T>(&mut self, items: &mut [T]) {
        for index in (1..items.len()).rev() {
            items.swap(index, self.below(index + 1));
        }
    }
}

pub(crate) const ORBIT: [&str; 3] = ["c0", "c1", "c2"];

pub(crate) const PRELUDE: &str = "(declare-sort U 0)(declare-const c0 U)(declare-const c1 U)\
    (declare-const c2 U)(declare-const x U)(declare-const p Bool)(declare-const q Bool)\
    (declare-fun f (Bool U) U)(declare-fun g (U) U)(declare-fun P (U) Bool)";

#[derive(Clone, Debug)]
pub(crate) enum Term {
    Member(usize),
    Fixed,
    G(Box<Term>),
    F(Box<Formula>, Box<Term>),
}

#[derive(Clone, Debug)]
pub(crate) enum Formula {
    Constant(bool),
    Atom(&'static str),
    P(Term),
    Equal(Term, Term),
    Distinct(Vec<Term>),
    Iff(Box<Formula>, Box<Formula>),
    Not(Box<Formula>),
    And(Vec<Formula>),
    Or(Vec<Formula>),
}

pub(crate) fn term(rng: &mut Rng, depth: usize) -> Term {
    if depth == 0 || rng.chance(45) {
        return if rng.chance(25) {
            Term::Fixed
        } else {
            Term::Member(rng.below(ORBIT.len()))
        };
    }
    if rng.chance(50) {
        Term::G(Box::new(term(rng, depth - 1)))
    } else {
        Term::F(
            Box::new(formula(rng, depth - 1)),
            Box::new(term(rng, depth - 1)),
        )
    }
}

pub(crate) fn formula(rng: &mut Rng, depth: usize) -> Formula {
    if depth == 0 || rng.chance(30) {
        return match rng.below(8) {
            0 => Formula::Constant(rng.chance(50)),
            1 => Formula::Atom(if rng.chance(50) { "p" } else { "q" }),
            2 | 3 => Formula::P(term(rng, depth.min(1))),
            4 => Formula::Distinct(
                (0..2 + rng.below(2))
                    .map(|_| term(rng, depth.min(1)))
                    .collect(),
            ),
            _ => Formula::Equal(term(rng, depth.min(1)), term(rng, depth.min(1))),
        };
    }
    let operands = |rng: &mut Rng| {
        (0..2 + rng.below(2))
            .map(|_| formula(rng, depth - 1))
            .collect::<Vec<_>>()
    };
    match rng.below(6) {
        0 => Formula::Not(Box::new(formula(rng, depth - 1))),
        1 => Formula::Iff(
            Box::new(formula(rng, depth - 1)),
            Box::new(formula(rng, depth - 1)),
        ),
        2 | 3 => Formula::And(operands(rng)),
        _ => Formula::Or(operands(rng)),
    }
}

/// Prints with orbit member `i` named `names[i]`; `folds` is the percentage of formulas wrapped
/// in a spelling that the solver folds back.
pub(crate) struct Printer<'a> {
    pub(crate) names: [&'a str; 3],
    pub(crate) rng: &'a mut Rng,
    pub(crate) folds: u64,
}

impl Printer<'_> {
    pub(crate) fn term(&mut self, term: &Term) -> String {
        match term {
            Term::Member(index) => self.names[*index].to_string(),
            Term::Fixed => "x".to_string(),
            Term::G(argument) => format!("(g {})", self.term(argument)),
            Term::F(condition, argument) => {
                format!("(f {} {})", self.formula(condition), self.term(argument))
            }
        }
    }

    fn operator(&mut self, head: &str, mut arguments: Vec<String>) -> String {
        self.rng.shuffle(&mut arguments);
        format!("({head} {})", arguments.join(" "))
    }

    /// The formula with its operands in a random order and without a fold at its root.
    pub(crate) fn plain(&mut self, formula: &Formula) -> String {
        match formula {
            Formula::Constant(value) => value.to_string(),
            Formula::Atom(name) => name.to_string(),
            Formula::P(argument) => format!("(P {})", self.term(argument)),
            Formula::Equal(left, right) => {
                let arguments = vec![self.term(left), self.term(right)];
                self.operator("=", arguments)
            }
            Formula::Distinct(terms) => {
                let arguments = terms.iter().map(|term| self.term(term)).collect();
                self.operator("distinct", arguments)
            }
            Formula::Iff(left, right) => {
                let arguments = vec![self.formula(left), self.formula(right)];
                self.operator("=", arguments)
            }
            Formula::Not(argument) => format!("(not {})", self.formula(argument)),
            Formula::And(operands) => {
                let arguments = operands
                    .iter()
                    .map(|operand| self.formula(operand))
                    .collect();
                self.operator("and", arguments)
            }
            Formula::Or(operands) => {
                let arguments = operands
                    .iter()
                    .map(|operand| self.formula(operand))
                    .collect();
                self.operator("or", arguments)
            }
        }
    }

    pub(crate) fn formula(&mut self, formula: &Formula) -> String {
        let plain = self.plain(formula);
        if !self.rng.chance(self.folds) {
            return plain;
        }
        match self.rng.below(14) {
            0 => format!("(not (not {plain}))"),
            1 => format!("(or false {plain})"),
            2 => format!("(and {plain} true)"),
            3 => format!("(or {plain} (not true))"),
            4 => format!("(= true {plain})"),
            5 => format!("(= (not {plain}) false)"),
            6 => format!("(distinct false {plain})"),
            7 => format!("(not (distinct {plain} true))"),
            8 => format!("(and {plain} {plain})"),
            9 => format!("(or {plain} (and q (not q)))"),
            10 => format!("(and (or (not p) p) {plain})"),
            11 => format!("(or (distinct p q {plain}) {plain})"),
            12 => format!("(= {plain} (= q q))"),
            _ => format!("(not (= (not {plain}) (= q q)))"),
        }
    }
}

/// Random assertions over [`PRELUDE`] that mention every orbit member.
pub(crate) fn folded_script(rng: &mut Rng) -> String {
    let mut script = format!("{PRELUDE}(assert (distinct c0 c1 c2))");
    for _ in 0..3 {
        let formula = formula(rng, 3);
        let mut printer = Printer {
            names: ORBIT,
            rng,
            folds: 40,
        };
        script.push_str(&format!("(assert {})", printer.formula(&formula)));
    }
    script
}

const PERMUTATIONS: [[usize; 3]; 6] = [
    [0, 1, 2],
    [1, 0, 2],
    [2, 1, 0],
    [0, 2, 1],
    [1, 2, 0],
    [2, 0, 1],
];

/// Assertions closed under every permutation of [`ORBIT`], each image spelled on its own, beside
/// a range root for `x` and one for `(g x)`; some roots are merged into a conjunction or a
/// negated disjunction.
pub(crate) fn symmetric_script(rng: &mut Rng, folds: u64) -> String {
    let bases = (0..1 + rng.below(3))
        .map(|_| formula(rng, 2))
        .collect::<Vec<_>>();
    let mut roots = Vec::new();
    for base in &bases {
        for permutation in PERMUTATIONS {
            let mut printer = Printer {
                names: permutation.map(|member| ORBIT[member]),
                rng,
                folds,
            };
            roots.push(printer.formula(base));
        }
    }
    for candidate in [Term::Fixed, Term::G(Box::new(Term::Fixed))] {
        let mut printer = Printer {
            names: ORBIT,
            rng,
            folds,
        };
        let leaves = (0..ORBIT.len())
            .map(|member| printer.formula(&Formula::Equal(candidate.clone(), Term::Member(member))))
            .collect();
        roots.push(printer.operator("or", leaves));
    }
    rng.shuffle(&mut roots);
    let mut script = String::from(PRELUDE);
    while let Some(root) = roots.pop() {
        let merged = match (roots.len() > 1).then(|| rng.below(6)) {
            Some(0) => format!("(and {root} {})", roots.pop().expect("a second root")),
            Some(1) => format!(
                "(not (or (not {root}) (not {})))",
                roots.pop().expect("a second root")
            ),
            _ => root,
        };
        script.push_str(&format!("(assert {merged})"));
    }
    script
}
