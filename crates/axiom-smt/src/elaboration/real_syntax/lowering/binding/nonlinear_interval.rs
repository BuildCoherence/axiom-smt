use std::cmp::Ordering;

use rug::{ops::Pow, Rational};

use crate::certify::real_eval::{RealNode, RealNodeKind as K, RealRoot, RealSort};
use crate::check_control::CheckControl;
use crate::engine::num::univariate::{
    real_root_count, real_roots_in, square_free_decomposition, NumBudget,
};
use crate::exact::{
    polynomial::{PolyBudget, Polynomial},
    ExactInteger, ExactRational,
};

const BITS: u32 = 4096;
const DEGREE: u32 = 16;
const POLYNOMIAL_BUDGET: PolyBudget = PolyBudget::new(256, DEGREE, BITS as u64, 100_000);
const ROOT_BUDGET: NumBudget = NumBudget::new(DEGREE, BITS as u64, DEGREE + 1, 256);

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::elaboration::real_syntax) struct Bound {
    value: Rational,
    open: bool,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(in crate::elaboration::real_syntax) struct Interval {
    low: Option<Bound>,
    high: Option<Bound>,
}

impl Interval {
    fn point(value: Rational) -> Self {
        let bound = Some(Bound { value, open: false });
        Self {
            low: bound.clone(),
            high: bound,
        }
    }

    fn empty(&self) -> bool {
        matches!((&self.low, &self.high), (Some(a), Some(b))
            if a.value > b.value || (a.value == b.value && (a.open || b.open)))
    }

    fn singleton(&self) -> Option<&Rational> {
        match (&self.low, &self.high) {
            (Some(a), Some(b)) if a.value == b.value && !a.open && !b.open => Some(&a.value),
            _ => None,
        }
    }

    fn intersect(&self, other: &Self) -> Self {
        let pick = |a: &Option<Bound>, b: &Option<Bound>, lower: bool| match (a, b) {
            (Some(a), Some(b)) if a.value == b.value => Some(Bound {
                value: a.value.clone(),
                open: a.open || b.open,
            }),
            (Some(a), Some(b)) => Some(if (a.value > b.value) == lower { a } else { b }.clone()),
            (Some(a), None) | (None, Some(a)) => Some(a.clone()),
            _ => None,
        };
        Self {
            low: pick(&self.low, &other.low, true),
            high: pick(&self.high, &other.high, false),
        }
    }

    fn integer(mut self) -> Self {
        if let Some(a) = &mut self.low {
            let exact = a.value.is_integer();
            a.value = a.value.clone().ceil();
            if a.open && exact {
                a.value += 1;
            }
            a.open = false;
        }
        if let Some(a) = &mut self.high {
            let exact = a.value.is_integer();
            a.value = a.value.clone().floor();
            if a.open && exact {
                a.value -= 1;
            }
            a.open = false;
        }
        self
    }

    fn neg(&self) -> Self {
        let neg = |a: &Bound| Bound {
            value: -a.value.clone(),
            open: a.open,
        };
        Self {
            low: self.high.as_ref().map(neg),
            high: self.low.as_ref().map(neg),
        }
    }

    fn add(&self, other: &Self) -> Self {
        let add = |a: &Option<Bound>, b: &Option<Bound>| match (a, b) {
            (Some(a), Some(b)) => Some(Bound {
                value: Rational::from(&a.value + &b.value),
                open: a.open || b.open,
            }),
            _ => None,
        };
        Self {
            low: add(&self.low, &other.low),
            high: add(&self.high, &other.high),
        }
    }

    fn positive(&self) -> bool {
        self.low
            .as_ref()
            .is_some_and(|a| a.value > 0 || (a.value == 0 && a.open))
    }

    fn nonnegative(&self) -> bool {
        self.low.as_ref().is_some_and(|a| a.value >= 0)
    }

    fn reciprocal(&self) -> Option<Self> {
        if !self.positive() && !self.neg().positive() {
            return None;
        }
        let reciprocal = |a: &Option<Bound>| match a {
            None => Some(Bound {
                value: Rational::new(),
                open: true,
            }),
            Some(a) if a.value == 0 => None,
            Some(a) => Some(Bound {
                value: Rational::from(1) / &a.value,
                open: a.open,
            }),
        };
        Some(Self {
            low: reciprocal(&self.high),
            high: reciprocal(&self.low),
        })
    }

    fn mul(&self, other: &Self) -> Self {
        if self.singleton().is_some_and(|v| *v == 0) || other.singleton().is_some_and(|v| *v == 0) {
            return Self::point(Rational::new());
        }
        let mut ends = Vec::with_capacity(4);
        for (a, a_sign) in [(&self.low, -1i8), (&self.high, 1)] {
            for (b, b_sign) in [(&other.low, -1i8), (&other.high, 1)] {
                let sign = |v: &Option<Bound>, infinite: i8| {
                    v.as_ref().map_or(infinite, |v| v.value.cmp0() as i8)
                };
                let (sa, sb) = (sign(a, a_sign), sign(b, b_sign));
                let (infinity, value) = match (a, b) {
                    (Some(a), Some(b)) => (0, Rational::from(&a.value * &b.value)),
                    _ if sa == 0 || sb == 0 => (0, Rational::new()),
                    _ => (sa * sb, Rational::new()),
                };
                let closed_zero = (sa == 0 && a.as_ref().is_some_and(|v| !v.open))
                    || (sb == 0 && b.as_ref().is_some_and(|v| !v.open));
                let open = !closed_zero
                    && (a.as_ref().is_none_or(|v| v.open) || b.as_ref().is_none_or(|v| v.open));
                ends.push((infinity, value, open));
            }
        }
        ends.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
        let bound = |end: &(i8, Rational, bool)| {
            if end.0 == 0 {
                Some(Bound {
                    value: end.1.clone(),
                    open: ends
                        .iter()
                        .filter(|e| e.0 == 0 && e.1 == end.1)
                        .all(|e| e.2),
                })
            } else {
                None
            }
        };
        Self {
            low: bound(&ends[0]),
            high: bound(&ends[3]),
        }
    }

    fn power(&self, exponent: u32) -> Option<Self> {
        let power = |a: &Option<Bound>| -> Option<Option<Bound>> {
            Some(match a {
                Some(a) => {
                    if a.value.numer().significant_bits().saturating_mul(exponent) > BITS
                        || a.value.denom().significant_bits().saturating_mul(exponent) > BITS
                    {
                        return None;
                    }
                    Some(Bound {
                        value: a.value.clone().pow(exponent),
                        open: a.open,
                    })
                }
                None => None,
            })
        };
        if exponent == 0 {
            return Some(Self::point(Rational::from(1)));
        }
        if exponent % 2 == 1 || self.nonnegative() {
            return Some(Self {
                low: power(&self.low)?,
                high: power(&self.high)?,
            });
        }
        if self.neg().nonnegative() {
            return self.neg().power(exponent);
        }
        let high = match (power(&self.low)?, power(&self.high)?) {
            (Some(a), Some(b)) => Some(match a.value.cmp(&b.value) {
                Ordering::Greater => a,
                Ordering::Less => b,
                Ordering::Equal => Bound {
                    value: a.value,
                    open: a.open && b.open,
                },
            }),
            _ => None,
        };
        Some(Self {
            low: Some(Bound {
                value: Rational::new(),
                open: false,
            }),
            high,
        })
    }

    fn bounded(&self) -> bool {
        [&self.low, &self.high]
            .iter()
            .filter_map(|a| a.as_ref())
            .all(|a| {
                a.value.numer().significant_bits() <= BITS
                    && a.value.denom().significant_bits() <= BITS
            })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::elaboration::real_syntax) enum Domain {
    Number(Interval),
    Truth(Option<bool>),
    Empty,
    Polynomial(Polynomial<u32>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in crate::elaboration::real_syntax) enum Rule {
    Assertion(usize),
    Forward,
    Backward(usize),
    Polynomial,
    Univariate,
    Modular(u32),
    Substitute { equation: u32, variable: u32 },
    PolynomialBound(u32),
    PositiveSum { first: u32, second: u32 },
    PolynomialInequality { comparison: u32, variable: u32 },
}

impl Rule {
    fn intervals_only(self) -> bool {
        matches!(self, Self::Assertion(_) | Self::Forward | Self::Backward(_))
    }
}

#[derive(Clone, Debug)]
pub(in crate::elaboration::real_syntax) struct Split {
    pub midpoint: Rational,
    pub low: Vec<Step>,
    pub high: Vec<Step>,
}

#[derive(Clone, Debug)]
pub(in crate::elaboration::real_syntax) struct Step {
    pub node: u32,
    pub rule: Rule,
    pub value: Domain,
    pub split: Option<Box<Split>>,
}

impl Step {
    fn new(node: u32, rule: Rule, value: Domain) -> Self {
        Self {
            node,
            rule,
            value,
            split: None,
        }
    }

    pub(in crate::elaboration::real_syntax) fn split(
        node: u32,
        midpoint: Rational,
        low: Vec<Step>,
        high: Vec<Step>,
        value: Domain,
    ) -> Self {
        Self {
            node,
            rule: Rule::Forward,
            value,
            split: Some(Box::new(Split {
                midpoint,
                low,
                high,
            })),
        }
    }
}

#[derive(Clone)]
pub(in crate::elaboration::real_syntax) struct State<'a> {
    control: &'a CheckControl,
    nodes: &'a [RealNode],
    roots: &'a [RealRoot],
    domains: Vec<Domain>,
    live: Vec<bool>,
    symbols: std::collections::HashMap<u32, usize>,
    polynomials: Vec<Option<Polynomial<u32>>>,
    univariate: Vec<Option<Interval>>,
    polynomials_prepared: bool,
}

impl<'a> State<'a> {
    pub fn new(
        nodes: &'a [RealNode],
        roots: &'a [RealRoot],
        control: &'a CheckControl,
    ) -> Option<Self> {
        let mut state = Self::new_intervals(nodes, roots, control)?;
        state.prepare_polynomials()?;
        Some(state)
    }

    pub fn new_intervals(
        nodes: &'a [RealNode],
        roots: &'a [RealRoot],
        control: &'a CheckControl,
    ) -> Option<Self> {
        for (id, node) in nodes.iter().enumerate() {
            control.poll().ok()?;
            if node.args.iter().any(|&child| child as usize >= id) {
                return None;
            }
        }
        if roots.iter().any(|root| root.node as usize >= nodes.len()) {
            return None;
        }
        let mut live = vec![false; nodes.len()];
        for root in roots {
            live[root.node as usize] = true;
        }
        for id in (0..nodes.len()).rev() {
            control.poll().ok()?;
            if live[id] {
                for &child in &nodes[id].args {
                    live[child as usize] = true;
                }
            }
        }
        let mut symbols = std::collections::HashMap::new();
        for (id, node) in nodes.iter().enumerate() {
            if live[id] {
                if let K::Variable(symbol) = node.kind {
                    symbols.entry(symbol).or_insert(id);
                }
            }
        }
        Some(Self {
            control,
            nodes,
            roots,
            live,
            symbols,
            polynomials: vec![None; nodes.len()],
            univariate: vec![None; nodes.len()],
            polynomials_prepared: false,
            domains: nodes
                .iter()
                .map(|node| {
                    if node.sort == RealSort::Boolean {
                        Domain::Truth(None)
                    } else {
                        Domain::Number(Interval::default())
                    }
                })
                .collect(),
        })
    }

    pub fn prepare_polynomials(&mut self) -> Option<()> {
        if self.polynomials_prepared {
            return Some(());
        }
        let polynomials = polynomials(self.nodes, &self.live, None, self.control)?;
        let univariate = self
            .nodes
            .iter()
            .zip(&polynomials)
            .map(|(node, polynomial)| {
                if node.sort != RealSort::Boolean {
                    return None;
                }
                univariate_sign(polynomial.as_ref()?, self.control)
            })
            .collect();
        self.control.poll().ok()?;
        self.polynomials = polynomials;
        self.univariate = univariate;
        self.polynomials_prepared = true;
        Some(())
    }

    pub fn polynomial_variables(&self, id: usize) -> Vec<u32> {
        self.polynomials[id].as_ref().map_or_else(Vec::new, |p| {
            p.variables()
                .iter()
                .filter_map(|symbol| self.symbols.get(symbol).map(|&node| node as u32))
                .collect()
        })
    }

    pub fn polynomial_degree(&self, id: usize) -> u32 {
        self.polynomials
            .get(id)
            .and_then(|p| p.as_ref())
            .map_or(0, |p| p.total_degree())
    }

    pub fn equations(&self) -> Vec<(u32, u32)> {
        let mut linear = Vec::new();
        let mut nonlinear = Vec::new();
        for (id, node) in self.nodes.iter().enumerate() {
            if node.kind != K::Equal || self.truth(id) != Some(true) {
                continue;
            }
            let Some(polynomial) = &self.polynomials[id] else {
                continue;
            };
            let variables = polynomial.variables();
            let univariate = variables.len() == 1;
            for variable in variables {
                if self.replacement(id, variable).is_some() {
                    linear.push((id as u32, variable));
                } else if univariate
                    && self
                        .univariate_divisor(id, variable, self.control)
                        .is_some()
                {
                    nonlinear.push((id as u32, variable));
                }
            }
        }
        if nonlinear.is_empty() {
            return linear;
        }
        // The producer processes a variable once: retain every existing linear
        // choice before admitting a remainder that may leave that variable live.
        let eliminated: std::collections::BTreeSet<_> =
            linear.iter().map(|&(_, variable)| variable).collect();
        linear.extend(
            nonlinear
                .into_iter()
                .filter(|&(_, variable)| !eliminated.contains(&variable)),
        );
        linear
    }

    fn replacement(&self, equation: usize, variable: u32) -> Option<Polynomial<u32>> {
        if self.nodes.get(equation)?.kind != K::Equal || self.truth(equation) != Some(true) {
            return None;
        }
        let p = self.polynomials[equation].as_ref()?;
        let mut coefficient = None;
        let mut rest = Vec::new();
        for (a, monomial) in p.terms() {
            if monomial.iter().any(|(symbol, _)| *symbol == variable) {
                if monomial != [(variable, 1)] {
                    return None;
                }
                coefficient = Some(a.clone());
            } else {
                rest.push((a.clone(), monomial.to_vec()));
            }
        }
        let factor = ExactRational::from_integer(ExactInteger::from(-1))
            .div(&coefficient?)
            .ok()?;
        Polynomial::from_terms(&rest, &POLYNOMIAL_BUDGET, self.control)
            .ok()?
            .scale(&factor, &POLYNOMIAL_BUDGET, self.control)
            .ok()
    }

    fn univariate_divisor(
        &self,
        equation: usize,
        variable: u32,
        control: &CheckControl,
    ) -> Option<Polynomial<u32>> {
        if self.nodes.get(equation)?.kind != K::Equal || self.truth(equation) != Some(true) {
            return None;
        }
        let polynomial = self.polynomials.get(equation)?.as_ref()?;
        if polynomial.variables() != [variable] || polynomial.degree_in(variable) < 2 {
            return None;
        }
        let view = polynomial
            .view(variable, &POLYNOMIAL_BUDGET, control)
            .ok()?;
        let leading = view.leading_coefficient()?.constant_value()?;
        let inverse = ExactRational::from_integer(ExactInteger::from(1))
            .div(&leading)
            .ok()?;
        polynomial.scale(&inverse, &POLYNOMIAL_BUDGET, control).ok()
    }

    fn substitute(
        &self,
        id: usize,
        equation: u32,
        variable: u32,
        control: &CheckControl,
    ) -> Option<Polynomial<u32>> {
        let original = self.polynomials.get(id)?.as_ref()?;
        if original.degree_in(variable) == 0 {
            return None;
        }
        let Some(replacement) = self.replacement(equation as usize, variable) else {
            let divisor = self.univariate_divisor(equation as usize, variable, control)?;
            if original.degree_in(variable) < divisor.degree_in(variable) {
                return None;
            }
            let (quotient, remainder, _) = original
                .pseudo_division(&divisor, variable, &POLYNOMIAL_BUDGET, control)
                .ok()?;
            // The divisor is monic, so pseudo-division has no residual scale.
            // Verify the exact value identity before using its checked zero set.
            let identity = quotient
                .multiply(&divisor, &POLYNOMIAL_BUDGET, control)
                .ok()?
                .add(&remainder, &POLYNOMIAL_BUDGET, control)
                .ok()?;
            if identity != *original {
                return None;
            }
            return (remainder != *original).then_some(remainder);
        };
        let view = original.view(variable, &POLYNOMIAL_BUDGET, control).ok()?;
        let mut value = Polynomial::from_terms(&[], &POLYNOMIAL_BUDGET, control).ok()?;
        for (exponent, coefficient) in view.coefficients() {
            let power = replacement
                .power(*exponent, &POLYNOMIAL_BUDGET, control)
                .ok()?;
            value = value
                .add(
                    &coefficient
                        .multiply(&power, &POLYNOMIAL_BUDGET, control)
                        .ok()?,
                    &POLYNOMIAL_BUDGET,
                    control,
                )
                .ok()?;
        }
        (value != *original).then_some(value)
    }

    fn polynomial_interval(
        &self,
        polynomial: &Polynomial<u32>,
        omit: Option<u32>,
    ) -> Option<Interval> {
        let mut value = Interval::point(Rational::new());
        let mut quadratics = std::collections::BTreeMap::<u32, (Rational, Rational)>::new();
        for (coefficient, monomial) in polynomial.terms() {
            let coefficient = coefficient.to_rug();
            if let [(symbol, exponent)] = monomial {
                if omit == Some(*symbol) {
                    continue;
                }
                if *exponent <= 2 {
                    let entry = quadratics.entry(*symbol).or_default();
                    if *exponent == 2 {
                        entry.0 += coefficient;
                    } else {
                        entry.1 += coefficient;
                    }
                    continue;
                }
            }
            let mut term = Interval::point(coefficient);
            for (symbol, exponent) in monomial {
                term = term.mul(&self.number(*self.symbols.get(symbol)?)?.power(*exponent)?);
                if !term.bounded() {
                    return None;
                }
            }
            value = value.add(&term);
            if !value.bounded() {
                return None;
            }
        }
        for (symbol, (a, b)) in quadratics {
            let x = self.number(*self.symbols.get(&symbol)?)?;
            let term = if a == 0 {
                x.mul(&Interval::point(b))
            } else {
                let shift = b.clone() / (a.clone() * 2);
                let square = x.add(&Interval::point(shift)).power(2)?;
                square
                    .mul(&Interval::point(a.clone()))
                    .add(&Interval::point(-b.clone() * b / (a * 4)))
            };
            value = value.add(&term);
            if !value.bounded() {
                return None;
            }
        }
        Some(value)
    }

    fn polynomial_forward(&self, id: usize) -> Option<Domain> {
        let p = self.polynomials[id].as_ref()?;
        let mut value = self.polynomial_interval(p, None)?;
        if let Some(quadratic) = self.quadratic_interval(p) {
            value = value.intersect(&quadratic);
        }
        if let Some(squares) = self.higher_square_interval(p) {
            value = value.intersect(&squares);
        }
        if self.nodes[id].sort != RealSort::Boolean {
            return Some(Domain::Number(value));
        }
        self.sign_truth(id, &value)
    }

    fn quadratic_interval(&self, polynomial: &Polynomial<u32>) -> Option<Interval> {
        const MAX_VARIABLES: usize = 8;
        if polynomial.total_degree() != 2
            || !polynomial.terms().any(|(_, monomial)| monomial.len() == 2)
            || !polynomial
                .terms()
                .any(|(_, monomial)| matches!(monomial, [(_, 2)]))
        {
            return None;
        }
        let variables = polynomial.variables();
        if variables.len() > MAX_VARIABLES {
            return None;
        }
        let one = ExactRational::from_integer(ExactInteger::from(1));
        let two = ExactRational::from_integer(ExactInteger::from(2));
        let mut remainder = polynomial.clone();
        let mut value = Interval::point(Rational::new());
        let mut completed = false;
        for symbol in variables {
            self.control.poll().ok()?;
            let Some((diagonal, _)) = remainder.terms().find(|(_, m)| *m == [(symbol, 2)]) else {
                continue;
            };
            let diagonal = diagonal.clone();
            let divisor = diagonal.mul(&two);
            let mut terms = vec![(one.clone(), vec![(symbol, 1)])];
            for (coefficient, monomial) in remainder.terms() {
                self.control.poll().ok()?;
                if monomial.contains(&(symbol, 1)) {
                    terms.push((
                        coefficient.div(&divisor).ok()?,
                        monomial
                            .iter()
                            .copied()
                            .filter(|(v, _)| *v != symbol)
                            .collect(),
                    ));
                }
            }
            let form = Polynomial::from_terms(&terms, &POLYNOMIAL_BUDGET, self.control).ok()?;
            let square = form
                .power(2, &POLYNOMIAL_BUDGET, self.control)
                .ok()?
                .scale(&diagonal, &POLYNOMIAL_BUDGET, self.control)
                .ok()?;
            remainder = remainder
                .subtract(&square, &POLYNOMIAL_BUDGET, self.control)
                .ok()?;
            let interval = self
                .polynomial_interval(&form, None)?
                .power(2)?
                .mul(&Interval::point(diagonal.to_rug()));
            value = value.add(&interval);
            if !value.bounded() {
                return None;
            }
            completed = true;
        }
        if !completed {
            return None;
        }
        value = value.add(&self.polynomial_interval(&remainder, None)?);
        value.bounded().then_some(value)
    }

    fn higher_square_interval(&self, polynomial: &Polynomial<u32>) -> Option<Interval> {
        const MAX_VARIABLES: usize = 8;
        const MAX_PIVOTS: usize = 8;
        if !(3..=DEGREE).contains(&polynomial.total_degree()) || polynomial.term_count() < 2 {
            return None;
        }
        let variables = polynomial.variables();
        if !(2..=MAX_VARIABLES).contains(&variables.len()) {
            return None;
        }
        let key = |monomial: &[(u32, u32)]| -> Option<(u32, Vec<u32>)> {
            let mut exponents = vec![0; variables.len()];
            let mut degree = 0;
            for &(symbol, exponent) in monomial {
                self.control.poll().ok()?;
                exponents[variables.binary_search(&symbol).ok()?] = exponent;
                degree += exponent;
            }
            Some((degree, exponents))
        };
        let one = ExactRational::from_integer(ExactInteger::from(1));
        let two = ExactRational::from_integer(ExactInteger::from(2));
        let mut remainder = polynomial.clone();
        let mut value = Interval::point(Rational::new());
        let mut completed = false;
        for _ in 0..MAX_PIVOTS {
            self.control.poll().ok()?;
            let mut pivot = None;
            let mut pivot_key = None;
            for (coefficient, monomial) in remainder.terms() {
                self.control.poll().ok()?;
                if monomial.is_empty() || monomial.iter().any(|(_, exponent)| exponent % 2 != 0) {
                    continue;
                }
                let candidate = key(monomial)?;
                if pivot_key
                    .as_ref()
                    .is_none_or(|previous| candidate > *previous)
                {
                    pivot = Some((coefficient, monomial));
                    pivot_key = Some(candidate);
                }
            }
            let Some((coefficient, monomial)) = pivot else {
                break;
            };
            let coefficient = coefficient.clone();
            let root: Vec<_> = monomial
                .iter()
                .map(|&(symbol, exponent)| (symbol, exponent / 2))
                .collect();
            let root_key = key(&root)?;
            let divisor = coefficient.mul(&two);
            let mut terms = vec![(one.clone(), root.clone())];
            for (cross, monomial) in remainder.terms() {
                self.control.poll().ok()?;
                let mut quotient = monomial.to_vec();
                let mut divisible = true;
                for &(symbol, exponent) in &root {
                    self.control.poll().ok()?;
                    let Ok(index) =
                        quotient.binary_search_by_key(&symbol, |&(variable, _)| variable)
                    else {
                        divisible = false;
                        break;
                    };
                    if quotient[index].1 < exponent {
                        divisible = false;
                        break;
                    }
                    quotient[index].1 -= exponent;
                }
                if divisible {
                    quotient.retain(|(_, exponent)| *exponent != 0);
                    // Quotients precede the pivot in a multiplicative monomial order.
                    if key(&quotient)? < root_key {
                        terms.push((cross.div(&divisor).ok()?, quotient));
                    }
                }
            }
            let form = Polynomial::from_terms(&terms, &POLYNOMIAL_BUDGET, self.control).ok()?;
            let square = form
                .power(2, &POLYNOMIAL_BUDGET, self.control)
                .ok()?
                .scale(&coefficient, &POLYNOMIAL_BUDGET, self.control)
                .ok()?;
            remainder = remainder
                .subtract(&square, &POLYNOMIAL_BUDGET, self.control)
                .ok()?;
            value = value.add(
                &self
                    .polynomial_interval(&form, None)?
                    .power(2)?
                    .mul(&Interval::point(coefficient.to_rug())),
            );
            if !value.bounded() {
                return None;
            }
            completed = true;
        }
        if !completed {
            return None;
        }
        value = value.add(&self.polynomial_interval(&remainder, None)?);
        value.bounded().then_some(value)
    }

    fn modular(&self, id: usize, modulus: u32) -> Option<Domain> {
        if !(2..=16).contains(&modulus) || !matches!(self.nodes[id].kind, K::Equal | K::Distinct) {
            return None;
        }
        let truth = self.nodes[id].kind == K::Distinct;
        if self.truth(id) == Some(truth) {
            return None;
        }
        let p = self.polynomials[id].as_ref()?;
        if p.variables().iter().any(|symbol| {
            self.symbols
                .get(symbol)
                .is_none_or(|&id| self.nodes[id].sort != RealSort::Int)
        }) {
            return None;
        }
        let combine = |a: u32, b: u32, multiply: bool| {
            let mut result = 0u32;
            for x in 0..modulus {
                for y in 0..modulus {
                    if (a >> x) & (b >> y) & 1 != 0 {
                        result |= 1 << (if multiply { x * y } else { x + y } % modulus);
                    }
                }
            }
            result
        };
        let mut residues = 1u32;
        for (coefficient, monomial) in p.terms() {
            self.control.poll().ok()?;
            if coefficient.denominator() != ExactInteger::from(1) {
                return None;
            }
            let residue = coefficient
                .numerator()
                .to_rug()
                .modulo(&rug::Integer::from(modulus))
                .to_u32_wrapping();
            let mut term = 1 << residue;
            for (_, exponent) in monomial {
                let mut powers = 0u32;
                for base in 0..modulus {
                    let mut power = 1;
                    for _ in 0..*exponent {
                        power = power * base % modulus;
                    }
                    powers |= 1 << power;
                }
                term = combine(term, powers, true);
            }
            residues = combine(residues, term, false);
        }
        (residues & 1 == 0).then_some(Domain::Truth(Some(truth)))
    }

    fn sign_truth(&self, id: usize, value: &Interval) -> Option<Domain> {
        let zero = Rational::new();
        let is_zero = value.singleton() == Some(&zero);
        let nonzero = value.positive() || value.neg().positive();
        let value = match self.nodes[id].kind {
            K::Equal | K::Distinct if is_zero || nonzero => {
                is_zero == (self.nodes[id].kind == K::Equal)
            }
            K::LessThan if value.neg().positive() => true,
            K::LessThan if value.nonnegative() => false,
            K::LessEqual if value.neg().nonnegative() => true,
            K::LessEqual if value.positive() => false,
            K::GreaterThan if value.positive() => true,
            K::GreaterThan if value.neg().nonnegative() => false,
            K::GreaterEqual if value.nonnegative() => true,
            K::GreaterEqual if value.neg().positive() => false,
            _ => return None,
        };
        Some(Domain::Truth(Some(value)))
    }

    fn univariate_truth(&self, id: usize) -> Option<Domain> {
        if let Some(value) = self.univariate[id].as_ref() {
            if let Some(truth) = self.sign_truth(id, value) {
                return Some(truth);
            }
        }
        let node = &self.nodes[id];
        if node.sort != RealSort::Boolean || node.args.len() != 2 {
            return None;
        }
        let polynomial = self.polynomials[id].as_ref()?;
        if !(3..=DEGREE).contains(&polynomial.total_degree()) {
            return None;
        }
        let variables = polynomial.variables();
        let &[symbol] = variables.as_slice() else {
            return None;
        };
        let domain = self.number(*self.symbols.get(&symbol)?)?;
        let (Some(low), Some(high)) = (&domain.low, &domain.high) else {
            return None;
        };
        if low.value >= high.value {
            return None;
        }
        let exact = |value: &Rational| {
            ExactRational::new(
                ExactInteger::from_rug(value.numer().clone()),
                ExactInteger::from_rug(value.denom().clone()),
            )
            .ok()
        };
        let lower = exact(&low.value)?;
        let upper = exact(&high.value)?;
        let primitive = polynomial
            .primitive_form(&POLYNOMIAL_BUDGET, self.control)
            .ok()?;
        // The counter excludes the lower endpoint and includes the upper endpoint.
        if real_roots_in(
            self.control,
            &ROOT_BUDGET,
            primitive.primitive(),
            &lower,
            &upper,
        )
        .ok()?
            != 0
        {
            return None;
        }
        let mut assignment = std::collections::BTreeMap::from([(symbol, upper)]);
        let sign = polynomial
            .evaluate(&assignment, &POLYNOMIAL_BUDGET, self.control)
            .ok()?
            .numerator()
            .sign();
        if sign == 0 {
            return None;
        }
        let strict = if low.open {
            true
        } else {
            assignment.insert(symbol, lower);
            let lower_sign = polynomial
                .evaluate(&assignment, &POLYNOMIAL_BUDGET, self.control)
                .ok()?
                .numerator()
                .sign();
            if lower_sign != 0 && lower_sign != sign {
                return None;
            }
            lower_sign != 0
        };
        self.control.poll().ok()?;
        let zero = Some(Bound {
            value: Rational::new(),
            open: strict,
        });
        self.sign_truth(
            id,
            &if sign > 0 {
                Interval {
                    low: zero,
                    high: None,
                }
            } else {
                Interval {
                    low: None,
                    high: zero,
                }
            },
        )
    }

    fn polynomial_bound(&self, id: usize, variable: u32) -> Option<Domain> {
        let K::Variable(symbol) = self.nodes.get(variable as usize)?.kind else {
            return None;
        };
        let p = self.polynomials[id].as_ref()?;
        let truth = self.truth(id)?;
        let mut coefficient = Rational::new();
        for (a, monomial) in p.terms() {
            if monomial.iter().any(|(v, _)| *v == symbol) {
                if monomial != [(symbol, 1)] {
                    return None;
                }
                coefficient += a.to_rug();
            }
        }
        if coefficient == 0 {
            return None;
        }
        let target = match self.nodes[id].kind {
            K::Equal | K::Distinct if truth == (self.nodes[id].kind == K::Equal) => {
                Interval::point(Rational::new())
            }
            kind @ (K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual) => {
                let less = matches!(kind, K::LessThan | K::LessEqual);
                let strict = truth == matches!(kind, K::LessThan | K::GreaterThan);
                let zero = Some(Bound {
                    value: Rational::new(),
                    open: strict,
                });
                if less == truth {
                    Interval {
                        low: None,
                        high: zero,
                    }
                } else {
                    Interval {
                        low: zero,
                        high: None,
                    }
                }
            }
            _ => return None,
        };
        Some(Domain::Number(
            target
                .add(&self.polynomial_interval(p, Some(symbol))?.neg())
                .mul(&Interval::point(Rational::from(1) / coefficient)),
        ))
    }

    /// A true comparison oriented to a nonnegative polynomial, with its strictness.
    fn positive_factor(&self, id: u32) -> Option<(Polynomial<u32>, bool)> {
        let node = self.nodes.get(id as usize)?;
        if !self.live.get(id as usize).copied()? {
            return None;
        }
        if node.sort != RealSort::Boolean || node.args.len() != 2 {
            return None;
        }
        let truth = self.truth(id as usize)?;
        let polynomial = self.polynomials.get(id as usize)?.as_ref()?;
        Some(match (node.kind, truth) {
            (K::GreaterThan, true) | (K::LessEqual, false) => (polynomial.clone(), true),
            (K::GreaterEqual, true) | (K::LessThan, false) => (polynomial.clone(), false),
            (K::LessThan, true) | (K::GreaterEqual, false) => (polynomial.negate(), true),
            (K::LessEqual, true) | (K::GreaterThan, false) => (polynomial.negate(), false),
            _ => return None,
        })
    }

    /// Cheap producer selection; the rule independently rechecks the complete identity.
    pub fn positive_sum_numeric_target(
        &self,
        targets: &[u32],
        first: u32,
        second: u32,
        control: &CheckControl,
    ) -> Option<u32> {
        let (a, a_strict) = self.positive_factor(first)?;
        let (b, b_strict) = self.positive_factor(second)?;
        let sum = a.add(&b, &POLYNOMIAL_BUDGET, control).ok()?;
        if sum.is_zero() {
            return None;
        }
        let negative = sum.negate();
        for &target in targets {
            control.poll().ok()?;
            let id = target as usize;
            let Some(polynomial) = self.polynomials.get(id).and_then(Option::as_ref) else {
                continue;
            };
            let bound = Some(Bound {
                value: Rational::new(),
                open: a_strict || b_strict,
            });
            let value = if polynomial == &sum {
                Interval {
                    low: bound,
                    high: None,
                }
            } else if polynomial == &negative {
                Interval {
                    low: None,
                    high: bound,
                }
            } else {
                continue;
            };
            if self
                .intersect(id, Domain::Number(value))
                .is_some_and(|value| Some(&value) != self.domain(id))
            {
                return Some(target);
            }
        }
        None
    }

    /// The target's identity and every factor's sign are re-derived from checked state.
    fn positive_sum(&self, target: usize, first: u32, second: u32) -> Option<Domain> {
        let (a, a_strict) = self.positive_factor(first)?;
        let (b, b_strict) = self.positive_factor(second)?;
        let sum = a.add(&b, &POLYNOMIAL_BUDGET, self.control).ok()?;
        if sum.is_zero() {
            return None;
        }
        let node = &self.nodes[target];
        match node.sort {
            RealSort::Boolean
                if node.args.len() == 2
                    && matches!(
                        node.kind,
                        K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual
                    ) => {}
            RealSort::Real | RealSort::Int => {}
            _ => return None,
        }
        let target_polynomial = self.polynomials.get(target)?.as_ref()?;
        let variable = sum
            .variables()
            .first()
            .copied()
            .or_else(|| target_polynomial.variables().first().copied())
            .unwrap_or(0);
        let quotient = target_polynomial
            .exact_division(&sum, variable, &POLYNOMIAL_BUDGET, self.control)
            .ok()?;
        let product = quotient
            .multiply(&sum, &POLYNOMIAL_BUDGET, self.control)
            .ok()?;
        if !product
            .subtract(target_polynomial, &POLYNOMIAL_BUDGET, self.control)
            .ok()?
            .is_zero()
        {
            return None;
        }
        let multiplier = self.polynomial_interval(&quotient, None)?;
        let zero = |open: bool| Bound {
            value: Rational::new(),
            open,
        };
        let value = if a_strict || b_strict {
            if multiplier.positive() {
                Interval {
                    low: Some(zero(true)),
                    high: None,
                }
            } else if multiplier.nonnegative() {
                Interval {
                    low: Some(zero(false)),
                    high: None,
                }
            } else if multiplier.neg().positive() {
                Interval {
                    low: None,
                    high: Some(zero(true)),
                }
            } else if multiplier.neg().nonnegative() {
                Interval {
                    low: None,
                    high: Some(zero(false)),
                }
            } else {
                return None;
            }
        } else if multiplier.nonnegative() {
            Interval {
                low: Some(zero(false)),
                high: None,
            }
        } else if multiplier.neg().nonnegative() {
            Interval {
                low: None,
                high: Some(zero(false)),
            }
        } else {
            return None;
        };
        if node.sort == RealSort::Boolean {
            self.sign_truth(target, &value)
        } else {
            Some(Domain::Number(value))
        }
    }

    fn polynomial_inequality(
        &self,
        target: usize,
        comparison: u32,
        variable: u32,
    ) -> Option<Domain> {
        let K::Variable(symbol) = self.nodes.get(variable as usize)?.kind else {
            return None;
        };
        let node = self.nodes.get(target)?;
        if node.args.len() != 2
            || !matches!(
                node.kind,
                K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual
            )
        {
            return None;
        }
        let (source, strict) = self.positive_factor(comparison)?;
        let source_view = source.view(symbol, &POLYNOMIAL_BUDGET, self.control).ok()?;
        let target_polynomial = self.polynomials.get(target)?.as_ref()?;
        let target_view = target_polynomial
            .view(symbol, &POLYNOMIAL_BUDGET, self.control)
            .ok()?;
        if source_view.degree() != 1 || target_view.degree() != 1 {
            return None;
        }
        let (_, coefficient) = source_view
            .coefficients()
            .iter()
            .find(|(degree, _)| *degree == 1)?;
        let mut terms = coefficient.terms();
        let (coefficient, monomial) = terms.next()?;
        if !monomial.is_empty() || terms.next().is_some() || coefficient.numerator().is_zero() {
            return None;
        }
        let (_, numerator) = target_view
            .coefficients()
            .iter()
            .find(|(degree, _)| *degree == 1)?;
        let scale = ExactRational::from_integer(ExactInteger::from(1))
            .div(coefficient)
            .ok()?;
        let quotient = numerator
            .scale(&scale, &POLYNOMIAL_BUDGET, self.control)
            .ok()?;
        let product = quotient
            .multiply(&source, &POLYNOMIAL_BUDGET, self.control)
            .ok()?;
        let remainder = target_polynomial
            .subtract(&product, &POLYNOMIAL_BUDGET, self.control)
            .ok()?;
        if !product
            .add(&remainder, &POLYNOMIAL_BUDGET, self.control)
            .ok()?
            .subtract(target_polynomial, &POLYNOMIAL_BUDGET, self.control)
            .ok()?
            .is_zero()
        {
            return None;
        }
        let source_interval = Interval {
            low: Some(Bound {
                value: Rational::new(),
                open: strict,
            }),
            high: None,
        };
        let value = source_interval
            .mul(&self.polynomial_interval(&quotient, None)?)
            .add(&self.polynomial_interval(&remainder, None)?);
        if !value.bounded() {
            return None;
        }
        self.control.poll().ok()?;
        self.sign_truth(target, &value)
    }

    fn number(&self, id: usize) -> Option<&Interval> {
        match self.domain(id)? {
            Domain::Number(v) => Some(v),
            _ => None,
        }
    }

    fn truth(&self, id: usize) -> Option<bool> {
        match self.domain(id)? {
            Domain::Truth(v) => *v,
            _ => None,
        }
    }

    fn target(&self, id: usize) -> Option<usize> {
        if !self.live.get(id).copied()? {
            return None;
        }
        Some(match self.nodes[id].kind {
            K::Variable(symbol) => *self.symbols.get(&symbol)?,
            _ => id,
        })
    }

    fn domain(&self, id: usize) -> Option<&Domain> {
        self.domains.get(self.target(id)?)
    }

    pub fn with_control<'b>(self, control: &'b CheckControl) -> State<'b>
    where
        'a: 'b,
    {
        State { control, ..self }
    }

    pub fn domain_clone(&self, node: u32) -> Option<Domain> {
        self.domain(node as usize).cloned()
    }

    /// Canonical variable domains, unbounded first, for branch-and-bound.
    pub fn split_candidates(&self, limit: usize) -> Vec<(u32, Rational)> {
        let mut candidates: Vec<(u32, Rational)> = self
            .symbols
            .values()
            .filter_map(|&id| {
                let Domain::Number(interval) = self.domains.get(id)? else {
                    return None;
                };
                let midpoint = match (&interval.low, &interval.high) {
                    (Some(low), Some(high)) => {
                        if low.value >= high.value {
                            return None;
                        }
                        (low.value.clone() + high.value.clone()) / Rational::from(2)
                    }
                    (Some(low), None) => low.value.clone() + Rational::from(1),
                    (None, Some(high)) => high.value.clone() - Rational::from(1),
                    (None, None) => Rational::from(0),
                };
                Some((id as u32, midpoint))
            })
            .collect();
        candidates.sort_by(|a, b| {
            let rank = |candidate: &(u32, Rational)| match self.domains.get(candidate.0 as usize) {
                Some(Domain::Number(interval))
                    if interval.low.is_some() && interval.high.is_some() =>
                {
                    1
                }
                _ => 0,
            };
            let width = |candidate: &(u32, Rational)| {
                let interval = match self.domains.get(candidate.0 as usize) {
                    Some(Domain::Number(interval)) => interval,
                    _ => return Rational::from(0),
                };
                match (&interval.low, &interval.high) {
                    (Some(low), Some(high)) => high.value.clone() - low.value.clone(),
                    _ => Rational::from(0),
                }
            };
            rank(a)
                .cmp(&rank(b))
                .then(
                    width(b)
                        .partial_cmp(&width(a))
                        .unwrap_or(std::cmp::Ordering::Equal),
                )
                .then(a.0.cmp(&b.0))
        });
        candidates.truncate(limit);
        candidates
    }

    pub fn split_intervals(&self, node: u32, midpoint: &Rational) -> (Interval, Interval) {
        let current = match self.domains.get(node as usize) {
            Some(Domain::Number(interval)) => interval.clone(),
            _ => Interval::default(),
        };
        (
            Interval {
                low: current.low,
                high: Some(Bound {
                    value: midpoint.clone(),
                    open: true,
                }),
            },
            Interval {
                low: Some(Bound {
                    value: midpoint.clone(),
                    open: false,
                }),
                high: current.high,
            },
        )
    }

    /// Intersect a canonical variable domain with `interval`. Returns false
    /// when the intersection is empty (including integer rounding).
    pub fn restrict(&mut self, node: u32, interval: Interval) -> bool {
        let id = node as usize;
        let Domain::Number(current) = &self.domains[id] else {
            return false;
        };
        let mut value = current.intersect(&interval);
        if self.nodes[id].sort == RealSort::Int {
            value = value.integer();
        }
        if value.empty() {
            self.domains[id] = Domain::Empty;
            return false;
        }
        self.domains[id] = Domain::Number(value);
        true
    }

    fn intersect(&self, id: usize, value: Domain) -> Option<Domain> {
        match (self.domain(id)?, value) {
            (Domain::Number(a), Domain::Number(b)) => {
                let mut value = a.intersect(&b);
                if self.nodes[id].sort == RealSort::Int {
                    value = value.integer();
                }
                if !value.bounded() {
                    return None;
                }
                Some(if value.empty() {
                    Domain::Empty
                } else {
                    Domain::Number(value)
                })
            }
            (Domain::Truth(a), Domain::Truth(Some(b))) => Some(if a.is_some_and(|a| a != b) {
                Domain::Empty
            } else {
                Domain::Truth(Some(b))
            }),
            _ => None,
        }
    }

    /// With m nonzero, both sides must be canonical remainders modulo
    /// the same m. With m zero their polynomials must agree exactly.
    /// Never use congruence alone to equate arbitrary integers.
    fn same_remainder(&self, a: usize, b: usize) -> Option<bool> {
        let (symbol, _) = guarded_mod(self.nodes, a)?;
        if guarded_mod(self.nodes, b)?.0 != symbol {
            return None;
        }
        let end = a.max(b);
        let values = polynomials(&self.nodes[..=end], &self.live, Some(symbol), self.control)?;
        (values[a].as_ref()? == values[b].as_ref()?).then_some(true)
    }

    fn relation(&self, kind: K, a: usize, b: usize) -> Option<bool> {
        if matches!(kind, K::GreaterThan | K::GreaterEqual) {
            return self.relation(
                if kind == K::GreaterThan {
                    K::LessThan
                } else {
                    K::LessEqual
                },
                b,
                a,
            );
        }
        let (x, y) = (self.number(a)?, self.number(b)?);
        if kind == K::Equal || kind == K::Distinct {
            let equal = if a == b
                || matches!((x.singleton(), y.singleton()), (Some(x), Some(y)) if x == y)
            {
                Some(true)
            } else if x.intersect(y).empty() {
                Some(false)
            } else {
                self.same_remainder(a, b)
            }?;
            return Some(equal == (kind == K::Equal));
        }
        if let (Some(x), Some(y)) = (&x.high, &y.low) {
            if x.value < y.value
                || (x.value == y.value && (kind == K::LessEqual || x.open || y.open))
            {
                return Some(true);
            }
        }
        if let (Some(x), Some(y)) = (&x.low, &y.high) {
            if x.value > y.value
                || (x.value == y.value && (kind == K::LessThan || x.open || y.open))
            {
                return Some(false);
            }
        }
        None
    }

    fn forward(&self, id: usize) -> Option<Domain> {
        let node = &self.nodes[id];
        self.control.account_work(node.args.len());
        self.control.poll().ok()?;
        let args = node.args.iter().map(|&a| a as usize).collect::<Vec<_>>();
        let number = |i| self.number(args[i]);
        let truth = |i| self.truth(args[i]);
        if let K::Variable(_) = node.kind {
            return None;
        }
        let numeric = match node.kind {
            K::RealNumeral | K::IntNumeral => {
                let v = node.constant.as_ref()?;
                Some(Interval::point(Rational::from((
                    v.numerator().clone(),
                    v.denominator().clone(),
                ))))
            }
            K::Add => {
                let mut sum = Interval::point(Rational::new());
                for &arg in &args {
                    self.control.poll().ok()?;
                    sum = sum.add(self.number(arg)?);
                    if !sum.bounded() {
                        return None;
                    }
                }
                Some(sum)
            }
            K::UnaryMinus => Some(number(0)?.neg()),
            K::Sub => {
                let mut value = number(0)?.clone();
                if args.len() == 1 {
                    value = value.neg();
                }
                for &arg in &args[1..] {
                    self.control.poll().ok()?;
                    value = value.add(&self.number(arg)?.neg());
                    if !value.bounded() {
                        return None;
                    }
                }
                Some(value)
            }
            K::Mul => {
                let mut factors = std::collections::BTreeMap::<usize, u32>::new();
                for &arg in &args {
                    self.control.poll().ok()?;
                    *factors.entry(arg).or_default() += 1;
                }
                let mut value = Interval::point(Rational::from(1));
                for (arg, power) in factors {
                    self.control.poll().ok()?;
                    value = value.mul(&self.number(arg)?.power(power)?);
                    if !value.bounded() {
                        return None;
                    }
                }
                Some(value)
            }
            K::Div if args.len() == 2 => Some(number(0)?.mul(&number(1)?.reciprocal()?)),
            K::IntMod if args.len() == 2 => {
                let divisor = number(1)?.singleton()?;
                if *divisor == 0 || !divisor.is_integer() {
                    return None;
                }
                Some(Interval {
                    low: Some(Bound {
                        value: Rational::new(),
                        open: false,
                    }),
                    high: Some(Bound {
                        value: divisor.clone().abs() - 1,
                        open: false,
                    }),
                })
            }
            K::Itte if args.len() == 3 => {
                return self.domain(args[if truth(0)? { 1 } else { 2 }]).cloned()
            }
            _ => None,
        };
        if let Some(value) = numeric {
            return Some(Domain::Number(value));
        }
        let value = match node.kind {
            K::BoolLiteral(v) => Some(v),
            K::Not => truth(0).map(|v| !v),
            K::And | K::Or => {
                let decisive = node.kind == K::Or;
                if args.iter().any(|&a| self.truth(a) == Some(decisive)) {
                    Some(decisive)
                } else if args.iter().all(|&a| self.truth(a).is_some()) {
                    Some(!decisive)
                } else {
                    None
                }
            }
            K::Implies if args.len() == 2 => match (truth(0), truth(1)) {
                (Some(false), _) | (_, Some(true)) => Some(true),
                (Some(true), Some(false)) => Some(false),
                _ => None,
            },
            K::Equal | K::Distinct
                if args.len() == 2 && self.nodes[args[0]].sort == RealSort::Boolean =>
            {
                Some((truth(0)? == truth(1)?) == (node.kind == K::Equal))
            }
            K::Xor if args.len() == 2 => Some(truth(0)? != truth(1)?),
            K::Equal
            | K::Distinct
            | K::LessThan
            | K::LessEqual
            | K::GreaterThan
            | K::GreaterEqual
                if args.len() == 2 =>
            {
                self.relation(node.kind, args[0], args[1])
            }
            _ => None,
        };
        value.map(|value| Domain::Truth(Some(value)))
    }

    fn backward(&self, id: usize, slot: usize) -> Option<(usize, Domain)> {
        let node = &self.nodes[id];
        self.control.account_work(node.args.len());
        self.control.poll().ok()?;
        let args = node.args.iter().map(|&a| a as usize).collect::<Vec<_>>();
        let &child = args.get(slot)?;
        if let Some(parent) = self.number(id) {
            let value = match node.kind {
                K::Add | K::Sub | K::UnaryMinus => {
                    let negative = |i| {
                        node.kind == K::UnaryMinus
                            || (node.kind == K::Sub && (i > 0 || args.len() == 1))
                    };
                    let mut value = parent.clone();
                    for (i, &arg) in args.iter().enumerate() {
                        self.control.poll().ok()?;
                        if i == slot {
                            continue;
                        }
                        let other = self.number(arg)?;
                        value = value.add(&if negative(i) {
                            other.clone()
                        } else {
                            other.neg()
                        });
                        if !value.bounded() {
                            return None;
                        }
                    }
                    if negative(slot) {
                        value.neg()
                    } else {
                        value
                    }
                }
                K::Mul => {
                    let mut other = Interval::point(Rational::from(1));
                    for (i, &arg) in args.iter().enumerate() {
                        self.control.poll().ok()?;
                        if i != slot {
                            other = other.mul(self.number(arg)?);
                            if !other.bounded() {
                                return None;
                            }
                        }
                    }
                    parent.mul(&other.reciprocal()?)
                }
                K::Div
                    if args.len() == 2
                        && slot == 0
                        && self.number(args[1])?.reciprocal().is_some() =>
                {
                    parent.mul(self.number(args[1])?)
                }
                K::Itte if args.len() == 3 && slot == if self.truth(args[0])? { 1 } else { 2 } => {
                    parent.clone()
                }
                _ => return None,
            };
            return Some((child, Domain::Number(value)));
        }
        let parent = self.truth(id)?;
        let boolean = match node.kind {
            K::Not => Some(!parent),
            K::And | K::Or => {
                let decisive = node.kind == K::Or;
                if parent != decisive
                    || args
                        .iter()
                        .enumerate()
                        .all(|(i, &a)| i == slot || self.truth(a) == Some(!decisive))
                {
                    Some(parent)
                } else {
                    None
                }
            }
            K::Implies if args.len() == 2 => {
                if !parent {
                    Some(slot == 0)
                } else if slot == 0 && self.truth(args[1]) == Some(false) {
                    Some(false)
                } else if slot == 1 && self.truth(args[0]) == Some(true) {
                    Some(true)
                } else {
                    None
                }
            }
            K::Equal | K::Distinct | K::Xor
                if args.len() == 2 && self.nodes[child].sort == RealSort::Boolean =>
            {
                let equal = parent == (node.kind == K::Equal);
                Some(self.truth(args[1 - slot])? == equal)
            }
            _ => None,
        };
        if let Some(value) = boolean {
            return Some((child, Domain::Truth(Some(value))));
        }
        if args.len() != 2 {
            return None;
        }
        let other = self.number(args[1 - slot])?;
        let value = match node.kind {
            K::Equal | K::Distinct => {
                if parent == (node.kind == K::Equal) {
                    other.clone()
                } else {
                    let point = other.singleton()?;
                    let mut value = self.number(child)?.clone();
                    if let Some(a) = &mut value.low {
                        if a.value == *point {
                            a.open = true;
                        }
                    }
                    if let Some(a) = &mut value.high {
                        if a.value == *point {
                            a.open = true;
                        }
                    }
                    value
                }
            }
            K::LessThan | K::LessEqual | K::GreaterThan | K::GreaterEqual => {
                let less = matches!(node.kind, K::LessThan | K::LessEqual);
                let strict = parent == matches!(node.kind, K::LessThan | K::GreaterThan);
                let upper = (slot == 0) == (less == parent);
                let mut bound = if upper {
                    other.high.clone()
                } else {
                    other.low.clone()
                };
                if strict {
                    if let Some(a) = &mut bound {
                        a.open = true;
                    }
                }
                if upper {
                    Interval {
                        low: None,
                        high: bound,
                    }
                } else {
                    Interval {
                        low: bound,
                        high: None,
                    }
                }
            }
            _ => return None,
        };
        Some((child, Domain::Number(value)))
    }

    pub fn propose(&self, node: u32, rule: Rule) -> Option<Step> {
        if !self.polynomials_prepared && !rule.intervals_only() {
            return None;
        }
        let id = node as usize;
        self.nodes.get(id)?;
        self.target(id)?;
        if let Rule::Substitute { equation, variable } = rule {
            return Some(Step::new(
                node,
                rule,
                Domain::Polynomial(self.substitute(id, equation, variable, self.control)?),
            ));
        }
        let (target, value) = match rule {
            Rule::Assertion(position) => {
                let root = self.roots.get(position)?;
                if root.node != node {
                    return None;
                }
                (id, Domain::Truth(Some(true)))
            }
            Rule::Forward => (id, self.forward(id)?),
            Rule::Backward(slot) => self.backward(id, slot)?,
            Rule::Polynomial => (id, self.polynomial_forward(id)?),
            Rule::Univariate => (id, self.univariate_truth(id)?),
            Rule::Modular(modulus) => (id, self.modular(id, modulus)?),
            Rule::PolynomialBound(variable) => {
                (variable as usize, self.polynomial_bound(id, variable)?)
            }
            Rule::PositiveSum { first, second } => (id, self.positive_sum(id, first, second)?),
            Rule::PolynomialInequality {
                comparison,
                variable,
            } => (id, self.polynomial_inequality(id, comparison, variable)?),
            Rule::Substitute { .. } => unreachable!(),
        };
        let value = self.intersect(target, value)?;
        (Some(&value) != self.domain(target)).then_some(Step::new(node, rule, value))
    }

    pub fn apply(&mut self, step: &Step) -> Option<bool> {
        if step.split.is_some() {
            return None;
        }
        let expected = self.propose(step.node, step.rule)?;
        if expected.value != step.value {
            return None;
        }
        if let Domain::Polynomial(value) = &step.value {
            self.polynomials[step.node as usize] = Some(value.clone());
            return Some(false);
        }
        let target = match step.rule {
            Rule::Backward(slot) => *self.nodes.get(step.node as usize)?.args.get(slot)? as usize,
            Rule::PolynomialBound(variable) => variable as usize,
            _ => step.node as usize,
        };
        let target = self.target(target)?;
        self.domains[target] = step.value.clone();
        Some(step.value == Domain::Empty)
    }
}

fn intervals_only_proof(proof: &[Step]) -> bool {
    proof
        .iter()
        .all(|step| step.split.is_none() && step.rule.intervals_only())
}

fn check_steps(state: &mut State, proof: &[Step], control: &CheckControl) -> bool {
    for (position, step) in proof.iter().enumerate() {
        if control.poll().is_err() {
            return false;
        }
        if let Some(split) = &step.split {
            if position + 1 != proof.len() {
                return false;
            }
            return check_split(state, step, split, control);
        }
        match state.apply(step) {
            Some(true) => return position + 1 == proof.len() && control.poll().is_ok(),
            Some(false) => {}
            None => return false,
        }
    }
    false
}

fn check_split(state: &mut State, step: &Step, split: &Split, control: &CheckControl) -> bool {
    let id = step.node as usize;
    let Some(K::Variable(symbol)) = state.nodes.get(id).map(|node| &node.kind) else {
        return false;
    };
    if state.symbols.get(symbol) != Some(&id) {
        return false;
    }
    let Some(Domain::Number(current)) = state.domain(id) else {
        return false;
    };
    if current.empty() {
        return false;
    }
    let low_inside = current
        .low
        .as_ref()
        .is_none_or(|bound| bound.value < split.midpoint);
    let high_inside = current
        .high
        .as_ref()
        .is_none_or(|bound| split.midpoint < bound.value);
    if !low_inside || !high_inside {
        return false;
    }
    let (low_interval, high_interval) = state.split_intervals(step.node, &split.midpoint);
    let mut low_state = state.clone();
    if !low_state.restrict(step.node, low_interval) {
        return false;
    }
    let mut high_state = state.clone();
    if !high_state.restrict(step.node, high_interval) {
        return false;
    }
    check_steps(&mut low_state, &split.low, control)
        && check_steps(&mut high_state, &split.high, control)
        && control.poll().is_ok()
}

pub(in crate::elaboration::real_syntax) fn check(
    nodes: &[RealNode],
    roots: &[RealRoot],
    proof: &[Step],
    control: &CheckControl,
) -> bool {
    if control.poll().is_err() {
        return false;
    }
    let state = if intervals_only_proof(proof) {
        State::new_intervals(nodes, roots, control)
    } else {
        State::new(nodes, roots, control)
    };
    let Some(mut state) = state else {
        return false;
    };
    check_steps(&mut state, proof, control)
}

fn univariate_sign(polynomial: &Polynomial<u32>, control: &CheckControl) -> Option<Interval> {
    if polynomial.variables().len() != 1 || !(3..=DEGREE).contains(&polynomial.total_degree()) {
        return None;
    }
    let primitive = polynomial
        .primitive_form(&POLYNOMIAL_BUDGET, control)
        .ok()?;
    let roots = real_root_count(control, &ROOT_BUDGET, primitive.primitive()).ok()?;
    if roots != 0 {
        let factors =
            square_free_decomposition(control, &ROOT_BUDGET, primitive.primitive()).ok()?;
        for (factor, multiplicity) in factors {
            if multiplicity % 2 == 1 && real_root_count(control, &ROOT_BUDGET, &factor).ok()? != 0 {
                return None;
            }
        }
    }
    let zero = Some(Bound {
        value: Rational::new(),
        open: roots == 0,
    });
    Some(if primitive.sign().numerator().sign() > 0 {
        Interval {
            low: zero,
            high: None,
        }
    } else {
        Interval {
            low: None,
            high: zero,
        }
    })
}

/// Read (ite (= m 0) alternative (mod numerator m)). The polynomial
/// pass separately checks the alternative against the numerator.
fn guarded_mod(nodes: &[RealNode], id: usize) -> Option<(u32, usize)> {
    let node = nodes.get(id)?;
    if node.kind != K::Itte || node.sort != RealSort::Int {
        return None;
    }
    let &[test, _, reduced] = node.args.as_ref() else {
        return None;
    };
    let test = nodes.get(test as usize)?;
    let reduced = nodes.get(reduced as usize)?;
    if test.kind != K::Equal || reduced.kind != K::IntMod {
        return None;
    }
    let &[numerator, divisor] = reduced.args.as_ref() else {
        return None;
    };
    let K::Variable(symbol) = nodes.get(divisor as usize)?.kind else {
        return None;
    };
    let &[left, right] = test.args.as_ref() else {
        return None;
    };
    let left = nodes.get(left as usize)?;
    let right = nodes.get(right as usize)?;
    let zero = |n: &RealNode| {
        n.kind == K::IntNumeral && n.constant.as_ref().is_some_and(|v| *v.numerator() == 0)
    };
    ((left.kind == K::Variable(symbol) && zero(right))
        || (right.kind == K::Variable(symbol) && zero(left)))
    .then_some((symbol, numerator as usize))
}

fn polynomials(
    nodes: &[RealNode],
    live: &[bool],
    modulus: Option<u32>,
    control: &CheckControl,
) -> Option<Vec<Option<Polynomial<u32>>>> {
    // Expansion caps are resource refusals, never evidence for a sign.
    let budget = POLYNOMIAL_BUDGET;
    let mut values: Vec<Option<Polynomial<u32>>> = Vec::with_capacity(nodes.len());
    for (id, node) in nodes.iter().enumerate() {
        control.poll().ok()?;
        if !live[id] || (modulus.is_some() && node.sort != RealSort::Int) {
            values.push(None);
            continue;
        }
        let build = || -> Option<Polynomial<u32>> {
            let child = |index: usize| values.get(*node.args.get(index)? as usize)?.as_ref();
            let constant =
                |value| Polynomial::from_terms(&[(value, Vec::new())], &budget, control).ok();
            match node.kind {
                // Setting m to zero preserves the polynomial modulo m,
                // and is exact in the guard's zero branch.
                K::Variable(symbol) if modulus == Some(symbol) => {
                    Polynomial::from_terms(&[], &budget, control).ok()
                }
                K::Itte if modulus.is_some() => {
                    let (symbol, numerator) = guarded_mod(nodes, id)?;
                    let alternative = child(1)?;
                    (Some(symbol) == modulus && alternative == values.get(numerator)?.as_ref()?)
                        .then(|| alternative.clone())
                }
                K::Variable(symbol) if node.sort != RealSort::Boolean => Polynomial::from_terms(
                    &[(
                        ExactRational::from_integer(ExactInteger::from(1)),
                        vec![(symbol, 1)],
                    )],
                    &budget,
                    control,
                )
                .ok(),
                K::RealNumeral | K::IntNumeral => {
                    let v = node.constant.as_ref()?;
                    constant(
                        ExactRational::new(
                            ExactInteger::from_rug(v.numerator().clone()),
                            ExactInteger::from_rug(v.denominator().clone()),
                        )
                        .ok()?,
                    )
                }
                K::UnaryMinus => Some(child(0)?.negate()),
                K::Add | K::Sub | K::Mul => {
                    let mut value = child(0)?.clone();
                    if node.kind == K::Sub && node.args.len() == 1 {
                        value = value.negate();
                    }
                    for index in 1..node.args.len() {
                        value = match node.kind {
                            K::Add => value.add(child(index)?, &budget, control).ok()?,
                            K::Sub => value.subtract(child(index)?, &budget, control).ok()?,
                            _ => value.multiply(child(index)?, &budget, control).ok()?,
                        };
                    }
                    Some(value)
                }
                K::Div if modulus.is_none() && node.args.len() == 2 => {
                    let divisor = child(1)?.constant_value()?;
                    let one = ExactRational::from_integer(ExactInteger::from(1));
                    child(0)?
                        .scale(&one.div(&divisor).ok()?, &budget, control)
                        .ok()
                }
                K::Equal
                | K::Distinct
                | K::LessThan
                | K::LessEqual
                | K::GreaterThan
                | K::GreaterEqual
                    if node.args.len() == 2
                        && node
                            .args
                            .iter()
                            .all(|&arg| nodes[arg as usize].sort != RealSort::Boolean) =>
                {
                    child(0)?.subtract(child(1)?, &budget, control).ok()
                }
                _ => None,
            }
        };
        values.push(build());
    }
    Some(values)
}

#[cfg(test)]
#[path = "nonlinear_interval_tests.rs"]
mod tests;
