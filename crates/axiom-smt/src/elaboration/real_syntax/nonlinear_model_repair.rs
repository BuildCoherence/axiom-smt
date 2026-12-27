use std::collections::BTreeMap;
use std::fmt::Write;
use std::rc::Rc;

use rug::Rational;

use super::refinement::{self, Value};
use super::{
    abstraction, candidate, satisfies, CheckControl, Decision, Limits, Meter, Originals, RealModel,
    RealRational, RealRoots, RealSort, K,
};

// Each product chooses one free factor; the others take an exact value near the proposal.
const REPAIR_ALTERNATIVES: usize = 256;
const REPAIR_PIVOTS: usize = 512;
const REPAIR_SEEDS: &[i32] = &[0, 1, -1, 2, -2];

/// The artificial factor domains a cover tries, smallest first: a covering factor without a narrow
/// declared interval ranges over `2 * K + 1` consecutive values, nearest zero within its interval.
const COVER_DOMAINS: [u32; 4] = [1, 2, 4, 8];
/// Each domain's weight in the time left when it starts: most covers that hold a model hold one
/// in the smallest domain.
const COVER_WEIGHTS: [u32; 4] = [4, 2, 1, 1];
/// A declared interval at most this wide is its factor's own domain.
const COVER_NARROW: u32 = 16;
/// The most case values one cover splits over in total.
const COVER_CASES: usize = 4_096;

struct Domain {
    node: u32,
    low: Rational,
    high: Rational,
    products: Vec<(usize, u32)>,
}

fn domain_constraints(
    originals: &Originals,
    view: &super::Abstraction,
    meter: &mut Meter<'_>,
    mut remaining: usize,
) -> Option<Vec<String>> {
    let intervals = super::integer_refinement::bounds::intervals(originals, meter).ok()?;
    let mut domains = BTreeMap::<u32, Domain>::new();
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).ok()?;
        if !view.fresh[id] || node.kind != K::Mul {
            continue;
        }
        let &[left, right] = node.args.as_ref() else {
            continue;
        };
        let mut choices = Vec::new();
        for (factor, other) in [(left, right), (right, left)] {
            let K::Variable(symbol) = originals.nodes[factor as usize].kind else {
                continue;
            };
            if originals.symbols[symbol as usize].result_sort != RealSort::Int {
                continue;
            }
            let (Some(low), Some(high)) = &intervals[symbol as usize] else {
                continue;
            };
            if low > high
                || *low.denom() != 1
                || *high.denom() != 1
                || low.numer().significant_bits() as usize > meter.bits
                || high.numer().significant_bits() as usize > meter.bits
            {
                continue;
            }
            let width = high.clone() - low;
            if width > super::integer_refinement::bounds::NARROW_WIDTH {
                continue;
            }
            let count = width.numer().to_u32()? as usize + 1;
            choices.push((count, symbol, factor, other, low.clone(), high.clone()));
        }
        choices.sort_by_key(|&(count, symbol, ..)| (count, symbol));
        let Some((count, symbol, factor, other, low, high)) = choices.into_iter().next() else {
            continue;
        };
        if let Some(domain) = domains.get_mut(&symbol) {
            domain.products.push((id, other));
        } else if count <= remaining {
            remaining -= count;
            domains.insert(
                symbol,
                Domain {
                    node: factor,
                    low,
                    high,
                    products: vec![(id, other)],
                },
            );
        }
    }
    let mut constraints = Vec::new();
    for domain in domains.into_values() {
        let mut choices = Vec::new();
        let mut value = domain.low;
        while value <= domain.high {
            meter.take(1).ok()?;
            let value_text = numeral(&value, true)?;
            let mut choice = format!(
                "(and (= {} {})",
                view.names[domain.node as usize], value_text
            );
            for &(product, other) in &domain.products {
                meter.take(1).ok()?;
                write!(
                    choice,
                    " (= {} (* {} {}))",
                    view.names[product], value_text, view.names[other as usize]
                )
                .ok()?;
            }
            choice.push(')');
            choices.push(choice);
            value += 1;
        }
        constraints.push(format!("(or {})", choices.join(" ")));
    }
    (!constraints.is_empty()).then_some(constraints)
}

fn numeral(value: &Rational, integer: bool) -> Option<String> {
    if integer {
        (*value.denom() == 1).then(|| super::super::script::integer(value.numer()))
    } else {
        Some(super::super::script::real(&RealRational::from_parts(
            value.numer().clone(),
            value.denom().clone(),
        )))
    }
}

fn constraints(
    originals: &Originals,
    view: &super::Abstraction,
    values: &[Option<Value>],
    integer: bool,
    meter: &mut Meter<'_>,
) -> Option<Vec<String>> {
    let mut constraints = Vec::new();
    let mut alternatives = 0;
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).ok()?;
        if !view.fresh[id] {
            continue;
        }
        let number = |child: u32| match values.get(child as usize)?.as_ref()? {
            Value::Number(value) => Some(value.clone()),
            _ => None,
        };
        let mut choices = Vec::new();
        match node.kind {
            K::Mul => {
                if node.args.len() > REPAIR_ALTERNATIVES {
                    return None;
                }
                for free in 0..node.args.len() {
                    for &shift in REPAIR_SEEDS {
                        meter.take(node.args.len()).ok()?;
                        let mut choice = String::from("(and");
                        let mut coefficient = Rational::from(1);
                        for (index, &child) in node.args.iter().enumerate() {
                            if index == free {
                                continue;
                            }
                            let value = number(child)? + shift;
                            coefficient *= &value;
                            if coefficient.numer().significant_bits() as usize > meter.bits
                                || coefficient.denom().significant_bits() as usize > meter.bits
                            {
                                return None;
                            }
                            write!(
                                choice,
                                " (= {} {})",
                                view.names[child as usize],
                                numeral(&value, integer)?
                            )
                            .ok()?;
                        }
                        write!(
                            choice,
                            " (= {} (* {} {})))",
                            view.names[id],
                            numeral(&coefficient, integer)?,
                            view.names[node.args[free] as usize]
                        )
                        .ok()?;
                        if !choices.contains(&choice) {
                            choices.push(choice);
                            alternatives += 1;
                            if alternatives > REPAIR_ALTERNATIVES {
                                return None;
                            }
                        }
                    }
                }
            }
            K::Div if node.args.len() == 2 => {
                let divisor = node.args[1] as usize;
                for &shift in REPAIR_SEEDS {
                    meter.take(1).ok()?;
                    let value = number(node.args[1])? + shift;
                    if value == 0 {
                        continue;
                    }
                    choices.push(format!(
                        "(and (= {} {}) (= {} (* {} {})))",
                        view.names[divisor],
                        numeral(&value, integer)?,
                        view.names[id],
                        numeral(&Rational::from(value.recip_ref()), integer)?,
                        view.names[node.args[0] as usize]
                    ));
                    alternatives += 1;
                    if alternatives > REPAIR_ALTERNATIVES {
                        return None;
                    }
                }
            }
            _ => return None,
        }
        if choices.is_empty() {
            return None;
        }
        constraints.push(format!("(or {})", choices.join(" ")));
    }
    (!constraints.is_empty()).then_some(constraints)
}

pub(super) fn search(
    originals: &Originals,
    integer: bool,
    preferred: &RealModel,
    control: &CheckControl,
) -> Option<RealModel> {
    let limits = Limits::corpus();
    let bound = limits.work / 4;
    let active = Rc::new(control.within_work(bound));
    let mut meter = Meter {
        control: &active,
        used: 0,
        bound,
        bits: limits.bits,
    };
    meter.take(originals.nodes.len()).ok()?;
    let folded = refinement::values(
        &originals.nodes,
        &[],
        &vec![false; originals.nodes.len()],
        &Default::default(),
        &preferred.values,
        limits.bits,
    );
    let view = abstraction(originals, integer, &mut meter, None).ok()?;
    let constraints = constraints(originals, &view, &folded, integer, &mut meter)?;
    let repaired = proposal(
        originals,
        integer,
        &view,
        &constraints,
        &active,
        limits,
        bound,
    )?;
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    if !satisfies(originals, &roots, &repaired, &limits, &active) {
        return None;
    }
    control.poll().ok()?;
    Some(repaired)
}

fn proposal(
    originals: &Originals,
    integer: bool,
    view: &super::Abstraction,
    constraints: &[String],
    active: &Rc<CheckControl>,
    limits: Limits,
    bound: usize,
) -> Option<RealModel> {
    let script = view.with_lemmas(constraints);
    let hint = if integer {
        let row = super::int_lowering::run_relaxation(
            &mut script.as_bytes(),
            "model repair",
            super::super::RealSyntaxLogic::QfLia,
            Rc::clone(active),
            Limits {
                work: bound,
                branches: 64,
                pivots: REPAIR_PIVOTS,
                ..limits
            },
            None,
        );
        matches!(row.outcome, super::Outcome::CheckedSat)
            .then_some(row.model)
            .flatten()
    } else {
        let (decision, model) = super::super::lowering::decide_model(
            &mut script.as_bytes(),
            Rc::clone(active),
            REPAIR_PIVOTS,
        );
        matches!(decision, Decision::CheckedSat)
            .then_some(model)
            .flatten()
    }?;
    Some(candidate(originals, &hint))
}

pub(in super::super) fn bounded(
    originals: &Originals,
    control: &CheckControl,
) -> Option<RealModel> {
    #[cfg(test)]
    tests::before_bounded();
    let limits = Limits::corpus();
    let bound = limits.work / 4;
    let active = Rc::new(control.within_work(bound));
    let mut meter = Meter {
        control: &active,
        used: 0,
        bound,
        bits: limits.bits,
    };
    let view = abstraction(originals, true, &mut meter, None).ok()?;
    let constraints = domain_constraints(originals, &view, &mut meter, REPAIR_ALTERNATIVES)?;
    let proposed = proposal(originals, true, &view, &constraints, &active, limits, bound)?;
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let model = if satisfies(originals, &roots, &proposed, &limits, &active) {
        proposed
    } else {
        super::partial_model(originals, true, Some(&proposed), &active)?
    };
    control.poll().ok()?;
    Some(model)
}

/// The originals' integer or real formula with each degree-two monomial a fresh variable: the
/// script text before its query, each monomial's fresh name with its two factor symbols, and
/// whether the arithmetic is integer.
struct Linearized {
    text: String,
    monomials: Vec<(String, [u32; 2])>,
    integer: bool,
}

/// `originals` printed over linear terms, symbol `i` as `v{i}` and each degree-two monomial as a
/// fresh variable shared by every occurrence; `None` for Int and Real symbols together, a term of
/// degree above two, a non-integral integer coefficient or any form outside Booleans, comparisons
/// and polynomials.
fn linearized(originals: &Originals, meter: &mut Meter<'_>) -> Option<Linearized> {
    let nodes = &originals.nodes;
    let integer = originals
        .symbols
        .iter()
        .all(|symbol| symbol.result_sort != RealSort::Real);
    let (arithmetic, sort_name) = if integer {
        (RealSort::Int, "Int")
    } else {
        (RealSort::Real, "Real")
    };
    let polynomials = if integer {
        super::search::integer_polynomials(nodes, meter.control)?
    } else {
        super::search::polynomials(nodes, meter.control)?
    };
    let mut text = String::from(if integer {
        "(set-logic QF_LIA)\n"
    } else {
        "(set-logic QF_LRA)\n"
    });
    for (id, symbol) in originals.symbols.iter().enumerate() {
        meter.take(1).ok()?;
        let sort = match symbol.result_sort {
            RealSort::Boolean => "Bool",
            ref sort if *sort == arithmetic => sort_name,
            _ => return None,
        };
        writeln!(text, "(declare-fun v{id} () {sort})").ok()?;
    }
    let mut monomials: BTreeMap<Vec<(u32, u32)>, usize> = BTreeMap::new();
    let mut linear = |polynomial: &super::search::Polynomial, meter: &mut Meter<'_>| {
        let mut terms = Vec::new();
        for (monomial, coefficient) in &polynomial.0 {
            meter.take(1).ok()?;
            let name = match monomial.as_slice() {
                [] => {
                    terms.push(numeral(coefficient, integer)?);
                    continue;
                }
                [(symbol, 1)] => format!("v{symbol}"),
                [(_, 2)] | [(_, 1), (_, 1)] => {
                    let next = monomials.len();
                    format!("w{}", *monomials.entry(monomial.clone()).or_insert(next))
                }
                _ => return None,
            };
            terms.push(if *coefficient == 1 {
                name
            } else {
                format!("(* {} {name})", numeral(coefficient, integer)?)
            });
        }
        Some(match terms.len() {
            0 => "0".to_string(),
            1 => terms.pop()?,
            _ => format!("(+ {})", terms.join(" ")),
        })
    };
    let mut parents = vec![0usize; nodes.len()];
    for node in nodes.iter() {
        for &child in node.args.iter() {
            *parents.get_mut(child as usize)? += 1;
        }
    }
    let mut printed: Vec<Option<String>> = vec![None; nodes.len()];
    let mut definitions = String::new();
    let mut boolean = |id: u32,
                       printed: &mut Vec<Option<String>>,
                       definitions: &mut String,
                       meter: &mut Meter<'_>|
     -> Option<String> {
        meter.take(1).ok()?;
        let node = nodes.get(id as usize)?;
        let child = |child: u32| printed.get(child as usize)?.clone();
        let body = match node.kind {
            K::Variable(symbol) if node.sort == RealSort::Boolean => {
                return Some(format!("v{symbol}"))
            }
            K::BoolLiteral(value) => return Some(value.to_string()),
            K::LessThan
            | K::LessEqual
            | K::GreaterThan
            | K::GreaterEqual
            | K::Equal
            | K::Distinct
                if node.args.len() == 2 && nodes.get(node.args[0] as usize)?.sort == arithmetic =>
            {
                let left = polynomials.get(node.args[0] as usize)?.as_ref()?;
                let right = polynomials.get(node.args[1] as usize)?.as_ref()?;
                let difference = linear(&left.add(right, -1), meter)?;
                match node.kind {
                    K::LessThan => format!("(< {difference} 0)"),
                    K::LessEqual => format!("(<= {difference} 0)"),
                    K::GreaterThan => format!("(> {difference} 0)"),
                    K::GreaterEqual => format!("(>= {difference} 0)"),
                    K::Equal => format!("(= {difference} 0)"),
                    _ => format!("(not (= {difference} 0))"),
                }
            }
            K::Not | K::And | K::Or | K::Xor | K::Implies | K::Itte | K::Equal | K::Distinct
                if node.sort == RealSort::Boolean
                    && node.args.iter().all(|&arg| {
                        nodes
                            .get(arg as usize)
                            .is_some_and(|arg| arg.sort == RealSort::Boolean)
                    }) =>
            {
                let head = match node.kind {
                    K::Not => "not",
                    K::And => "and",
                    K::Or => "or",
                    K::Xor => "xor",
                    K::Implies => "=>",
                    K::Itte => "ite",
                    K::Equal => "=",
                    _ => "distinct",
                };
                let mut body = format!("({head}");
                for &arg in node.args.iter() {
                    write!(body, " {}", child(arg)?).ok()?;
                }
                body.push(')');
                body
            }
            _ => return None,
        };
        if parents[id as usize] > 1 {
            writeln!(definitions, "(define-fun b{id} () Bool {body})").ok()?;
            Some(format!("b{id}"))
        } else {
            Some(body)
        }
    };
    // Children precede parents, so one ascending pass prints every node the roots reach.
    let mut reachable = vec![false; nodes.len()];
    for root in originals.roots.iter() {
        *reachable.get_mut(root.node as usize)? = true;
    }
    for id in (0..nodes.len()).rev() {
        if reachable[id] && nodes[id].sort == RealSort::Boolean {
            for &child in nodes[id].args.iter() {
                *reachable.get_mut(child as usize)? = true;
            }
        }
    }
    for id in 0..nodes.len() {
        if reachable[id] && nodes[id].sort == RealSort::Boolean {
            let value = boolean(id as u32, &mut printed, &mut definitions, meter)?;
            printed[id] = Some(value);
        }
    }
    let monomials: Vec<(String, [u32; 2])> = {
        let mut ordered: Vec<_> = monomials.into_iter().collect();
        ordered.sort_by_key(|(_, index)| *index);
        ordered
            .into_iter()
            .map(|(monomial, index)| {
                let factors = match monomial.as_slice() {
                    [(symbol, 2)] => [*symbol, *symbol],
                    [(left, 1), (right, 1)] => [*left, *right],
                    _ => return None,
                };
                Some((format!("w{index}"), factors))
            })
            .collect::<Option<_>>()?
    };
    for (name, _) in &monomials {
        writeln!(text, "(declare-fun {name} () {sort_name})").ok()?;
    }
    text.push_str(&definitions);
    for root in originals.roots.iter() {
        writeln!(
            text,
            "(assert {})",
            printed.get(root.node as usize)?.as_ref()?
        )
        .ok()?;
    }
    Some(Linearized {
        text,
        monomials,
        integer,
    })
}

/// One covering factor symbol and each monomial it makes linear, with the monomial's other factor.
struct Factor {
    symbol: u32,
    interval: (Option<Rational>, Option<Rational>),
    narrow: bool,
    monomials: Vec<(usize, u32)>,
}

/// A factor of every monomial: a symbol with a narrow declared interval when either factor has
/// one, else a factor already covering another monomial, else the factor met most often.
fn cover(
    originals: &Originals,
    monomials: &[(String, [u32; 2])],
    meter: &mut Meter<'_>,
) -> Option<Vec<Factor>> {
    let intervals = super::integer_refinement::bounds::intervals(originals, meter).ok()?;
    let narrow_width = |symbol: u32| match intervals.get(symbol as usize)? {
        (Some(low), Some(high)) if low <= high && *low.denom() == 1 && *high.denom() == 1 => {
            let width = Rational::from(high - low);
            (width <= COVER_NARROW).then_some(width)
        }
        _ => None,
    };
    let mut chosen: BTreeMap<u32, Factor> = BTreeMap::new();
    let mut deferred = Vec::new();
    let mut counts: BTreeMap<u32, usize> = BTreeMap::new();
    for (index, (_, [left, right])) in monomials.iter().enumerate() {
        meter.take(1).ok()?;
        let narrowest = [(*left, *right), (*right, *left)]
            .into_iter()
            .filter_map(|(factor, other)| narrow_width(factor).map(|width| (width, factor, other)))
            .min_by(|a, b| a.0.cmp(&b.0).then(a.1.cmp(&b.1)));
        match narrowest {
            Some((_, factor, other)) => chosen
                .entry(factor)
                .or_insert_with(|| Factor {
                    symbol: factor,
                    interval: intervals[factor as usize].clone(),
                    narrow: true,
                    monomials: Vec::new(),
                })
                .monomials
                .push((index, other)),
            None => {
                *counts.entry(*left).or_default() += 1;
                if right != left {
                    *counts.entry(*right).or_default() += 1;
                }
                deferred.push((index, *left, *right));
            }
        }
    }
    for (index, left, right) in deferred {
        meter.take(1).ok()?;
        let factor = if chosen.contains_key(&left) {
            left
        } else if chosen.contains_key(&right) || counts[&right] > counts[&left] {
            right
        } else {
            left
        };
        let other = if factor == left { right } else { left };
        chosen
            .entry(factor)
            .or_insert_with(|| Factor {
                symbol: factor,
                interval: intervals[factor as usize].clone(),
                narrow: false,
                monomials: Vec::new(),
            })
            .monomials
            .push((index, other));
    }
    Some(chosen.into_values().collect())
}

/// The case values of `factor` under the artificial bound `bound`: its declared interval when
/// narrow, else the `2 * bound + 1` consecutive values nearest zero within that interval.
fn cover_domain(factor: &Factor, bound: u32) -> (Rational, Rational) {
    let (low, high) = &factor.interval;
    if factor.narrow {
        if let (Some(low), Some(high)) = (low, high) {
            return (low.clone(), high.clone());
        }
    }
    let bound = Rational::from(bound);
    let span = Rational::from(&bound * 2u32);
    let mut start = Rational::from(-&bound);
    if let Some(low) = low {
        start = start.max(low.clone().ceil());
    }
    if let Some(high) = high {
        let floor = high.clone().floor();
        if Rational::from(&start + &span) > floor {
            let shifted = Rational::from(&floor - &span);
            start = match low {
                Some(low) => shifted.max(low.clone().ceil()),
                None => shifted,
            };
        }
    }
    let mut end = Rational::from(&start + &span);
    if let Some(high) = high {
        end = end.min(high.clone().floor());
    }
    (start, end)
}

/// The exact case split of `cover` under `bound`: per factor, one case per integer value fixing
/// the factor and every monomial it covers to that value's multiple of the other factor.
fn cover_constraints(
    linearized: &Linearized,
    cover: &[Factor],
    bound: u32,
    meter: &mut Meter<'_>,
) -> Option<Vec<String>> {
    let (monomials, integer) = (&linearized.monomials, linearized.integer);
    let mut cases_left = COVER_CASES;
    let mut constraints = Vec::new();
    for factor in cover {
        let (low, high) = cover_domain(factor, bound);
        let mut cases = Vec::new();
        let mut value = low;
        while value <= high {
            meter.take(factor.monomials.len() + 1).ok()?;
            cases_left = cases_left.checked_sub(1)?;
            let mut case = format!("(and (= v{} {})", factor.symbol, numeral(&value, integer)?);
            for &(index, other) in &factor.monomials {
                let name = &monomials.get(index)?.0;
                if value == 0 {
                    write!(case, " (= {name} {})", numeral(&value, integer)?).ok()?;
                } else if other == factor.symbol {
                    let square = Rational::from(&value * &value);
                    write!(case, " (= {name} {})", numeral(&square, integer)?).ok()?;
                } else {
                    write!(
                        case,
                        " (= {name} (* {} v{other}))",
                        numeral(&value, integer)?
                    )
                    .ok()?;
                }
            }
            case.push(')');
            cases.push(case);
            value += 1;
        }
        match cases.len() {
            0 => return None,
            1 => constraints.extend(cases),
            _ => constraints.push(format!("(or {})", cases.join(" "))),
        }
    }
    Some(constraints)
}

/// A model of the integer or real originals proposed by exactly linearizing their degree-two
/// monomials under small integer factor domains, as for termination templates whose coefficients
/// are small: one factor of every monomial takes each value of its domain in turn ([`cover`]), so
/// the monomial is a linear multiple of its other factor, and the domains widen through
/// [`COVER_DOMAINS`] while `control` lasts, each attempt taking its [`COVER_WEIGHTS`] share of the
/// time left. Each linearization is searched for a model with lazy disequality splits, since an
/// unsatisfiable domain only passes its time on. A proposal answers only after the originals' own
/// evaluation judges it a model; a domain without one says nothing.
pub(in super::super) fn covered(
    originals: &Originals,
    control: &CheckControl,
) -> Option<RealModel> {
    let limits = Limits::corpus();
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let linearized = linearized(originals, &mut meter)?;
    let cover = cover(originals, &linearized.monomials, &mut meter)?;
    if cover.is_empty() {
        return None;
    }
    let artificial = cover.iter().any(|factor| !factor.narrow);
    let roots = RealRoots {
        assertions: originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let attempts = if artificial { COVER_DOMAINS.len() } else { 1 };
    for (index, &bound) in COVER_DOMAINS[..attempts].iter().enumerate() {
        control.poll().ok()?;
        let Some(constraints) = cover_constraints(&linearized, &cover, bound, &mut meter) else {
            break;
        };
        let weights: u32 = COVER_WEIGHTS[index..attempts].iter().sum();
        let active = Rc::new(match control.remaining() {
            Some(left) => control.within(left * COVER_WEIGHTS[index] / weights),
            None => control.within_work(limits.work),
        });
        let mut script = linearized.text.clone();
        for constraint in &constraints {
            writeln!(script, "(assert {constraint})").ok()?;
        }
        script.push_str("(check-sat)\n");
        let hint = if linearized.integer {
            let row = super::int_lowering::propose_relaxation(
                &mut script.as_bytes(),
                "factor cover",
                super::super::RealSyntaxLogic::QfLia,
                Rc::clone(&active),
                limits,
            );
            row.model
                .filter(|_| matches!(row.outcome, super::Outcome::CheckedSat))
        } else {
            let (decision, model) = super::super::lowering::propose_model(
                &mut script.as_bytes(),
                Rc::clone(&active),
                usize::MAX,
            );
            model.filter(|_| matches!(decision, Decision::CheckedSat))
        };
        let Some(hint) = hint else {
            continue;
        };
        let proposed = candidate(originals, &hint);
        if satisfies(originals, &roots, &proposed, &limits, control) {
            control.poll().ok()?;
            return Some(proposed);
        }
    }
    None
}

/// Try a single point before splitting high fan-out products into cases.
/// Setting a covering symbol to one identifies each product with its other
/// factor. Only a model of the original nonlinear assertions may escape.
pub(super) fn unit_cover(
    originals: &Originals,
    roots: &RealRoots,
    control: &CheckControl,
) -> Option<RealModel> {
    let limits = Limits::corpus();
    let active = Rc::new(control.within_work(limits.work / 4));
    let mut meter = Meter {
        control: &active,
        used: 0,
        bound: limits.work / 4,
        bits: limits.bits,
    };
    let view = linearized(originals, &mut meter)?;
    let factors = cover(originals, &view.monomials, &mut meter)?;
    if factors.is_empty() || factors.len() * 4 > view.monomials.len() {
        return None;
    }
    let mut query = view.text;
    for factor in factors {
        meter.take(1 + factor.monomials.len()).ok()?;
        writeln!(query, "(assert (= v{} 1))", factor.symbol).ok()?;
        for (i, other) in factor.monomials {
            writeln!(query, "(assert (= {} v{other}))", view.monomials[i].0).ok()?;
        }
    }
    query.push_str("(check-sat)\n");
    let (Decision::CheckedSat, Some(model)) =
        super::super::lowering::propose_model(&mut query.as_bytes(), active, limits.pivots)
    else {
        return None;
    };
    let proposed = candidate(originals, &model);
    satisfies(originals, roots, &proposed, &limits, control).then_some(proposed)
}

#[cfg(test)]
#[path = "nonlinear_model_repair_tests.rs"]
mod tests;
