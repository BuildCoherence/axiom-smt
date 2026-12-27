use std::collections::HashMap;
use std::fmt::Write;
use std::rc::Rc;

use super::file_driver::{read_events, FileFailure, PreparedEvent};
use super::int_lowering::{self, original::Originals, Limits, Meter, Outcome};
#[cfg(test)]
use super::lowering::decide_model;
use super::lowering::pipe::{Parsed, Prepared};
use super::lowering::{decide_checked_refinement, decide_relaxation, RelaxationBinding};
use super::script::ScriptAnswer;
use super::{RealSyntaxLogic, RealSyntaxOperator as P, RealSyntaxOutcome};
use crate::certify::real_eval::{
    evaluate_originals, RealEvalValue, RealEvaluation, RealLimits, RealModel, RealNodeKind as K,
    RealRational, RealRoots, RealSort,
};
use crate::certify::real_relaxation::refinement::Claim;
use crate::check_control::CheckControl;
use crate::engine::theory::lra::join::{Decision, Phase};
use crate::exact::{ExactInteger, ExactRational};

pub(super) use interval_proposal::refutes as refute_interval;

/// Branch-and-bound splits of the abstraction's integer search: its refutation publishes, and an
/// unbounded search stalls an incremental script on a check it cannot finish.
const ABSTRACTION_BRANCHES: usize = 256;

/// Abstraction searches after the first, each with the refinement lemmas of every spurious model
/// before it.
const REFINEMENT_ROUNDS: usize = 4;
const CHECKED_REFINEMENT_ROUNDS: usize = 16;

#[allow(
    clippy::disallowed_methods,
    reason = "L: fixed nonlinear proposal ceiling; parent deadlines and work limits still apply"
)]
const PROPOSAL_TIME: std::time::Duration = std::time::Duration::from_millis(100);

/// The linear abstraction of the originals: its script, the abstraction's name of every original
/// node, and which nodes are fresh symbols.
struct Abstraction {
    script: String,
    names: Vec<String>,
    fresh: Vec<bool>,
}

impl Abstraction {
    /// The abstraction script with `lemmas` asserted before its query.
    fn with_lemmas(&self, lemmas: &[String]) -> String {
        let query = "(check-sat)\n";
        let mut script = self
            .script
            .strip_suffix(query)
            .unwrap_or(&self.script)
            .to_string();
        for lemma in lemmas {
            writeln!(script, "(assert {lemma})").unwrap();
        }
        script.push_str(query);
        script
    }
}

fn unknown(reason: impl Into<String>) -> (ScriptAnswer, Option<RealModel>) {
    (ScriptAnswer::Unknown(reason.into()), None)
}

fn preparation_reason(outcome: RealSyntaxOutcome) -> String {
    match outcome {
        RealSyntaxOutcome::Error(error) => format!("preparation: {error:?}"),
        RealSyntaxOutcome::Stopped(reason) => format!("preparation stopped: {reason:?}"),
        RealSyntaxOutcome::Incomplete { bound } => format!("preparation bound: {bound}"),
        RealSyntaxOutcome::Prepared(_) => "unexpected prepared graph".into(),
    }
}

fn sort(sort: RealSort) -> &'static str {
    match sort {
        RealSort::Int => "Int",
        RealSort::Real => "Real",
        RealSort::Boolean => "Bool",
        RealSort::Declared(_) => unreachable!("declared sorts refused during preparation"),
    }
}

fn abstraction(
    originals: &Originals,
    integer: bool,
    meter: &mut Meter<'_>,
    folded: Option<&[Option<refinement::Value>]>,
) -> Result<Abstraction, String> {
    let logic = if integer { "QF_LIA" } else { "QF_LRA" };
    let mut text = format!("(set-logic {logic})\n");
    let mut assigned = vec![false; originals.symbols.len()];
    if let Some(folded) = folded {
        for (id, node) in originals.nodes.iter().enumerate() {
            if let K::Variable(symbol) = node.kind {
                assigned[symbol as usize] = folded[id].is_some();
            }
        }
    }
    for (id, symbol) in originals.symbols.iter().enumerate() {
        if assigned[id] {
            continue;
        }
        writeln!(text, "(declare-const v{id} {})", sort(symbol.result_sort)).unwrap();
    }
    let mut names: Vec<String> = Vec::new();
    let mut fresh: Vec<bool> = Vec::new();
    let mut constants: Vec<Option<ExactRational>> = Vec::new();
    let mut shared = HashMap::new();
    for (id, node) in originals.nodes.iter().enumerate() {
        meter.take(1).map_err(|error| format!("{error:?}"))?;
        if let Some(value) = folded.and_then(|folded| folded[id].as_ref()) {
            let (name, constant) = match value {
                refinement::Value::Truth(value) => (value.to_string(), None),
                refinement::Value::Number(value) => {
                    let constant = ExactRational::new(
                        ExactInteger::from_rug(value.numer().clone()),
                        ExactInteger::from_rug(value.denom().clone()),
                    )
                    .map_err(|error| format!("invalid numeral: {error:?}"))?;
                    let name = if node.sort == RealSort::Int {
                        super::script::integer(value.numer())
                    } else {
                        super::script::real(&RealRational::from_parts(
                            value.numer().clone(),
                            value.denom().clone(),
                        ))
                    };
                    (name, Some(constant))
                }
            };
            names.push(name);
            fresh.push(false);
            constants.push(constant);
            continue;
        }
        let operands: Vec<_> = node
            .args
            .iter()
            .map(|&id| constants[id as usize].clone())
            .collect();
        let operator = match node.kind {
            K::Add => Some(P::Add),
            K::Mul => Some(P::Mul),
            K::Sub | K::UnaryMinus => Some(P::Sub),
            K::Div => Some(P::Div),
            K::IntDiv => Some(P::IntegerDiv),
            K::IntMod => Some(P::Mod),
            K::IntAbs => Some(P::Abs),
            _ => None,
        };
        let constant = if let Some(value) = &node.constant {
            Some(
                ExactRational::new(
                    ExactInteger::from_rug(value.numerator().clone()),
                    ExactInteger::from_rug(value.denominator().clone()),
                )
                .map_err(|error| format!("invalid numeral: {error:?}"))?,
            )
        } else if let Some(operator) = operator {
            super::applications::bounded_fold(operator, &operands, integer)
                .map_err(preparation_reason)?
        } else {
            None
        };
        let nonlinear = match node.kind {
            K::Mul => operands.iter().filter(|value| value.is_none()).count() > 1,
            K::Div | K::IntDiv | K::IntMod => operands[1..].iter().any(|value| {
                value
                    .as_ref()
                    .is_none_or(|value| value.numerator().is_zero())
            }),
            _ => false,
        };
        let expression = match node.kind {
            K::Variable(symbol) => format!("v{symbol}"),
            K::RealNumeral => super::script::real(node.constant.as_ref().unwrap()),
            K::IntNumeral => super::script::integer(node.constant.as_ref().unwrap().numerator()),
            K::BoolLiteral(value) => value.to_string(),
            kind => {
                let head = match kind {
                    K::Add => "+",
                    K::Mul => "*",
                    K::Sub | K::UnaryMinus => "-",
                    K::Div => "/",
                    K::IntDiv => "div",
                    K::IntMod => "mod",
                    K::IntAbs => "abs",
                    K::LessThan => "<",
                    K::LessEqual => "<=",
                    K::GreaterThan => ">",
                    K::GreaterEqual => ">=",
                    K::Equal => "=",
                    K::Distinct => "distinct",
                    K::Itte => "ite",
                    K::Not => "not",
                    K::And => "and",
                    K::Or => "or",
                    K::Xor => "xor",
                    K::Implies => "=>",
                    _ => return Err(format!("unsupported original operator {kind:?}")),
                };
                let mut expression = format!("({head}");
                for &child in &node.args {
                    write!(expression, " {}", names[child as usize]).unwrap();
                }
                expression.push(')');
                expression
            }
        };
        // The Real lane's arena multiplies and divides only by an interned constant, so a constant
        // composite is printed as its value.
        let expression = match &constant {
            Some(value)
                if !integer && node.sort == RealSort::Real && node.kind != K::RealNumeral =>
            {
                let value = value.to_rug();
                super::script::real(&RealRational::from_parts(
                    value.numer().clone(),
                    value.denom().clone(),
                ))
            }
            _ => expression,
        };
        let name = if matches!(node.kind, K::Variable(_)) {
            expression
        } else if let Some(name) = shared.get(&expression) {
            String::clone(name)
        } else {
            let name = format!("t{}", shared.len());
            if nonlinear {
                writeln!(text, "(declare-const {name} {})", sort(node.sort)).unwrap();
            } else {
                writeln!(
                    text,
                    "(define-fun {name} () {} {expression})",
                    sort(node.sort)
                )
                .unwrap();
            }
            shared.insert(expression, name.clone());
            name
        };
        names.push(name);
        fresh.push(nonlinear);
        constants.push(constant);
    }
    for root in &originals.roots {
        writeln!(text, "(assert {})", names[root.node as usize]).unwrap();
    }
    text.push_str("(check-sat)\n");
    Ok(Abstraction {
        script: text,
        names,
        fresh,
    })
}

fn candidate(originals: &Originals, abstract_model: &RealModel) -> RealModel {
    let assigned: HashMap<_, _> = abstract_model
        .symbols
        .iter()
        .enumerate()
        .filter_map(|(id, symbol)| {
            let value = abstract_model.symbol_values[id]?;
            Some((
                symbol.name.as_str(),
                abstract_model.values[value as usize].clone(),
            ))
        })
        .collect();
    let values: Vec<_> = originals
        .symbols
        .iter()
        .enumerate()
        .map(|(id, symbol)| {
            assigned
                .get(format!("v{id}").as_str())
                .cloned()
                .unwrap_or_else(|| match symbol.result_sort {
                    RealSort::Int => RealEvalValue::Int(0.into()),
                    RealSort::Real => {
                        RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into()))
                    }
                    RealSort::Boolean => RealEvalValue::Boolean(false),
                    RealSort::Declared(_) => {
                        unreachable!("declared sorts refused during preparation")
                    }
                })
        })
        .collect();
    model_of(originals, values)
}

fn lifted_candidate(
    originals: &Originals,
    abstraction: &Abstraction,
    abstract_model: &RealModel,
    bits: usize,
) -> RealModel {
    let mut model = candidate(originals, abstract_model);
    exceptional::complete(originals, abstraction, abstract_model, &mut model, bits);
    model
}

/// The model giving each original symbol its value, in symbol order.
fn model_of(originals: &Originals, values: Vec<RealEvalValue>) -> RealModel {
    RealModel {
        symbols: originals.symbols.clone().into(),
        symbol_values: (0..values.len()).map(|id| Some(id as u32)).collect(),
        values: values.into(),
        interpretations: vec![None; originals.symbols.len()].into(),
        exceptional: Box::new([]),
    }
}

/// Whether every original assertion evaluates true on `model`, exactly.
fn satisfies(
    originals: &Originals,
    roots: &RealRoots,
    model: &RealModel,
    limits: &Limits,
    control: &CheckControl,
) -> bool {
    matches!(
        evaluate_originals(
            &originals.nodes,
            roots,
            model,
            &RealLimits {
                unique_nodes: limits.work,
                rational_bits: limits.bits,
            },
            control,
        ),
        RealEvaluation::Decided(verdict)
            if verdict.first_false.is_none() && verdict.assertions.iter().all(|truth| *truth)
    )
}

fn substituted_model(
    originals: &Originals,
    roots: &RealRoots,
    preferred: &RealModel,
    limits: &Limits,
    control: &CheckControl,
) -> Option<RealModel> {
    let sorts = originals
        .symbols
        .iter()
        .map(|symbol| symbol.result_sort)
        .collect::<Vec<_>>();
    let accept = |values: &[RealEvalValue]| {
        satisfies(
            originals,
            roots,
            &model_of(originals, values.to_vec()),
            limits,
            control,
        )
    };
    let values = search::search_substitution(
        &originals.nodes,
        &originals.roots,
        &sorts,
        &preferred.values[..originals.symbols.len()],
        limits.bits,
        &accept,
        control,
    )?;
    control.poll().ok()?;
    Some(model_of(originals, values))
}

/// A bounded rational search near a lifted point, accepted on the original assertions.
fn nearby_rational_point(
    originals: &Originals,
    roots: &RealRoots,
    sorts: &[RealSort],
    preferred: &[RealEvalValue],
    limits: &Limits,
    control: &CheckControl,
) -> Option<Vec<RealEvalValue>> {
    const WORK: usize = 1_000;
    let active = control.within(PROPOSAL_TIME).within_work(WORK);
    let accept = |values: &[RealEvalValue]| {
        satisfies(
            originals,
            roots,
            &model_of(originals, values.to_vec()),
            limits,
            &active,
        )
    };
    search::search(
        &originals.nodes,
        &originals.roots,
        sorts,
        preferred,
        limits.bits,
        &accept,
        &active,
    )
}

/// Bounded model construction before the linear relaxation can spend the remaining query budget.
fn initial_point(
    originals: &Originals,
    roots: &RealRoots,
    limits: &Limits,
    control: &CheckControl,
) -> Option<(RealModel, Option<Printed>)> {
    let active = control.within_work(limits.work / 40);
    let sorts = originals
        .symbols
        .iter()
        .map(|symbol| {
            symbol
                .argument_sorts
                .is_empty()
                .then_some(symbol.result_sort)
        })
        .collect::<Option<Vec<_>>>()?;
    let values = sorts
        .iter()
        .map(|sort| match sort {
            RealSort::Real => Some(RealEvalValue::Real(RealRational::from_parts(
                0.into(),
                1.into(),
            ))),
            RealSort::Boolean => Some(RealEvalValue::Boolean(false)),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    let preferred = model_of(originals, values);
    if sorts.iter().all(|sort| *sort == RealSort::Real) {
        let trial = active.within(PROPOSAL_TIME);
        let accept = |values: &[RealEvalValue]| {
            satisfies(
                originals,
                roots,
                &model_of(originals, values.to_vec()),
                limits,
                &trial,
            )
        };
        if let Some(point) = search::independent_cells(
            &originals.nodes,
            &originals.roots,
            sorts.len(),
            limits.bits,
            &accept,
            &trial,
        ) {
            control.poll().ok()?;
            return Some((model_of(originals, point), None));
        }
    }
    if search::substitution::has_nonlinear_definition(&originals.nodes, &originals.roots, &active) {
        // Leave the initial algebraic construction a chance when rational substitution stalls.
        let substitution = active.within(PROPOSAL_TIME);
        if let Some(model) = substituted_model(originals, roots, &preferred, limits, &substitution)
        {
            control.poll().ok()?;
            return Some((model, None));
        }
    }
    let (values, printed) =
        multiple_algebraic_point(originals, &sorts, &preferred, limits, &active)?;
    let rational = nearby_rational_point(originals, roots, &sorts, &values, limits, &active);
    let (values, printed) = match rational {
        Some(values) => (values, None),
        None => (values, Some(printed)),
    };
    active.poll().ok()?;
    control.poll().ok()?;
    Some((model_of(originals, values), printed))
}

fn parameter_point(
    originals: &Originals,
    roots: &RealRoots,
    limits: &Limits,
    control: &CheckControl,
) -> Option<RealModel> {
    parameter_point_with_bounds(originals, roots, limits, control, false)
}

fn parameter_point_with_bounds(
    originals: &Originals,
    roots: &RealRoots,
    limits: &Limits,
    control: &CheckControl,
    bounded: bool,
) -> Option<RealModel> {
    let sorts = originals
        .symbols
        .iter()
        .map(|symbol| {
            symbol
                .argument_sorts
                .is_empty()
                .then_some(symbol.result_sort)
        })
        .collect::<Option<Vec<_>>>()?;
    let guarded = bounded && sorts.contains(&RealSort::Boolean);
    let active = control.within_work(
        limits.work
            / if guarded {
                20
            } else if bounded {
                80
            } else {
                200
            },
    );
    let preferred = sorts
        .iter()
        .map(|sort| match sort {
            RealSort::Boolean => RealEvalValue::Boolean(false),
            _ => RealEvalValue::Real(RealRational::from_parts(0.into(), 1.into())),
        })
        .collect::<Vec<_>>();
    let accept = |values: &[RealEvalValue]| {
        satisfies(
            originals,
            roots,
            &model_of(originals, values.to_vec()),
            limits,
            &active,
        )
    };
    let search = if guarded {
        search::guards::search
    } else if bounded {
        search::parameter::search_bounds
    } else {
        search::parameter::search
    };
    let values = search(
        &originals.nodes,
        &originals.roots,
        &sorts,
        &preferred,
        limits.bits,
        &accept,
        &active,
    )?;
    active.poll().ok()?;
    control.poll().ok()?;
    Some(model_of(originals, values))
}

/// The end of the refinement rounds: on the Real lane the factor cover, while `uncovered` (once per
/// decision), then a model search over the originals, starting from the last spurious model, may
/// still find a model every assertion holds on exactly.
#[allow(clippy::too_many_arguments)]
fn exhausted(
    originals: &Originals,
    roots: &RealRoots,
    last: &RealModel,
    limits: &Limits,
    control: &CheckControl,
    integer: bool,
    uncovered: &mut bool,
    reason: String,
) -> (ScriptAnswer, Option<RealModel>, Option<Printed>) {
    if let Some(model) = repair::search(originals, integer, last, control) {
        return (ScriptAnswer::Sat, Some(model), None);
    }
    if let Some(model) = partial_model(originals, integer, Some(last), control) {
        return (ScriptAnswer::Sat, Some(model), None);
    }
    // Once per decision, before the cell search: real templates whose spurious abstract models
    // the repairs above cannot move often hold a model with small integer coefficients.
    if !integer && std::mem::take(uncovered) {
        let covering = control.within(super::nonlinear_bounded::COVER_TIME);
        if let Some(model) = repair::covered(originals, &covering) {
            return (ScriptAnswer::Sat, Some(model), None);
        }
    }
    let mut printed = None;
    let sorts: Option<Vec<RealSort>> = originals
        .symbols
        .iter()
        .map(|symbol| {
            symbol
                .argument_sorts
                .is_empty()
                .then_some(symbol.result_sort)
        })
        .collect();
    let searched = sorts
        .clone()
        .filter(|_| !integer)
        .and_then(|sorts| {
            let accept = |values: &[RealEvalValue]| {
                satisfies(
                    originals,
                    roots,
                    &model_of(originals, values.to_vec()),
                    limits,
                    control,
                )
            };
            search::search(
                &originals.nodes,
                &originals.roots,
                &sorts,
                &last.values[..originals.symbols.len()],
                limits.bits,
                &accept,
                control,
            )
        })
        .map(|values| model_of(originals, values))
        .or_else(|| {
            let sorts = sorts.as_ref().filter(|_| !integer)?;
            let (values, found) = algebraic_point(originals, sorts, last, limits, control)?;
            printed = Some(found);
            Some(model_of(originals, values))
        });
    match searched {
        Some(model) => {
            if let Err(reason) = control.poll() {
                let (answer, model) = unknown(format!("{reason:?}"));
                return (answer, model, None);
            }
            (ScriptAnswer::Sat, Some(model), printed)
        }
        None => {
            let (answer, model) = unknown(reason);
            (answer, model, None)
        }
    }
}

/// A constant whose model value prints as given rather than from the model's rational stand-in.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Printed {
    pub(super) name: String,
    pub(super) text: String,
    pub(super) additional: Vec<(String, String)>,
}

/// A point with one coordinate at an irrational root of an equality among the conjuncts: the model
/// search runs with the equality relaxed, and a proposal is kept when, with every other symbol at
/// its proposed rational, some real root of the equality restricted to the one symbol makes every
/// original assertion hold exactly. The returned values carry the root's rational stand-in at its
/// symbol; the root prints as `Printed`.
fn algebraic_point(
    originals: &Originals,
    sorts: &[RealSort],
    last: &RealModel,
    limits: &Limits,
    control: &CheckControl,
) -> Option<(Vec<RealEvalValue>, Printed)> {
    for equality in algebraic::equalities(&originals.nodes, &originals.roots, control) {
        // A univariate equality's roots are known first, so each is pinned in turn; otherwise the
        // root follows the other symbols' proposed values.
        let pins: Vec<Option<algebraic::Root>> = if equality.univariate() {
            algebraic::roots_at(&equality, &last.values[..originals.symbols.len()], control)
                .into_iter()
                .map(Some)
                .collect()
        } else {
            vec![None]
        };
        for pin in pins {
            if let Some(found) =
                algebraic_attempt(originals, sorts, last, limits, control, &equality, pin)
            {
                return Some(found);
            }
        }
    }
    multiple_algebraic_point(originals, sorts, last, limits, control)
}

/// One search for [`algebraic_point`], with `equality` relaxed and its symbol pinned at `pin`.
fn algebraic_attempt(
    originals: &Originals,
    sorts: &[RealSort],
    last: &RealModel,
    limits: &Limits,
    control: &CheckControl,
    equality: &algebraic::Equality,
    pin: Option<algebraic::Root>,
) -> Option<(Vec<RealEvalValue>, Printed)> {
    let found: std::cell::RefCell<Option<algebraic::Root>> = std::cell::RefCell::new(None);
    let accept = |values: &[RealEvalValue]| {
        let candidates = match &pin {
            Some(root) => vec![root.clone()],
            None => algebraic::roots_at(equality, values, control),
        };
        let kept = candidates.into_iter().find(|root| {
            algebraic::holds(&originals.nodes, &originals.roots, values, root, control)
        });
        let accepted = kept.is_some();
        *found.borrow_mut() = kept;
        accepted
    };
    let relaxed = algebraic::relaxed(
        &originals.nodes,
        &originals.roots,
        equality,
        pin.as_ref(),
        control,
    )?;
    let values = search::search(
        &relaxed,
        &originals.roots,
        sorts,
        &last.values[..originals.symbols.len()],
        limits.bits,
        &accept,
        control,
    )?;
    with_root(originals, values, found.into_inner()?, control)
}

fn with_root(
    originals: &Originals,
    mut values: Vec<RealEvalValue>,
    root: algebraic::Root,
    control: &CheckControl,
) -> Option<(Vec<RealEvalValue>, Printed)> {
    let text = algebraic::printed(&root.value, control)?;
    let symbol = usize::try_from(root.symbol).ok()?;
    let name = originals.symbols.get(symbol)?.name.clone();
    let (numerator, denominator) = root.stand_in.clone().into_numer_denom();
    *values.get_mut(symbol)? =
        RealEvalValue::Real(RealRational::from_parts(numerator, denominator));
    Some((
        values,
        Printed {
            name,
            text,
            additional: Vec::new(),
        },
    ))
}

fn multiple_algebraic_point(
    originals: &Originals,
    sorts: &[RealSort],
    last: &RealModel,
    limits: &Limits,
    control: &CheckControl,
) -> Option<(Vec<RealEvalValue>, Printed)> {
    use algebraic::point;
    let bounded = control.within_work(limits.work / 4);
    let control = &bounded;
    let equalities = algebraic::equalities(&originals.nodes, &originals.roots, control);
    let mut ordered = equalities.iter().collect::<Vec<_>>();
    ordered.sort_by_key(|equality| {
        (
            !equality.univariate(),
            equality.clause,
            std::cmp::Reverse(equality.symbol),
        )
    });
    let mut extensions = algebraic::linear_equalities(&originals.nodes, &originals.roots, control);
    extensions.sort_by_key(|equality| (equality.clause, std::cmp::Reverse(equality.symbol)));
    let mut selected: Vec<&algebraic::Equality> = Vec::new();
    let mut clauses = std::collections::BTreeSet::new();
    loop {
        control.poll().ok()?;
        let unused = |equality: &&algebraic::Equality| {
            !clauses.contains(&equality.clause)
                && !selected.iter().any(|prior| prior.symbol == equality.symbol)
        };
        let dependent = extensions
            .iter()
            .filter(unused)
            .filter(|equality| {
                equality
                    .difference
                    .degrees()
                    .keys()
                    .any(|symbol| selected.iter().any(|prior| prior.symbol == *symbol))
            })
            .min_by_key(|equality| {
                // Reserve a linear definition for a coordinate that has no quadratic alternative.
                (
                    ordered.iter().any(|other| {
                        other.symbol == equality.symbol && !clauses.contains(&other.clause)
                    }),
                    equality.clause,
                    std::cmp::Reverse(equality.symbol),
                )
            });
        let next = dependent.or_else(|| {
            ordered
                .iter()
                .copied()
                .filter(unused)
                .min_by_key(|equality| {
                    equality
                        .difference
                        .degrees()
                        .keys()
                        .filter(|&&symbol| {
                            symbol != equality.symbol
                                && !selected.iter().any(|prior| prior.symbol == symbol)
                        })
                        .count()
                })
        });
        let Some(next) = next else { break };
        if selected.len() == point::COORDINATES {
            return None;
        }
        selected.push(next);
        clauses.insert(next.clause);
    }
    if selected.is_empty() {
        return None;
    }
    let selected = point::ordered(selected, control)?;
    let orientation = Orientation {
        originals,
        sorts,
        last,
        limits,
        equalities: &equalities,
        extensions: &extensions,
    };
    if let Some(result) =
        orientation_search(&orientation, control, &selected, CoordinateSearch::Cells)
    {
        return Some(result);
    }
    // Bounded fallback: with no other selector than the current one, an equality chosen for the
    // wrong reason on the same clause may leave a root that does not exist; swap each binary
    // selection for the other equality on the same clause and retry once, spending the remaining
    // budget this same child control already holds.
    let alternates = alternate_orientation(&selected, &ordered);
    let mut tried = Vec::new();
    for alternative in alternates {
        let Some(alternative) = point::ordered(alternative, control) else {
            continue;
        };
        if let Some(result) =
            orientation_search(&orientation, control, &alternative, CoordinateSearch::Cells)
        {
            return Some(result);
        }
        tried.push(alternative);
    }
    // Keep every existing orientation ahead of the incomplete parameter grid. Its samples
    // supply only free coordinates; the same exact guard must reconstruct and check the roots.
    const GRID_WORK: usize = 100_000;
    let active = control.within(PROPOSAL_TIME).within_work(GRID_WORK);
    let mut attempts = Vec::new();
    for selection in std::iter::once(&selected).chain(tried.iter()) {
        active.poll().ok()?;
        attempts.push((selection, None));
        for equality in selection {
            active.poll().ok()?;
            let degrees = equality.difference.degrees();
            let mut linear = degrees.iter().filter(|(_, degree)| **degree == 1);
            let Some((&parameter, _)) = linear.next() else {
                continue;
            };
            if linear.next().is_none() && !selection.iter().any(|root| root.symbol == parameter) {
                attempts.push((selection, Some(equality.clause)));
            }
        }
    }
    let count = attempts.len();
    for (selection, retained) in attempts {
        active.poll().ok()?;
        let attempt = active
            .within(PROPOSAL_TIME / count as u32)
            .within_work(GRID_WORK / count);
        if let Some(result) = orientation_search(
            &orientation,
            &attempt,
            selection,
            CoordinateSearch::ParameterGrid(retained),
        ) {
            attempt.poll().ok()?;
            active.poll().ok()?;
            return Some(result);
        }
    }
    None
}

/// The equality orientations the greedy selection could not have reached: one candidate per
/// non-univariate slot, swapping in the other equality on the same clause. Each candidate is
/// distinct from the current selection, so no orientation repeats.
fn alternate_orientation<'a>(
    selected: &[&'a algebraic::Equality],
    ordered: &[&'a algebraic::Equality],
) -> Vec<Vec<&'a algebraic::Equality>> {
    let mut alternates = Vec::new();
    for (index, &chosen) in selected.iter().enumerate() {
        if chosen.univariate() {
            continue;
        }
        let Some(other) = ordered.iter().copied().find(|equality| {
            equality.clause == chosen.clause
                && equality.symbol != chosen.symbol
                && !selected.iter().any(|s| s.symbol == equality.symbol)
        }) else {
            continue;
        };
        let mut alternative = selected.to_vec();
        alternative[index] = other;
        let repeats = alternates.iter().any(|seen: &Vec<&algebraic::Equality>| {
            seen.len() == alternative.len()
                && seen.iter().all(|picked| {
                    alternative
                        .iter()
                        .any(|s| s.clause == picked.clause && s.symbol == picked.symbol)
                })
        });
        if !repeats {
            alternates.push(alternative);
        }
    }
    alternates
}

#[derive(Clone, Copy)]
enum CoordinateSearch {
    Cells,
    ParameterGrid(Option<usize>),
}

struct Orientation<'a> {
    originals: &'a Originals,
    sorts: &'a [RealSort],
    last: &'a RealModel,
    limits: &'a Limits,
    equalities: &'a [algebraic::Equality],
    extensions: &'a [algebraic::Equality],
}

/// One coordinate cascade search at a fixed cascade: relax the equalities the cascade names,
/// run the relaxed search, and publish a model from any originals that evaluates exactly.
/// The caller reuses the same child control, so the fallback spends the budget the failed
/// primary path already burned through.
fn orientation_search(
    orientation: &Orientation<'_>,
    control: &CheckControl,
    selected: &[&algebraic::Equality],
    strategy: CoordinateSearch,
) -> Option<(Vec<RealEvalValue>, Printed)> {
    use algebraic::point;
    let Orientation {
        originals,
        sorts,
        last,
        limits,
        equalities,
        extensions,
    } = *orientation;
    let retained = match strategy {
        CoordinateSearch::Cells => None,
        CoordinateSearch::ParameterGrid(retained) => retained,
    };
    let mut relaxed = originals.nodes.clone();
    for equality in equalities
        .iter()
        .chain(extensions.iter().filter(|equality| {
            selected
                .iter()
                .any(|chosen| chosen.clause == equality.clause && chosen.symbol == equality.symbol)
        }))
    {
        if retained == Some(equality.clause) {
            continue;
        }
        relaxed[equality.clause] = crate::certify::real_eval::RealNode {
            kind: K::BoolLiteral(true),
            sort: RealSort::Boolean,
            args: Box::new([]),
            constant: None,
        };
    }
    let found = std::cell::RefCell::new(None);
    let accept = |values: &[RealEvalValue]| {
        *found.borrow_mut() = None;
        let Some(pending) = point::combinations(selected, values, control) else {
            return false;
        };
        let kept = pending.into_iter().find(|roots| {
            point::holds(
                &originals.nodes,
                &originals.roots,
                values,
                roots,
                limits.bits,
                control,
            )
        });
        let accepted = kept.is_some();
        *found.borrow_mut() = kept;
        accepted
    };
    let search = match strategy {
        CoordinateSearch::Cells => search::search,
        CoordinateSearch::ParameterGrid(_) => search::parameter::search_grid,
    };
    let mut values = search(
        &relaxed,
        &originals.roots,
        sorts,
        &last.values[..originals.symbols.len()],
        limits.bits,
        &accept,
        control,
    )?;
    let roots = found.into_inner()?;
    let mut printing = Vec::new();
    for root in roots {
        let symbol = usize::try_from(root.symbol).ok()?;
        let name = originals.symbols.get(symbol)?.name.clone();
        let text = algebraic::printed(&root.value, control)?;
        let (numerator, denominator) = root.stand_in.into_numer_denom();
        *values.get_mut(symbol)? =
            RealEvalValue::Real(RealRational::from_parts(numerator, denominator));
        printing.push((name, text));
    }
    let (name, text) = printing.first()?.clone();
    let additional = printing.into_iter().skip(1).collect();
    Some((
        values,
        Printed {
            name,
            text,
            additional,
        },
    ))
}

/// Every model of the originals extends to the abstraction, so only its refutation is theirs.
fn publishes_refutation(outcome: &Outcome) -> bool {
    matches!(outcome, Outcome::Unsat)
}

fn bind_relaxation(
    originals: &Originals,
    relaxed: &Originals,
    limits: &Limits,
    control: &CheckControl,
) -> Result<(), int_lowering::Failure> {
    use crate::certify::real_relaxation::{check_relaxation, RealGraph, RelaxationRefusal};
    fn graph(originals: &Originals) -> RealGraph<'_> {
        RealGraph {
            nodes: &originals.nodes,
            roots: &originals.roots,
            symbols: &originals.symbols,
        }
    }
    check_relaxation(
        &graph(originals),
        &graph(relaxed),
        limits.work,
        limits.bits,
        control,
    )
    .map_err(|refusal| match refusal {
        RelaxationRefusal::Stopped(reason) => int_lowering::Failure::Stopped(reason),
        refusal => int_lowering::Failure::Refused(int_lowering::Refusal::RelaxationBinding {
            reason: format!("{refusal:?}"),
        }),
    })
}

/// The Real lane's relaxation binding: the relaxed graph is built from the very preparation the
/// refutation was lowered from, never from a second reading of the script.
fn bind_prepared(
    originals: &Originals,
    parsed: &Parsed,
    prepared: &Prepared,
    limits: &Limits,
    control: &CheckControl,
) -> Result<(), Decision> {
    let mut meter = Meter {
        control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let mut relaxed = Originals::new();
    let mut bound = Ok(());
    for (ordinal, graph) in prepared.graphs().iter().enumerate() {
        bound = relaxed.append(
            graph,
            prepared.definitions(),
            parsed.environment(),
            ordinal,
            &mut meter,
        );
        if bound.is_err() {
            break;
        }
    }
    bound
        .and_then(|()| bind_relaxation(originals, &relaxed, limits, control))
        .map_err(|failure| match failure {
            int_lowering::Failure::Stopped(reason) => Decision::Stopped(Phase::Lowering, reason),
            failure => Decision::Refused(format!("relaxation binding: {failure:?}")),
        })
}

pub(super) fn check_printed(
    script: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
) -> (ScriptAnswer, Option<RealModel>, Option<Printed>) {
    check_printed_with_preparation(script, logic, control, None)
}

/// Reuses integer preparation for the first abstraction; refinement rounds remain independent.
pub(super) fn check_printed_with_preparation(
    script: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
    preparation: Option<&mut int_lowering::IncrementalPreparation>,
) -> (ScriptAnswer, Option<RealModel>, Option<Printed>) {
    let mut printed = None;
    let (answer, model) = decide(script, logic, control, &mut printed, preparation);
    let printed = printed.filter(|_| answer == ScriptAnswer::Sat);
    (answer, model, printed)
}

pub(super) fn check_integer_refinement(
    script: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
) -> (ScriptAnswer, Option<RealModel>) {
    integer_refinement::check(script, logic, control)
}

/// The integer refinement's escalated general strategy alone, within `control`.
pub(super) fn check_integer_refinement_escalated(
    script: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
) -> (ScriptAnswer, Option<RealModel>) {
    integer_refinement::check_escalated(script, logic, control)
}

/// [`check_printed`] without the printed root, for tests that read the answer and rational model.
#[cfg(test)]
pub(super) fn check(
    script: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
) -> (ScriptAnswer, Option<RealModel>) {
    let (answer, model, _) = check_printed(script, logic, control);
    (answer, model)
}

enum EagerOutcome {
    Unsat,
    Model(RealModel),
    Inconclusive,
}

fn eager_check(
    originals: &Originals,
    abstraction: &Abstraction,
    limits: &Limits,
    control: &CheckControl,
) -> EagerOutcome {
    let active = Rc::new(control.within_work(limits.work));
    let Some(generated) = refinement::eager_products(
        &originals.nodes,
        &abstraction.names,
        &abstraction.fresh,
        &active,
    ) else {
        return EagerOutcome::Inconclusive;
    };
    if generated.is_empty() {
        return EagerOutcome::Inconclusive;
    }
    let (texts, claims): (Vec<_>, Vec<_>) = generated.into_iter().unzip();
    match decide_checked_refinement(
        &mut abstraction.with_lemmas(&texts).as_bytes(),
        originals,
        &claims,
        active,
        usize::MAX,
    ) {
        Ok(_) => EagerOutcome::Unsat,
        Err((Decision::CheckedSat, Some(model))) => EagerOutcome::Model(model),
        Err(_) => EagerOutcome::Inconclusive,
    }
}

#[cfg(test)]
fn eager_refutation(
    originals: &Originals,
    abstraction: &Abstraction,
    limits: &Limits,
    control: &CheckControl,
) -> bool {
    matches!(
        eager_check(originals, abstraction, limits, control),
        EagerOutcome::Unsat
    )
}

/// Decides `script`; a SAT whose model has a constant at an irrational root leaves that constant's
/// printed value in `printed`.
fn decide(
    script: &str,
    logic: RealSyntaxLogic,
    control: Rc<CheckControl>,
    printed: &mut Option<Printed>,
    mut preparation: Option<&mut int_lowering::IncrementalPreparation>,
) -> (ScriptAnswer, Option<RealModel>) {
    let limits = Limits::corpus();
    let mut meter = Meter {
        control: &control,
        used: 0,
        bound: limits.work,
        bits: limits.bits,
    };
    let mut originals = Originals::new();
    let events = read_events(
        &mut script.as_bytes(),
        "script",
        logic,
        &control,
        limits.work,
        |event, env, defs| {
            if let PreparedEvent::Assertion { ordinal, graph } = event {
                originals.append(&graph, &defs.graph, env, ordinal, &mut meter)?;
            }
            Ok::<(), int_lowering::Failure>(())
        },
    );
    if let Err(failure) = events.result {
        return unknown(match failure {
            FileFailure::Preparation(error) => preparation_reason(error),
            FileFailure::Reader(error) => format!("reader: {error:?}"),
            FileFailure::Consumer(error) => format!("originals: {error:?}"),
        });
    }
    let mut source =
        match super::lowering::NonlinearSource::read(script, logic, &originals.symbols, &control) {
            Ok(source) => source,
            Err(reason) => return unknown(format!("source binding: {reason:?}")),
        };
    if let Err(reason) = source.matches(&originals, &control) {
        return unknown(format!("source binding: {reason:?}"));
    }
    if !logic.is_integer() && source.positive_contradiction(&control) {
        return (ScriptAnswer::Unsat, None);
    }
    let refuted = interval_proposal::refutes(&mut source, &originals, &control);
    if refuted {
        return (ScriptAnswer::Unsat, None);
    }
    if let Err(reason) = control.poll() {
        return unknown(format!("{reason:?}"));
    }
    let roots = RealRoots {
        assertions: source.originals.roots.clone().into(),
        assumptions: Box::new([]),
    };
    let abstraction = match abstraction(&originals, logic.is_integer(), &mut meter, None) {
        Ok(abstraction) => abstraction,
        Err(reason) => return unknown(reason),
    };
    if !logic.is_integer() {
        if let Some((values, root)) = subtropical::point(&source.originals, &control) {
            *printed = Some(root);
            return (ScriptAnswer::Sat, Some(model_of(&source.originals, values)));
        }
        if (128..=8192).contains(&source.originals.symbols.len()) {
            if let Some(model) = repair::unit_cover(&source.originals, &roots, &control) {
                return (ScriptAnswer::Sat, Some(model));
            }
        }
        match eager_check(&originals, &abstraction, &limits, &control) {
            EagerOutcome::Unsat => {
                if let Err(reason) = control.poll() {
                    return unknown(format!("{reason:?}"));
                }
                return (ScriptAnswer::Unsat, None);
            }
            EagerOutcome::Model(abstract_model) => {
                let model =
                    lifted_candidate(&originals, &abstraction, &abstract_model, limits.bits);
                if satisfies(&source.originals, &roots, &model, &limits, &control) {
                    if let Err(reason) = control.poll() {
                        return unknown(format!("{reason:?}"));
                    }
                    return (ScriptAnswer::Sat, Some(model));
                }
            }
            EagerOutcome::Inconclusive => {}
        }
        if let Some(model) =
            parameter_point_with_bounds(&source.originals, &roots, &limits, &control, true)
        {
            return (ScriptAnswer::Sat, Some(model));
        }
        if let Some((model, at_root)) = initial_point(&source.originals, &roots, &limits, &control)
        {
            *printed = at_root;
            return (ScriptAnswer::Sat, Some(model));
        }
        if let Some(model) = parameter_point(&source.originals, &roots, &limits, &control) {
            return (ScriptAnswer::Sat, Some(model));
        }
        if let Some(model) = partial_model(&source.originals, false, None, &control) {
            return (ScriptAnswer::Sat, Some(model));
        }
    }
    let mut lemmas: Vec<String> = Vec::new();
    let mut claims = Vec::new();
    let mut last = None;
    let mut prefix_result = None;
    let mut uncovered = true;
    let rounds = if logic.is_integer() {
        REFINEMENT_ROUNDS
    } else {
        CHECKED_REFINEMENT_ROUNDS
    };
    for round in 0..=rounds {
        let script = abstraction.with_lemmas(&lemmas);
        let model = if logic.is_integer() {
            let bind = |relaxed: &Originals, control: &CheckControl| {
                bind_relaxation(&originals, relaxed, &limits, control)
            };
            let row = int_lowering::run_relaxation_with_preparation(
                &mut script.as_bytes(),
                "abstraction",
                RealSyntaxLogic::QfLia,
                control.clone(),
                Limits {
                    branches: ABSTRACTION_BRANCHES,
                    ..limits
                },
                (round == 0).then_some(&bind as int_lowering::RelaxationBinding<'_>),
                if round == 0 {
                    preparation.as_deref_mut()
                } else {
                    None
                },
            );
            // Only the bound relaxation's refutation is published; a refinement round's is not.
            if round == 0 && publishes_refutation(&row.outcome) {
                if let Err(reason) = control.poll() {
                    return unknown(format!("{reason:?}"));
                }
                return (ScriptAnswer::Unsat, None);
            }
            match row.outcome {
                Outcome::CheckedSat => row.model,
                outcome => return unknown(format!("abstraction round {round}: {outcome:?}")),
            }
        } else {
            let decided = if round == 0 {
                let bind = |parsed: &Parsed, prepared: &Prepared, control: &CheckControl| {
                    bind_prepared(&originals, parsed, prepared, &limits, control)
                };
                decide_relaxation(
                    &mut script.as_bytes(),
                    control.clone(),
                    usize::MAX,
                    &bind as RelaxationBinding<'_>,
                )
            } else {
                decide_checked_refinement(
                    &mut script.as_bytes(),
                    &originals,
                    &claims,
                    control.clone(),
                    usize::MAX,
                )
            };
            let (decision, model) = match decided {
                Ok(_bound) => {
                    if let Err(reason) = control.poll() {
                        return unknown(format!("{reason:?}"));
                    }
                    return (ScriptAnswer::Unsat, None);
                }
                Err(decided) => decided,
            };
            if !matches!(decision, Decision::CheckedSat) {
                let reason = format!("abstraction round {round}: {decision:?}");
                if let (Decision::Incomplete(_), Some(last)) = (&decision, last.as_ref()) {
                    let (answer, model, at_root) = exhausted(
                        &source.originals,
                        &roots,
                        last,
                        &limits,
                        &control,
                        false,
                        &mut uncovered,
                        reason,
                    );
                    *printed = at_root;
                    return (answer, model);
                }
                return unknown(reason);
            }
            model
        };
        let Some(abstract_model) = model else {
            return unknown("abstraction has no model");
        };
        let model = lifted_candidate(&originals, &abstraction, &abstract_model, limits.bits);
        let outcome = evaluate_originals(
            &source.originals.nodes,
            &roots,
            &model,
            &RealLimits {
                unique_nodes: limits.work,
                rational_bits: limits.bits,
            },
            &control,
        );
        match outcome {
            RealEvaluation::Decided(verdict)
                if verdict.first_false.is_none()
                    && verdict.assertions.iter().all(|truth| *truth) =>
            {
                if let Err(reason) = control.poll() {
                    return unknown(format!("{reason:?}"));
                }
                return (ScriptAnswer::Sat, Some(model));
            }
            RealEvaluation::Stopped(reason) => return unknown(format!("{reason:?}")),
            outcome if round < rounds => {
                if round == 0 {
                    if !logic.is_integer() {
                        if let Some(searched) =
                            substituted_model(&source.originals, &roots, &model, &limits, &control)
                        {
                            return (ScriptAnswer::Sat, Some(searched));
                        }
                    }
                    if let Some(repaired) =
                        repair::search(&source.originals, logic.is_integer(), &model, &control)
                    {
                        return (ScriptAnswer::Sat, Some(repaired));
                    }
                }
                if round == REFINEMENT_ROUNDS && !logic.is_integer() {
                    let reason = format!("exact evaluation: {outcome:?}");
                    let result = exhausted(
                        &source.originals,
                        &roots,
                        &model,
                        &limits,
                        &control,
                        false,
                        &mut uncovered,
                        reason,
                    );
                    if result.0 == ScriptAnswer::Sat {
                        *printed = result.2;
                        return (result.0, result.1);
                    }
                    prefix_result = Some(result);
                }
                let next = refinement_lemmas(
                    &originals,
                    &abstraction,
                    &abstract_model,
                    &model,
                    limits.bits,
                    logic.is_integer(),
                )
                .into_iter()
                .filter(|(lemma, _)| !lemmas.contains(lemma))
                .collect::<Vec<_>>();
                if next.is_empty() {
                    let reason = format!("exact evaluation: {outcome:?}");
                    let (answer, model, at_root) = exhausted(
                        &source.originals,
                        &roots,
                        &model,
                        &limits,
                        &control,
                        logic.is_integer(),
                        &mut uncovered,
                        reason,
                    );
                    *printed = at_root;
                    return (answer, model);
                }
                if let Err(error) = meter.take(next.len()) {
                    return unknown(format!("refinement: {error:?}"));
                }
                for (lemma, claim) in next {
                    lemmas.push(lemma);
                    if let Some(claim) = claim {
                        claims.push(claim);
                    }
                }
                if !logic.is_integer() {
                    last = Some(model);
                }
            }
            outcome => {
                if let Some((answer, model, at_root)) = prefix_result {
                    *printed = at_root;
                    return (answer, model);
                }
                let reason = format!("exact evaluation: {outcome:?}");
                let (answer, model, at_root) = exhausted(
                    &source.originals,
                    &roots,
                    &model,
                    &limits,
                    &control,
                    logic.is_integer(),
                    &mut uncovered,
                    reason,
                );
                *printed = at_root;
                return (answer, model);
            }
        }
    }
    unknown("refinement rounds spent")
}

/// The lemmas of a spurious model: operand values are computed from the original nodes with every
/// fresh term at its abstract value.
fn refinement_lemmas(
    originals: &Originals,
    abstraction: &Abstraction,
    abstract_model: &RealModel,
    model: &RealModel,
    bits: usize,
    integer: bool,
) -> Vec<(String, Option<Claim>)> {
    let abstract_values: HashMap<&str, &RealEvalValue> = abstract_model
        .symbols
        .iter()
        .zip(abstract_model.symbol_values.iter())
        .filter_map(|(symbol, value)| {
            Some((
                symbol.name.as_str(),
                abstract_model
                    .values
                    .get(usize::try_from((*value)?).ok()?)?,
            ))
        })
        .collect();
    let values = refinement::values(
        &originals.nodes,
        &abstraction.names,
        &abstraction.fresh,
        &abstract_values,
        &model.values,
        bits,
    );
    refinement::lemmas(
        &originals.nodes,
        &abstraction.names,
        &abstraction.fresh,
        &values,
        integer,
        // Preserve the existing small/medium model-search regime. Extra cuts serve problems
        // above the source-size limits of both cell sampling and early substitution.
        originals.symbols.len() > search::SUBSTITUTION_SOURCE_SYMBOLS,
    )
}

mod exceptional;

#[path = "lowering/binding/nonlinear_interval.rs"]
pub(super) mod interval;

#[path = "nonlinear_abstraction/interval_proposal.rs"]
mod interval_proposal;
pub(super) use interval_proposal::refutes as interval_refutes;

#[path = "nonlinear_partial_assignment.rs"]
mod partial_assignment;
pub(super) use partial_assignment::search as partial_model;

#[path = "nonlinear_model_repair.rs"]
mod repair;
pub(super) use repair::bounded as bounded_model;
pub(super) use repair::covered as covered_model;

#[path = "nonlinear_refinement.rs"]
mod refinement;

#[path = "nonlinear_model_patching.rs"]
mod patching;

#[path = "nonlinear_integer_refinement.rs"]
mod integer_refinement;
pub(super) use integer_refinement::bounds::bounded_offsets;
pub(super) use integer_refinement::bounds::unsigned_offset_width;
pub(super) use integer_refinement::bounds::variable_widths as bounded_variable_widths;

#[path = "nonlinear_model_search.rs"]
mod search;

#[path = "nonlinear_separable_search.rs"]
mod separable;
pub(super) use separable::search as separable_integer_model;

#[path = "nonlinear_algebraic.rs"]
mod algebraic;
#[path = "nonlinear_subtropical.rs"]
mod subtropical;

#[cfg(test)]
#[path = "nonlinear_abstraction_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "nonlinear_checked_tests.rs"]
mod checked_tests;

#[cfg(test)]
#[path = "nonlinear_eager_tests.rs"]
mod eager_tests;

#[cfg(test)]
#[path = "nonlinear_model_lifting_tests.rs"]
mod lifting_tests;

#[cfg(test)]
#[path = "nonlinear_integer_schema_tests.rs"]
mod integer_schema_tests;
