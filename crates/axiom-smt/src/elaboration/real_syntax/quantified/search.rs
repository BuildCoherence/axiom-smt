use std::rc::Rc;

use super::checker::{self, CompositeReceipt};
use super::*;
#[cfg(test)]
use crate::elaboration::real_syntax::script::ArithmeticScript;
use crate::elaboration::real_syntax::script::{ScriptAnswer, ScriptModel};
use crate::engine::quantified::{substitute_with, AtomId, Incomplete, Lowering};
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader};

const ROUND_LIMIT: usize = 12;

#[cfg(test)]
#[path = "search/candidate_tests.rs"]
mod candidate_tests;
mod conflict;
mod selection;
mod vacuous;
const ENUMERATION_LIMIT: usize = 256;
// The first UF model tries conflict instances before this closed-trigger fallback.
const EARLY_TRIGGER_DELTA: usize = 8;

#[cfg(test)]
std::thread_local! {
    static PRODUCER_FAILURE: std::cell::Cell<u8> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
fn take_producer_failure(kind: u8) -> bool {
    PRODUCER_FAILURE.with(|failure| {
        if failure.get() == kind {
            failure.set(0);
            true
        } else {
            false
        }
    })
}

fn candidate<T>(result: Result<T, String>, control: &CheckControl) -> Result<Option<T>, String> {
    match result {
        Ok(value) => Ok(Some(value)),
        Err(_) => {
            control.poll().map_err(|e| format!("{e:?}"))?;
            Ok(None)
        }
    }
}

pub(crate) struct Accepted {
    source: String,
    transport: Transport,
    receipt: CompositeReceipt,
}

impl Accepted {
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn prepared_source(
        &self,
    ) -> (
        &super::super::RealSyntaxEnvironment,
        &[super::super::PreparedRealSyntaxGraph],
    ) {
        (self.transport.parsed.environment(), &self.transport.graphs)
    }

    pub(crate) fn matches(&self, source: &str) -> bool {
        self.source == source && self.receipt.refutes(&self.transport.snapshot)
    }
}

pub(crate) fn has_quantifiers(source: &str) -> bool {
    has_binders(source, 1)
}

pub(crate) fn has_binders(source: &str, mut remaining: usize) -> bool {
    let Ok(forms) = read(source) else {
        return false;
    };
    let mut todo: Vec<_> = forms.iter().collect();
    while let Some(form) = todo.pop() {
        if let SExprKind::List(children) = &form.kind {
            if children
                .first()
                .and_then(atom)
                .is_some_and(|h| matches!(h, "forall" | "exists"))
            {
                if let Some(SExprKind::List(binders)) = children.get(1).map(|v| &v.kind) {
                    remaining = remaining.saturating_sub(binders.len());
                    if remaining == 0 {
                        return true;
                    }
                }
            }
            todo.extend(children);
        }
    }
    false
}

pub(crate) fn check(
    source: &str,
    integer: bool,
    control: Rc<CheckControl>,
) -> Result<Option<Accepted>, String> {
    Ok(check_with_model(source, integer, control)?.0)
}

pub(crate) fn check_with_model(
    source: &str,
    integer: bool,
    control: Rc<CheckControl>,
) -> Result<(Option<Accepted>, Option<ScriptModel>), String> {
    let transport = Transport::capture(source, integer, &control)?;
    let uf = transport.parsed.environment().logic.has_uf();
    let initial = attempt(source, integer, transport, Rc::clone(&control), false);
    if !uf || initial.as_ref().is_ok_and(|(receipt, _)| receipt.is_some()) {
        return initial;
    }
    control.poll().map_err(|error| format!("{error:?}"))?;
    let fallback = Transport::capture(source, integer, &control)
        .and_then(|transport| attempt(source, integer, transport, Rc::clone(&control), true));
    control.poll().map_err(|error| format!("{error:?}"))?;
    match fallback {
        Ok((Some(receipt), _)) => Ok((Some(receipt), None)),
        _ => initial,
    }
}

fn attempt(
    source: &str,
    integer: bool,
    mut transport: Transport,
    control: Rc<CheckControl>,
    force_triggers: bool,
) -> Result<(Option<Accepted>, Option<ScriptModel>), String> {
    #[cfg(test)]
    if (!force_triggers && take_producer_failure(5)) || (force_triggers && take_producer_failure(6))
    {
        return Err("incomplete instance proposal".into());
    }
    let mut lowering = Lowering::of_query_controlled(&transport.snapshot, &control)
        .map_err(|e| format!("{e:?}"))?;
    lowering.limit_lemmas(INSTANCE_LIMIT);
    let mut budget = INSTANCE_LIMIT.saturating_sub(lowering.lemmas().len());
    let (refuted, model) = search(
        &mut transport,
        &mut lowering,
        integer,
        &control,
        0,
        &mut budget,
        force_triggers,
    )?;
    if !refuted {
        let names = (0..transport.parsed.environment().symbols.len())
            .map(|id| format!("v{id}"))
            .collect::<Vec<_>>();
        let model = model.and_then(|model| model.renamed_constants(&names));
        return Ok((None, model));
    }
    transport.snapshot = transport
        .session
        .prepare_query(&[], CheckLimits::default())
        .map_err(|e| format!("{e:?}"))?;
    let steps = lowering
        .certificate_with(&transport.snapshot, checker::NODE_BUDGET as u64, &control)
        .map_err(|e| format!("{e:?}"))?;
    Ok((
        checker::check(&transport, steps, control)?.map(|receipt| Accepted {
            source: source.to_owned(),
            transport,
            receipt,
        }),
        None,
    ))
}

fn charge(budget: &mut usize, count: usize) -> bool {
    match budget.checked_sub(count) {
        Some(left) => {
            *budget = left;
            true
        }
        None => {
            *budget = 0;
            false
        }
    }
}

fn trigger_round(
    lowering: &mut Lowering,
    control: &CheckControl,
    delta: usize,
) -> Result<usize, String> {
    let before = lowering.lemmas().len();
    let ceiling = before.saturating_add(delta).min(INSTANCE_LIMIT);
    match lowering.match_closed_triggers(ceiling, control) {
        Ok(_) | Err(Incomplete::Budget) => {}
        Err(error) => return Err(format!("{error:?}")),
    }
    Ok(lowering.lemmas().len() - before)
}

fn pending_quantifier(formula: &Formula, control: &CheckControl) -> Result<bool, String> {
    let mut todo = collected([formula], control)?;
    while let Some(formula) = todo.pop() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        match formula {
            Formula::Forall { .. } => return Ok(true),
            Formula::Ground { arguments, .. } => {
                reserve(&mut todo, arguments.len(), control)?;
                todo.extend(arguments);
            }
            _ => {}
        }
    }
    Ok(false)
}

fn quantifier_depth(lowering: &Lowering, control: &CheckControl) -> Result<usize, String> {
    let mut todo = collected(lowering.atoms().iter().map(|atom| (&atom.body, 1)), control)?;
    let mut maximum = 0;
    while let Some((formula, depth)) = todo.pop() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        maximum = maximum.max(depth);
        match formula {
            Formula::Forall { body, .. } => {
                reserve(&mut todo, 1, control)?;
                todo.push((body, depth + 1));
            }
            Formula::Ground { arguments, .. } => {
                reserve(&mut todo, arguments.len(), control)?;
                todo.extend(arguments.iter().map(|argument| (argument, depth)));
            }
            _ => {}
        }
    }
    Ok(maximum)
}

fn finish(
    transport: &Transport,
    lowering: &Lowering,
    integer: bool,
    control: &Rc<CheckControl>,
) -> Result<(bool, Option<ScriptModel>), String> {
    let roots = copied_formulas(lowering.roots().iter().chain(lowering.lemmas()), control)?;
    let query = ground(
        transport,
        integer,
        lowering.witness_sorts(),
        lowering.atom_count(),
        &roots,
        &[],
        None,
        control,
    )?;
    let (_, answer, model) = query.decide(integer, control)?;
    Ok((
        answer == ScriptAnswer::Unsat,
        if answer == ScriptAnswer::Sat {
            model
        } else {
            None
        },
    ))
}

fn seed(
    transport: &Transport,
    lowering: &Lowering,
    binders: &[Sort],
    control: &CheckControl,
) -> Result<Option<Vec<Formula>>, String> {
    let inventory = lowering
        .ground_terms_with(control)
        .map_err(|e| format!("{e:?}"))?;
    let mut tuple = Vec::new();
    reserve(&mut tuple, binders.len(), control)?;
    for sort in binders {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let Some(terms) = inventory.get(sort) else {
            return Ok(None);
        };
        let mut selected = None;
        for term in terms {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let leaf = match term {
                Formula::Witness { symbol, sort } => {
                    lowering.witness_sorts().get(*symbol as usize) == Some(sort)
                }
                Formula::Ground {
                    operator: Operator::BoolConst(_),
                    ..
                } => true,
                Formula::Ground {
                    operator: Operator::Apply(d),
                    arguments,
                    ..
                } => {
                    arguments.is_empty()
                        && matches!(
                            transport.meanings.get(d),
                            Some(Meaning::Variable(..) | Meaning::Number(..))
                        )
                }
                _ => false,
            };
            if leaf {
                selected = Some(term.copy_with(control).map_err(|e| format!("{e:?}"))?);
                break;
            }
        }
        let Some(term) = selected else {
            return Ok(None);
        };
        tuple.push(term);
    }
    Ok(Some(tuple))
}

fn search(
    transport: &mut Transport,
    lowering: &mut Lowering,
    integer: bool,
    control: &Rc<CheckControl>,
    depth: usize,
    budget: &mut usize,
    force_triggers: bool,
) -> Result<(bool, Option<ScriptModel>), String> {
    if depth > MAX_DEPTH {
        return Err("counterexample depth".into());
    }
    let uf = transport.parsed.environment().logic.has_uf();
    let eager_progress = quantifier_depth(lowering, control)? < ROUND_LIMIT;
    let match_nonlinear_terms = matches!(
        transport.parsed.environment().logic,
        RealSyntaxLogic::QfNia | RealSyntaxLogic::QfNra
    ) && !transport
        .meanings
        .values()
        .any(|meaning| matches!(meaning, Meaning::Operation(Op::IntegerDiv | Op::Mod, ..)));
    let mut rounds = 0;
    let mut fallback_rounds = 0;
    let mut seeded = std::collections::HashSet::new();
    let mut next_vacuous = 0;
    loop {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if *budget == 0 {
            return finish(transport, lowering, integer, control);
        }
        let previous_atoms = lowering.atom_count();
        let before = lowering.lemmas().len();
        if uf && force_triggers {
            let added = trigger_round(lowering, control, ENUMERATION_LIMIT)?;
            if !charge(budget, added) {
                return finish(transport, lowering, integer, control);
            }
        }
        if !uf {
            lowering
                .skolemize_all(control)
                .map_err(|e| format!("{e:?}"))?;
            vacuous::instantiate(transport, lowering, &mut next_vacuous, control)?;
            if !charge(budget, lowering.lemmas().len() - before) {
                return finish(transport, lowering, integer, control);
            }
        }
        let skolem_closed = previous_atoms == lowering.atom_count();
        let after_skolem = lowering.lemmas().len();
        // Deep prefixes retain the round budget's existing closure deferral.
        let before = if eager_progress { after_skolem } else { before };
        let prepare = |lowering: &Lowering| {
            let roots = copied_formulas(lowering.roots().iter().chain(lowering.lemmas()), control)?;
            let representatives = if uf {
                lowering
                    .ground_terms_with(control)
                    .map_err(|e| format!("{e:?}"))?
            } else {
                Default::default()
            };
            let mut sorts = collected(representatives.keys().copied(), control)?;
            sorts.sort_unstable_by_key(|sort| format!("{sort:?}"));
            let probes = copied_formulas(
                sorts.iter().flat_map(|sort| representatives[sort].iter()),
                control,
            )?;
            let query = ground(
                transport,
                integer,
                lowering.witness_sorts(),
                lowering.atom_count(),
                &roots,
                &probes,
                None,
                control,
            )?;
            Ok::<_, String>((query, representatives, probes))
        };
        let (mut text, mut representatives, mut probes) = prepare(lowering)?;
        let early = !force_triggers && uf && rounds == 0 && !text.requires_refinement();
        if !force_triggers && ((match_nonlinear_terms && rounds == 0) || text.requires_refinement())
        {
            let added = trigger_round(lowering, control, ENUMERATION_LIMIT)?;
            if !charge(budget, added) {
                return finish(transport, lowering, integer, control);
            }
            if added != 0 {
                (text, representatives, probes) = prepare(lowering)?;
            }
        }
        let (text, answer, model) = text.decide(integer, control)?;
        if answer == ScriptAnswer::Unsat {
            return Ok((true, None));
        }
        if answer != ScriptAnswer::Sat {
            return Ok((false, None));
        }
        let Some(model) = model else {
            return Ok((false, None));
        };
        if uf {
            let saved =
                conflict::saved_model(transport, lowering, &text, &model, &probes, control)?;
            let old = lowering.lemmas().len();
            lowering
                .activate_false_atoms(&saved, control)
                .map_err(|e| format!("{e:?}"))?;
            if lowering.lemmas().len() == old {
                lowering
                    .select_conflict_instances(
                        &saved,
                        &probes,
                        INSTANCE_LIMIT,
                        ENUMERATION_LIMIT,
                        control,
                    )
                    .map_err(|e| format!("{e:?}"))?;
            }
            if early && lowering.lemmas().len() == old {
                trigger_round(lowering, control, EARLY_TRIGGER_DELTA)?;
            }
            let added = lowering.lemmas().len() - old;
            if !charge(budget, added) {
                return finish(transport, lowering, integer, control);
            }
            if added != 0 {
                rounds += 1;
                if rounds >= ROUND_LIMIT * 4 {
                    return finish(transport, lowering, integer, control);
                }
                continue;
            }
        }
        let atoms = lowering.atom_count();
        let mut symbolic_progress = false;
        let mut validated = !uf && skolem_closed;
        let mut pending = Vec::new();
        for index in 0..atoms {
            control.poll().map_err(|e| format!("{e:?}"))?;
            match text.value(&format!("q{index}"), &model) {
                Some("true") => {}
                Some("false") => continue,
                _ => {
                    validated = false;
                    continue;
                }
            }
            reserve(&mut pending, 1, control)?;
            pending.push((
                index,
                !uf && pending_quantifier(&lowering.atoms()[index].body, control)?,
            ));
        }
        pending.sort_unstable_by_key(|(index, nested)| (*nested, *index));
        for (index, nested) in pending {
            validated &= !nested;
            control.poll().map_err(|e| format!("{e:?}"))?;
            // Give the ground solver the new instances before querying nested counterexamples.
            if nested && (!eager_progress || lowering.lemmas().len() != before) {
                break;
            }
            let entry = &lowering.atoms()[index];
            let binders = collected(entry.binders.iter().copied(), control)?;
            let body = entry
                .body
                .copy_with(control)
                .map_err(|e| format!("{e:?}"))?;
            if *budget == 0 {
                return finish(transport, lowering, integer, control);
            }
            if nested && !seeded.contains(&index) {
                if let Some(tuple) = seed(transport, lowering, &binders, control)? {
                    seeded.try_reserve(1).map_err(|_| memory_stop(control))?;
                    seeded.insert(index);
                    let old = lowering.lemmas().len();
                    lowering
                        .instantiate_with(AtomId(index as u32), &tuple, INSTANCE_LIMIT, control)
                        .map_err(|e| format!("{e:?}"))?;
                    let added = lowering.lemmas().len() - old;
                    if !charge(budget, added) {
                        return finish(transport, lowering, integer, control);
                    }
                    if added != 0 {
                        symbolic_progress = true;
                        continue;
                    }
                }
            }
            let start = lowering.witness_sorts().len();
            let dummy = collected(
                binders
                    .iter()
                    .enumerate()
                    .map(|(i, &sort)| Formula::Witness {
                        symbol: (start + i) as u32,
                        sort,
                    }),
                control,
            )?;
            let instance =
                substitute_with(&body, &dummy, 0, 0, control).map_err(|e| format!("{e:?}"))?;
            let witnesses = collected(
                lowering.witness_sorts().iter().chain(&binders).copied(),
                control,
            )?;
            let mut constraints = fixed(transport, lowering, &text, &model, control)?;
            reserve(&mut constraints, 1, control)?;
            constraints
                .push(lowering.not(instance.copy_with(control).map_err(|e| format!("{e:?}"))?));
            let query_probes = copied_formulas(probes.iter().chain(&dummy), control)?;
            let Ok(query) = ground(
                transport,
                integer,
                &witnesses,
                atoms,
                &constraints,
                &query_probes,
                Some(depth),
                control,
            ) else {
                validated = false;
                continue;
            };
            let (tuple, symbolic) = if !uf {
                let outcome = counterexample(
                    transport,
                    query.source(),
                    integer,
                    control,
                    depth + 1,
                    budget,
                )?;
                let values = match outcome {
                    CounterexampleOutcome::GroundUnsat => continue,
                    CounterexampleOutcome::Found(values) => values,
                    CounterexampleOutcome::Inconclusive => {
                        validated = false;
                        continue;
                    }
                };
                validated = false;
                let selected = selection::tuple(
                    transport,
                    lowering,
                    AtomId(index as u32),
                    &instance,
                    &binders,
                    start,
                    &values,
                    control,
                );
                #[cfg(test)]
                let selected = if take_producer_failure(1) {
                    Err("unsupported selected term".into())
                } else {
                    selected
                };
                let Some(selected) = candidate(selected, control)? else {
                    continue;
                };
                selected
            } else {
                let (query, answer, values) = query.decide(integer, control)?;
                if answer != ScriptAnswer::Sat {
                    continue;
                }
                let Some(values) = values else {
                    continue;
                };
                let mut tuple = Vec::new();
                reserve(&mut tuple, binders.len(), control)?;
                for (i, &sort) in binders.iter().enumerate() {
                    control.poll().map_err(|e| format!("{e:?}"))?;
                    let Some(value) = query.value(&format!("k{}", start + i), &values) else {
                        break;
                    };
                    tuple.push(if matches!(transport.ty(sort)?, Ty::Uninterpreted(_)) {
                        let Some(term) = representatives.get(&sort).and_then(|terms| {
                            terms
                                .iter()
                                .find(|term| query.term_value(term, &values) == Some(value))
                        }) else {
                            break;
                        };
                        term.copy_with(control).map_err(|e| format!("{e:?}"))?
                    } else if transport.ty(sort)? == Ty::Boolean {
                        Formula::Ground {
                            operator: Operator::BoolConst(value == "true"),
                            sort,
                            arguments: Box::new([]),
                        }
                    } else {
                        match numeric_representative(
                            transport,
                            lowering,
                            representatives.get(&sort).map_or(&[], Vec::as_slice),
                            &query,
                            &values,
                            value,
                            sort,
                        ) {
                            Some(term) => term,
                            None => transport.number(parse_number(value)?, sort)?,
                        }
                    });
                }
                (tuple, false)
            };
            if tuple.len() != binders.len() {
                continue;
            }
            if *budget == 0 {
                return finish(transport, lowering, integer, control);
            }
            let old = lowering.lemmas().len();
            lowering
                .instantiate_with(AtomId(index as u32), &tuple, INSTANCE_LIMIT, control)
                .map_err(|e| format!("{e:?}"))?;
            let added = lowering.lemmas().len() - old;
            if !charge(budget, added) {
                return finish(transport, lowering, integer, control);
            }
            symbolic_progress |= symbolic && added != 0;
        }
        if validated && lowering.lemmas().len() == after_skolem && lowering.atom_count() == atoms {
            return Ok((false, Some(model)));
        }
        transport.snapshot = transport
            .session
            .prepare_query(&[], CheckLimits::default())
            .map_err(|e| format!("{e:?}"))?;
        if lowering.lemmas().len() == before {
            let old = lowering.lemmas().len();
            match lowering.saturate(1, ENUMERATION_LIMIT, control) {
                Ok(()) | Err(Incomplete::Budget) => {}
                Err(e) => return Err(format!("{e:?}")),
            }
            if !charge(budget, lowering.lemmas().len() - old) {
                return finish(transport, lowering, integer, control);
            }
        }
        if lowering.lemmas().len() == before {
            return Ok((false, Some(model)));
        }
        rounds += 1;
        fallback_rounds = if symbolic_progress {
            0
        } else {
            fallback_rounds + 1
        };
        if (uf && rounds >= ROUND_LIMIT) || fallback_rounds >= ROUND_LIMIT {
            return Ok((false, Some(model)));
        }
    }
}

struct Counterexample {
    model: ScriptModel,
    names: Option<std::collections::HashMap<String, usize>>,
    literals: Vec<Formula>,
}

impl Counterexample {
    fn value(&self, name: &str) -> Option<&str> {
        match &self.names {
            Some(names) => self.model.value(&format!("v{}", names.get(name)?)),
            None => self.model.value(name),
        }
    }
}

enum CounterexampleOutcome {
    Found(Counterexample),
    GroundUnsat,
    Inconclusive,
}

fn counterexample(
    origin: &mut Transport,
    source: &str,
    integer: bool,
    control: &Rc<CheckControl>,
    depth: usize,
    budget: &mut usize,
) -> Result<CounterexampleOutcome, String> {
    control.poll().map_err(|e| format!("{e:?}"))?;
    #[cfg(test)]
    let source = if take_producer_failure(2) {
        "(set-logic QF_LRA)(assert (forall ((z Real)) (= (to_int z) 0)))"
    } else {
        source
    };
    if !has_quantifiers(source) {
        let (answer, model) = decide(
            source,
            integer,
            Rc::clone(control),
            !origin.parsed.environment().logic.has_uf(),
        )?;
        return Ok(match (answer, model) {
            (ScriptAnswer::Unsat, _) => CounterexampleOutcome::GroundUnsat,
            (ScriptAnswer::Sat, Some(model)) => CounterexampleOutcome::Found(Counterexample {
                model,
                names: None,
                literals: Vec::new(),
            }),
            _ => CounterexampleOutcome::Inconclusive,
        });
    }
    let Some(mut transport) = candidate(Transport::capture(source, integer, control), control)?
    else {
        return Ok(CounterexampleOutcome::Inconclusive);
    };
    let mut names = std::collections::HashMap::new();
    for (id, symbol) in transport.parsed.environment().symbols.iter().enumerate() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        names.try_reserve(1).map_err(|_| memory_stop(control))?;
        let mut name = String::new();
        name.try_reserve(symbol.name.len())
            .map_err(|_| memory_stop(control))?;
        name.push_str(&symbol.name);
        names.insert(name, id);
    }
    let mut lowering = Lowering::of_query_controlled(&transport.snapshot, control)
        .map_err(|e| format!("{e:?}"))?;
    lowering.limit_lemmas(INSTANCE_LIMIT);
    let (_, model) = search(
        &mut transport,
        &mut lowering,
        integer,
        control,
        depth,
        budget,
        false,
    )?;
    control.poll().map_err(|e| format!("{e:?}"))?;
    // These models select instances only; the original-query checker decides publication.
    let Some(model) = model else {
        return Ok(CounterexampleOutcome::Inconclusive);
    };
    let literals = selection::literals(origin, &transport, &lowering, &model, control)?;
    Ok(CounterexampleOutcome::Found(Counterexample {
        model,
        names: Some(names),
        literals,
    }))
}

fn memory_stop(control: &CheckControl) -> String {
    let reason = control
        .exhaust(crate::check_control::ResourceKind::Memory)
        .expect_err("allocation failure stops the check");
    format!("{:?}", Incomplete::Stopped(reason))
}

fn reserve<T>(
    values: &mut Vec<T>,
    additional: usize,
    control: &CheckControl,
) -> Result<(), String> {
    control.poll().map_err(|e| format!("{e:?}"))?;
    values
        .try_reserve(additional)
        .map_err(|_| memory_stop(control))
}

fn collected<T>(
    values: impl IntoIterator<Item = T>,
    control: &CheckControl,
) -> Result<Vec<T>, String> {
    let values = values.into_iter();
    let mut result = Vec::new();
    reserve(&mut result, values.size_hint().0, control)?;
    for value in values {
        reserve(&mut result, 1, control)?;
        result.push(value);
    }
    Ok(result)
}

fn copied_formulas<'a>(
    formulas: impl IntoIterator<Item = &'a Formula>,
    control: &CheckControl,
) -> Result<Vec<Formula>, String> {
    let mut copied = Vec::new();
    for formula in formulas {
        reserve(&mut copied, 1, control)?;
        copied.push(formula.copy_with(control).map_err(|e| format!("{e:?}"))?);
    }
    Ok(copied)
}

fn numeric_representative(
    transport: &Transport,
    lowering: &Lowering,
    terms: &[Formula],
    query: &Ground,
    model: &ScriptModel,
    value: &str,
    sort: Sort,
) -> Option<Formula> {
    terms
        .iter()
        .find(|term| {
            let leaf = match term {
                Formula::Witness {
                    symbol,
                    sort: actual,
                } => {
                    *actual == sort && lowering.witness_sorts().get(*symbol as usize) == Some(&sort)
                }
                Formula::Ground {
                    operator: Operator::Apply(declaration),
                    sort: actual,
                    arguments,
                } => {
                    *actual == sort
                        && arguments.is_empty()
                        && matches!(
                            transport.meanings.get(declaration),
                            Some(Meaning::Variable(..))
                        )
                }
                _ => false,
            };
            leaf && query.term_value(term, model) == Some(value)
        })
        .cloned()
}

fn fixed(
    transport: &mut Transport,
    lowering: &Lowering,
    candidate: &Ground,
    model: &ScriptModel,
    control: &CheckControl,
) -> Result<Vec<Formula>, String> {
    let mut entries = Vec::new();
    for (&declaration, meaning) in &transport.meanings {
        if let Meaning::Variable(id, ty) = meaning {
            reserve(&mut entries, 1, control)?;
            entries.push((
                format!("v{id}"),
                Formula::Ground {
                    operator: Operator::Apply(declaration),
                    sort: transport.sort(*ty)?,
                    arguments: Box::new([]),
                },
                *ty,
            ));
        }
    }
    entries.sort_unstable_by(|left, right| left.0.cmp(&right.0));
    for (i, &sort) in lowering.witness_sorts().iter().enumerate() {
        reserve(&mut entries, 1, control)?;
        entries.push((
            format!("k{i}"),
            Formula::Witness {
                symbol: i as u32,
                sort,
            },
            transport.ty(sort)?,
        ));
    }
    for i in 0..lowering.atom_count() {
        reserve(&mut entries, 1, control)?;
        entries.push((
            format!("q{i}"),
            Formula::Atom(AtomId(i as u32)),
            Ty::Boolean,
        ));
    }
    let mut fixed = Vec::new();
    for (name, term, ty) in entries {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if matches!(ty, Ty::Uninterpreted(_)) {
            continue;
        }
        let Some(value) = candidate.value(&name, model) else {
            continue;
        };
        reserve(&mut fixed, 1, control)?;
        fixed.push(fix(transport, term, ty, value)?);
    }
    if let Ground::Uf(candidate) = candidate {
        for term in candidate.terms() {
            let Formula::Ground {
                operator: Operator::Apply(declaration),
                ..
            } = term
            else {
                continue;
            };
            let Some(Meaning::Function(_, _, ty)) = transport.meanings.get(declaration) else {
                continue;
            };
            let ty = *ty;
            if matches!(ty, Ty::Uninterpreted(_)) {
                continue;
            }
            if let Some(value) = candidate.term_value(term, model) {
                reserve(&mut fixed, 1, control)?;
                fixed.push(fix(
                    transport,
                    term.copy_with(control).map_err(|e| format!("{e:?}"))?,
                    ty,
                    value,
                )?);
            }
        }
    }
    Ok(fixed)
}

fn fix(transport: &mut Transport, term: Formula, ty: Ty, value: &str) -> Result<Formula, String> {
    let value = if ty == Ty::Boolean {
        if !matches!(value, "true" | "false") {
            return Err("non-Boolean candidate".into());
        }
        Formula::Ground {
            operator: Operator::BoolConst(value == "true"),
            sort: transport.session.bool_sort(),
            arguments: Box::new([]),
        }
    } else {
        transport.number(parse_number(value)?, transport.sort(ty)?)?
    };
    Ok(Formula::Ground {
        operator: Operator::Equal,
        sort: transport.session.bool_sort(),
        arguments: vec![term, value].into(),
    })
}

fn decide(
    source: &str,
    integer: bool,
    control: Rc<CheckControl>,
    arithmetic: bool,
) -> Result<(ScriptAnswer, Option<ScriptModel>), String> {
    let (script, logic) = super::ground_script(source, integer, &control)?;
    let nonlinear = matches!(logic, RealSyntaxLogic::QfNia | RealSyntaxLogic::QfNra);
    let linear = nonlinear.then(|| script.linear_ground());
    #[cfg(test)]
    if take_producer_failure(7) {
        return Ok((ScriptAnswer::Unsat, None));
    }
    let (answer, model) = linear
        .as_ref()
        .unwrap_or(&script)
        .check_quantified_candidate(arithmetic && !integer && !nonlinear, Rc::clone(&control));
    let (answer, model) = if nonlinear && !matches!(answer, ScriptAnswer::Sat | ScriptAnswer::Unsat)
    {
        script.check_model(control)
    } else {
        (answer, model)
    };
    #[cfg(test)]
    let model = if take_producer_failure(8) {
        model.map(|model| {
            ScriptModel::from_constants(
                model
                    .constants()
                    .map(|(name, ty, value)| {
                        (
                            name.to_string(),
                            ty,
                            if name == "v0" { "(- 1.0)" } else { value }.to_string(),
                        )
                    })
                    .collect(),
            )
        })
    } else {
        model
    };
    Ok((answer, model))
}

enum Ground {
    Arithmetic(String),
    Uf(checker::Candidate),
}

impl Ground {
    fn requires_refinement(&self) -> bool {
        matches!(self, Self::Uf(candidate) if candidate.requires_refinement())
    }

    fn decide(
        mut self,
        integer: bool,
        control: &Rc<CheckControl>,
    ) -> Result<(Self, ScriptAnswer, Option<ScriptModel>), String> {
        loop {
            let (answer, model) = decide(
                self.source(),
                integer,
                Rc::clone(control),
                matches!(self, Self::Arithmetic(_)),
            )?;
            if answer == ScriptAnswer::Sat {
                if let (Self::Uf(candidate), Some(model)) = (&mut self, &model) {
                    if candidate.refine(model, control)? {
                        continue;
                    }
                }
            }
            return Ok((self, answer, model));
        }
    }
    fn source(&self) -> &str {
        match self {
            Self::Arithmetic(source) => source,
            Self::Uf(candidate) => &candidate.source,
        }
    }

    fn value<'a>(&self, name: &str, model: &'a ScriptModel) -> Option<&'a str> {
        match self {
            Self::Arithmetic(_) => model.value(name),
            Self::Uf(candidate) => candidate.value(name, model),
        }
    }

    fn term_value<'a>(&self, term: &Formula, model: &'a ScriptModel) -> Option<&'a str> {
        match self {
            Self::Arithmetic(_) => None,
            Self::Uf(candidate) => candidate.term_value(term, model),
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn ground(
    transport: &Transport,
    integer: bool,
    witnesses: &[Sort],
    atoms: usize,
    roots: &[Formula],
    probes: &[Formula],
    guard: Option<usize>,
    control: &CheckControl,
) -> Result<Ground, String> {
    if transport.parsed.environment().logic.is_integer() != integer {
        return Err("arithmetic ground logic family".into());
    }
    if transport.parsed.environment().logic.has_uf() {
        return checker::candidate(transport, roots, probes, control).map(Ground::Uf);
    }
    let mut source = format!(
        "(set-logic {})\n",
        super::existential::ground_logic(transport.parsed.environment().logic)
    );
    for (i, symbol) in transport.parsed.environment().symbols.iter().enumerate() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if !symbol.arg_sorts.is_empty() {
            return Err("arithmetic function declaration".into());
        }
        source.push_str(&format!(
            "(declare-const v{i} {})\n",
            sort_name(symbol.result_sort)?
        ));
    }
    for (i, &sort) in witnesses.iter().enumerate() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        source.push_str(&format!(
            "(declare-const k{i} {})\n",
            sort_name(transport.ty(sort)?)?
        ));
    }
    for i in 0..atoms {
        control.poll().map_err(|e| format!("{e:?}"))?;
        source.push_str(&format!("(declare-const q{i} Bool)\n"));
    }
    if let Some(guard) = guard {
        source.push_str(&format!(
            "(declare-const e{guard} Bool)\n(assert e{guard})\n"
        ));
    }
    let units = selection::units(transport, roots, atoms, control)?;
    for (index, root) in roots.iter().enumerate() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let value = units
            .as_ref()
            .and_then(|units| selection::truth(transport, root, units, control, 0));
        if value == Some(true) {
            continue;
        }
        #[cfg(test)]
        if units.is_some() && value.is_none() && take_producer_failure(4) {
            continue;
        }
        let text = term(transport, root, 0, &mut Vec::new(), control)?;
        if let Some(guard) = guard.filter(|_| index + 1 == roots.len()) {
            source.push_str(&format!("(assert (=> e{guard} {text}))\n"));
        } else {
            source.push_str(&format!("(assert {text})\n"));
        }
    }
    if let Some(units) = units {
        for (name, _, value) in units.model.constants() {
            control.poll().map_err(|e| format!("{e:?}"))?;
            source.push_str(&format!("(assert (= {name} {value}))\n"));
        }
    }
    Ok(Ground::Arithmetic(source))
}

fn term(
    transport: &Transport,
    formula: &Formula,
    depth: usize,
    bound: &mut Vec<String>,
    control: &CheckControl,
) -> Result<String, String> {
    term_under(transport, formula, depth, bound, &mut Vec::new(), control)
}

fn term_under(
    transport: &Transport,
    formula: &Formula,
    depth: usize,
    bound: &mut Vec<String>,
    guards: &mut Vec<(u32, bool)>,
    control: &CheckControl,
) -> Result<String, String> {
    control.poll().map_err(|e| format!("{e:?}"))?;
    if depth > MAX_DEPTH {
        return Err("ground arithmetic depth".into());
    }
    match formula {
        Formula::Ground {
            operator,
            arguments,
            ..
        } => {
            // A witness keeps the same identity in both branches and under
            // binders. Discard unreachable arms before arithmetic lowering.
            if let (Operator::Ite, [Formula::Witness { symbol, .. }, yes, no]) =
                (operator, arguments.as_ref())
            {
                if let Some(&(_, value)) = guards.iter().rev().find(|(id, _)| id == symbol) {
                    return term_under(
                        transport,
                        if value { yes } else { no },
                        depth + 1,
                        bound,
                        guards,
                        control,
                    );
                }
                reserve(guards, 1, control)?;
                guards.push((*symbol, true));
                let left = term_under(transport, yes, depth + 1, bound, guards, control)?;
                guards.pop();
                guards.push((*symbol, false));
                let right = term_under(transport, no, depth + 1, bound, guards, control)?;
                guards.pop();
                return Ok(format!("(ite k{symbol} {left} {right})"));
            }
            let head = match operator {
                Operator::BoolConst(value) => return Ok(value.to_string()),
                Operator::Apply(declaration) => match transport
                    .meanings
                    .get(declaration)
                    .ok_or("unbound arithmetic declaration")?
                {
                    Meaning::Number(value, ty) => return Ok(numeral(value, *ty == Ty::Real)),
                    Meaning::Variable(id, _) => return Ok(format!("v{id}")),
                    Meaning::Operation(operator, _, _) => spelling(*operator)?,
                    Meaning::Function(..) => return Err("unpurified search function".into()),
                },
                Operator::Not => "not",
                Operator::And => "and",
                Operator::Or => "or",
                Operator::Xor => "xor",
                Operator::Implies => "=>",
                Operator::Equal => "=",
                Operator::Distinct => "distinct",
                Operator::Ite => "ite",
                _ => return Err("non-arithmetic ground operator".into()),
            };
            let mut text = format!("({head}");
            for argument in arguments {
                control.poll().map_err(|e| format!("{e:?}"))?;
                text.push(' ');
                text.push_str(&term_under(
                    transport,
                    argument,
                    depth + 1,
                    bound,
                    guards,
                    control,
                )?);
            }
            text.push(')');
            Ok(text)
        }
        Formula::Witness { symbol, .. } => Ok(format!("k{symbol}")),
        Formula::Atom(atom) => Ok(format!("q{}", atom.0)),
        Formula::Bound { index, .. } => {
            let position = bound
                .len()
                .checked_sub(*index as usize + 1)
                .ok_or("open arithmetic counterexample")?;
            Ok(bound[position].clone())
        }
        Formula::Forall { binders, body } => {
            let start = bound.len();
            let mut text = String::from("(forall (");
            for &sort in binders {
                control.poll().map_err(|e| format!("{e:?}"))?;
                let name = format!("b{}", bound.len());
                text.push_str(&format!("({name} {})", sort_name(transport.ty(sort)?)?));
                bound.push(name);
            }
            text.push_str(") ");
            text.push_str(&term_under(
                transport,
                body,
                depth + 1,
                bound,
                guards,
                control,
            )?);
            bound.truncate(start);
            text.push(')');
            Ok(text)
        }
    }
}

fn read(source: &str) -> Result<Vec<SExpr>, String> {
    let mut reader = SExprReader::new("arithmetic-ground.smt2");
    reader
        .feed(source.as_bytes())
        .map_err(|e| format!("{e:?}"))?;
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader.next_form().map_err(|e| format!("{e:?}"))? {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => return Ok(forms),
            _ => return Err("unfinished arithmetic query".into()),
        }
    }
}

fn atom(form: &SExpr) -> Option<&str> {
    match &form.kind {
        SExprKind::Atom(t) => Some(&t.text),
        _ => None,
    }
}

fn parse_number(text: &str) -> Result<Rational, String> {
    fn value(form: &SExpr) -> Result<Rational, String> {
        if let Some(text) = atom(form) {
            let value = crate::certify::real_eval::RealRational::parse(text)
                .ok_or("arithmetic model numeral")?;
            return Ok(Rational::from((
                value.numerator().clone(),
                value.denominator().clone(),
            )));
        }
        let SExprKind::List(args) = &form.kind else {
            return Err("arithmetic model numeral".into());
        };
        match args.as_slice() {
            [op, arg] if atom(op) == Some("-") => Ok(-value(arg)?),
            [op, a, b] if atom(op) == Some("/") => {
                let b = value(b)?;
                if b == 0 {
                    return Err("model zero divisor".into());
                }
                Ok(value(a)? / b)
            }
            _ => Err("arithmetic model numeral".into()),
        }
    }
    let forms = read(text)?;
    let [form] = forms.as_slice() else {
        return Err("arithmetic model value".into());
    };
    value(form)
}

#[cfg(test)]
mod tests {
    #[test]
    fn a_failed_closed_counterquery_leaves_the_ordinary_refutation_available() {
        let _reset = Reset(PRODUCER_FAILURE.with(|failure| failure.replace(5)));
        let mut script = ArithmeticScript::new("LRA").unwrap();
        let mut reader = SExprReader::new("closed counterquery");
        reader
            .feed(b"(assert (forall ((x Real)) (> x 0)))")
            .unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("missing assertion")
        };
        script.command(Syntax::from_tree(&form).root());
        let result = script.check_for_core(Rc::new(CheckControl::new(&CheckLimits::default())));
        assert_eq!(result.answer, ScriptAnswer::Unsat);
        assert!(result.is_checked_unsat());
        assert_eq!(PRODUCER_FAILURE.with(|failure| failure.get()), 0);
    }

    #[test]
    fn incomplete_uf_search_retries_from_the_original_query() {
        let source = "(set-logic QF_UFLIA)(declare-fun f (Int) Int)
            (assert (forall ((x Int)) (= (f x) (+ x 1))))
            (assert (distinct (f 0) 1))";
        let _reset = Reset(PRODUCER_FAILURE.with(|failure| failure.replace(5)));
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let receipt = check(source, true, control).unwrap().unwrap();
        assert!(receipt.matches(source));
        assert_eq!(PRODUCER_FAILURE.with(|failure| failure.get()), 0);
    }

    #[test]
    fn an_accepted_ordinary_refutation_skips_trigger_fallback() {
        let source = "(set-logic QF_UFLIA)(declare-fun f (Int) Int)
            (assert (forall ((x Int)) (= (f x) (+ x 1))))
            (assert (distinct (f 0) 1))";
        let _reset = Reset(PRODUCER_FAILURE.with(|failure| failure.replace(6)));
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let receipt = check(source, true, control).unwrap().unwrap();
        assert!(receipt.matches(source));
        assert_eq!(PRODUCER_FAILURE.with(|failure| failure.get()), 6);
    }

    #[test]
    fn an_inconclusive_retry_cannot_publish_an_unchecked_model() {
        let source = "(set-logic QF_UFLIA)(declare-fun f (Int) Int)
            (assert (forall ((x Int)) (= x x)))";
        let _reset = Reset(PRODUCER_FAILURE.with(|failure| failure.replace(5)));
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(
            matches!(check_with_model(source, true, control), Err(reason) if reason == "incomplete instance proposal")
        );
        assert_eq!(PRODUCER_FAILURE.with(|failure| failure.get()), 0);
    }

    #[test]
    fn trigger_rescue_preserves_uncapped_ground_preparation() {
        for dense in [false, true] {
            let mut source = String::from(
                "(set-logic QF_UFLIA)(declare-fun f (Int) Int)
                (assert (forall ((x Int)) (= (f x) (+ x 1))))
                (assert (distinct (f 0) 1))",
            );
            if dense {
                for i in 0..94 {
                    source.push_str(&format!("(declare-const c{i} Int)(assert (>= (f c{i}) 0))"));
                }
            }
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let transport = Transport::capture(&source, true, &control).unwrap();
            let lowering = Lowering::of_query_controlled(&transport.snapshot, &control).unwrap();
            let query = ground(
                &transport,
                true,
                lowering.witness_sorts(),
                lowering.atom_count(),
                lowering.roots(),
                &[],
                None,
                &control,
            )
            .unwrap();
            assert_eq!(query.requires_refinement(), dense);
            let receipt = check(&source, true, control).unwrap().unwrap();
            assert!(receipt.matches(&source));
        }
    }

    #[test]
    fn closed_trigger_proposals_refute_dense_ground_queries() {
        let mut source = String::from(
            "(set-logic QF_UFLIA)(declare-fun f (Int) Int)
            (assert (forall ((x Int)) (= (f x) (+ x 1))))
            (assert (distinct (f 0) 1))",
        );
        for i in 0..94 {
            source.push_str(&format!("(declare-const c{i} Int)(assert (>= (f c{i}) 0))"));
        }
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let receipt = check(&source, true, control).unwrap().unwrap();
        assert!(receipt.matches(&source));
    }

    #[test]
    fn dense_ground_congruence_is_replayed_before_publication() {
        for refuted in [true, false] {
            let mut source = String::from(
                "(set-logic QF_UFLIA)(declare-fun f (Int) Int)
                (declare-fun g (Int) Int)(declare-const a Int)(declare-const b Int)
                (assert (<= a b))(assert (<= b a))(assert (= a 0))",
            );
            source.push_str(if refuted {
                "(assert (distinct (f a) (f b)))"
            } else {
                "(assert (distinct (f a) (g b)))"
            });
            for i in 0..94 {
                source.push_str(&format!(
                    "(declare-const c{i} Int)(assert (= c{i} 0))(assert (>= (f c{i}) 0))"
                ));
            }
            source.push_str("(assert (forall ((x Int)) (= x x)))");
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            Transport::capture(&source, true, &control).unwrap();
            let accepted = check(&source, true, Rc::clone(&control)).unwrap();
            assert!(control.poll().is_ok());
            assert_eq!(accepted.is_some(), refuted);
            if let Some(receipt) = accepted {
                assert!(receipt.matches(&source));
            }
        }
    }

    use super::*;
    use crate::engine::quantified::substitute;

    struct Reset(u8);

    impl Drop for Reset {
        fn drop(&mut self) {
            PRODUCER_FAILURE.with(|failure| failure.set(self.0));
        }
    }

    #[test]
    fn skolem_closure_keeps_nested_counterexamples_deferred() {
        let source = "(set-logic QF_LRA)(assert (forall ((x2 Real)) (exists ((x6 Real)) (forall ((x12 Real)) (exists ((x3 Real)) (forall ((x10 Real)) (exists ((x5 Real)) (forall ((x1 Real)) (exists ((x8 Real)) (forall ((x13 Real)) (exists ((x7 Real)) (forall ((x4 Real)) (exists ((x9 Real)) (let ((x11 (+ (* (- 1) x9) (+ (* x7 14) (* (- 5) x6))))) (<= (+ x11 (* x4 3)) 7)))))))))))))))";
        let _reset = Reset(PRODUCER_FAILURE.with(|failure| failure.replace(2)));
        let limits = CheckLimits {
            timeout: Some(std::time::Duration::from_secs(2)),
            ..CheckLimits::default()
        };
        let (refutation, _) =
            check_with_model(source, false, Rc::new(CheckControl::new(&limits))).unwrap();
        assert!(refutation.is_none());
        assert_eq!(PRODUCER_FAILURE.with(|failure| failure.get()), 2);
    }

    #[test]
    fn omitted_non_implied_roots_cannot_authorize_sat() {
        let body = "(declare-const a Int)(assert (forall ((x Int)) (>= (+ x 1) x)))(assert (> a 0))(assert (< a 0))";
        let source = format!("(set-logic QF_LIA){body}");
        let limits = CheckLimits {
            timeout: Some(std::time::Duration::from_secs(3)),
            ..CheckLimits::default()
        };
        let control = || Rc::new(CheckControl::new(&limits));
        assert!(check(&source, true, control()).unwrap().is_some());
        {
            let _reset = Reset(PRODUCER_FAILURE.with(|failure| failure.replace(4)));
            let (refutation, model) = check_with_model(&source, true, control()).unwrap();
            assert_eq!(PRODUCER_FAILURE.with(|failure| failure.get()), 0);
            assert!(refutation.is_none());
            assert!(checker::sat::check(&source, true, model.unwrap(), control()).is_none());
        }
        let mut script = ArithmeticScript::new("LIA").unwrap();
        let mut reader = crate::reader::FormReader::new("omitted-root.smt2");
        reader.feed(body.as_bytes()).unwrap();
        reader.finish();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            script.command(form);
        }
        let _reset = Reset(PRODUCER_FAILURE.with(|failure| failure.replace(4)));
        let (answer, model) = script.check_model(control());
        assert_eq!(PRODUCER_FAILURE.with(|failure| failure.get()), 0);
        assert!(matches!(answer, ScriptAnswer::Unknown(_)));
        assert!(model.is_none());
    }

    #[test]
    fn unit_gap_candidate_has_a_checked_model() {
        let source = "(set-logic QF_LIA)(declare-const a Int)(declare-const b Int)(assert (= b (+ a 1)))(assert (forall ((x Int)) (or (<= x a) (>= x b))))";
        let limits = CheckLimits {
            timeout: Some(std::time::Duration::from_secs(3)),
            ..CheckLimits::default()
        };
        let control = Rc::new(CheckControl::new(&limits));
        let result = check_with_model(source, true, control);
        let model = result.unwrap().1.unwrap();
        let receipt = checker::sat::check(source, true, model, Rc::new(CheckControl::new(&limits)));
        assert!(receipt.unwrap().matches(source));
    }

    #[test]
    fn counterexample_outcomes_distinguish_ground_refutation_from_incompleteness() {
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        let mut transport =
            Transport::capture("(set-logic QF_LIA)(assert true)", true, &control).unwrap();
        let mut budget = INSTANCE_LIMIT;
        assert!(matches!(
            counterexample(
                &mut transport,
                "(set-logic QF_LIA)(assert false)",
                true,
                &control,
                0,
                &mut budget
            )
            .unwrap(),
            CounterexampleOutcome::GroundUnsat
        ));
        assert!(matches!(
            counterexample(
                &mut transport,
                "(set-logic QF_LIA)(assert true)",
                true,
                &control,
                0,
                &mut budget
            )
            .unwrap(),
            CounterexampleOutcome::Found(_)
        ));
        assert!(matches!(
            counterexample(
                &mut transport,
                "(set-logic QF_LRA)(assert (forall ((x Real)) (= (to_int x) 0)))",
                false,
                &control,
                0,
                &mut budget
            )
            .unwrap(),
            CounterexampleOutcome::Inconclusive
        ));
    }

    #[test]
    fn nested_boolean_comparisons_keep_checked_refutations_fast() {
        for operation in ["=", "distinct"] {
            let mut body = "(< x a)".to_owned();
            for _ in 0..60 {
                body = format!("({operation} {body} p)");
            }
            let source = format!("(set-logic QF_LIA)(declare-const a Int)(declare-const p Bool)(assert (forall ((x Int)) {body}))");
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let start = std::time::Instant::now();
            let receipt = check(&source, true, control).unwrap().unwrap();
            assert!(receipt.matches(&source));
            assert!(start.elapsed() < std::time::Duration::from_secs(1));
        }
    }

    #[test]
    fn integer_counterexamples_cover_both_guard_values_and_unused_binders() {
        let query = |low: &str| {
            format!(
                "(set-logic QF_LIA)(declare-const p Bool)\
             (assert (forall ((x Int) (b Bool) (unused Int))\
             (or (not (= b p)) (ite b (ite b (< x 2) true) (ite b false {low})))))"
            )
        };
        let control = || Rc::new(CheckControl::new(&CheckLimits::default()));
        let impossible = query("(> x (- 3))");
        let receipt = check(&impossible, true, control()).unwrap().unwrap();
        assert!(receipt.matches(&impossible));
        let possible = query("(<= x x)");
        assert!(!receipt.matches(&possible));
        let (proof, model) = check_with_model(&possible, true, control()).unwrap();
        assert!(proof.is_none());
        let model = model.unwrap();
        assert_eq!(model.value("v0"), Some("false"));
        assert!(checker::sat::check(&possible, true, model, control())
            .is_some_and(|checked| checked.matches(&possible)));
    }

    #[test]
    fn model_cubes_produce_checked_instances_for_both_arithmetic_sorts() {
        for (integer, logic, sort, gap) in [
            (true, "QF_LIA", "Int", "2"),
            (false, "QF_LRA", "Real", "0.5"),
        ] {
            for body in [
                format!("(assert (forall ((x {sort})) (and (<= x a) (<= x b))))"),
                format!("(assert (= b (+ a {gap})))(assert (forall ((x {sort})) (or (<= x a) (>= x b))))"),
            ] {
                let source = format!("(set-logic {logic})(declare-const a {sort})(declare-const b {sort}){body}");
                let control = Rc::new(CheckControl::new(&CheckLimits::default()));
                let receipt = check(&source, integer, control).unwrap().unwrap();
                assert!(receipt.matches(&source));
            }
        }
    }

    #[test]
    fn symbolic_bounds_ignore_unused_binders_when_counting_fallbacks() {
        let source = include_str!("search/numeric_rounds.smt2");
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(check(source, false, control).unwrap().is_some());
    }

    #[test]
    fn symbolic_bounds_distinguish_model_fallbacks_from_symbolic_selection() {
        for (binders, body, fallback, expected) in [
            ("((x Real))", "(<= x 0)", true, false),
            ("((x Real))", "(<= x 0)", false, false),
            ("((x Real) (y Real))", "(= x y)", false, false),
            (
                "((x Real) (y Real))",
                "(and (<= x a) (<= y 0))",
                false,
                true,
            ),
            ("((x Real) (y Real))", "(<= x a)", false, true),
            (
                "((x Real) (y Real))",
                "(and (<= x a) (= (ite (= a 0) y 0) 0))",
                false,
                true,
            ),
        ] {
            let source = format!(
                "(set-logic QF_LRA)(declare-const a Real)(assert (forall {binders} {body}))"
            );
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let mut transport = Transport::capture(&source, false, &control).unwrap();
            let lowering = Lowering::of_query(&transport.snapshot).unwrap();
            let entry = &lowering.atoms()[0];
            let dummy: Vec<_> = entry
                .binders
                .iter()
                .enumerate()
                .map(|(symbol, &sort)| Formula::Witness {
                    symbol: symbol as u32,
                    sort,
                })
                .collect();
            let body = if fallback {
                Formula::Ground {
                    operator: Operator::BoolConst(true),
                    sort: transport.session.bool_sort(),
                    arguments: Box::new([]),
                }
            } else {
                substitute(&entry.body, &dummy, 0, 0).unwrap()
            };
            let (_, model) = decide("(set-logic QF_LRA)(declare-const v0 Real)(declare-const k0 Real)(declare-const k1 Real)(assert (= v0 0))(assert (= k0 1))(assert (= k1 0))", false, Rc::clone(&control), false).unwrap();
            let model = Counterexample {
                model: model.unwrap(),
                names: None,
                literals: Vec::new(),
            };
            let (_, symbolic) = selection::tuple(
                &mut transport,
                &lowering,
                AtomId(0),
                &body,
                &entry.binders,
                0,
                &model,
                &control,
            )
            .unwrap();
            assert_eq!(symbolic, expected, "{source}, fallback={fallback}");
        }
    }

    #[test]
    fn symbolic_bounds_skip_one_invalid_atom_and_keep_checked_refutations() {
        let source = "(set-logic QF_LRA)(declare-const b Bool)(declare-const c Real)(assert b)(assert (forall ((x Real)) (= (ite b x 0) 0)))(assert (forall ((y Real)) (<= y c)))";
        for kind in [1, 2] {
            let _reset = Reset(PRODUCER_FAILURE.with(|failure| failure.replace(kind)));
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let accepted = check(source, false, control).unwrap();
            assert_eq!(PRODUCER_FAILURE.with(|failure| failure.get()), 0);
            assert!(accepted.unwrap().matches(source));
        }
    }

    #[test]
    fn symbolic_bounds_recovery_preserves_stops() {
        let control = CheckControl::new(&CheckLimits::default());
        assert_eq!(
            candidate::<()>(Err("unsupported candidate".into()), &control).unwrap(),
            None
        );
        let token = crate::query::CancellationToken::new();
        token.cancel();
        let control = CheckControl::new(&CheckLimits {
            cancellation: Some(token),
            ..CheckLimits::default()
        });
        assert_eq!(
            candidate::<()>(Err("unsupported candidate".into()), &control),
            Err("Cancelled".into())
        );
    }

    #[test]
    fn symbolic_bounds_preserve_alternating_disjunction_refutations() {
        let source = include_str!("search/alternating_disjunction.smt2");
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(check(source, false, control).unwrap().is_some());
    }

    #[test]
    fn symbolic_bounds_refute_moving_upper_limits() {
        for (logic, sort, integer) in [("QF_LRA", "Real", false), ("QF_LIA", "Int", true)] {
            let source = format!("(set-logic {logic})(declare-const c {sort})(assert (forall ((x {sort})) (<= x c)))");
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            assert!(check(&source, integer, control).unwrap().is_some());
        }
    }

    #[test]
    fn symbolic_bounds_choose_a_concrete_real_midpoint() {
        let source = "(set-logic QF_LRA)(declare-const c Real)(assert (forall ((x Real)) (or (<= x c) (>= x (+ c 1)))))";
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(check(source, false, control).unwrap().is_some());
    }

    #[test]
    fn symbolic_bounds_recurse_through_alternating_quantifiers() {
        let source = "(set-logic QF_LRA)(assert (forall ((x Real)) (exists ((y Real)) (forall ((z Real)) (> y z)))))";
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(check(source, false, control).unwrap().is_some());
    }

    #[test]
    fn symbolic_bounds_prefer_a_symbolic_term_on_numeric_ties() {
        for (relation, constraint) in [("<", ">="), (">", "<=")] {
            let source = format!("(set-logic QF_LRA)(declare-const a Real)(assert ({constraint} a 0))(assert (forall ((x Real)) (or ({relation} x a) ({relation} x 0))))");
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let mut transport = Transport::capture(&source, false, &control).unwrap();
            let lowering = Lowering::of_query(&transport.snapshot).unwrap();
            let entry = &lowering.atoms()[0];
            let dummy = Formula::Witness {
                symbol: 0,
                sort: entry.binders[0],
            };
            let body = substitute(&entry.body, &[dummy], 0, 0).unwrap();
            let (_, model) = decide("(set-logic QF_LRA)(declare-const v0 Real)(declare-const k0 Real)(assert (= v0 0))(assert (= k0 0))", false, Rc::clone(&control), false).unwrap();
            let model = Counterexample {
                model: model.unwrap(),
                names: None,
                literals: Vec::new(),
            };
            let (tuple, _) = selection::tuple(
                &mut transport,
                &lowering,
                AtomId(0),
                &body,
                &entry.binders,
                0,
                &model,
                &control,
            )
            .unwrap();
            let selected = term(&transport, &tuple[0], 0, &mut Vec::new(), &control).unwrap();
            let query = format!(
                "(set-logic QF_LRA)(declare-const v0 Real)(assert (not (= {selected} v0)))"
            );
            assert_eq!(
                decide(&query, false, Rc::clone(&control), false).unwrap().0,
                ScriptAnswer::Unsat
            );
            assert!(check(&source, false, control).unwrap().is_some());
        }
    }

    #[test]
    fn symbolic_bounds_exhaustion_keeps_ground_refutations_checked() {
        for (body, unsat) in [("(= x 0)", true), ("(or (< x 0) (>= x 0))", false)] {
            let source = format!("(set-logic QF_LRA)(assert (forall ((x Real)) {body}))");
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let mut transport = Transport::capture(&source, false, &control).unwrap();
            let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
            let sort = lowering.atoms()[0].binders[0];
            let one = transport.number(Rational::from(1), sort).unwrap();
            lowering
                .instantiate(AtomId(0), &[one], INSTANCE_LIMIT)
                .unwrap();
            let mut budget = 1;
            assert!(!charge(&mut budget, 2));
            assert_eq!(budget, 0);
            assert_eq!(
                search(
                    &mut transport,
                    &mut lowering,
                    false,
                    &control,
                    0,
                    &mut budget,
                    false,
                )
                .unwrap()
                .0,
                unsat
            );
            transport.snapshot = transport
                .session
                .prepare_query(&[], CheckLimits::default())
                .unwrap();
            let steps = lowering
                .certificate_with(&transport.snapshot, checker::NODE_BUDGET as u64, &control)
                .unwrap();
            assert_eq!(
                checker::check(&transport, steps, control)
                    .unwrap()
                    .is_some(),
                unsat
            );
        }
    }

    #[test]
    fn symbolic_bounds_preserve_nested_disjunction_refutations() {
        let source = include_str!("search/nested_disjunction.smt2");
        let control = Rc::new(CheckControl::new(&CheckLimits {
            timeout: Some(std::time::Duration::from_secs(120)),
            ..CheckLimits::default()
        }));
        assert!(check(source, false, control).unwrap().is_some());
    }

    #[test]
    fn symbolic_bounds_compose_inner_interval_bounds() {
        for coefficient in [1, 2] {
            let source = format!("(set-logic QF_LRA)(declare-const a Real)(assert (forall ((x Real)) (exists ((y Real)) (and (> (* {coefficient} y) x) (< y a)))))");
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            assert!(check(&source, false, control).unwrap().is_some());
        }
    }

    #[test]
    fn symbolic_bounds_recurse_with_free_parameters() {
        for source in [
            "(set-logic QF_LRA)(declare-const c Real)(assert (forall ((x Real)) (exists ((y Real)) (and (= y x) (forall ((z Real)) (<= z c))))))",
            "(set-logic QF_LRA)(assert (forall ((b Bool)) (exists ((x Real)) (forall ((y Real)) (and b (> x y))))))",
        ] {
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            assert!(check(source, false, control).unwrap().is_some());
        }
    }

    #[test]
    fn symbolic_bounds_cover_relations_and_multiple_variables() {
        for (logic, sort, integer) in [("QF_LRA", "Real", false), ("QF_LIA", "Int", true)] {
            for relation in ["<", "<=", ">", ">=", "=", "distinct"] {
                let source = format!("(set-logic {logic})(declare-const c {sort})(assert (forall ((x {sort}) (y {sort})) ({relation} (+ x y) c)))");
                let control = Rc::new(CheckControl::new(&CheckLimits::default()));
                assert!(
                    check(&source, integer, control).unwrap().is_some(),
                    "{sort} {relation}"
                );
            }
        }
    }

    #[test]
    fn symbolic_bounds_keep_nonunit_integer_quotients_incomplete() {
        let source = "(set-logic QF_LIA)(declare-const a Int)(assert (forall ((x Int)) (or (< (* 2 x) a) (> (* 2 x) (+ a 1)))))";
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(check(source, true, control).unwrap().is_none());
    }

    #[test]
    fn symbolic_bounds_do_not_refute_satisfiable_alternation() {
        let source = "(set-logic QF_LRA)(assert (forall ((x Real)) (exists ((y Real)) (> y x))))";
        let control = Rc::new(CheckControl::new(&CheckLimits::default()));
        assert!(check(source, false, control).unwrap().is_none());
    }

    #[test]
    fn variable_pins_preserve_names_values_and_lexical_order() {
        for (logic, numeric, integer) in [("QF_LIA", "Int", true), ("QF_LRA", "Real", false)] {
            let mut source = format!("(set-logic {logic})");
            for i in 0..12 {
                source.push_str(&format!(
                    "(declare-const c{i} {numeric})(assert (= c{i} {i}))"
                ));
            }
            source.push_str(&format!(
                "(declare-const b Bool)(assert b)
                 (assert (exists ((x {numeric})) (= x c0)))
                 (assert (forall ((y {numeric})) (= y y)))"
            ));
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let mut transport = Transport::capture(&source, integer, &control).unwrap();
            let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
            lowering.skolemize_all(&control).unwrap();
            let roots: Vec<_> = lowering
                .roots()
                .iter()
                .chain(lowering.lemmas())
                .cloned()
                .collect();
            let query = ground(
                &transport,
                integer,
                lowering.witness_sorts(),
                lowering.atom_count(),
                &roots,
                &[],
                None,
                &control,
            )
            .unwrap();
            let (answer, model) =
                decide(query.source(), integer, Rc::clone(&control), false).unwrap();
            assert_eq!(answer, ScriptAnswer::Sat);
            let model = model.unwrap();
            let mut meanings: Vec<_> = transport
                .meanings
                .iter()
                .map(|(&declaration, meaning)| (declaration, meaning.clone()))
                .collect();
            meanings.sort_unstable_by_key(|(declaration, _)| declaration.index());
            let mut previous = None;
            for _ in 0..2 {
                transport.meanings = meanings.iter().cloned().collect();
                let pins = fixed(&mut transport, &lowering, &query, &model, &control).unwrap();
                let names: Vec<_> = pins
                    .iter()
                    .map(|pin| {
                        let Formula::Ground { arguments, .. } = pin else {
                            panic!("fixed equality")
                        };
                        term(&transport, &arguments[0], 0, &mut Vec::new(), &control).unwrap()
                    })
                    .collect();
                assert_eq!(
                    &names[..13],
                    [
                        "v0", "v1", "v10", "v11", "v12", "v2", "v3", "v4", "v5", "v6", "v7", "v8",
                        "v9"
                    ]
                );
                assert!(names[13..].iter().any(|name| name.starts_with('k')));
                assert!(names[13..].iter().any(|name| name.starts_with('q')));
                let serialized: Vec<_> = pins
                    .iter()
                    .map(|pin| term(&transport, pin, 0, &mut Vec::new(), &control).unwrap())
                    .collect();
                if let Some(previous) = &previous {
                    assert_eq!(&serialized, previous);
                }
                previous = Some(serialized);
                let mut pinned = roots.clone();
                pinned.extend(pins);
                let query = ground(
                    &transport,
                    integer,
                    lowering.witness_sorts(),
                    lowering.atom_count(),
                    &pinned,
                    &[],
                    None,
                    &control,
                )
                .unwrap();
                assert_eq!(
                    decide(query.source(), integer, Rc::clone(&control), false)
                        .unwrap()
                        .0,
                    ScriptAnswer::Sat
                );
                meanings.reverse();
            }
        }
    }

    #[test]
    fn quantified_uf_candidates_fix_scalar_results_and_reuse_only_registered_leaves() {
        for (logic, numeric, integer) in [("QF_UFLIA", "Int", true), ("QF_UFLRA", "Real", false)] {
            let control = Rc::new(CheckControl::new(&CheckLimits::default()));
            let source = format!("(set-logic {logic})(declare-sort U 0)(declare-const u U)(declare-fun f (U) {numeric})(declare-fun h (U) U)(declare-fun p (U) Bool)(assert (= (f u) 2))(assert (= (h u) u))(assert (p u))(assert (forall ((x {numeric})) (= x x)))");
            let mut transport = Transport::capture(&source, integer, &control).unwrap();
            let mut lowering = Lowering::of_query(&transport.snapshot).unwrap();
            lowering.skolemize_all(&control).unwrap();
            let roots: Vec<_> = lowering
                .roots()
                .iter()
                .chain(lowering.lemmas())
                .cloned()
                .collect();
            let sort = transport
                .sort(if integer { Ty::Integer } else { Ty::Real })
                .unwrap();
            let witness = Formula::Witness { symbol: 0, sort };
            let ghost = Formula::Witness { symbol: 999, sort };
            let query = ground(
                &transport,
                integer,
                lowering.witness_sorts(),
                lowering.atom_count(),
                &roots,
                &[witness.clone(), ghost.clone()],
                None,
                &control,
            )
            .unwrap();
            let (answer, model) =
                decide(query.source(), integer, Rc::clone(&control), false).unwrap();
            assert_eq!(answer, ScriptAnswer::Sat);
            let model = model.unwrap();
            let fixed = fixed(&mut transport, &lowering, &query, &model, &control).unwrap();
            let mut result_sorts = Vec::new();
            for equality in fixed {
                let Formula::Ground { arguments, .. } = equality else {
                    panic!("fixed equality")
                };
                if let Formula::Ground {
                    operator: Operator::Apply(declaration),
                    ..
                } = &arguments[0]
                {
                    if let Some(Meaning::Function(_, _, sort)) = transport.meanings.get(declaration)
                    {
                        result_sorts.push(*sort);
                    }
                }
            }
            assert_eq!(result_sorts.len(), 2);
            assert!(result_sorts.contains(&Ty::Boolean));
            assert!(result_sorts.contains(&if integer { Ty::Integer } else { Ty::Real }));
            let value = query.term_value(&witness, &model).unwrap();
            assert_eq!(
                numeric_representative(
                    &transport,
                    &lowering,
                    &[ghost.clone(), witness.clone()],
                    &query,
                    &model,
                    value,
                    sort
                ),
                Some(witness)
            );
            assert!(numeric_representative(
                &transport,
                &lowering,
                &[ghost],
                &query,
                &model,
                value,
                sort
            )
            .is_none());
            if let Ground::Uf(candidate) = &query {
                let application = candidate.terms().find(|term| matches!(term, Formula::Ground { operator: Operator::Apply(declaration), .. } if matches!(transport.meanings.get(declaration), Some(Meaning::Function(_, _, ty)) if *ty == if integer { Ty::Integer } else { Ty::Real }))).unwrap();
                let value = candidate.term_value(application, &model).unwrap();
                assert!(numeric_representative(
                    &transport,
                    &lowering,
                    std::slice::from_ref(application),
                    &query,
                    &model,
                    value,
                    sort
                )
                .is_none());
            } else {
                panic!("UF candidate")
            }
        }
    }
}
