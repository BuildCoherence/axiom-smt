use super::*;
use crate::session::{decide_quantified_bv_ground, QuantifiedBvGroundOutcome};
use std::collections::HashSet;

type Point = Vec<Vec<Value>>;

struct Prefix {
    body: OriginalFormulaRef,
    depth: usize,
    binders: Vec<Sort>,
}

struct Query<'a> {
    snapshot: &'a QuerySnapshot,
    globals: Vec<(Declaration, Sort)>,
    prefixes: Vec<Prefix>,
}

fn memory(control: &CheckControl) -> Failure {
    Failure::Stopped(control.exhaust(ResourceKind::Memory).unwrap_err())
}

fn vector<T>(capacity: usize, control: &CheckControl) -> Result<Vec<T>, Failure> {
    let mut result = Vec::new();
    result.try_reserve(capacity).map_err(|_| memory(control))?;
    Ok(result)
}

impl<'a> Query<'a> {
    fn new(snapshot: &'a QuerySnapshot, control: &CheckControl) -> Result<Option<Self>, Failure> {
        if !matches!(snapshot.config().logic, Logic::Bv | Logic::QfBv) {
            return Ok(None);
        }
        let mut globals = Vec::new();
        for (declaration, signature) in snapshot.live_declarations() {
            control.poll().map_err(Failure::Stopped)?;
            if !signature.arguments.is_empty() || sort(snapshot, signature.result).is_err() {
                return Ok(None);
            }
            globals.try_reserve(1).map_err(|_| memory(control))?;
            globals.push((declaration, signature.result));
        }
        let view = snapshot.original_view().map_err(Failure::Originals)?;
        let mut prefixes = Vec::new();
        let mut has_universal = false;
        let mut seen = HashSet::new();
        for root in view
            .assertions()
            .map(|fact| fact.root)
            .chain(view.assumptions().map(|fact| fact.root))
        {
            let mut prefix = Prefix {
                body: root,
                depth: 0,
                binders: Vec::new(),
            };
            while let OriginalFormulaRef::Syntax(id) = prefix.body {
                control.poll().map_err(Failure::Stopped)?;
                let node = view.node(id).map_err(Failure::Originals)?;
                if node.kind != OriginalKind::Forall {
                    break;
                }
                if prefix.depth >= MAX_DEPTH {
                    return Err(Failure::Budget);
                }
                let &[body] = node.arguments else {
                    return Err(Failure::Invalid);
                };
                if node.sort != snapshot.bool_sort() || node.binders.is_empty() {
                    return Err(Failure::Invalid);
                }
                prefix
                    .binders
                    .try_reserve(node.binders.len())
                    .map_err(|_| memory(control))?;
                for &binder in node.binders {
                    sort(snapshot, binder)?;
                    prefix.binders.push(binder);
                }
                has_universal = true;
                prefix.body = OriginalFormulaRef::Syntax(body);
                prefix.depth += 1;
            }
            let mut pending = vector(1, control)?;
            pending.push(prefix.body);
            while let Some(reference) = pending.pop() {
                control.poll().map_err(Failure::Stopped)?;
                let OriginalFormulaRef::Syntax(id) = reference else {
                    continue;
                };
                if seen.contains(&id) {
                    continue;
                }
                seen.try_reserve(1).map_err(|_| memory(control))?;
                seen.insert(id);
                let node = view.node(id).map_err(Failure::Originals)?;
                if matches!(node.kind, OriginalKind::Forall | OriginalKind::Exists) {
                    return Ok(None);
                }
                sort(snapshot, node.sort)?;
                pending
                    .try_reserve(node.arguments.len())
                    .map_err(|_| memory(control))?;
                pending.extend(
                    node.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Syntax),
                );
            }
            prefixes.try_reserve(1).map_err(|_| memory(control))?;
            prefixes.push(prefix);
        }
        Ok(has_universal.then_some(Self {
            snapshot,
            globals,
            prefixes,
        }))
    }

    fn seed(&self, point: u8, control: &CheckControl) -> Result<Point, Failure> {
        let mut result = vector(self.prefixes.len(), control)?;
        for prefix in &self.prefixes {
            let mut values = vector(prefix.binders.len(), control)?;
            for &binder in &prefix.binders {
                control.poll().map_err(Failure::Stopped)?;
                values.push(scalar(self.snapshot, binder, point)?);
            }
            result.push(values);
        }
        Ok(result)
    }

    fn instance(&self, rebuild: &mut Rebuild<'_>, point: &Point) -> Result<Vec<Term>, Failure> {
        if point.len() != self.prefixes.len() {
            return Err(Failure::Invalid);
        }
        let mut roots = vector(self.prefixes.len(), rebuild.control)?;
        for (prefix, values) in self.prefixes.iter().zip(point) {
            if values.len() != prefix.binders.len() {
                return Err(Failure::Invalid);
            }
            rebuild.cache.clear();
            rebuild.environment.clear();
            rebuild
                .environment
                .try_reserve(prefix.binders.len())
                .map_err(|_| memory(rebuild.control))?;
            let mut terms = vector(values.len(), rebuild.control)?;
            for (&binder, value) in prefix.binders.iter().zip(values) {
                checked_value(value, sort(self.snapshot, binder)?)?;
                terms.push(rebuild.value(value)?);
                rebuild.environment.push(binder);
            }
            rebuild.bound_terms = Some(terms);
            roots.push(rebuild.formula(prefix.body, prefix.depth)?);
        }
        Ok(roots)
    }

    fn candidate(
        &self,
        samples: &[Point],
        control: &CheckControl,
        budget: usize,
    ) -> Result<Option<Interpretation>, Failure> {
        let empty = Interpretation::default();
        let mut rebuild = builder(self.snapshot, &empty, control, budget)?;
        let mut global_terms = HashMap::new();
        global_terms
            .try_reserve(self.globals.len())
            .map_err(|_| memory(control))?;
        let mut images = vector(self.globals.len(), control)?;
        for (index, &(original, original_sort)) in self.globals.iter().enumerate() {
            control.poll().map_err(Failure::Stopped)?;
            let mapped = rebuild.mapped_sort(original_sort)?;
            let declaration = rebuild
                .session
                .declare(format!("model_global_{index}"), &[], mapped)
                .map_err(|_| Failure::Invalid)?;
            let term = rebuild
                .session
                .apply(declaration, &[])
                .map_err(|_| Failure::Invalid)?;
            global_terms.insert(original, term);
            images.push((original, declaration, original_sort));
        }
        rebuild.global_terms = Some(global_terms);
        for point in samples {
            for root in self.instance(&mut rebuild, point)? {
                rebuild
                    .session
                    .assert(root, None)
                    .map_err(|_| Failure::Invalid)?;
            }
        }
        let private = rebuild
            .session
            .prepare_query(&[], CheckLimits::default())
            .map_err(|_| Failure::Invalid)?;
        match decide_quantified_bv_ground(&private, control) {
            Some(QuantifiedBvGroundOutcome::Sat(model)) => {
                let mut interpretation = Interpretation::default();
                interpretation
                    .constants
                    .try_reserve(images.len())
                    .map_err(|_| memory(control))?;
                for (original, declaration, original_sort) in images {
                    let value = match model.constants.get(&declaration) {
                        Some(value) => value.clone(),
                        None => scalar(self.snapshot, original_sort, 0)?,
                    };
                    checked_value(&value, sort(self.snapshot, original_sort)?)?;
                    interpretation.constants.insert(original, value);
                }
                checked_interpretation(self.snapshot, &interpretation)?;
                Ok(Some(interpretation))
            }
            _ => {
                control.poll().map_err(Failure::Stopped)?;
                Ok(None)
            }
        }
    }

    fn counterexample(
        &self,
        interpretation: &Interpretation,
        control: &CheckControl,
        budget: usize,
    ) -> Result<Counterexample, Failure> {
        checked_interpretation(self.snapshot, interpretation)?;
        let mut rebuild = builder(self.snapshot, interpretation, control, budget)?;
        let mut roots = vector(self.prefixes.len(), control)?;
        let mut variables = vector(self.prefixes.len(), control)?;
        let mut next_name = 0usize;
        for prefix in &self.prefixes {
            rebuild.cache.clear();
            rebuild.environment.clear();
            rebuild
                .environment
                .try_reserve(prefix.binders.len())
                .map_err(|_| memory(control))?;
            let mut terms = vector(prefix.binders.len(), control)?;
            let mut declarations = vector(prefix.binders.len(), control)?;
            for &binder in &prefix.binders {
                control.poll().map_err(Failure::Stopped)?;
                let mapped = rebuild.mapped_sort(binder)?;
                let declaration = rebuild
                    .session
                    .declare(format!("model_bound_{next_name}"), &[], mapped)
                    .map_err(|_| Failure::Invalid)?;
                next_name = next_name.checked_add(1).ok_or(Failure::Budget)?;
                terms.push(
                    rebuild
                        .session
                        .apply(declaration, &[])
                        .map_err(|_| Failure::Invalid)?,
                );
                declarations.push(declaration);
                rebuild.environment.push(binder);
            }
            rebuild.bound_terms = Some(terms);
            roots.push(rebuild.formula(prefix.body, prefix.depth)?);
            variables.push(declarations);
        }
        let conjunction = match roots.as_slice() {
            [] => rebuild.session.bool_const(true),
            [only] => Ok(*only),
            _ => rebuild.session.construct(Operator::And, &roots),
        }
        .map_err(|_| Failure::Invalid)?;
        let negation = rebuild
            .session
            .construct(Operator::Not, &[conjunction])
            .map_err(|_| Failure::Invalid)?;
        rebuild
            .session
            .assert(negation, None)
            .map_err(|_| Failure::Invalid)?;
        let private = rebuild
            .session
            .prepare_query(&[], CheckLimits::default())
            .map_err(|_| Failure::Invalid)?;
        match decide_quantified_bv_ground(&private, control) {
            Some(QuantifiedBvGroundOutcome::Unsat(receipt)) if receipt.matches(&private) => {
                Ok(Counterexample::Valid)
            }
            Some(QuantifiedBvGroundOutcome::Unsat(_)) => Err(Failure::Invalid),
            Some(QuantifiedBvGroundOutcome::Sat(model)) => {
                let mut point = vector(self.prefixes.len(), control)?;
                for (prefix, declarations) in self.prefixes.iter().zip(variables) {
                    let mut values = vector(prefix.binders.len(), control)?;
                    for (&binder, declaration) in prefix.binders.iter().zip(declarations) {
                        let value = match model.constants.get(&declaration) {
                            Some(value) => value.clone(),
                            None => scalar(self.snapshot, binder, 0)?,
                        };
                        checked_value(&value, sort(self.snapshot, binder)?)?;
                        values.push(value);
                    }
                    point.push(values);
                }
                Ok(Counterexample::Values(point))
            }
            _ => {
                control.poll().map_err(Failure::Stopped)?;
                Ok(Counterexample::Unknown)
            }
        }
    }
}

enum Counterexample {
    Valid,
    Values(Point),
    Unknown,
}

fn scalar(snapshot: &QuerySnapshot, original: Sort, point: u8) -> Result<Value, Failure> {
    Ok(match sort(snapshot, original)? {
        BvSort::Boolean => Value::Bool(point != 0),
        BvSort::BitVec { width } => {
            let integer = if point == 2 {
                (rug::Integer::from(1) << width) - 1
            } else {
                rug::Integer::from(point)
            };
            Value::Word(Word::try_from_int(width, integer).map_err(|_| Failure::Invalid)?)
        }
    })
}

fn builder<'a>(
    snapshot: &'a QuerySnapshot,
    interpretation: &'a Interpretation,
    control: &'a CheckControl,
    budget: usize,
) -> Result<Rebuild<'a>, Failure> {
    Ok(Rebuild {
        snapshot,
        interpretation,
        control,
        session: Session::try_with_config(SessionConfig {
            logic: Logic::QfBv,
            ..Default::default()
        })
        .map_err(|_| Failure::Unsupported)?,
        environment: Vec::new(),
        bound_terms: Some(Vec::new()),
        global_terms: None,
        cache: HashMap::new(),
        last_height: 0,
        nodes: 0,
        budget,
    })
}

pub(crate) fn propose(
    snapshot: &QuerySnapshot,
    control: &CheckControl,
    node_budget: usize,
    round_budget: usize,
) -> Result<Option<Interpretation>, Failure> {
    let Some(query) = Query::new(snapshot, control)? else {
        return Ok(None);
    };
    let mut samples = vector(3, control)?;
    for seed in [0, 1, 2] {
        let point = query.seed(seed, control)?;
        if !samples.contains(&point) {
            samples.push(point);
        }
    }
    for _ in 0..round_budget {
        control.poll().map_err(Failure::Stopped)?;
        let Some(interpretation) = query.candidate(&samples, control, node_budget)? else {
            return Ok(None);
        };
        match query.counterexample(&interpretation, control, node_budget)? {
            Counterexample::Valid => {
                control.poll().map_err(Failure::Stopped)?;
                return Ok(Some(interpretation));
            }
            Counterexample::Values(point) if !samples.contains(&point) => {
                samples.try_reserve(1).map_err(|_| memory(control))?;
                samples.push(point);
            }
            _ => return Ok(None),
        }
    }
    Ok(None)
}

pub(super) fn validate(
    snapshot: &QuerySnapshot,
    interpretation: &Interpretation,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Option<Evaluation>, Failure> {
    if !interpretation.arrays.is_empty() || !interpretation.functions.is_empty() {
        return Ok(None);
    }
    checked_interpretation(snapshot, interpretation)?;
    let Some(query) = Query::new(snapshot, control)? else {
        return Ok(None);
    };
    match query.counterexample(interpretation, control, node_budget)? {
        Counterexample::Valid => {
            snapshot.original_view().map_err(Failure::Originals)?;
            control.poll().map_err(Failure::Stopped)?;
            Ok(Some(Evaluation {
                roots: vec![true; query.prefixes.len()],
                assignments: 0,
            }))
        }
        Counterexample::Values(_) => Err(Failure::Invalid),
        Counterexample::Unknown => Err(Failure::Budget),
    }
}
