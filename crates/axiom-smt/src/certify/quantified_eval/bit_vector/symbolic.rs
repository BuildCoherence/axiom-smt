use super::*;
use crate::check_control::ResourceKind;
use crate::query::{CheckLimits, Logic, SessionConfig};
use crate::session::Session;
use crate::term::Term;
use std::collections::HashMap;

mod closed_points;
mod universals;
pub(crate) use universals::propose as propose_universal;
pub(crate) use universals::validate_projections;

/// Explicit image of one original global in the private capture.
///
/// `Constant` is a fresh zero-arity declaration applied with zero arguments;
/// `Function` is a fresh full-arity declaration applied with every original argument.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum GlobalImage {
    Constant,
    Function,
}

struct Rebuild<'a> {
    snapshot: &'a QuerySnapshot,
    interpretation: &'a Interpretation,
    control: &'a CheckControl,
    session: Session,
    environment: Vec<Sort>,
    bound_terms: Option<Vec<Term>>,
    global_declarations: Option<HashMap<Declaration, (Declaration, GlobalImage)>>,
    cache: HashMap<OriginalFormulaRef, (Term, usize)>,
    last_height: usize,
    nodes: usize,
    budget: usize,
}

impl Rebuild<'_> {
    fn mapped_sort(&mut self, original: Sort) -> Result<Sort, Failure> {
        match sort(self.snapshot, original)? {
            BvSort::Boolean => Ok(self.session.bool_sort()),
            BvSort::BitVec { width } => self
                .session
                .bit_vector_sort(width)
                .map_err(|_| Failure::Invalid),
        }
    }

    fn value(&mut self, value: &Value) -> Result<Term, Failure> {
        match value {
            Value::Bool(value) => self.session.bool_const(*value),
            Value::Word(word) => {
                let integer = match word {
                    Word::Narrow { bits, .. } => rug::Integer::from(*bits),
                    Word::Wide { value, .. } => value.clone(),
                };
                Word::try_from_int(word.width(), integer.clone()).map_err(|_| Failure::Invalid)?;
                self.session
                    .bit_vector_literal(&integer.to_string(), word.width())
            }
        }
        .map_err(|_| Failure::Invalid)
    }

    fn application(
        &mut self,
        declaration: Declaration,
        result: Sort,
        children: Vec<OriginalFormulaRef>,
        binders: &[Sort],
        depth: usize,
    ) -> Result<(Term, usize), Failure> {
        let mut height = 1;
        let term = {
            let signature = self
                .snapshot
                .declaration(declaration)
                .ok_or(Failure::Invalid)?;
            if children.len() != signature.arguments.len()
                || signature.result != result
                || !binders.is_empty()
            {
                return Err(Failure::Invalid);
            }
            let mut arguments = Vec::new();
            arguments.try_reserve(children.len()).map_err(|_| {
                Failure::Stopped(self.control.exhaust(ResourceKind::Memory).unwrap_err())
            })?;
            for (child, &argument_sort) in children.into_iter().zip(&signature.arguments) {
                let term = self.formula(child, depth + 1)?;
                height = height.max(self.last_height + 1);
                let expected = self.mapped_sort(argument_sort)?;
                if self.session.term_sort(term).map_err(|_| Failure::Invalid)? != expected {
                    return Err(Failure::Invalid);
                }
                arguments.push(term);
            }
            if let Some(global_declarations) = self.global_declarations.as_ref() {
                let Some(&(mapped, image)) = global_declarations.get(&declaration) else {
                    return Err(Failure::Invalid);
                };
                let arguments = match image {
                    GlobalImage::Constant => &[][..],
                    GlobalImage::Function => &arguments[..],
                };
                self.session
                    .apply(mapped, arguments)
                    .map_err(|_| Failure::Invalid)?
            } else if arguments.is_empty() {
                let value = self
                    .interpretation
                    .constants
                    .get(&declaration)
                    .ok_or(Failure::Invalid)?;
                self.value(value)?
            } else {
                let function = self
                    .interpretation
                    .functions
                    .get(&declaration)
                    .ok_or(Failure::Invalid)?;
                let mut value = self.value(&function.default)?;
                for row in function.rows.iter().rev() {
                    self.control.poll().map_err(Failure::Stopped)?;
                    if row.arguments.len() != arguments.len() {
                        return Err(Failure::Invalid);
                    }
                    let mut conditions = Vec::new();
                    conditions.try_reserve(arguments.len()).map_err(|_| {
                        Failure::Stopped(self.control.exhaust(ResourceKind::Memory).unwrap_err())
                    })?;
                    for (&argument, expected) in arguments.iter().zip(&row.arguments) {
                        self.control.poll().map_err(Failure::Stopped)?;
                        let expected = self.value(expected)?;
                        conditions.push(
                            self.session
                                .construct(Operator::Equal, &[argument, expected])
                                .map_err(|_| Failure::Invalid)?,
                        );
                    }
                    let condition = match conditions.as_slice() {
                        [only] => *only,
                        _ => self
                            .session
                            .construct(Operator::And, &conditions)
                            .map_err(|_| Failure::Invalid)?,
                    };
                    let result = self.value(&row.result)?;
                    value = self
                        .session
                        .construct(Operator::Ite, &[condition, result, value])
                        .map_err(|_| Failure::Invalid)?;
                }
                value
            }
        };
        Ok((term, height))
    }

    fn formula(&mut self, root: OriginalFormulaRef, depth: usize) -> Result<Term, Failure> {
        self.control.poll().map_err(Failure::Stopped)?;
        if depth > MAX_DEPTH || self.nodes >= self.budget {
            return Err(Failure::Budget);
        }
        self.nodes += 1;
        if self.bound_terms.is_some() {
            if let Some(&(term, height)) = self.cache.get(&root) {
                if depth + height - 1 > MAX_DEPTH {
                    return Err(Failure::Budget);
                }
                self.last_height = height;
                return Ok(term);
            }
        }
        let (kind, result, children, binders) = match root {
            OriginalFormulaRef::Ground(term) => {
                let node = self.snapshot.term(term).ok_or(Failure::Invalid)?;
                (
                    OriginalKind::Ground(node.operator),
                    node.sort,
                    node.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Ground)
                        .collect::<Vec<_>>(),
                    Vec::new(),
                )
            }
            OriginalFormulaRef::Syntax(id) => {
                let view = self.snapshot.original_view().map_err(Failure::Originals)?;
                let node = view.node(id).map_err(Failure::Originals)?;
                (
                    node.kind,
                    node.sort,
                    node.arguments
                        .iter()
                        .copied()
                        .map(OriginalFormulaRef::Syntax)
                        .collect(),
                    node.binders.to_vec(),
                )
            }
        };
        let expected = self.mapped_sort(result)?;
        let mut height = 1;
        let term = match kind {
            OriginalKind::Bound(index) => {
                let position = self
                    .environment
                    .len()
                    .checked_sub(index as usize + 1)
                    .ok_or(Failure::Invalid)?;
                if self.environment[position] != result
                    || !children.is_empty()
                    || !binders.is_empty()
                {
                    return Err(Failure::Invalid);
                }
                match &self.bound_terms {
                    Some(terms) => *terms.get(position).ok_or(Failure::Invalid)?,
                    None => self
                        .session
                        .bound_variable(index, expected)
                        .map_err(|_| Failure::Invalid)?,
                }
            }
            OriginalKind::Forall | OriginalKind::Exists => {
                if self.bound_terms.is_some() {
                    return Err(Failure::Unsupported);
                }
                let &[body] = children.as_slice() else {
                    return Err(Failure::Invalid);
                };
                if expected != self.session.bool_sort() || binders.is_empty() {
                    return Err(Failure::Invalid);
                }
                let original_len = self.environment.len();
                self.environment.extend_from_slice(&binders);
                let mut body = self.formula(body, depth + 1)?;
                height = self.last_height + 1;
                self.environment.truncate(original_len);
                for binder in binders.into_iter().rev() {
                    let binder = self.mapped_sort(binder)?;
                    body = if kind == OriginalKind::Forall {
                        self.session.forall(binder, body)
                    } else {
                        self.session.exists(binder, body)
                    }
                    .map_err(|_| Failure::Invalid)?;
                }
                body
            }
            OriginalKind::Ground(Operator::Apply(declaration)) => {
                let (term, subtree_height) =
                    self.application(declaration, result, children, &binders, depth)?;
                height = subtree_height;
                term
            }
            OriginalKind::Ground(operator) => {
                if !binders.is_empty() {
                    return Err(Failure::Invalid);
                }
                let arguments = children
                    .into_iter()
                    .map(|child| {
                        let term = self.formula(child, depth + 1)?;
                        height = height.max(self.last_height + 1);
                        Ok(term)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                if let Operator::BitVector(operation) = operator {
                    let descriptor = self
                        .snapshot
                        .bit_vector_descriptor(operation)
                        .ok_or(Failure::Invalid)?;
                    if descriptor.result != result || descriptor.arguments.len() != arguments.len()
                    {
                        return Err(Failure::Invalid);
                    }
                    for (&declared, &argument) in descriptor.arguments.iter().zip(&arguments) {
                        let expected = self.mapped_sort(declared)?;
                        if self
                            .session
                            .term_sort(argument)
                            .map_err(|_| Failure::Invalid)?
                            != expected
                        {
                            return Err(Failure::Invalid);
                        }
                    }
                    self.session
                        .copy_bit_vector_operation(self.snapshot, operation, &arguments)
                } else {
                    self.session.construct(operator, &arguments)
                }
                .map_err(|_| Failure::Invalid)?
            }
        };
        if self.session.term_sort(term).map_err(|_| Failure::Invalid)? != expected {
            return Err(Failure::Invalid);
        }
        if self.bound_terms.is_some() {
            self.cache.try_reserve(1).map_err(|_| {
                Failure::Stopped(self.control.exhaust(ResourceKind::Memory).unwrap_err())
            })?;
            self.cache.insert(root, (term, height));
        }
        self.last_height = height;
        Ok(term)
    }
}

pub(crate) fn try_closed_points(
    snapshot: &QuerySnapshot,
    interpretation: &Interpretation,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Option<Evaluation>, Failure> {
    let mut remaining_nodes = node_budget;
    closed_points::validate(snapshot, interpretation, control, &mut remaining_nodes)
}

pub(crate) fn validate(
    snapshot: &QuerySnapshot,
    interpretation: &Interpretation,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Evaluation, Failure> {
    if matches!(snapshot.config().logic, Logic::UfBv | Logic::QfUfBv) {
        return universals::validate(snapshot, interpretation, control, node_budget)?
            .ok_or(Failure::Unsupported);
    }
    if !matches!(snapshot.config().logic, Logic::Bv | Logic::QfBv)
        || !interpretation.arrays.is_empty()
        || !interpretation.functions.is_empty()
    {
        return Err(Failure::Unsupported);
    }
    checked_interpretation(snapshot, interpretation)?;
    for (_, signature) in snapshot.live_declarations() {
        if !signature.arguments.is_empty() {
            return Err(Failure::Unsupported);
        }
        sort(snapshot, signature.result)?;
    }
    let mut remaining_nodes = node_budget;
    if let Some(evaluation) =
        closed_points::validate(snapshot, interpretation, control, &mut remaining_nodes)?
    {
        return Ok(evaluation);
    }
    if let Some(evaluation) =
        universals::validate(snapshot, interpretation, control, remaining_nodes)?
    {
        return Ok(evaluation);
    }
    if let Some(evaluation) =
        validate_projections(snapshot, interpretation, control, &mut remaining_nodes)?
    {
        return Ok(evaluation);
    }
    let originals = snapshot.original_view().map_err(Failure::Originals)?;
    let roots: Vec<_> = originals
        .assertions()
        .map(|assertion| assertion.root)
        .chain(originals.assumptions().map(|assumption| assumption.root))
        .collect();
    let mut rebuild = Rebuild {
        snapshot,
        interpretation,
        control,
        session: Session::try_with_config(SessionConfig {
            logic: Logic::Bv,
            ..Default::default()
        })
        .map_err(|_| Failure::Unsupported)?,
        environment: Vec::new(),
        bound_terms: None,
        global_declarations: None,
        cache: HashMap::new(),
        last_height: 0,
        nodes: 0,
        budget: remaining_nodes,
    };
    let mut terms = roots
        .iter()
        .map(|&root| rebuild.formula(root, 0))
        .collect::<Result<Vec<_>, _>>()?;
    let conjunction = match terms.len() {
        0 => rebuild.session.bool_const(true),
        1 => Ok(terms.pop().ok_or(Failure::Invalid)?),
        _ => rebuild.session.construct(Operator::And, &terms),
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
    // Refutation-only search cannot recursively ask this model validator for SAT.
    let Some(receipt) = crate::engine::quantified::bit_vector::refute(&private, control) else {
        control.poll().map_err(Failure::Stopped)?;
        return Err(Failure::Budget);
    };
    if !receipt.has_bv_receipt() || !receipt.refutes(&private) {
        return Err(Failure::Invalid);
    }
    snapshot.original_view().map_err(Failure::Originals)?;
    control.poll().map_err(Failure::Stopped)?;
    Ok(Evaluation {
        roots: vec![true; roots.len()],
        assignments: 0,
    })
}

#[cfg(test)]
#[path = "../bit_vector_symbolic_tests.rs"]
mod tests;
