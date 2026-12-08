//! The model of an admitted script decoded from a model of its reduced query: each list the
//! occupied prefix of its cells, each enumeration the constructor whose index its element's
//! Booleans spell. SAT stands only when the independent evaluator finds every original assertion true on
//! the decoded model.

use crate::certify::qf_uf::{check_qf_uf, Certification};
use crate::check_control::CheckControl;
use crate::engine::datatype::bridge;
use crate::engine::datatype::encode::{evaluation_input, Accepted};
use crate::engine::datatype::evaluate::{finalize, Decision};
use crate::engine::datatype::model::{FlatModel, SelectorInterpretation, ValueNode};
use crate::engine::datatype::Input;
use crate::engine::hash::FxHashMap;
use crate::engine::reconstruct::EngineCandidate;
use crate::model::{complete_term_values, FiniteModel};
use crate::term::{Declaration, Operator, Term};

use super::reduce::Reduction;
use super::{post_order, Admitted, Refused, SortShape, Value};

/// The decoded model, accepted by the evaluator, or why it was not.
pub(crate) enum Lifted {
    Sat(Accepted),
    Unconfirmed(String),
}

/// Decodes the reduced query's model into a model of `source` and evaluates it there.
pub(crate) fn lift(
    source: bridge::Input,
    admitted: &Admitted,
    reduction: &Reduction,
    mut candidate: EngineCandidate,
    control: &CheckControl,
) -> Result<Lifted, Refused> {
    let unconfirmed = |reason: String| Ok(Lifted::Unconfirmed(reason));
    if let Err(error) = candidate.reconstruct(&reduction.snapshot) {
        return unconfirmed(format!("slot model reconstruction: {error:?}"));
    }
    let (values, _) = candidate.into_parts();
    let completed = match complete_term_values(&reduction.snapshot, &values, control) {
        Ok(completed) => completed,
        Err(failure) => return unconfirmed(format!("slot model: {failure:?}")),
    };
    let certified = match check_qf_uf(&reduction.snapshot, completed, control) {
        Ok(Certification::Certified(certified)) => certified,
        Ok(Certification::Incomplete(reason)) => {
            return unconfirmed(format!("slot model: {reason:?}"))
        }
        Err(failure) => return unconfirmed(format!("slot model: {failure:?}")),
    };
    let model = match FiniteModel::from_certified(reduction.snapshot.clone(), certified, control) {
        Ok(model) => model,
        Err(failure) => return unconfirmed(format!("slot model: {failure:?}")),
    };
    let constants = original_constants(&source, control)?;
    let input = match evaluation_input(source, control, usize::MAX) {
        Ok(input) => input,
        Err(reason) => return unconfirmed(reason),
    };
    let flat = match Decoder::new(&input, admitted, reduction, &model).flat(&constants) {
        Ok(flat) => flat,
        Err(reason) => return unconfirmed(reason),
    };
    match finalize(&input, flat, &[], control, usize::MAX) {
        Ok(Decision::Sat(model)) => Ok(Lifted::Sat(Accepted { input, model })),
        Ok(Decision::Unknown(reason)) => unconfirmed(reason),
        Err(reason) => unconfirmed(format!("slot model rejected: {reason}")),
    }
}

/// Every original constant's term, by declaration.
fn original_constants(
    source: &bridge::Input,
    control: &CheckControl,
) -> Result<Vec<(Declaration, Term)>, Refused> {
    let mut constants = Vec::new();
    for term in post_order(&source.context, &source.assertions, control)? {
        let view = source
            .context
            .term(term)
            .map_err(|e| Refused::Internal(super::term_error(e)))?;
        if let Operator::Apply(declaration) = view.operator {
            if view.arguments().len() == 0 {
                constants.push((declaration, term));
            }
        }
    }
    Ok(constants)
}

struct Decoder<'a> {
    input: &'a Input,
    admitted: &'a Admitted,
    reduction: &'a Reduction,
    model: &'a FiniteModel,
    nodes: Vec<ValueNode>,
    interned: FxHashMap<ValueNode, usize>,
}

impl<'a> Decoder<'a> {
    fn new(
        input: &'a Input,
        admitted: &'a Admitted,
        reduction: &'a Reduction,
        model: &'a FiniteModel,
    ) -> Self {
        Self {
            input,
            admitted,
            reduction,
            model,
            nodes: Vec::new(),
            interned: FxHashMap::default(),
        }
    }

    fn node(&mut self, node: ValueNode) -> usize {
        if let Some(&index) = self.interned.get(&node) {
            return index;
        }
        self.nodes.push(node.clone());
        self.interned.insert(node, self.nodes.len() - 1);
        self.nodes.len() - 1
    }

    fn boolean(&self, term: Term) -> Result<bool, String> {
        self.model
            .value(term)
            .and_then(|value| value.as_bool())
            .ok_or_else(|| "slot model Boolean missing".into())
    }

    fn element(&mut self, bits: &[Term], sort: usize) -> Result<usize, String> {
        // A Boolean no assertion constrains takes false; the evaluator judges the decoded model.
        let mut constructor = 0usize;
        for (index, &bit) in bits.iter().enumerate() {
            let set = self
                .model
                .value(bit)
                .and_then(|value| value.as_bool())
                .unwrap_or(false);
            constructor |= usize::from(set) << index;
        }
        if constructor >= self.input.signature.sorts[sort].constructors.len() {
            return Err("slot model element outside its constructors".into());
        }
        Ok(self.node(ValueNode::Datatype {
            instance: sort,
            constructor,
            fields: Vec::new(),
        }))
    }

    fn list(&mut self, value: &Value, sort: usize) -> Result<usize, String> {
        let SortShape::List {
            cons,
            nil,
            head,
            tail,
            element,
        } = self.admitted.shapes[sort]
        else {
            return Err("slot model list of a non-list".into());
        };
        let Value::List { occupied, cells } = value else {
            return Err("slot model list value".into());
        };
        let mut length = 0;
        while length < occupied.len() && self.boolean(occupied[length])? {
            length += 1;
        }
        let mut list = self.node(ValueNode::Datatype {
            instance: sort,
            constructor: nil,
            fields: Vec::new(),
        });
        for slot in (0..length).rev() {
            let first = self.element(&cells[slot], element)?;
            let mut fields = vec![0; 2];
            fields[head] = first;
            fields[tail] = list;
            list = self.node(ValueNode::Datatype {
                instance: sort,
                constructor: cons,
                fields,
            });
        }
        Ok(list)
    }

    fn value(&mut self, value: &Value, sort: Option<usize>) -> Result<usize, String> {
        match (value, sort) {
            (Value::Bool(term), None) => {
                let truth = self.boolean(*term)?;
                Ok(self.node(ValueNode::Bool(truth)))
            }
            (Value::Element(bits), Some(sort)) => self.element(bits, sort),
            (Value::List { .. }, Some(sort)) => self.list(value, sort),
            (Value::Record(values), Some(sort)) => {
                let field_sorts = self.input.signature.sorts[sort].constructors[0]
                    .fields
                    .clone();
                let mut fields = Vec::with_capacity(values.len());
                for (field, field_sort) in values.iter().zip(field_sorts) {
                    fields.push(self.value(field, self.input.signature.sort_index(field_sort))?);
                }
                Ok(self.node(ValueNode::Datatype {
                    instance: sort,
                    constructor: 0,
                    fields,
                }))
            }
            _ => Err("slot model value of another shape".into()),
        }
    }

    /// A value of every signature sort, for symbols the model does not fix.
    fn default(&mut self, sort: usize) -> usize {
        match self.admitted.shapes[sort] {
            SortShape::Enumeration => self.node(ValueNode::Datatype {
                instance: sort,
                constructor: 0,
                fields: Vec::new(),
            }),
            SortShape::List { nil, .. } => self.node(ValueNode::Datatype {
                instance: sort,
                constructor: nil,
                fields: Vec::new(),
            }),
            SortShape::Record => {
                let field_sorts = self.input.signature.sorts[sort].constructors[0]
                    .fields
                    .clone();
                let fields = field_sorts
                    .into_iter()
                    .map(|field| match self.input.signature.sort_index(field) {
                        Some(index) => self.default(index),
                        None => self.node(ValueNode::Bool(false)),
                    })
                    .collect();
                self.node(ValueNode::Datatype {
                    instance: sort,
                    constructor: 0,
                    fields,
                })
            }
        }
    }

    fn flat(mut self, constants: &[(Declaration, Term)]) -> Result<FlatModel, String> {
        let mut assigned = Vec::with_capacity(constants.len());
        for &(declaration, term) in constants {
            let Some(value) = self.reduction.constants.get(&declaration) else {
                continue;
            };
            let sort = self
                .input
                .context
                .term_sort(term)
                .map_err(super::term_error)?;
            let index = self.input.signature.sort_index(sort);
            assigned.push((term, self.value(value, index)?));
        }
        let mut selectors = Vec::new();
        for (index, shape) in self.admitted.shapes.clone().into_iter().enumerate() {
            let SortShape::List {
                cons,
                head,
                tail,
                element,
                ..
            } = shape
            else {
                continue;
            };
            let constructor = &self.input.signature.sorts[index].constructors[cons];
            let (head_selector, tail_selector) =
                (constructor.selectors[head], constructor.selectors[tail]);
            let reduction = self.reduction;
            let head_default = match reduction.empty_heads.get(&index) {
                Some(bits) => self.element(bits, element)?,
                None => self.default(element),
            };
            let tail_default = match self.reduction.empty_tails.get(&index).cloned() {
                Some(value) => self.list(&value, index)?,
                None => self.default(index),
            };
            selectors.push(SelectorInterpretation {
                declaration: head_selector,
                default: head_default,
                rows: Vec::new(),
            });
            selectors.push(SelectorInterpretation {
                declaration: tail_selector,
                default: tail_default,
                rows: Vec::new(),
            });
        }
        let defaults = (0..self.admitted.shapes.len())
            .map(|sort| self.default(sort))
            .collect();
        Ok(FlatModel {
            nodes: self.nodes,
            term_values: FxHashMap::default(),
            constants: assigned,
            functions: Vec::new(),
            selectors,
            defaults,
        })
    }
}
