//! Translation of the original assertions and the flat model to the independent evaluator.
//!
//! The declarations, terms, and values go through the evaluator's checked constructors, so a
//! translation the evaluator would not accept is an error here, never a malformed input there.
//! The original assertion roots are translated, without preparation projections or
//! reconstruction obligations.
use crate::certify::dt_eval as e;
use crate::check_control::{CheckControl, StopReason};
use crate::engine::hash::FxHashMap;
use crate::term::{Declaration, Operator, Sort, SortDescriptor, Term};

use super::model::{FlatModel, ValueNode};
use super::Input;

pub(crate) struct Export {
    pub(crate) symbols: Symbols,
    pub(crate) vocabulary: e::TermVocab,
    pub(crate) model: e::DtModel,
    pub(crate) assertions: Vec<e::Term>,
    pub(crate) assumptions: Vec<e::Term>,
}

/// Why a model could not be evaluated. A stop or a spent bound leaves the answer unknown; any
/// other failure is a defect of the model or of its translation.
#[derive(Debug)]
pub(crate) enum Failure {
    Unknown(String),
    Invalid(String),
}

impl From<String> for Failure {
    fn from(reason: String) -> Self {
        Self::Invalid(reason)
    }
}

impl From<&str> for Failure {
    fn from(reason: &str) -> Self {
        Self::Invalid(reason.into())
    }
}

impl Failure {
    fn reason(self) -> String {
        match self {
            Self::Unknown(reason) | Self::Invalid(reason) => reason,
        }
    }
}

fn stopped(reason: StopReason) -> Failure {
    Failure::Unknown(format!("{reason:?}"))
}

/// A stop inside the evaluator's checked builders leaves the answer unknown; every other
/// builder error is a translation defect.
fn built(error: e::BuildError) -> Failure {
    match error {
        e::BuildError::Stopped(reason) => stopped(reason),
        other => Failure::Invalid(format!("{other:?}")),
    }
}

/// The finalizer's decision on a SAT candidate model.
pub(crate) enum Decision {
    /// Every original assertion and every temporary assumption is true on the model.
    Sat(FlatModel),
    /// The check stopped or spent a bound before the model was decided.
    Unknown(String),
}

/// The evaluator's declaration group and the reader's symbols it was built from.
pub(crate) struct Symbols {
    pub(crate) declarations: e::DtDecls,
    pub(crate) sorts: FxHashMap<Sort, e::Sort>,
    /// The constructors of each datatype instance, in declaration order.
    pub(crate) constructors: Vec<Vec<e::Ctor>>,
    pub(super) ctors: FxHashMap<Declaration, e::Ctor>,
    pub(super) testers: FxHashMap<Declaration, e::Tester>,
    pub(crate) selectors: FxHashMap<Declaration, e::Selector>,
    pub(crate) constants: FxHashMap<Term, e::Constant>,
    pub(crate) functions: FxHashMap<Declaration, e::Function>,
}

fn error(value: impl std::fmt::Debug) -> String {
    format!("{value:?}")
}

impl Symbols {
    /// Declares every datatype instance, its constructors, testers, and selectors.
    fn new(input: &Input) -> Result<Self, String> {
        let mut symbols = Self {
            declarations: e::DtDecls::new(),
            sorts: FxHashMap::default(),
            constructors: Vec::new(),
            ctors: FxHashMap::default(),
            testers: FxHashMap::default(),
            selectors: FxHashMap::default(),
            constants: FxHashMap::default(),
            functions: FxHashMap::default(),
        };
        // Every instance is a sort before any constructor names it, for mutual recursion.
        for instance in &input.signature.sorts {
            let sort = symbols.declarations.sort(e::SortKind::Datatype);
            symbols.sorts.insert(instance.sort, sort);
        }
        for instance in &input.signature.sorts {
            let sort = symbols.sorts[&instance.sort];
            let mut constructors = Vec::with_capacity(instance.constructors.len());
            for constructor in &instance.constructors {
                let fields = constructor
                    .fields
                    .iter()
                    .map(|&field| symbols.sort(input, field))
                    .collect::<Result<Vec<_>, _>>()?;
                let ctor = symbols
                    .declarations
                    .constructor(sort, &fields)
                    .map_err(error)?;
                symbols.ctors.insert(constructor.declaration, ctor);
                let tester = symbols.declarations.tester(ctor).map_err(error)?;
                symbols.testers.insert(constructor.tester, tester);
                for (field, &selector) in constructor.selectors.iter().enumerate() {
                    let selector_id = symbols.declarations.selector(ctor, field).map_err(error)?;
                    symbols.selectors.insert(selector, selector_id);
                }
                constructors.push(ctor);
            }
            symbols.constructors.push(constructors);
        }
        Ok(symbols)
    }

    /// The evaluator sort of `sort`: Bool, a datatype instance, or a declared sort.
    fn sort(&mut self, input: &Input, sort: Sort) -> Result<e::Sort, String> {
        if let Some(&known) = self.sorts.get(&sort) {
            return Ok(known);
        }
        let kind = match input.context.sort_descriptor(sort).map_err(error)? {
            SortDescriptor::Boolean => return Ok(self.declarations.bool_sort()),
            SortDescriptor::Uninterpreted(_) => e::SortKind::Uninterpreted,
            other => return Err(format!("evaluator translation: unsupported sort {other:?}")),
        };
        let declared = self.declarations.sort(kind);
        self.sorts.insert(sort, declared);
        Ok(declared)
    }

    fn constant(&mut self, input: &Input, term: Term) -> Result<e::Constant, String> {
        if let Some(&constant) = self.constants.get(&term) {
            return Ok(constant);
        }
        let sort = self.sort(input, input.context.term_sort(term).map_err(error)?)?;
        let constant = self.declarations.constant(sort).map_err(error)?;
        self.constants.insert(term, constant);
        Ok(constant)
    }

    fn function(&mut self, input: &Input, declaration: Declaration) -> Result<e::Function, String> {
        if let Some(&function) = self.functions.get(&declaration) {
            return Ok(function);
        }
        let view = input.context.declaration(declaration).map_err(error)?;
        let (arguments, result) = (view.arguments.to_vec(), view.result);
        let arguments = arguments
            .into_iter()
            .map(|sort| self.sort(input, sort))
            .collect::<Result<Vec<_>, _>>()?;
        let result = self.sort(input, result)?;
        let function = self
            .declarations
            .function(&arguments, result)
            .map_err(error)?;
        self.functions.insert(declaration, function);
        Ok(function)
    }
}

/// Declares the constants and functions the formulas `roots` use, walking their graph on a
/// work stack, and returns the symbols with the terms in children-first order.
fn declare(
    input: &Input,
    roots: &[Term],
    control: &CheckControl,
    budget: usize,
) -> Result<(Symbols, Vec<Term>), Failure> {
    let mut symbols = Symbols::new(input)?;
    let mut order = Vec::new();
    let mut seen = crate::engine::hash::FxHashSet::default();
    let mut pending: Vec<(Term, bool)> = roots.iter().rev().map(|&term| (term, false)).collect();
    let mut work = 0usize;
    while let Some((term, ready)) = pending.pop() {
        if ready {
            order.push(term);
            continue;
        }
        if !seen.insert(term) {
            continue;
        }
        if work.is_multiple_of(1024) {
            control.poll().map_err(stopped)?;
        }
        work += 1;
        if work > budget {
            return Err(Failure::Unknown("evaluator export node bound".into()));
        }
        pending.push((term, true));
        let view = input.context.term(term).map_err(error)?;
        if let Operator::Apply(declaration) = view.operator {
            let datatype_symbol = symbols.ctors.contains_key(&declaration)
                || symbols.testers.contains_key(&declaration)
                || symbols.selectors.contains_key(&declaration);
            if !datatype_symbol {
                if view.arguments().next().is_none() {
                    symbols.constant(input, term)?;
                } else {
                    symbols.function(input, declaration)?;
                }
            }
        }
        pending.extend(view.arguments().map(|child| (child, false)));
    }
    Ok((symbols, order))
}

/// Translates the terms of `order`, children first, through the checked term builder, and
/// returns the vocabulary with the translations of `roots`.
fn translate(
    input: &Input,
    symbols: &Symbols,
    order: &[Term],
    roots: &[Term],
    control: &CheckControl,
) -> Result<(e::TermVocab, Vec<e::Term>), Failure> {
    let mut builder = e::TermBuilder::new(&symbols.declarations, control);
    let mut terms: FxHashMap<Term, e::Term> = FxHashMap::default();
    for (position, &term) in order.iter().enumerate() {
        if position.is_multiple_of(1024) {
            control.poll().map_err(stopped)?;
        }
        let view = input.context.term(term).map_err(error)?;
        let children = view
            .arguments()
            .map(|child| terms.get(&child).copied().ok_or("untranslated child term"))
            .collect::<Result<Vec<_>, _>>()?;
        let unary = || -> Result<e::Term, String> {
            match children[..] {
                [only] => Ok(only),
                _ => Err("evaluator translation expected one argument".into()),
            }
        };
        let binary = || -> Result<(e::Term, e::Term), String> {
            match children[..] {
                [left, right] => Ok((left, right)),
                _ => Err("evaluator translation expected two arguments".into()),
            }
        };
        let translated = match view.operator {
            Operator::BitVector(_) => return Err("unsupported bit-vector operation".into()),
            Operator::BoolConst(value) => builder.bool(value),
            Operator::Apply(declaration) => {
                if let Some(&ctor) = symbols.ctors.get(&declaration) {
                    builder.ctor(ctor, &children)
                } else if let Some(&tester) = symbols.testers.get(&declaration) {
                    builder.test(tester, unary()?)
                } else if let Some(&selector) = symbols.selectors.get(&declaration) {
                    builder.select(selector, unary()?)
                } else if children.is_empty() {
                    builder.constant(symbols.constants[&term])
                } else {
                    builder.apply(symbols.functions[&declaration], &children)
                }
            }
            Operator::Equal => {
                // A chained equality holds when every operand equals the first.
                let (&first, rest) = children.split_first().ok_or("empty equality")?;
                let pairs = rest
                    .iter()
                    .map(|&other| builder.eq(first, other))
                    .collect::<Result<Vec<_>, _>>()
                    .map_err(built)?;
                match pairs[..] {
                    [only] => Ok(only),
                    _ => builder.and(&pairs),
                }
            }
            Operator::Distinct => builder.distinct(&children),
            Operator::Not => builder.not(unary()?),
            Operator::And => builder.and(&children),
            Operator::Or => builder.or(&children),
            Operator::Implies => {
                let (left, right) = binary()?;
                builder.implies(left, right)
            }
            Operator::Xor => {
                let (left, right) = binary()?;
                builder.xor(left, right)
            }
            Operator::Ite => match children[..] {
                [condition, then, otherwise] => builder.ite(condition, then, otherwise),
                _ => return Err("evaluator translation expected three arguments".into()),
            },
        };
        terms.insert(term, translated.map_err(built)?);
    }
    let roots = roots.iter().map(|term| terms[term]).collect();
    Ok((builder.finish(), roots))
}

/// Builds the evaluator's model from the flat model through the checked model builder.
fn translate_model(
    symbols: &Symbols,
    flat: &FlatModel,
    control: &CheckControl,
) -> Result<e::DtModel, Failure> {
    let mut model = e::DtModelBuilder::new(&symbols.declarations, control);
    let mut values = Vec::with_capacity(flat.nodes.len());
    for node in &flat.nodes {
        let value = match node {
            ValueNode::Bool(value) => model.bool(*value),
            ValueNode::Uninterp { sort, ordinal } => {
                let sort = *symbols
                    .sorts
                    .get(sort)
                    .ok_or("model value of an undeclared sort")?;
                model.uninterp(sort, usize::try_from(*ordinal).map_err(error)?)
            }
            ValueNode::Datatype {
                instance,
                constructor,
                fields,
            } => {
                let ctor = *symbols
                    .constructors
                    .get(*instance)
                    .and_then(|constructors| constructors.get(*constructor))
                    .ok_or("model constructor out of range")?;
                let fields = fields
                    .iter()
                    .map(|&field| values.get(field).copied())
                    .collect::<Option<Vec<_>>>()
                    .ok_or("model value forest is not topological")?;
                model.tree(ctor, &fields)
            }
        };
        values.push(value.map_err(built)?);
    }
    let value = |index: usize| values.get(index).copied().ok_or("model value out of range");
    for &(term, index) in &flat.constants {
        if let Some(&constant) = symbols.constants.get(&term) {
            model.constant(constant, value(index)?).map_err(built)?;
        }
    }
    for table in &flat.functions {
        let Some(&function) = symbols.functions.get(&table.declaration) else {
            continue;
        };
        let rows = table
            .rows
            .iter()
            .map(|(arguments, result)| {
                let arguments = arguments
                    .iter()
                    .map(|&argument| value(argument))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok((arguments, value(*result)?))
            })
            .collect::<Result<Vec<_>, &str>>()?;
        model
            .function(function, value(table.default)?, &rows)
            .map_err(built)?;
    }
    for table in &flat.selectors {
        let &selector = symbols
            .selectors
            .get(&table.declaration)
            .ok_or("unknown model selector")?;
        let rows = table
            .rows
            .iter()
            .map(|&(argument, result)| Ok((value(argument)?, value(result)?)))
            .collect::<Result<Vec<_>, &str>>()?;
        model
            .selector(selector, value(table.default)?, &rows)
            .map_err(built)?;
    }
    Ok(model.finish())
}

/// The original assertions and their symbols, translated for the evaluator.
pub(crate) fn export_assertions(
    input: &Input,
    control: &CheckControl,
    budget: usize,
) -> Result<(Symbols, e::TermVocab, Vec<e::Term>), String> {
    let roots = &input.original_assertions;
    let (symbols, order) = declare(input, roots, control, budget).map_err(Failure::reason)?;
    let (vocabulary, assertions) =
        translate(input, &symbols, &order, roots, control).map_err(Failure::reason)?;
    Ok((symbols, vocabulary, assertions))
}

/// The original assertions, the temporary assumptions `assumptions`, and the model, translated
/// for the evaluator.
pub(crate) fn export(
    input: &Input,
    flat: &FlatModel,
    assumptions: &[Term],
    control: &CheckControl,
    budget: usize,
) -> Result<Export, Failure> {
    flat.check_export_shape(input)?;
    let roots: Vec<Term> = input
        .original_assertions
        .iter()
        .chain(assumptions)
        .copied()
        .collect();
    let (symbols, order) = declare(input, &roots, control, budget)?;
    let (vocabulary, mut assertions) = translate(input, &symbols, &order, &roots, control)?;
    let assumptions = assertions.split_off(input.original_assertions.len());
    let model = translate_model(&symbols, flat, control)?;
    Ok(Export {
        symbols,
        vocabulary,
        model,
        assertions,
        assumptions,
    })
}

/// Evaluates the original assertions on the model.
#[cfg(test)]
pub(crate) fn evaluate(
    input: &Input,
    flat: &FlatModel,
    control: &CheckControl,
    budget: usize,
) -> Result<(), String> {
    evaluate_with_assumptions(input, flat, &[], control, budget)
        .map(|_| ())
        .map_err(Failure::reason)
}

/// Evaluates the original assertions and temporary assumptions, retaining their checked export.
pub(crate) fn evaluate_with_assumptions(
    input: &Input,
    flat: &FlatModel,
    assumptions: &[Term],
    control: &CheckControl,
    budget: usize,
) -> Result<Export, Failure> {
    let export = export(input, flat, assumptions, control, budget)?;
    e::DtEvaluator::new(
        &export.symbols.declarations,
        &export.vocabulary,
        &export.model,
        control,
        budget,
    )
    .run_with_assumptions(&export.assertions, &export.assumptions)
    .map_err(classify)?;
    Ok(export)
}

/// A stop or a spent node budget leaves the answer unknown; a false formula or a refused model
/// is a defect of the model.
fn classify(outcome: e::DtOutcome) -> Failure {
    let reason = format!("model evaluation: {outcome:?}");
    match outcome {
        e::DtOutcome::Stopped(_) | e::DtOutcome::Incomplete(_) => Failure::Unknown(reason),
        e::DtOutcome::FalseAssertion(_)
        | e::DtOutcome::FalseAssumption(_)
        | e::DtOutcome::Refused(_) => Failure::Invalid(reason),
    }
}

/// Decides a SAT candidate: SAT, with the model, only when the independent evaluator finds every
/// original assertion and every temporary assumption true on it. A stop or a spent bound is
/// unknown; any other failure is an internal error, and the model is dropped with it.
pub(crate) fn finalize(
    input: &Input,
    model: FlatModel,
    assumptions: &[Term],
    control: &CheckControl,
    budget: usize,
) -> Result<Decision, String> {
    match evaluate_with_assumptions(input, &model, assumptions, control, budget) {
        Ok(export) => {
            match &input.source {
                Some(source) => source.evaluate(input, &export, control, budget)?,
                None => return Err("datatype parsed source is missing".into()),
            }
            Ok(Decision::Sat(model))
        }
        Err(Failure::Unknown(reason)) => Ok(Decision::Unknown(reason)),
        Err(Failure::Invalid(reason)) => Err(reason),
    }
}

#[cfg(test)]
mod finalize_tests;
#[cfg(test)]
mod fixture_format;
#[cfg(test)]
mod fixture_tests;
#[cfg(test)]
mod tests;
