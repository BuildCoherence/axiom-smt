//! Independent evaluation of original datatype models.
//!
//! Given a declaration group, the original assertion terms, and a model that assigns a value to
//! every constant, this recomputes every original term and reports true only when every original
//! is true. It shares nothing with the solver: the declaration group, the term vocabulary, and the
//! model are its own small types, each built through checked constructors, so a malformed
//! vocabulary or an ill-sorted model value cannot be built at all.
//!
//! The semantics follow the standard's datatype chapters: a value of a datatype is a finite
//! constructor tree; a tester is true exactly on its constructor; a selector on its own constructor
//! gives the field; a selector on another constructor is whatever the model's table for that
//! selector says at that argument, and is a typed refusal when the model gives no table. `match`
//! takes the first case whose pattern matches, binding its binders simultaneously to the fields,
//! and a catch-all variable is bound to the whole value. `ite` evaluates only the branch its
//! condition takes, and `and`, `or` and `=>` stop at the first operand that decides them.
//! Equality is structural equality of the trees. Parametric instances are distinct sorts. A model
//! whose constant equations are cyclic is refused.
//!
//! Values are hash-consed: a tree node is interned by its constructor and the canonical ids of its
//! fields, so structurally equal values have one id, equality and table lookup compare ids, and a
//! value shared many times is stored once. Nothing recurses on the depth of a term or a value: the
//! walk runs on a work stack, and every loop asks the caller's check control whether the run was
//! stopped every this many steps; a stop is `Stopped`, a node budget is `Incomplete`, never an
//! answer.

use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::check_control::{CheckControl, StopReason};

/// Every this many steps of any loop the evaluator asks the check control whether the run was
/// stopped.
const POLL_INTERVAL: usize = 1024;

/// The source of the identities that tie vocabularies and models to their declaration group.
static NEXT_IDENTITY: AtomicU64 = AtomicU64::new(1);

fn fresh_identity() -> u64 {
    NEXT_IDENTITY.fetch_add(1, Ordering::Relaxed)
}

/// A sort, by its index in the declaration group.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Sort(usize);

/// A constructor, by its index in the declaration group.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Ctor(usize);

/// A selector: the constructor it is declared on and the field it picks.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Selector(usize, usize);

/// A tester: the constructor it is true on.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Tester(usize);

/// A constant, by its index in the declaration group.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Constant(usize);

/// A declared function, by its index in the declaration group.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Function(usize);

/// A term of one vocabulary: the vocabulary's identity and the term's index in it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Term {
    vocab: u64,
    index: usize,
}

/// What a sort's values are.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SortKind {
    Bool,
    /// A declared sort: its values are ordinals.
    Uninterpreted,
    /// A datatype: its values are trees of its constructors.
    Datatype,
}

/// A declared function's argument sorts and result sort.
#[derive(Clone, Debug)]
struct Signature {
    arguments: Box<[Sort]>,
    result: Sort,
}

/// A construction that would make a malformed declaration group, vocabulary, or model.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BuildError {
    /// A sort, constructor, constant, function, or term that was never declared here.
    Unknown,
    /// A field index at or past the constructor's arity.
    FieldOutOfRange { ctor: Ctor, field: usize },
    /// A sort that is not of the kind the construction needs.
    WrongKind(Sort),
    /// A term or value of another sort than the declaration requires.
    WrongSort { want: Sort, got: Sort },
    /// A number of arguments other than the declaration's arity.
    Arity { want: usize, got: usize },
    /// A term, value, or vocabulary of another declaration group or model.
    Foreign,
    /// A binder no enclosing case binds, or bound at another sort.
    UnboundBinder { depth: usize, index: usize },
    /// A term with a free binder where a closed term is required.
    OpenTerm,
    /// A `match` with no case.
    NoCases,
    /// A constant, function, or selector given two interpretations.
    DuplicateDefinition,
    /// A table row given twice with different results.
    ConflictingRow,
    /// A selector row on the selector's own constructor whose result is not the field.
    RowOnOwnConstructor,
    /// More values than the evaluator's ids can name.
    ValueLimit,
    /// The caller's check control was stopped while the model was being built.
    Stopped(StopReason),
}

/// The declaration group: its sorts, constructors with their field sorts, constants with their
/// sorts, and declared functions with their signatures. Sort 0 is Bool.
#[derive(Clone, Debug)]
pub struct DtDecls {
    identity: u64,
    sorts: Vec<SortKind>,
    ctor_sort: Vec<Sort>,
    ctor_fields: Vec<Box<[Sort]>>,
    constants: Vec<Sort>,
    functions: Vec<Signature>,
}

impl Default for DtDecls {
    fn default() -> Self {
        Self::new()
    }
}

impl DtDecls {
    /// A declaration group holding only Bool.
    pub fn new() -> Self {
        Self {
            identity: fresh_identity(),
            sorts: vec![SortKind::Bool],
            ctor_sort: Vec::new(),
            ctor_fields: Vec::new(),
            constants: Vec::new(),
            functions: Vec::new(),
        }
    }

    /// The Boolean sort.
    pub fn bool_sort(&self) -> Sort {
        Sort(0)
    }

    /// Declares a sort of `kind`. A sort declared twice is two sorts, as parametric instances are.
    pub fn sort(&mut self, kind: SortKind) -> Sort {
        self.sorts.push(kind);
        Sort(self.sorts.len() - 1)
    }

    /// Declares a constructor of the datatype `sort` with the field sorts `fields`.
    pub fn constructor(&mut self, sort: Sort, fields: &[Sort]) -> Result<Ctor, BuildError> {
        if self.kind(sort)? != SortKind::Datatype {
            return Err(BuildError::WrongKind(sort));
        }
        for &field in fields {
            self.kind(field)?;
        }
        self.ctor_sort.push(sort);
        self.ctor_fields.push(fields.into());
        Ok(Ctor(self.ctor_sort.len() - 1))
    }

    /// The selector of `ctor`'s field `field`.
    pub fn selector(&self, ctor: Ctor, field: usize) -> Result<Selector, BuildError> {
        if field >= self.fields(ctor)?.len() {
            return Err(BuildError::FieldOutOfRange { ctor, field });
        }
        Ok(Selector(ctor.0, field))
    }

    /// The tester of `ctor`.
    pub fn tester(&self, ctor: Ctor) -> Result<Tester, BuildError> {
        self.fields(ctor)?;
        Ok(Tester(ctor.0))
    }

    /// Declares a constant of `sort`.
    pub fn constant(&mut self, sort: Sort) -> Result<Constant, BuildError> {
        self.kind(sort)?;
        self.constants.push(sort);
        Ok(Constant(self.constants.len() - 1))
    }

    /// Declares a function from `arguments` to `result`.
    pub fn function(&mut self, arguments: &[Sort], result: Sort) -> Result<Function, BuildError> {
        for &sort in arguments.iter().chain([&result]) {
            self.kind(sort)?;
        }
        self.functions.push(Signature {
            arguments: arguments.into(),
            result,
        });
        Ok(Function(self.functions.len() - 1))
    }

    fn kind(&self, sort: Sort) -> Result<SortKind, BuildError> {
        self.sorts.get(sort.0).copied().ok_or(BuildError::Unknown)
    }

    fn fields(&self, ctor: Ctor) -> Result<&[Sort], BuildError> {
        self.ctor_fields
            .get(ctor.0)
            .map(|fields| &**fields)
            .ok_or(BuildError::Unknown)
    }

    fn ctor_sort(&self, ctor: Ctor) -> Result<Sort, BuildError> {
        self.ctor_sort
            .get(ctor.0)
            .copied()
            .ok_or(BuildError::Unknown)
    }

    fn constant_sort(&self, constant: Constant) -> Result<Sort, BuildError> {
        self.constants
            .get(constant.0)
            .copied()
            .ok_or(BuildError::Unknown)
    }

    fn signature(&self, function: Function) -> Result<&Signature, BuildError> {
        self.functions.get(function.0).ok_or(BuildError::Unknown)
    }
}

/// A value of one model: the model's identity and the value's canonical id in it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Value {
    store: u64,
    id: u32,
}

/// The bound that was reached when the run came up `Incomplete`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Bound {
    /// The node budget was spent.
    Nodes,
}

/// An `Incomplete` outcome: the bound and the operation at the frontier.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Incomplete {
    pub bound: Bound,
    pub operation: Term,
}

/// A typed refusal: the model or the run's input is not one the evaluator will use.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Refusal {
    /// A constant the model gives no value for.
    MissingConstantValue(Term),
    /// A declared function the model gives no table for.
    MissingFunctionTable(Term),
    /// A selector applied to a value of another constructor, with no table in the model.
    MissingSelectorValue {
        term: Term,
        selector: Selector,
        argument: Value,
    },
    /// A model whose constant equations are cyclic.
    CyclicValue(Term),
    /// A `match` with no matching case.
    NoMatchCase(Term),
    /// A vocabulary, model, or assertion built over another declaration group or vocabulary.
    Foreign,
    /// An assertion that is not a closed Boolean term.
    NotAClosedFormula(Term),
    /// More values than the evaluator's ids can name.
    ValueLimit(Term),
}

/// The reason a run did not finish.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DtOutcome {
    /// An original assertion evaluated to false, by its position.
    FalseAssertion(usize),
    /// A temporary assumption evaluated to false, by its position.
    FalseAssumption(usize),
    /// The caller's check control was stopped.
    Stopped(StopReason),
    /// The node budget was spent.
    Incomplete(Incomplete),
    /// The model was refused.
    Refused(Refusal),
}

/// The evaluator: one model, one term vocabulary, one declaration group, one check control, and a
/// node budget.
pub struct DtEvaluator<'a> {
    machine: machine::Machine<'a>,
}

impl<'a> DtEvaluator<'a> {
    /// Builds an evaluator over the model, vocabulary, declaration group, check control, and node
    /// budget.
    pub fn new(
        decls: &'a DtDecls,
        vocab: &'a TermVocab,
        model: &'a DtModel,
        control: &'a CheckControl,
        budget_nodes: usize,
    ) -> Self {
        Self {
            machine: machine::Machine::new(decls, vocab, model, control, budget_nodes),
        }
    }

    /// Evaluates every original assertion and reports false for the first one that is. Every run
    /// starts from a clean state, also after a run that ended in an error.
    pub fn run(&mut self, assertions: &[Term]) -> Result<(), DtOutcome> {
        self.machine.run(assertions, &[])
    }

    /// Evaluates every original assertion, then every temporary assumption, and reports false for
    /// the first one that is: a false assertion before any assumption.
    pub fn run_with_assumptions(
        &mut self,
        assertions: &[Term],
        assumptions: &[Term],
    ) -> Result<(), DtOutcome> {
        self.machine.run(assertions, assumptions)
    }
}

/// Counts steps of a loop and asks the check control every `POLL_INTERVAL` of them.
struct Poll<'a> {
    control: &'a CheckControl,
    remaining: usize,
}

impl<'a> Poll<'a> {
    fn new(control: &'a CheckControl) -> Self {
        Self {
            control,
            remaining: POLL_INTERVAL,
        }
    }

    fn tick(&mut self) -> Result<(), StopReason> {
        if self.remaining == 0 {
            self.control.poll()?;
            self.remaining = POLL_INTERVAL;
        }
        self.remaining -= 1;
        Ok(())
    }
}

#[path = "dt_eval_vocab.rs"]
mod vocab;
pub use vocab::{Pattern, TermBuilder, TermVocab};

#[path = "dt_eval_model.rs"]
mod model;
pub use model::{DtModel, DtModelBuilder};

#[path = "dt_eval_machine.rs"]
mod machine;

#[cfg(test)]
#[path = "dt_eval_test_support.rs"]
mod test_support;

#[cfg(test)]
#[path = "dt_eval_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "dt_eval_refusal_tests.rs"]
mod refusal_tests;

#[cfg(test)]
#[path = "dt_eval_deep_tests.rs"]
mod deep_tests;

#[cfg(test)]
#[path = "dt_eval_alteration_tests.rs"]
mod alteration_tests;

#[cfg(test)]
#[path = "dt_eval_poll_tests.rs"]
mod poll_tests;

#[cfg(test)]
#[path = "dt_eval_assumption_tests.rs"]
mod assumption_tests;

#[cfg(test)]
pub(crate) use model::test_value_limit;
