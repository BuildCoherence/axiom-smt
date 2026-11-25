//! The evaluator's kernel: one work stack that walks the term vocabulary, computes each term once
//! the children it needs are, and resolves constants, declared functions, selectors, and testers
//! against the model.
//!
//! A closed term is computed once per run. A term under a `match` binder depends on the case
//! activation it is evaluated in, so it is memoized by (term, activation); each case activation is
//! a fresh frame whose parent is the activation it was entered from.

use super::model::{Def, Interner, ValueNode};
use super::vocab::{Node, Pattern};
use super::*;

/// No enclosing case activation.
const NO_FRAME: usize = usize::MAX;

/// One case activation: the binder values and the activation it was entered from.
struct Frame {
    parent: usize,
    values: Box<[u32]>,
}

/// A work item: a term to evaluate in a frame, or the continuation of one whose children are in.
#[derive(Clone, Copy, Debug)]
enum Task {
    Eval(usize, usize),
    /// Every child is computed; compute the term.
    Apply(usize, usize),
    /// The condition is computed; evaluate the branch it takes.
    Branch(usize, usize),
    /// Operands before `next` did not decide the connective; look at `next`.
    Connective {
        term: usize,
        frame: usize,
        next: usize,
    },
    /// The matched value is computed; enter the first matching case.
    Case(usize, usize),
    /// The term's value is the value of `from`, computed in `from_frame`.
    Copy {
        term: usize,
        frame: usize,
        from: usize,
        from_frame: usize,
    },
    /// The equation of `constant` is computed.
    Defined {
        constant: Constant,
        equation: usize,
    },
}

/// A constant's state within a run.
#[derive(Clone, Copy)]
enum Resolution {
    Expanding,
    Done(u32),
}

/// The evaluator's kernel.
pub(super) struct Machine<'a> {
    decls: &'a DtDecls,
    vocab: &'a TermVocab,
    model: &'a DtModel,
    control: &'a CheckControl,
    budget_nodes: usize,
    poll: Poll<'a>,
    values: Interner,
    closed: Vec<Option<u32>>,
    open: HashMap<(usize, usize), u32>,
    frames: Vec<Frame>,
    constants: HashMap<Constant, Resolution>,
    stack: Vec<Task>,
    evaluated: usize,
    scratch: Vec<u32>,
}

impl<'a> Machine<'a> {
    pub(super) fn new(
        decls: &'a DtDecls,
        vocab: &'a TermVocab,
        model: &'a DtModel,
        control: &'a CheckControl,
        budget_nodes: usize,
    ) -> Self {
        Self {
            decls,
            vocab,
            model,
            control,
            budget_nodes,
            poll: Poll::new(control),
            values: Interner::default(),
            closed: Vec::new(),
            open: HashMap::new(),
            frames: Vec::new(),
            constants: HashMap::new(),
            stack: Vec::new(),
            evaluated: 0,
            scratch: Vec::new(),
        }
    }

    /// Evaluates every original assertion and reports false for the first one that is.
    pub(super) fn run(
        &mut self,
        assertions: &[Term],
        assumptions: &[Term],
    ) -> Result<(), DtOutcome> {
        self.reset();
        // A control already stopped gives Stopped at the first poll, never a budget or an answer.
        self.control.poll().map_err(DtOutcome::Stopped)?;
        if self.vocab.decls != self.decls.identity || self.model.decls != self.decls.identity {
            return Err(DtOutcome::Refused(Refusal::Foreign));
        }
        for (position, &assertion) in assertions.iter().enumerate() {
            if !self.holds(assertion)? {
                return Err(DtOutcome::FalseAssertion(position));
            }
        }
        for (position, &assumption) in assumptions.iter().enumerate() {
            if !self.holds(assumption)? {
                return Err(DtOutcome::FalseAssumption(position));
            }
        }
        Ok(())
    }

    /// Whether `formula`, a closed Boolean term of this vocabulary, is true in the model.
    fn holds(&mut self, formula: Term) -> Result<bool, DtOutcome> {
        let index = self
            .vocab
            .index(formula)
            .ok_or(DtOutcome::Refused(Refusal::Foreign))?;
        if !self.vocab.is_closed(index) || self.vocab.sort(index) != self.decls.bool_sort() {
            return Err(DtOutcome::Refused(Refusal::NotAClosedFormula(formula)));
        }
        let value = self.evaluate(index)?;
        Ok(self.boolean(value))
    }

    fn reset(&mut self) {
        self.poll = Poll::new(self.control);
        self.values.clear();
        self.closed.clear();
        self.closed.resize(self.vocab.nodes.len(), None);
        self.open.clear();
        self.frames.clear();
        self.constants.clear();
        self.stack.clear();
        self.evaluated = 0;
    }

    /// Evaluates the closed term `root` and every term it needs, on the work stack.
    fn evaluate(&mut self, root: usize) -> Result<u32, DtOutcome> {
        self.stack.push(Task::Eval(root, NO_FRAME));
        while let Some(task) = self.stack.pop() {
            self.poll.tick().map_err(DtOutcome::Stopped)?;
            match task {
                Task::Eval(term, frame) => self.visit(term, frame)?,
                Task::Apply(term, frame) => {
                    let value = self.compute(term, frame)?;
                    self.store(term, frame, value);
                }
                Task::Branch(term, frame) => self.branch(term, frame),
                Task::Connective { term, frame, next } => self.connective(term, frame, next),
                Task::Case(term, frame) => self.enter_case(term, frame)?,
                Task::Copy {
                    term,
                    frame,
                    from,
                    from_frame,
                } => {
                    let value = self.memo(from, from_frame);
                    self.store(term, frame, value);
                }
                Task::Defined { constant, equation } => {
                    let value = self.memo(equation, NO_FRAME);
                    self.constants.insert(constant, Resolution::Done(value));
                }
            }
        }
        Ok(self.memo(root, NO_FRAME))
    }

    /// Starts the evaluation of `term` in `frame`: a term already computed there is skipped.
    fn visit(&mut self, term: usize, frame: usize) -> Result<(), DtOutcome> {
        if self.lookup(term, frame).is_some() {
            return Ok(());
        }
        if self.evaluated >= self.budget_nodes {
            return Err(DtOutcome::Incomplete(Incomplete {
                bound: Bound::Nodes,
                operation: self.vocab.term(term),
            }));
        }
        self.evaluated += 1;
        match self.node(term) {
            Node::Ite(condition, ..) => {
                self.stack.push(Task::Branch(term, frame));
                self.stack.push(Task::Eval(*condition, frame));
            }
            Node::And(_) | Node::Or(_) | Node::Implies(..) => {
                self.stack.push(Task::Connective {
                    term,
                    frame,
                    next: 0,
                });
            }
            Node::Match(value, _) => {
                self.stack.push(Task::Case(term, frame));
                self.stack.push(Task::Eval(*value, frame));
            }
            Node::Constant(constant) => self.visit_constant(*constant, term)?,
            node => {
                self.stack.push(Task::Apply(term, frame));
                for &child in children(node) {
                    self.poll.tick().map_err(DtOutcome::Stopped)?;
                    self.stack.push(Task::Eval(child, frame));
                }
            }
        }
        Ok(())
    }

    /// A constant's value, or the evaluation of its equation when it is defined by one.
    fn visit_constant(&mut self, constant: Constant, term: usize) -> Result<(), DtOutcome> {
        let refused = |refusal| Err(DtOutcome::Refused(refusal));
        let def = match self.model.constants.get(&constant) {
            Some(def) => *def,
            None => return refused(Refusal::MissingConstantValue(self.vocab.term(term))),
        };
        let equation = match (def, self.constants.get(&constant)) {
            (Def::Value(value), _) | (_, Some(&Resolution::Done(value))) => {
                self.store(term, NO_FRAME, value);
                return Ok(());
            }
            // A constant reached again while its own equation is evaluated is a cyclic value.
            (_, Some(Resolution::Expanding)) => {
                return refused(Refusal::CyclicValue(self.vocab.term(term)))
            }
            (Def::Equation(equation), None) => match self.vocab.index(equation) {
                Some(index) => index,
                None => return refused(Refusal::Foreign),
            },
        };
        self.constants.insert(constant, Resolution::Expanding);
        self.stack.push(Task::Copy {
            term,
            frame: NO_FRAME,
            from: equation,
            from_frame: NO_FRAME,
        });
        self.stack.push(Task::Defined { constant, equation });
        self.stack.push(Task::Eval(equation, NO_FRAME));
        Ok(())
    }

    /// The condition of an `ite` is in: evaluate only the branch it takes.
    fn branch(&mut self, term: usize, frame: usize) {
        let Node::Ite(condition, then, otherwise) = *self.node(term) else {
            unreachable!("a branch task is pushed for an ite")
        };
        let taken = if self.boolean(self.memo(condition, frame)) {
            then
        } else {
            otherwise
        };
        self.defer(term, frame, taken, frame);
    }

    /// Looks at the operands of `and`, `or`, or `=>` in order and stops at the first that decides.
    fn connective(&mut self, term: usize, frame: usize, next: usize) {
        let (operands, decisive, decided): (&[usize], bool, bool) = match self.node(term) {
            Node::And(operands) => (operands, false, false),
            Node::Or(operands) => (operands, true, true),
            Node::Implies(left, right) => {
                // `a => b` is decided true by a false `a`; otherwise it is the value of `b`.
                if next == 0 {
                    return self.operand(term, frame, *left, 1);
                }
                if !self.boolean(self.memo(*left, frame)) {
                    let value = self.bool_id(true);
                    return self.store(term, frame, value);
                }
                return self.defer(term, frame, *right, frame);
            }
            _ => unreachable!("a connective task is pushed for and, or, or implies"),
        };
        if next > 0 && self.boolean(self.memo(operands[next - 1], frame)) == decisive {
            let value = self.bool_id(decided);
            return self.store(term, frame, value);
        }
        match operands.get(next) {
            Some(&operand) => self.operand(term, frame, operand, next + 1),
            None => {
                let value = self.bool_id(!decided);
                self.store(term, frame, value);
            }
        }
    }

    fn operand(&mut self, term: usize, frame: usize, operand: usize, next: usize) {
        self.stack.push(Task::Connective { term, frame, next });
        self.stack.push(Task::Eval(operand, frame));
    }

    /// The value of `term` is the value of `from`: copy it, after evaluating `from` if needed.
    fn defer(&mut self, term: usize, frame: usize, from: usize, from_frame: usize) {
        self.stack.push(Task::Copy {
            term,
            frame,
            from,
            from_frame,
        });
        self.stack.push(Task::Eval(from, from_frame));
    }

    /// The matched value is in: bind the first matching case's binders in a fresh frame and
    /// evaluate its body there.
    fn enter_case(&mut self, term: usize, frame: usize) -> Result<(), DtOutcome> {
        let Node::Match(value, cases) = self.node(term) else {
            unreachable!("a case task is pushed for a match")
        };
        let value = self.memo(*value, frame);
        let node = self.values.node(&self.model.values, value);
        for &(pattern, body) in cases.iter() {
            self.poll.tick().map_err(DtOutcome::Stopped)?;
            let values: Box<[u32]> = match (pattern, node) {
                (Pattern::CatchAll, _) => Box::new([value]),
                (Pattern::Ctor(ctor), ValueNode::Tree(own, fields)) if ctor == *own => {
                    fields.clone()
                }
                _ => continue,
            };
            self.frames.push(Frame {
                parent: frame,
                values,
            });
            let entered = self.frames.len() - 1;
            self.defer(term, frame, body, entered);
            return Ok(());
        }
        Err(DtOutcome::Refused(Refusal::NoMatchCase(
            self.vocab.term(term),
        )))
    }

    /// Computes a term whose children are all computed in `frame`.
    fn compute(&mut self, term: usize, frame: usize) -> Result<u32, DtOutcome> {
        let refused = |refusal| Err(DtOutcome::Refused(refusal));
        let id = self.vocab.term(term);
        let value = match self.node(term) {
            Node::Bool(value) => self.bool_id(*value),
            Node::Uninterp(sort, ordinal) => {
                self.intern(ValueNode::Uninterp(*sort, *ordinal), id)?
            }
            Node::CtorApp(ctor, fields) => {
                let mut values = Vec::with_capacity(fields.len());
                for &field in fields.iter() {
                    self.poll.tick().map_err(DtOutcome::Stopped)?;
                    values.push(self.memo(field, frame));
                }
                self.intern(ValueNode::Tree(*ctor, values.into()), id)?
            }
            Node::Apply(function, arguments) => {
                let Some(table) = self.model().functions.get(function) else {
                    return refused(Refusal::MissingFunctionTable(id));
                };
                self.scratch.clear();
                for &argument in arguments.iter() {
                    self.poll.tick().map_err(DtOutcome::Stopped)?;
                    let value = self.memo(argument, frame);
                    self.scratch.push(value);
                }
                table.lookup(&self.scratch)
            }
            Node::Select(selector, argument) => {
                let argument = self.memo(*argument, frame);
                let ValueNode::Tree(ctor, fields) = self.values.node(&self.model.values, argument)
                else {
                    unreachable!("a selector's argument is sorted as its datatype")
                };
                if ctor.0 == selector.0 {
                    fields[selector.1]
                } else {
                    // A value of another constructor: the model's table for this selector.
                    let Some(table) = self.model().selectors.get(selector) else {
                        return refused(Refusal::MissingSelectorValue {
                            term: id,
                            selector: *selector,
                            argument: Value {
                                store: self.model.identity,
                                id: argument,
                            },
                        });
                    };
                    table.lookup(&[argument])
                }
            }
            Node::Test(tester, argument) => {
                let argument = self.memo(*argument, frame);
                let node = self.values.node(&self.model.values, argument);
                let is = matches!(node, ValueNode::Tree(ctor, _) if ctor.0 == tester.0);
                self.bool_id(is)
            }
            Node::Eq([left, right]) => {
                let equal = self.memo(*left, frame) == self.memo(*right, frame);
                self.bool_id(equal)
            }
            Node::Distinct(terms) => {
                let mut seen = std::collections::HashSet::with_capacity(terms.len());
                let mut distinct = true;
                for &operand in terms.iter() {
                    self.poll.tick().map_err(DtOutcome::Stopped)?;
                    if !seen.insert(self.memo(operand, frame)) {
                        distinct = false;
                        break;
                    }
                }
                self.bool_id(distinct)
            }
            Node::Not(operand) => {
                let value = !self.boolean(self.memo(*operand, frame));
                self.bool_id(value)
            }
            Node::Xor([left, right]) => {
                let left = self.boolean(self.memo(*left, frame));
                let value = left ^ self.boolean(self.memo(*right, frame));
                self.bool_id(value)
            }
            Node::Binder { depth, index } => {
                let mut at = frame;
                for _ in 0..*depth {
                    at = self.frames[at].parent;
                }
                self.frames[at].values[*index]
            }
            Node::Constant(_)
            | Node::Ite(..)
            | Node::And(_)
            | Node::Or(_)
            | Node::Implies(..)
            | Node::Match(..) => unreachable!("computed by their own tasks"),
        };
        Ok(value)
    }

    fn node(&self, term: usize) -> &'a Node {
        let vocab: &'a TermVocab = self.vocab;
        &vocab.nodes[term]
    }

    fn model(&self) -> &'a DtModel {
        self.model
    }

    /// The value of a term computed in `frame`; a closed term's value holds in every frame.
    fn lookup(&self, term: usize, frame: usize) -> Option<u32> {
        if self.vocab.is_closed(term) {
            self.closed[term]
        } else {
            self.open.get(&(term, frame)).copied()
        }
    }

    fn memo(&self, term: usize, frame: usize) -> u32 {
        self.lookup(term, frame)
            .expect("a term is read only after it is computed")
    }

    fn store(&mut self, term: usize, frame: usize, value: u32) {
        if self.vocab.is_closed(term) {
            self.closed[term] = Some(value);
        } else {
            self.open.insert((term, frame), value);
        }
    }

    fn intern(&mut self, node: ValueNode, term: Term) -> Result<u32, DtOutcome> {
        self.values
            .intern(&self.model.values, node)
            .ok_or(DtOutcome::Refused(Refusal::ValueLimit(term)))
    }

    fn bool_id(&mut self, value: bool) -> u32 {
        self.values
            .intern(&self.model.values, ValueNode::Bool(value))
            .expect("two Boolean values fit any id range")
    }

    fn boolean(&self, value: u32) -> bool {
        matches!(
            self.values.node(&self.model.values, value),
            ValueNode::Bool(true)
        )
    }
}

/// The children an eagerly computed term needs before it is computed.
fn children(node: &Node) -> &[usize] {
    match node {
        Node::CtorApp(_, terms) | Node::Apply(_, terms) | Node::Distinct(terms) => terms,
        Node::Select(_, term) | Node::Test(_, term) | Node::Not(term) => std::slice::from_ref(term),
        Node::Eq(pair) | Node::Xor(pair) => pair,
        _ => &[],
    }
}
