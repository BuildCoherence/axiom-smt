//! The term vocabulary and its checked builder. Every term is built from terms already in the
//! vocabulary, so the vocabulary is acyclic by construction; every term is sorted when it is
//! built, and a binder is checked against the case that binds it when that case is built.

use super::*;

/// A free binder of an open term: how many enclosing cases lie between the binder and the case
/// that binds it, its index in that case, and its sort.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Free {
    depth: usize,
    index: usize,
    sort: Sort,
}

/// A `match` case pattern: a constructor whose fields the case binds in order, or a catch-all
/// variable bound to the whole value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Pattern {
    Ctor(Ctor),
    CatchAll,
}

/// One node of the vocabulary; children are indices of earlier nodes.
#[derive(Clone, Debug)]
pub(super) enum Node {
    Bool(bool),
    Constant(Constant),
    /// A declared-sort value by its sort and ordinal.
    Uninterp(Sort, usize),
    CtorApp(Ctor, Box<[usize]>),
    Apply(Function, Box<[usize]>),
    Select(Selector, usize),
    Test(Tester, usize),
    Match(usize, Box<[(Pattern, usize)]>),
    Ite(usize, usize, usize),
    Eq([usize; 2]),
    Distinct(Box<[usize]>),
    Not(usize),
    And(Box<[usize]>),
    Or(Box<[usize]>),
    Implies(usize, usize),
    Xor([usize; 2]),
    /// The `index`-th binder of the case `depth` cases out from this term.
    Binder {
        depth: usize,
        index: usize,
    },
}

/// The term vocabulary, tied to the declaration group it was built over.
#[derive(Clone, Debug)]
pub struct TermVocab {
    identity: u64,
    pub(super) decls: u64,
    pub(super) nodes: Vec<Node>,
    sorts: Vec<Sort>,
    /// Each term's free binders, sorted and distinct; empty for a closed term.
    free: Vec<Box<[Free]>>,
}

impl TermVocab {
    /// The index of `term` when it is a term of this vocabulary.
    pub(super) fn index(&self, term: Term) -> Option<usize> {
        (term.vocab == self.identity && term.index < self.nodes.len()).then_some(term.index)
    }

    pub(super) fn term(&self, index: usize) -> Term {
        Term {
            vocab: self.identity,
            index,
        }
    }

    pub(super) fn is_closed(&self, index: usize) -> bool {
        self.free[index].is_empty()
    }

    pub(super) fn sort(&self, index: usize) -> Sort {
        self.sorts[index]
    }

    /// The sort of `term`, when it is a term of this vocabulary.
    pub fn sort_of(&self, term: Term) -> Option<Sort> {
        self.index(term).map(|index| self.sorts[index])
    }
}

/// Builds a vocabulary over one declaration group, checking every term as it is added; the loops
/// over a term's arguments and a `match`'s cases ask the caller's check control whether the build
/// was stopped.
pub struct TermBuilder<'a> {
    decls: &'a DtDecls,
    vocab: TermVocab,
    poll: Poll<'a>,
}

impl<'a> TermBuilder<'a> {
    pub fn new(decls: &'a DtDecls, control: &'a CheckControl) -> Self {
        Self {
            decls,
            poll: Poll::new(control),
            vocab: TermVocab {
                identity: fresh_identity(),
                decls: decls.identity,
                nodes: Vec::new(),
                sorts: Vec::new(),
                free: Vec::new(),
            },
        }
    }

    /// The finished vocabulary.
    pub fn finish(self) -> TermVocab {
        self.vocab
    }

    /// The vocabulary built so far.
    pub fn vocab(&self) -> &TermVocab {
        &self.vocab
    }

    pub fn bool(&mut self, value: bool) -> Result<Term, BuildError> {
        Ok(self.push(Node::Bool(value), self.decls.bool_sort(), Vec::new()))
    }

    pub fn constant(&mut self, constant: Constant) -> Result<Term, BuildError> {
        let sort = self.decls.constant_sort(constant)?;
        Ok(self.push(Node::Constant(constant), sort, Vec::new()))
    }

    /// The declared-sort value `ordinal` of `sort`.
    pub fn uninterp(&mut self, sort: Sort, ordinal: usize) -> Result<Term, BuildError> {
        if self.decls.kind(sort)? != SortKind::Uninterpreted {
            return Err(BuildError::WrongKind(sort));
        }
        Ok(self.push(Node::Uninterp(sort, ordinal), sort, Vec::new()))
    }

    pub fn ctor(&mut self, ctor: Ctor, fields: &[Term]) -> Result<Term, BuildError> {
        let sort = self.decls.ctor_sort(ctor)?;
        let fields = self.arguments(self.decls.fields(ctor)?, fields)?;
        let free = self.union(&fields)?;
        Ok(self.push(Node::CtorApp(ctor, fields), sort, free))
    }

    pub fn apply(&mut self, function: Function, arguments: &[Term]) -> Result<Term, BuildError> {
        let signature = self.decls.signature(function)?;
        let arguments = self.arguments(&signature.arguments, arguments)?;
        let free = self.union(&arguments)?;
        Ok(self.push(Node::Apply(function, arguments), signature.result, free))
    }

    pub fn select(&mut self, selector: Selector, argument: Term) -> Result<Term, BuildError> {
        let ctor = Ctor(selector.0);
        let field = self.decls.fields(ctor)?.get(selector.1).copied().ok_or(
            BuildError::FieldOutOfRange {
                ctor,
                field: selector.1,
            },
        )?;
        let argument = self.typed(argument, self.decls.ctor_sort(ctor)?)?;
        let free = self.union(&[argument])?;
        Ok(self.push(Node::Select(selector, argument), field, free))
    }

    pub fn test(&mut self, tester: Tester, argument: Term) -> Result<Term, BuildError> {
        let argument = self.typed(argument, self.decls.ctor_sort(Ctor(tester.0))?)?;
        let free = self.union(&[argument])?;
        Ok(self.push(Node::Test(tester, argument), self.decls.bool_sort(), free))
    }

    pub fn ite(
        &mut self,
        condition: Term,
        then: Term,
        otherwise: Term,
    ) -> Result<Term, BuildError> {
        let condition = self.typed(condition, self.decls.bool_sort())?;
        let then = self.child(then)?;
        let otherwise = self.typed(otherwise, self.vocab.sorts[then])?;
        let free = self.union(&[condition, then, otherwise])?;
        let sort = self.vocab.sorts[then];
        Ok(self.push(Node::Ite(condition, then, otherwise), sort, free))
    }

    pub fn eq(&mut self, left: Term, right: Term) -> Result<Term, BuildError> {
        let left = self.child(left)?;
        let right = self.typed(right, self.vocab.sorts[left])?;
        let free = self.union(&[left, right])?;
        Ok(self.push(Node::Eq([left, right]), self.decls.bool_sort(), free))
    }

    pub fn distinct(&mut self, terms: &[Term]) -> Result<Term, BuildError> {
        let first = self.child(*terms.first().ok_or(BuildError::Arity { want: 1, got: 0 })?)?;
        let sorts = vec![self.vocab.sorts[first]; terms.len()];
        let terms = self.arguments(&sorts, terms)?;
        let free = self.union(&terms)?;
        Ok(self.push(Node::Distinct(terms), self.decls.bool_sort(), free))
    }

    pub fn not(&mut self, operand: Term) -> Result<Term, BuildError> {
        let operand = self.typed(operand, self.decls.bool_sort())?;
        let free = self.union(&[operand])?;
        Ok(self.push(Node::Not(operand), self.decls.bool_sort(), free))
    }

    pub fn and(&mut self, operands: &[Term]) -> Result<Term, BuildError> {
        let operands = self.booleans(operands)?;
        let free = self.union(&operands)?;
        Ok(self.push(Node::And(operands), self.decls.bool_sort(), free))
    }

    pub fn or(&mut self, operands: &[Term]) -> Result<Term, BuildError> {
        let operands = self.booleans(operands)?;
        let free = self.union(&operands)?;
        Ok(self.push(Node::Or(operands), self.decls.bool_sort(), free))
    }

    pub fn implies(&mut self, left: Term, right: Term) -> Result<Term, BuildError> {
        let operands = self.booleans(&[left, right])?;
        let free = self.union(&operands)?;
        let node = Node::Implies(operands[0], operands[1]);
        Ok(self.push(node, self.decls.bool_sort(), free))
    }

    pub fn xor(&mut self, left: Term, right: Term) -> Result<Term, BuildError> {
        let operands = self.booleans(&[left, right])?;
        let free = self.union(&operands)?;
        let node = Node::Xor([operands[0], operands[1]]);
        Ok(self.push(node, self.decls.bool_sort(), free))
    }

    /// The `index`-th binder, of `sort`, of the case `depth` cases out from where it is used:
    /// depth 0 is the innermost enclosing case. The case that binds it checks it when it is built.
    pub fn binder(&mut self, depth: usize, index: usize, sort: Sort) -> Result<Term, BuildError> {
        self.decls.kind(sort)?;
        let free = vec![Free { depth, index, sort }];
        Ok(self.push(Node::Binder { depth, index }, sort, free))
    }

    /// A `match` of `value` against `cases`, in order. Each case body's depth-0 binders must be
    /// the case's binders at their sorts; deeper binders are free in the `match`, one level out.
    pub fn match_(&mut self, value: Term, cases: &[(Pattern, Term)]) -> Result<Term, BuildError> {
        let value = self.child(value)?;
        let value_sort = self.vocab.sorts[value];
        let first = cases.first().ok_or(BuildError::NoCases)?;
        let sort = self.vocab.sorts[self.child(first.1)?];
        let mut free = self.vocab.free[value].to_vec();
        let mut checked = Vec::with_capacity(cases.len());
        for &(pattern, body) in cases {
            self.poll.tick().map_err(BuildError::Stopped)?;
            let body = self.typed(body, sort)?;
            let binders: &[Sort] = match pattern {
                Pattern::Ctor(ctor) => {
                    let got = self.decls.ctor_sort(ctor)?;
                    if got != value_sort {
                        return Err(BuildError::WrongSort {
                            want: value_sort,
                            got,
                        });
                    }
                    self.decls.fields(ctor)?
                }
                Pattern::CatchAll => std::slice::from_ref(&value_sort),
            };
            for binder in self.vocab.free[body].iter() {
                if binder.depth > 0 {
                    free.push(Free {
                        depth: binder.depth - 1,
                        ..*binder
                    });
                } else if binders.get(binder.index) != Some(&binder.sort) {
                    return Err(BuildError::UnboundBinder {
                        depth: 0,
                        index: binder.index,
                    });
                }
            }
            checked.push((pattern, body));
        }
        let free = canonical(free)?;
        Ok(self.push(Node::Match(value, checked.into()), sort, free))
    }

    fn push(&mut self, node: Node, sort: Sort, free: Vec<Free>) -> Term {
        self.vocab.nodes.push(node);
        self.vocab.sorts.push(sort);
        self.vocab.free.push(free.into());
        self.vocab.term(self.vocab.nodes.len() - 1)
    }

    fn child(&self, term: Term) -> Result<usize, BuildError> {
        self.vocab.index(term).ok_or(BuildError::Foreign)
    }

    fn typed(&self, term: Term, want: Sort) -> Result<usize, BuildError> {
        let index = self.child(term)?;
        let got = self.vocab.sorts[index];
        if got != want {
            return Err(BuildError::WrongSort { want, got });
        }
        Ok(index)
    }

    fn arguments(&mut self, sorts: &[Sort], terms: &[Term]) -> Result<Box<[usize]>, BuildError> {
        if sorts.len() != terms.len() {
            return Err(BuildError::Arity {
                want: sorts.len(),
                got: terms.len(),
            });
        }
        let mut checked = Vec::with_capacity(terms.len());
        for (&sort, &term) in sorts.iter().zip(terms) {
            self.poll.tick().map_err(BuildError::Stopped)?;
            checked.push(self.typed(term, sort)?);
        }
        Ok(checked.into())
    }

    fn booleans(&mut self, terms: &[Term]) -> Result<Box<[usize]>, BuildError> {
        let sorts = vec![self.decls.bool_sort(); terms.len()];
        self.arguments(&sorts, terms)
    }

    fn union(&self, children: &[usize]) -> Result<Vec<Free>, BuildError> {
        let free: Vec<Free> = children
            .iter()
            .flat_map(|&child| self.vocab.free[child].iter().copied())
            .collect();
        canonical(free)
    }
}

/// Sorts and deduplicates free binders, refusing one binder used at two sorts.
fn canonical(mut free: Vec<Free>) -> Result<Vec<Free>, BuildError> {
    free.sort_unstable();
    free.dedup();
    for pair in free.windows(2) {
        if (pair[0].depth, pair[0].index) == (pair[1].depth, pair[1].index) {
            return Err(BuildError::UnboundBinder {
                depth: pair[0].depth,
                index: pair[0].index,
            });
        }
    }
    Ok(free)
}
