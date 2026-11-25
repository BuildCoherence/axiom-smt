use std::collections::HashMap;

use super::{Context, Declaration, IdentityKind, Operator, OperatorKey, Sort, Term, TermError};
use crate::engine::hash::FxHashSet;

/// An operator of quantified syntax. A term spells it as an application of a
/// reserved declaration, made when the context is first asked for it, so the
/// ground operators and their conversions carry none of it.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum QuantifiedOperator {
    /// Binds one variable of the sort over a Boolean body; a binder list is a
    /// nest of quantifiers, the first variable outermost.
    Forall(Sort),
    /// Binds one variable of the sort over a Boolean body.
    Exists(Sort),
    /// The variable of the enclosing quantifier `index` levels out, zero the
    /// innermost.
    Bound { index: u32, sort: Sort },
    /// A Boolean body, then one trigger group; it means its body.
    Pattern,
}

/// The reserved declarations of one context generation.
#[derive(Default)]
pub(super) struct QuantifiedDeclarations {
    /// Each reserved declaration, by its operator and argument sorts.
    declarations: HashMap<(QuantifiedOperator, Box<[Sort]>), Declaration>,
    /// The operator each reserved declaration spells, by declaration index.
    operators: HashMap<u32, QuantifiedOperator>,
    /// The term `true`, once an assertion of quantified syntax is admitted.
    truth: Option<Term>,
}

impl Context {
    /// The reserved declaration of `operator`, a pattern over the sorts of
    /// its `triggers`, made on first use; true when this call made it.
    pub(crate) fn quantified_declaration(
        &mut self,
        operator: QuantifiedOperator,
        triggers: &[Sort],
    ) -> Result<(Declaration, bool), TermError> {
        let boolean = self.bool_sort();
        let (name, arguments, result) = match operator {
            QuantifiedOperator::Forall(sort) | QuantifiedOperator::Exists(sort) => {
                self.check(sort.0, self.sorts.len(), IdentityKind::Sort)?;
                let name = if matches!(operator, QuantifiedOperator::Forall(_)) {
                    "forall"
                } else {
                    "exists"
                };
                (name, vec![boolean], boolean)
            }
            QuantifiedOperator::Bound { sort, .. } => ("bound", Vec::new(), sort),
            QuantifiedOperator::Pattern => {
                let mut arguments = Vec::with_capacity(triggers.len() + 1);
                arguments.push(boolean);
                arguments.extend_from_slice(triggers);
                ("pattern", arguments, boolean)
            }
        };
        let key = (operator, arguments.into_boxed_slice());
        if let Some(&declaration) = self
            .quantified
            .as_deref()
            .and_then(|table| table.declarations.get(&key))
        {
            return Ok((declaration, false));
        }
        let declaration = self.declare(name, &key.1, result)?;
        let index = declaration.0.index;
        let table = self.quantified.get_or_insert_with(Box::default);
        table.declarations.insert(key, declaration);
        table.operators.insert(index, operator);
        Ok((declaration, true))
    }

    /// The quantified operator `declaration` spells, when it is reserved.
    pub(crate) fn quantified_operator(
        &self,
        declaration: Declaration,
    ) -> Option<QuantifiedOperator> {
        let table = self.quantified.as_deref()?;
        let index = self
            .check(
                declaration.0,
                self.declarations.len(),
                IdentityKind::Declaration,
            )
            .ok()?;
        table.operators.get(&index).copied()
    }

    /// Whether a term may hold quantified syntax; false means none does.
    #[inline]
    pub(crate) fn has_quantified_syntax(&self) -> bool {
        self.quantified.is_some()
    }

    /// Whether `root` holds an operator of quantified syntax.
    pub(crate) fn holds_quantified_syntax(&self, root: Term) -> Result<bool, TermError> {
        let mut pending = vec![self.check_term(root)?];
        let Some(table) = self.quantified.as_deref() else {
            return Ok(false);
        };
        let mut seen = FxHashSet::default();
        while let Some(index) = pending.pop() {
            if !seen.insert(index) {
                continue;
            }
            if let OperatorKey::Apply(declaration) = self.terms[index as usize].operator {
                if table.operators.contains_key(&declaration) {
                    return Ok(true);
                }
            }
            pending.extend_from_slice(self.node_arguments(index as usize));
        }
        Ok(false)
    }

    /// Keeps `truth`, the term `true`, for [`Self::existing_truth`].
    pub(crate) fn keep_truth(&mut self, truth: Term) {
        if let Some(table) = self.quantified.as_deref_mut() {
            table.truth = Some(truth);
        }
    }

    /// The term `true`, once an assertion of quantified syntax is admitted.
    pub(crate) fn existing_truth(&self) -> Option<Term> {
        self.quantified.as_deref()?.truth
    }
}

macro_rules! original_id {
    ($name:ident) => {
        #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
        pub(crate) struct $name {
            owner: u64,
            index: u32,
        }

        impl $name {
            pub(crate) fn new(owner: u64, index: u32) -> Self {
                Self { owner, index }
            }

            pub(crate) fn owner(self) -> u64 {
                self.owner
            }

            pub(crate) fn index(self) -> u32 {
                self.index
            }
        }
    };
}

original_id!(OriginalNodeId);
original_id!(OriginalRootId);
original_id!(OriginalPatternId);

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(crate) enum OriginalFormulaRef {
    Ground(Term),
    Syntax(OriginalNodeId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum OriginalKind {
    Ground(Operator),
    Bound(u32),
    Forall,
    Exists,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct OriginalNodeView<'a> {
    pub(crate) kind: OriginalKind,
    pub(crate) sort: Sort,
    pub(crate) arguments: &'a [OriginalNodeId],
    pub(crate) binders: &'a [Sort],
    pub(crate) ground_term: Option<Term>,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) struct OriginalBinderLocation {
    pub(crate) root: OriginalRootId,
    pub(crate) path: Box<[u32]>,
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct OriginalPatternView<'a> {
    pub(crate) id: OriginalPatternId,
    pub(crate) binder: &'a OriginalBinderLocation,
    pub(crate) terms: &'a [OriginalNodeId],
}
