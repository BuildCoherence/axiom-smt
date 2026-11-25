//! The model: hash-consed values, the constants' definitions, and the tables of the declared
//! functions and of the selectors on other constructors, built through checked constructors.
//!
//! A tree node is interned by its constructor and the canonical ids of its fields, and its fields
//! are interned before it, so a value is acyclic by construction, structurally equal values have
//! one id, and a value of any depth or sharing is compared, hashed, and dropped without recursion.

use super::*;

/// One interned value node; tree fields are canonical ids of earlier nodes.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum ValueNode {
    Bool(bool),
    Uninterp(Sort, usize),
    Tree(Ctor, Box<[u32]>),
}

/// The canonical ids of a set of value nodes, on top of an optional base store: a node present in
/// the base keeps the base's id, so ids stay canonical across both.
#[derive(Clone, Debug, Default)]
pub(super) struct Interner {
    nodes: Vec<ValueNode>,
    ids: HashMap<ValueNode, u32>,
}

impl Interner {
    /// The id of `node`, interning it on top of `base` when neither holds it yet.
    pub(super) fn intern(&mut self, base: &Interner, node: ValueNode) -> Option<u32> {
        if let Some(&id) = base.ids.get(&node).or_else(|| self.ids.get(&node)) {
            return Some(id);
        }
        let next = base.nodes.len() + self.nodes.len();
        #[cfg(test)]
        if next >= test_value_limit::get() {
            return None;
        }
        let id = u32::try_from(next).ok()?;
        self.nodes.push(node.clone());
        self.ids.insert(node, id);
        Some(id)
    }

    /// The node of `id`, looked up in `base` first.
    pub(super) fn node<'n>(&'n self, base: &'n Interner, id: u32) -> &'n ValueNode {
        let index = id as usize;
        match base.nodes.get(index) {
            Some(node) => node,
            None => &self.nodes[index - base.nodes.len()],
        }
    }

    pub(super) fn clear(&mut self) {
        self.nodes.clear();
        self.ids.clear();
    }
}

/// A value-id limit below the `u32` range, so a test reaches the limit without four billion
/// values; it holds on the calling thread only and is unlimited unless a test sets it.
#[cfg(test)]
pub(crate) mod test_value_limit {
    use std::cell::Cell;

    thread_local! {
        static LIMIT: Cell<usize> = const { Cell::new(usize::MAX) };
    }

    pub(in super::super) fn get() -> usize {
        LIMIT.with(Cell::get)
    }

    /// Runs `body` with at most `limit` value ids on this thread.
    pub(crate) fn with<R>(limit: usize, body: impl FnOnce() -> R) -> R {
        let previous = LIMIT.with(|cell| cell.replace(limit));
        let result = body();
        LIMIT.with(|cell| cell.set(previous));
        result
    }
}

/// A table: a default and rows from argument ids to a result id.
#[derive(Clone, Debug)]
pub(super) struct Table {
    pub(super) default: u32,
    pub(super) rows: HashMap<Box<[u32]>, u32>,
}

impl Table {
    pub(super) fn lookup(&self, arguments: &[u32]) -> u32 {
        self.rows.get(arguments).copied().unwrap_or(self.default)
    }
}

/// The model, tied to the declaration group it was built over.
#[derive(Clone, Debug)]
pub struct DtModel {
    pub(super) identity: u64,
    pub(super) decls: u64,
    pub(super) values: Interner,
    pub(super) constants: HashMap<Constant, Def>,
    pub(super) functions: HashMap<Function, Table>,
    pub(super) selectors: HashMap<Selector, Table>,
}

/// A constant's definition, by value id or by equation term index in the equation vocabulary.
#[derive(Clone, Copy, Debug)]
pub(super) enum Def {
    Value(u32),
    Equation(Term),
}

/// Builds a model over one declaration group, validating every value, definition, and row.
pub struct DtModelBuilder<'a> {
    decls: &'a DtDecls,
    poll: Poll<'a>,
    empty: Interner,
    model: DtModel,
}

impl<'a> DtModelBuilder<'a> {
    pub fn new(decls: &'a DtDecls, control: &'a CheckControl) -> Self {
        Self {
            decls,
            poll: Poll::new(control),
            empty: Interner::default(),
            model: DtModel {
                identity: fresh_identity(),
                decls: decls.identity,
                values: Interner::default(),
                constants: HashMap::new(),
                functions: HashMap::new(),
                selectors: HashMap::new(),
            },
        }
    }

    /// The finished model.
    pub fn finish(self) -> DtModel {
        self.model
    }

    pub fn bool(&mut self, value: bool) -> Result<Value, BuildError> {
        self.intern(ValueNode::Bool(value))
    }

    /// The declared-sort value `ordinal` of `sort`.
    pub fn uninterp(&mut self, sort: Sort, ordinal: usize) -> Result<Value, BuildError> {
        if self.decls.kind(sort)? != SortKind::Uninterpreted {
            return Err(BuildError::WrongKind(sort));
        }
        self.intern(ValueNode::Uninterp(sort, ordinal))
    }

    /// The tree `ctor(fields)`: every field must be a value of this model at its field sort.
    pub fn tree(&mut self, ctor: Ctor, fields: &[Value]) -> Result<Value, BuildError> {
        let sorts = self.decls.fields(ctor)?;
        if sorts.len() != fields.len() {
            return Err(BuildError::Arity {
                want: sorts.len(),
                got: fields.len(),
            });
        }
        let mut ids = Vec::with_capacity(fields.len());
        for (&field, &sort) in fields.iter().zip(sorts) {
            ids.push(self.typed(field, sort)?);
        }
        self.intern(ValueNode::Tree(ctor, ids.into()))
    }

    /// The sort of a value of this model.
    pub fn sort_of(&self, value: Value) -> Result<Sort, BuildError> {
        let id = self.own(value)?;
        value_sort(self.decls, self.model.values.node(&self.empty, id))
    }

    /// Defines `constant` as `value`.
    pub fn constant(&mut self, constant: Constant, value: Value) -> Result<(), BuildError> {
        let id = self.typed(value, self.decls.constant_sort(constant)?)?;
        self.define(constant, Def::Value(id))
    }

    /// Defines `constant` by the closed term `term` of `vocab`, evaluated when the constant is.
    pub fn constant_equation(
        &mut self,
        constant: Constant,
        vocab: &TermVocab,
        term: Term,
    ) -> Result<(), BuildError> {
        let index = vocab
            .index(term)
            .filter(|_| vocab.decls == self.decls.identity)
            .ok_or(BuildError::Foreign)?;
        let want = self.decls.constant_sort(constant)?;
        let got = vocab.sort(index);
        if got != want {
            return Err(BuildError::WrongSort { want, got });
        }
        if !vocab.is_closed(index) {
            return Err(BuildError::OpenTerm);
        }
        self.define(constant, Def::Equation(term))
    }

    /// Gives `function` the table `default` and `rows`: each row's arguments and result at the
    /// function's signature. A row given twice is one row; with two results it is refused.
    pub fn function(
        &mut self,
        function: Function,
        default: Value,
        rows: &[(Vec<Value>, Value)],
    ) -> Result<(), BuildError> {
        let signature = self.decls.signature(function)?;
        if self.model.functions.contains_key(&function) {
            return Err(BuildError::DuplicateDefinition);
        }
        let mut table = Table {
            default: self.typed(default, signature.result)?,
            rows: HashMap::with_capacity(rows.len()),
        };
        for (arguments, result) in rows {
            if arguments.len() != signature.arguments.len() {
                return Err(BuildError::Arity {
                    want: signature.arguments.len(),
                    got: arguments.len(),
                });
            }
            let mut ids = Vec::with_capacity(arguments.len());
            for (&argument, &sort) in arguments.iter().zip(signature.arguments.iter()) {
                ids.push(self.typed(argument, sort)?);
            }
            let result = self.typed(*result, signature.result)?;
            insert_row(&mut table, ids.into(), result)?;
        }
        self.model.functions.insert(function, table);
        Ok(())
    }

    /// Gives `selector` its table on the other constructors: `default` and `rows`, each row's
    /// argument a value of the selector's datatype and its result at the field's sort. A row on
    /// the selector's own constructor must give that constructor's field.
    pub fn selector(
        &mut self,
        selector: Selector,
        default: Value,
        rows: &[(Value, Value)],
    ) -> Result<(), BuildError> {
        let ctor = Ctor(selector.0);
        let datatype = self.decls.ctor_sort(ctor)?;
        let field =
            *self
                .decls
                .fields(ctor)?
                .get(selector.1)
                .ok_or(BuildError::FieldOutOfRange {
                    ctor,
                    field: selector.1,
                })?;
        if self.model.selectors.contains_key(&selector) {
            return Err(BuildError::DuplicateDefinition);
        }
        let mut table = Table {
            default: self.typed(default, field)?,
            rows: HashMap::with_capacity(rows.len()),
        };
        for &(argument, result) in rows {
            let argument = self.typed(argument, datatype)?;
            let result = self.typed(result, field)?;
            if let ValueNode::Tree(own, fields) = self.model.values.node(&self.empty, argument) {
                if *own == ctor {
                    if fields[selector.1] != result {
                        return Err(BuildError::RowOnOwnConstructor);
                    }
                    continue;
                }
            }
            insert_row(&mut table, Box::new([argument]), result)?;
        }
        self.model.selectors.insert(selector, table);
        Ok(())
    }

    fn define(&mut self, constant: Constant, def: Def) -> Result<(), BuildError> {
        if self.model.constants.insert(constant, def).is_some() {
            return Err(BuildError::DuplicateDefinition);
        }
        Ok(())
    }

    fn intern(&mut self, node: ValueNode) -> Result<Value, BuildError> {
        self.poll.tick().map_err(BuildError::Stopped)?;
        let id = self
            .model
            .values
            .intern(&self.empty, node)
            .ok_or(BuildError::ValueLimit)?;
        Ok(Value {
            store: self.model.identity,
            id,
        })
    }

    fn own(&self, value: Value) -> Result<u32, BuildError> {
        if value.store != self.model.identity {
            return Err(BuildError::Foreign);
        }
        Ok(value.id)
    }

    fn typed(&mut self, value: Value, want: Sort) -> Result<u32, BuildError> {
        self.poll.tick().map_err(BuildError::Stopped)?;
        let got = self.sort_of(value)?;
        if got != want {
            return Err(BuildError::WrongSort { want, got });
        }
        Ok(value.id)
    }
}

fn insert_row(table: &mut Table, arguments: Box<[u32]>, result: u32) -> Result<(), BuildError> {
    match table.rows.insert(arguments, result) {
        Some(previous) if previous != result => Err(BuildError::ConflictingRow),
        _ => Ok(()),
    }
}

/// The sort of an interned value node.
pub(super) fn value_sort(decls: &DtDecls, node: &ValueNode) -> Result<Sort, BuildError> {
    match node {
        ValueNode::Bool(_) => Ok(decls.bool_sort()),
        ValueNode::Uninterp(sort, _) => Ok(*sort),
        ValueNode::Tree(ctor, _) => decls.ctor_sort(*ctor),
    }
}
