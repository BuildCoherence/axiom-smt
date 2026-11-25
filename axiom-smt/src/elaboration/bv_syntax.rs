use std::collections::HashMap;
#[cfg(test)]
use std::collections::HashSet;
use std::num::NonZeroU32;
use std::sync::Arc;

use crate::check_control::{CheckControl, StopReason};
use crate::reader::{Node, NodeKind, SourceSpan, TokenKind};
use num_bigint::BigUint;

mod operator;
mod preparation;
pub(crate) mod public;
pub use operator::Operator;
use preparation::prepare_parameters;
#[cfg(test)]
use preparation::POLL_INTERVAL;

#[cfg(test)]
mod driver;
#[cfg(test)]
mod printer;
#[cfg(test)]
mod tests;
#[cfg(test)]
mod uf_tests;

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum Sort {
    Bool,
    BitVector(NonZeroU32),
    /// A session array sort; its index and element sorts are in [`Environment::arrays`].
    Array(crate::term::Sort),
    Uninterpreted(crate::term::Sort),
}

impl Sort {
    pub(crate) fn bits(width: u32) -> Option<Self> {
        NonZeroU32::new(width).map(Self::BitVector)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ExpectedSort {
    Bool,
    BitVector,
    Exact(Sort),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ErrorKind {
    UnknownSymbol(String),
    Arity {
        form: String,
        minimum: usize,
        maximum: Option<usize>,
        actual: usize,
    },
    SortMismatch {
        expected: ExpectedSort,
        found: Sort,
    },
    WidthMismatch {
        expected: u32,
        found: u32,
    },
    IndexOutOfRange {
        width: u32,
        high: u32,
        low: u32,
    },
    LiteralDoesNotFit {
        width: u32,
        bits: u64,
    },
    WidthOrCountDoesNotFit {
        form: String,
        value: String,
    },
    WidthOverflow {
        form: String,
    },
    InvalidCount {
        form: String,
        value: String,
    },
    OutsideLogic {
        form: String,
    },
    DuplicateBinding(String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Error {
    pub(crate) span: SourceSpan,
    pub(crate) kind: ErrorKind,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Failure {
    Invalid(Error),
    Stopped(StopReason),
    Incomplete { bound: usize },
}

impl From<Error> for Failure {
    fn from(error: Error) -> Self {
        Self::Invalid(error)
    }
}

pub(crate) type Id = usize;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Kind {
    Boolean(bool),
    Literal(BigUint),
    Symbol(String),
    Parameter(usize),
    Apply {
        operator: Operator,
        arguments: Box<[Id]>,
    },
    Call {
        definition: usize,
        arguments: Box<[Id]>,
    },
    Function {
        function: usize,
        arguments: Box<[Id]>,
    },
    /// `select` (array, index) or `store` (array, index, element).
    Array {
        store: bool,
        arguments: Box<[Id]>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PreparedNode {
    pub(crate) kind: Kind,
    pub(crate) sort: Sort,
    pub(crate) span: SourceSpan,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Prepared {
    pub(crate) nodes: Vec<PreparedNode>,
    pub(crate) root: Id,
    pub(crate) binding_forms: usize,
}

#[derive(Clone, Debug)]
pub(crate) struct Definition {
    pub(crate) parameters: Vec<(String, Sort)>,
    pub(crate) body: Prepared,
}

#[derive(Clone, Debug)]
pub(crate) struct FunctionSignature {
    pub(crate) name: String,
    pub(crate) argument_sorts: Vec<Sort>,
    pub(crate) result: Sort,
}

#[derive(Clone, Debug)]
enum Symbol {
    Constant(Sort),
    Definition(usize),
    Function(usize),
}

#[derive(Clone, Debug, Default)]
pub(crate) struct Environment {
    symbols: HashMap<String, Symbol>,
    pub(crate) definitions: Vec<Arc<Definition>>,
    pub(crate) functions: Vec<FunctionSignature>,
    /// Each array sort's index and element sorts.
    pub(crate) arrays: HashMap<crate::term::Sort, (Sort, Sort)>,
    uf_logic: Option<bool>,
}

impl Environment {
    pub(crate) fn insert_definition(&mut self, name: &str, definition: Definition) {
        let id = self.definitions.len();
        self.definitions.push(Arc::new(definition));
        self.symbols.insert(name.to_owned(), Symbol::Definition(id));
    }

    pub(crate) fn insert_constant(&mut self, name: &str, sort: Sort) {
        self.symbols.insert(name.to_owned(), Symbol::Constant(sort));
    }

    pub(crate) fn insert_function(&mut self, name: &str, argument_sorts: Vec<Sort>, result: Sort) {
        let id = self.functions.len();
        self.functions.push(FunctionSignature {
            name: name.to_owned(),
            argument_sorts,
            result,
        });
        self.symbols.insert(name.to_owned(), Symbol::Function(id));
    }

    pub(crate) fn function_index(&self, name: &str) -> Option<usize> {
        match self.symbols.get(name) {
            Some(Symbol::Function(id)) => Some(*id),
            _ => None,
        }
    }

    pub(crate) fn declare(&mut self, name: Node<'_>, sort: Sort) -> Result<(), Error> {
        let text = binder(name)?;
        self.vacant(name, text)?;
        self.symbols.insert(text.into(), Symbol::Constant(sort));
        Ok(())
    }

    pub(crate) fn declare_function(
        &mut self,
        name: Node<'_>,
        argument_sorts: Vec<Sort>,
        result: Sort,
    ) -> Result<(), Error> {
        let text = binder(name)?;
        self.vacant(name, text)?;
        let id = self.functions.len();
        self.functions.push(FunctionSignature {
            name: text.into(),
            argument_sorts,
            result,
        });
        self.symbols.insert(text.into(), Symbol::Function(id));
        Ok(())
    }

    pub(crate) fn define(&mut self, name: Node<'_>, definition: Definition) -> Result<(), Error> {
        let text = binder(name)?;
        self.vacant(name, text)?;
        let id = self.definitions.len();
        self.definitions.push(Arc::new(definition));
        self.symbols.insert(text.into(), Symbol::Definition(id));
        Ok(())
    }

    fn vacant(&self, name: Node<'_>, text: &str) -> Result<(), Error> {
        if matches!(text, "true" | "false") || Operator::parse(text).is_some() {
            return Err(outside(name, spelling(name)));
        }
        if self.symbols.contains_key(text) {
            Err(error(name, ErrorKind::DuplicateBinding(text.into())))
        } else {
            Ok(())
        }
    }
}

pub(crate) fn sort(form: Node<'_>) -> Result<Sort, Error> {
    if identifier(form) == Some("Bool") {
        return Ok(Sort::Bool);
    }
    if let NodeKind::List(items) = form.kind() {
        if items.len() == 3
            && reserved(items.get(0), "_")
            && identifier(items.get(1)) == Some("BitVec")
        {
            let width = count(items.get(2), "BitVec")?;
            return Sort::bits(width).ok_or_else(|| {
                error(
                    items.get(2),
                    ErrorKind::InvalidCount {
                        form: "BitVec".into(),
                        value: "0".into(),
                    },
                )
            });
        }
    }
    Err(outside(form, spelling(form)))
}

pub(crate) fn prepare(
    root: Node<'_>,
    environment: &Environment,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Prepared, Failure> {
    prepare_parameters(root, environment, &[], control, node_budget)
}

pub(crate) fn prepare_definition(
    root: Node<'_>,
    environment: &Environment,
    parameters: Vec<(String, Sort)>,
    result: Sort,
    control: &CheckControl,
    node_budget: usize,
) -> Result<Definition, Failure> {
    let body = prepare_parameters(root, environment, &parameters, control, node_budget)?;
    operator::same_sort(result, body.nodes[body.root].sort).map_err(|kind| error(root, kind))?;
    Ok(Definition { parameters, body })
}

pub(crate) fn indexed(form: Node<'_>) -> Result<Operator, Error> {
    let NodeKind::List(items) = form.kind() else {
        unreachable!()
    };
    if atom(items.get(0)) == Some("as") && identifier(items.get(1)) == Some("const") {
        return Err(outside(form, "Array"));
    }
    if items.len() < 2 || !reserved(items.get(0), "_") {
        return Err(outside(form, spelling(form)));
    }
    let name =
        identifier(items.get(1)).ok_or_else(|| outside(items.get(1), spelling(items.get(1))))?;
    if name == "extract" {
        arity(form, name, 4, Some(4), items.len())?;
        return Ok(Operator::Extract(
            count(items.get(2), name)?,
            count(items.get(3), name)?,
        ));
    }
    if !matches!(
        name,
        "repeat" | "zero_extend" | "sign_extend" | "rotate_left" | "rotate_right"
    ) {
        return Err(outside(items.get(1), name));
    }
    arity(form, name, 3, Some(3), items.len())?;
    let count = count(items.get(2), name)?;
    Ok(match name {
        "repeat" => Operator::Repeat(count),
        "zero_extend" => Operator::ZeroExtend(count),
        "sign_extend" => Operator::SignExtend(count),
        "rotate_left" => Operator::RotateLeft(count),
        "rotate_right" => Operator::RotateRight(count),
        _ => unreachable!(),
    })
}

pub(super) fn atom(form: Node<'_>) -> Option<&str> {
    if let NodeKind::Atom(token) = form.kind() {
        Some(token.text())
    } else {
        None
    }
}

pub(crate) fn binder(form: Node<'_>) -> Result<&str, Error> {
    if let NodeKind::Atom(token) = form.kind() {
        if matches!(
            token.kind(),
            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
        ) {
            return Ok(token.text());
        }
    }
    Err(outside(form, spelling(form)))
}

fn numeral(value: &str) -> bool {
    !value.is_empty()
        && value.bytes().all(|b| b.is_ascii_digit())
        && (value.len() == 1 || !value.starts_with('0'))
}

fn count(form: Node<'_>, name: &str) -> Result<u32, Error> {
    let Some(text) = atom(form) else {
        return Err(outside(form, name));
    };
    if !matches!(form.kind(), NodeKind::Atom(token) if token.kind() == TokenKind::Numeral)
        || !numeral(text)
    {
        return Err(outside(form, format!("{name} index {text}")));
    }
    text.parse().map_err(|_| {
        error(
            form,
            ErrorKind::WidthOrCountDoesNotFit {
                form: name.into(),
                value: text.into(),
            },
        )
    })
}

pub(super) fn spelling(form: Node<'_>) -> &str {
    match form.kind() {
        NodeKind::Atom(token) => token.text(),
        NodeKind::List(items) => items.first().and_then(atom).unwrap_or("list"),
    }
}

pub(super) fn arity(
    form: Node<'_>,
    name: &str,
    minimum: usize,
    maximum: Option<usize>,
    actual: usize,
) -> Result<(), Error> {
    if actual < minimum || maximum.is_some_and(|max| actual > max) {
        Err(error(
            form,
            ErrorKind::Arity {
                form: name.into(),
                minimum,
                maximum,
                actual,
            },
        ))
    } else {
        Ok(())
    }
}

pub(super) fn error(form: Node<'_>, kind: ErrorKind) -> Error {
    Error {
        span: form.span(),
        kind,
    }
}
pub(super) fn outside(form: Node<'_>, name: impl Into<String>) -> Error {
    error(form, ErrorKind::OutsideLogic { form: name.into() })
}

fn identifier(form: Node<'_>) -> Option<&str> {
    match form.kind() {
        NodeKind::Atom(token)
            if matches!(
                token.kind(),
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) =>
        {
            Some(token.text())
        }
        _ => None,
    }
}

fn reserved(form: Node<'_>, name: &str) -> bool {
    matches!(form.kind(), NodeKind::Atom(token) if token.kind() == TokenKind::Reserved && token.text() == name)
}

#[cfg(test)]
pub(crate) mod lowering;
