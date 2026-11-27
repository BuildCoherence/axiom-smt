use std::collections::{BTreeMap, HashMap, HashSet};

use crate::check_control::{CheckControl, StopReason};
use crate::reader::{Node, NodeKind, SourceSpan, TokenKind};

mod signature;
mod term;

#[cfg(test)]
mod declaration_tests;
#[allow(
    dead_code,
    reason = "The combined-theory routes have no product caller yet; every combined logic stays refused at set-logic."
)]
mod driver;
#[cfg(test)]
mod printer;
#[cfg(test)]
mod tests;

pub(crate) type Id = usize;
pub(crate) type Sort = usize;
pub(crate) const BOOL: Sort = 0;
const POLL_INTERVAL: usize = 256;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Logic {
    Dt,
    UfDt,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ExpectedSort {
    Exact(Sort),
    Datatype(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ErrorKind {
    UnknownSymbol(String),
    UnknownSort(String),
    SortArity {
        name: String,
        expected: usize,
        actual: usize,
    },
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
    DuplicateName(String),
    DuplicateParameter(String),
    ParameterShadowsHead(String),
    AmbiguousConstructor(String),
    WrongConstructor {
        constructor: String,
        head: String,
    },
    BinderCount {
        constructor: String,
        expected: usize,
        actual: usize,
    },
    DuplicateBinder(String),
    NonExhaustive(String),
    BranchSortMismatch {
        expected: Sort,
        found: Sort,
    },
    NotWellFounded(String),
    OutsideLogic {
        form: String,
    },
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

struct Meter<'a> {
    control: &'a CheckControl,
    bound: usize,
    nodes: usize,
    work: usize,
}

impl<'a> Meter<'a> {
    fn new(control: &'a CheckControl, bound: usize) -> Result<Self, Failure> {
        control.poll().map_err(Failure::Stopped)?;
        Ok(Self {
            control,
            bound,
            nodes: 0,
            work: 0,
        })
    }
    fn tick(&mut self) -> Result<(), Failure> {
        if self.work.is_multiple_of(POLL_INTERVAL) {
            self.control.poll().map_err(Failure::Stopped)?;
        }
        self.work = self.work.wrapping_add(1);
        Ok(())
    }
    fn node(&mut self) -> Result<(), Failure> {
        self.tick()?;
        if self.nodes >= self.bound {
            return Err(Failure::Incomplete { bound: self.bound });
        }
        self.nodes += 1;
        Ok(())
    }
    fn finish(&self) -> Result<(), Failure> {
        self.control.poll().map_err(Failure::Stopped)
    }
}

#[derive(Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) enum SortKind {
    Bool,
    Declared(usize),
    Instance { head: usize, arguments: Box<[Sort]> },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Sorts {
    pub(crate) nodes: Vec<SortKind>,
    interned: HashMap<SortKind, Sort>,
}

impl Default for Sorts {
    fn default() -> Self {
        Self {
            nodes: vec![SortKind::Bool],
            interned: HashMap::from([(SortKind::Bool, BOOL)]),
        }
    }
}

impl Sorts {
    fn intern(&mut self, kind: SortKind, meter: &mut Meter<'_>) -> Result<Sort, Failure> {
        meter.tick()?;
        if let Some(&id) = self.interned.get(&kind) {
            return Ok(id);
        }
        meter.node()?;
        let id = self.nodes.len();
        self.nodes.push(kind.clone());
        self.interned.insert(kind, id);
        Ok(id)
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Type {
    Bool,
    Declared(usize),
    Parameter(usize),
    Apply { head: usize, arguments: Box<[Id]> },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Template {
    pub(crate) nodes: Vec<Type>,
    pub(crate) root: Id,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Field {
    pub(crate) name: String,
    pub(crate) sort: Template,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Constructor {
    pub(crate) name: String,
    pub(crate) head: usize,
    pub(crate) fields: Vec<Field>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Head {
    pub(crate) name: String,
    pub(crate) parameters: Vec<String>,
    pub(crate) constructors: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Signature {
    pub(crate) declared_sorts: Vec<String>,
    pub(crate) heads: Vec<Head>,
    pub(crate) constructors: Vec<Constructor>,
    pub(crate) groups: Vec<Vec<usize>>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Symbol {
    Sort(usize),
    Head(usize),
    Constructor(usize),
    Selector { constructor: usize, field: usize },
    Function(usize),
    Definition(usize),
}

#[derive(Clone, Copy)]
enum Namespace {
    Sort,
    Function,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Function {
    pub(crate) name: String,
    pub(crate) parameters: Vec<Sort>,
    pub(crate) result: Sort,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Definition {
    pub(crate) name: String,
    pub(crate) parameters: Vec<(String, Sort)>,
    pub(crate) body: Prepared,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Environment {
    sort_symbols: HashMap<String, Symbol>,
    symbols: HashMap<String, Symbol>,
    pub(crate) signature: Signature,
    pub(crate) sorts: Sorts,
    pub(crate) functions: Vec<Function>,
    pub(crate) definitions: Vec<Definition>,
}

impl Default for Environment {
    fn default() -> Self {
        Self {
            sort_symbols: HashMap::new(),
            symbols: HashMap::new(),
            signature: Signature {
                declared_sorts: Vec::new(),
                heads: Vec::new(),
                constructors: Vec::new(),
                groups: Vec::new(),
            },
            sorts: Sorts::default(),
            functions: Vec::new(),
            definitions: Vec::new(),
        }
    }
}

impl Environment {
    fn vacant(&self, form: Node<'_>, namespace: Namespace) -> Result<String, Error> {
        let name = identifier(form).ok_or_else(|| outside(form, spelling(form)))?;
        if datatype_keyword(name)
            && !matches!(form.kind(),NodeKind::Atom(token) if token.kind()==TokenKind::QuotedSymbol)
        {
            return Err(outside(form, name));
        }
        let (symbols, predefined) = match namespace {
            Namespace::Sort => {
                if matches!(
                    name,
                    "Int" | "Real" | "Array" | "BitVec" | "String" | "RegLan"
                ) {
                    return Err(outside(form, name));
                }
                (&self.sort_symbols, name == "Bool")
            }
            Namespace::Function => (&self.symbols, builtin(name)),
        };
        if symbols.contains_key(name) || predefined {
            return Err(error(form, ErrorKind::DuplicateName(name.into())));
        }
        Ok(name.into())
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Operator {
    Not,
    And,
    Or,
    Xor,
    Implies,
    Equal,
    Distinct,
    Ite,
}

impl Operator {
    fn parse(name: &str) -> Option<Self> {
        Some(match name {
            "not" => Self::Not,
            "and" => Self::And,
            "or" => Self::Or,
            "xor" => Self::Xor,
            "=>" => Self::Implies,
            "=" => Self::Equal,
            "distinct" => Self::Distinct,
            "ite" => Self::Ite,
            _ => return None,
        })
    }
    fn name(self) -> &'static str {
        match self {
            Self::Not => "not",
            Self::And => "and",
            Self::Or => "or",
            Self::Xor => "xor",
            Self::Implies => "=>",
            Self::Equal => "=",
            Self::Distinct => "distinct",
            Self::Ite => "ite",
        }
    }
    fn arity(self) -> (usize, Option<usize>) {
        match self {
            Self::Not => (1, Some(1)),
            Self::Ite => (3, Some(3)),
            _ => (2, None),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Case {
    pub(crate) constructor: Option<usize>,
    pub(crate) binders: Box<[Id]>,
    pub(crate) body: Id,
    pub(crate) span: SourceSpan,
    pub(crate) body_span: SourceSpan,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Kind {
    Boolean(bool),
    Symbol(String),
    Parameter(usize),
    Bound(String),
    Apply {
        operator: Operator,
        arguments: Box<[Id]>,
    },
    Constructor {
        constructor: usize,
        arguments: Box<[Id]>,
    },
    Selector {
        constructor: usize,
        field: usize,
        argument: Id,
    },
    Tester {
        constructor: usize,
        argument: Id,
    },
    Function {
        function: usize,
        arguments: Box<[Id]>,
    },
    Call {
        definition: usize,
        arguments: Box<[Id]>,
    },
    Match {
        scrutinee: Id,
        cases: Box<[Case]>,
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
    pub(crate) sorts: Sorts,
    pub(crate) root: Id,
    pub(crate) binding_forms: usize,
    pub(crate) occurrences: BTreeMap<&'static str, usize>,
}

fn atom(form: Node<'_>) -> Option<&str> {
    match form.kind() {
        NodeKind::Atom(token) => Some(token.text()),
        _ => None,
    }
}

fn identifier(form: Node<'_>) -> Option<&str> {
    match form.kind() {
        NodeKind::Atom(token)
            if matches!(
                token.kind(),
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) && (token.kind() == TokenKind::QuotedSymbol
                || !datatype_keyword(token.text())) =>
        {
            Some(token.text())
        }
        _ => None,
    }
}

fn binder(form: Node<'_>) -> Result<&str, Error> {
    identifier(form)
        .filter(|name| !datatype_keyword(name) || matches!(form.kind(),NodeKind::Atom(token) if token.kind()==TokenKind::QuotedSymbol))
        .ok_or_else(|| outside(form, spelling(form)))
}

fn datatype_keyword(name: &str) -> bool {
    matches!(
        name,
        "match" | "par" | "declare-datatype" | "declare-datatypes"
    )
}

fn keyword(form: Node<'_>, name: &str) -> bool {
    matches!(form.kind(),NodeKind::Atom(token) if token.kind()!=TokenKind::QuotedSymbol && token.text()==name)
}

fn builtin(name: &str) -> bool {
    matches!(name, "true" | "false") || Operator::parse(name).is_some()
}

fn spelling(form: Node<'_>) -> &str {
    match form.kind() {
        NodeKind::Atom(token) => token.text(),
        NodeKind::List(items) => items.first().and_then(atom).unwrap_or("list"),
    }
}

fn list(form: Node<'_>) -> Result<Vec<Node<'_>>, Error> {
    match form.kind() {
        NodeKind::List(items) => Ok(items.iter().collect()),
        _ => Err(outside(form, spelling(form))),
    }
}

fn arity(
    form: Node<'_>,
    name: &str,
    minimum: usize,
    maximum: Option<usize>,
    actual: usize,
) -> Result<(), Error> {
    if actual < minimum || maximum.is_some_and(|n| actual > n) {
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

fn count(form: Node<'_>) -> Result<usize, Error> {
    match form.kind() {
        NodeKind::Atom(token) if token.kind() == TokenKind::Numeral => token
            .text()
            .parse()
            .map_err(|_| outside(form, "sort arity does not fit")),
        _ => Err(outside(form, "sort arity numeral")),
    }
}

fn error(form: Node<'_>, kind: ErrorKind) -> Error {
    Error {
        span: form.span(),
        kind,
    }
}
fn outside(form: Node<'_>, name: impl Into<String>) -> Error {
    error(form, ErrorKind::OutsideLogic { form: name.into() })
}
fn same_sort(form: Node<'_>, expected: Sort, found: Sort) -> Result<(), Error> {
    if expected == found {
        Ok(())
    } else {
        Err(error(
            form,
            ErrorKind::SortMismatch {
                expected: ExpectedSort::Exact(expected),
                found,
            },
        ))
    }
}

mod solver_access;
pub(crate) use solver_access::{prepare_term, sort_text, symbol_text, SolverCommands, SolverMeter};
