use std::collections::HashMap;
use std::sync::Arc;

use crate::check_control::StopReason;
use crate::exact::{ExactInteger, ExactRational};
use crate::reader::{SExpr, SourceSpan};

#[cfg(test)]
thread_local! {
    static SIGNATURE_CHECKS: crate::check_control::test_work::Counter = const {
        crate::check_control::test_work::Counter::new()
    };
}

#[cfg(test)]
pub(crate) fn measured_signature_checks<R>(action: impl FnOnce() -> R) -> (R, usize) {
    SIGNATURE_CHECKS.with(|counter| counter.measure(action))
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum RealSyntaxSort {
    Boolean,
    Real,
    Integer,
    /// A declared arity-0 (uninterpreted) sort, by environment id.
    Uninterpreted(usize),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[allow(clippy::enum_variant_names)]
pub(crate) enum RealSyntaxLogic {
    QfLra,
    QfNia,
    QfNra,
    QfUflra,
    QfRdl,
    QfLia,
    QfIdl,
    QfUflia,
    QfUfidl,
}

/// An admitted operator, kept exactly as the source wrote it.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub(crate) enum RealSyntaxOperator {
    True,
    False,
    Not,
    And,
    Or,
    Xor,
    Implies,
    Equal,
    Distinct,
    Ite,
    Add,
    Sub,
    Mul,
    Div,
    IntegerDiv,
    Mod,
    Abs,
    Divisible,
    Lt,
    Leq,
    Gt,
    Geq,
    /// A declared constant or function, by environment symbol id.
    Symbol(usize),
    /// A `define-fun` use, by environment definition id.
    DefinedFunction(usize),
}

/// One node of the prepared DAG.
#[derive(Clone, Debug)]
pub(crate) enum PreparedRealSyntaxNode {
    /// An exact Real literal; `spelling` is the source text beside the value.
    Literal {
        value: ExactRational,
        spelling: Arc<str>,
    },
    /// An operator application; children are node ids, so a shared term is one node.
    Application {
        operator: RealSyntaxOperator,
        children: Vec<usize>,
        sort: RealSyntaxSort,
        /// The exact value when the node is a constant built from literals by the
        /// arithmetic operators only; `None` otherwise.
        constant: Option<ExactRational>,
    },
    Bound {
        index: usize,
        sort: RealSyntaxSort,
    },
    Quantifier {
        universal: bool,
        binders: Vec<(Arc<str>, RealSyntaxSort)>,
        children: Vec<usize>,
    },
    /// The `index`-th argument of an enclosing defined-function application.
    Argument {
        index: usize,
        sort: RealSyntaxSort,
    },
    IntegerLiteral {
        value: ExactInteger,
        spelling: Arc<str>,
    },
    IndexedApplication {
        operator: RealSyntaxOperator,
        index: ExactInteger,
        spelling: Arc<str>,
        children: Vec<usize>,
        sort: RealSyntaxSort,
    },
    Annotated {
        children: Vec<usize>,
        sort: RealSyntaxSort,
        constant: Option<ExactRational>,
        attributes: Vec<SExpr>,
    },
}

impl PreparedRealSyntaxNode {
    pub(crate) fn sort(&self) -> RealSyntaxSort {
        match self {
            Self::Literal { .. } => RealSyntaxSort::Real,
            Self::IntegerLiteral { .. } => RealSyntaxSort::Integer,
            Self::IndexedApplication { sort, .. } | Self::Annotated { sort, .. } => *sort,
            Self::Application { sort, .. } => *sort,
            Self::Argument { sort, .. } | Self::Bound { sort, .. } => *sort,
            Self::Quantifier { .. } => RealSyntaxSort::Boolean,
        }
    }

    pub(crate) fn constant(&self) -> Option<ExactRational> {
        match self {
            Self::Literal { value, .. } => Some(value.clone()),
            Self::IntegerLiteral { value, .. } => Some(ExactRational::from_integer(value.clone())),
            Self::IndexedApplication { .. } => None,
            Self::Annotated { constant, .. } => constant.clone(),
            Self::Application { constant, .. } => constant.clone(),
            Self::Argument { .. } | Self::Bound { .. } | Self::Quantifier { .. } => None,
        }
    }

    pub(crate) fn children(&self) -> &[usize] {
        match self {
            Self::Literal { .. }
            | Self::Argument { .. }
            | Self::IntegerLiteral { .. }
            | Self::Bound { .. } => &[],
            Self::IndexedApplication { children, .. }
            | Self::Annotated { children, .. }
            | Self::Quantifier { children, .. } => children,
            Self::Application { children, .. } => children,
        }
    }
}

/// A prepared term and every node it references, a DAG rooted at `root`.
#[derive(Clone, Debug)]
pub(crate) struct PreparedRealSyntaxGraph {
    pub(crate) nodes: Vec<PreparedRealSyntaxNode>,
    pub(crate) root: usize,
    /// The bodies of the environment's `define-fun`s, prepared into `nodes`.
    pub(crate) definitions: Vec<PreparedRealSyntaxDefinition>,
}

/// A prepared `define-fun` whose body is shared by every use of the name.
#[derive(Clone, Debug)]
pub(crate) struct PreparedRealSyntaxDefinition {
    pub(crate) name: Arc<str>,
    pub(crate) params: Vec<(Arc<str>, RealSyntaxSort)>,
    pub(crate) result_sort: RealSyntaxSort,
    pub(crate) body: usize,
}

/// A declared function or constant.
#[derive(Clone, Debug)]
pub(crate) struct RealSyntaxSymbol {
    pub(crate) name: Arc<str>,
    pub(crate) arg_sorts: Vec<RealSyntaxSort>,
    pub(crate) result_sort: RealSyntaxSort,
}

/// A `define-fun` source form: name, parameters, result sort, and body form.
#[derive(Clone, Debug)]
pub(crate) struct RealSyntaxDefinition {
    pub(crate) name: Arc<str>,
    pub(crate) params: Vec<(Arc<str>, RealSyntaxSort)>,
    pub(crate) result_sort: RealSyntaxSort,
    pub(crate) body: SExpr,
}

/// The symbol environment: the logic plus declared and defined forms.
#[derive(Clone, Debug)]
pub(crate) struct RealSyntaxEnvironment {
    pub(crate) logic: RealSyntaxLogic,
    // Only the private command validator sets this; it discards every prepared graph.
    pub(super) validation_only: bool,
    pub(super) quantified_annotations: bool,
    pub(crate) symbols: Vec<RealSyntaxSymbol>,
    /// Declared arity-0 sorts, by id.
    pub(crate) sorts: Vec<Arc<str>>,
    pub(crate) definitions: Vec<RealSyntaxDefinition>,
    pub(crate) symbol_by_name: HashMap<Arc<str>, usize>,
    pub(crate) sort_by_name: HashMap<Arc<str>, usize>,
    pub(crate) definition_by_name: HashMap<Arc<str>, usize>,
    signature_check: std::sync::OnceLock<(RealSyntaxLogic, Result<(), RealSyntaxErrorKind>)>,
    prepared_definitions: std::sync::OnceLock<DefinitionSet>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum RealSyntaxErrorKind {
    UnknownSymbol,
    Arity {
        expected_min: usize,
        expected_max: Option<usize>,
        actual: usize,
    },
    SortMismatch {
        expected: RealSyntaxSort,
        found: RealSyntaxSort,
    },
    NotLinearProduct {
        operand: usize,
    },
    NotLinearDivisor,
    ZeroDivisor,
    OutsideLogic {
        name: Arc<str>,
    },
    MalformedLiteral,
    MalformedLet,
    MalformedQuantifier,
    NonSymbolHead,
    MalformedAnnotation,
    DuplicateBinder {
        name: Arc<str>,
    },
    UnknownSort {
        name: Arc<str>,
    },
    MalformedDeclaration {
        name: Arc<str>,
    },
    DuplicateDeclaration {
        namespace: &'static str,
        name: Arc<str>,
    },
    MalformedDefinition {
        name: Arc<str>,
    },
    InvalidIndex {
        name: Arc<str>,
    },
    NotDifferenceLogic {
        form: Arc<str>,
    },
    UnsupportedCommand {
        name: Arc<str>,
    },
}

/// A located preparation failure.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct PreparedRealSyntaxError {
    pub(crate) span: SourceSpan,
    pub(crate) kind: RealSyntaxErrorKind,
}

/// The outcome of a preparation: a graph, a cooperative stop, a budget, or an error.
pub(crate) enum RealSyntaxOutcome {
    Prepared(PreparedRealSyntaxGraph),
    Stopped(StopReason),
    Incomplete { bound: usize },
    Error(PreparedRealSyntaxError),
}

impl RealSyntaxEnvironment {
    pub(crate) fn new(logic: RealSyntaxLogic) -> Self {
        Self {
            logic,
            validation_only: false,
            quantified_annotations: false,
            symbols: Vec::new(),
            sorts: Vec::new(),
            definitions: Vec::new(),
            symbol_by_name: HashMap::new(),
            sort_by_name: HashMap::new(),
            definition_by_name: HashMap::new(),
            signature_check: std::sync::OnceLock::new(),
            prepared_definitions: std::sync::OnceLock::new(),
        }
    }

    pub(super) fn validate_real_signature(&self) -> Result<(), RealSyntaxErrorKind> {
        if let Some((logic, result)) = self.signature_check.get() {
            if *logic == self.logic {
                return result.clone();
            }
            return self.check_real_signature();
        }
        self.signature_check
            .get_or_init(|| (self.logic, self.check_real_signature()))
            .1
            .clone()
    }

    fn check_real_signature(&self) -> Result<(), RealSyntaxErrorKind> {
        #[cfg(test)]
        SIGNATURE_CHECKS.with(crate::check_control::test_work::Counter::step);
        let mut names = std::collections::HashSet::new();
        for symbol in &self.symbols {
            if super::heads::admitted(symbol.name.as_ref(), self).is_some()
                || !names.insert(symbol.name.as_ref())
            {
                return Err(RealSyntaxErrorKind::DuplicateDeclaration {
                    namespace: "function",
                    name: symbol.name.clone(),
                });
            }
        }
        for definition in &self.definitions {
            if super::heads::admitted(definition.name.as_ref(), self).is_some()
                || !names.insert(definition.name.as_ref())
            {
                return Err(RealSyntaxErrorKind::DuplicateDeclaration {
                    namespace: "function",
                    name: definition.name.clone(),
                });
            }
            let mut params = std::collections::HashSet::new();
            for (name, _) in &definition.params {
                if !params.insert(name.as_ref()) {
                    return Err(RealSyntaxErrorKind::DuplicateBinder { name: name.clone() });
                }
            }
        }
        let mut sorts = std::collections::HashSet::new();
        for sort in &self.sorts {
            if matches!(sort.as_ref(), "Int" | "Bool" | "Real") || !sorts.insert(sort.as_ref()) {
                return Err(RealSyntaxErrorKind::DuplicateDeclaration {
                    namespace: "sort",
                    name: sort.clone(),
                });
            }
        }
        if let Some(name) = self.uf_declaration_outside_logic() {
            return Err(RealSyntaxErrorKind::OutsideLogic { name });
        }
        let admitted = Self::real_signature_sort;
        if self
            .symbols
            .iter()
            .any(|s| !admitted(s.result_sort) || s.arg_sorts.iter().any(|&s| !admitted(s)))
            || self
                .definitions
                .iter()
                .any(|d| !admitted(d.result_sort) || d.params.iter().any(|(_, s)| !admitted(*s)))
        {
            return Err(RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from("Int"),
            });
        }
        Ok(())
    }

    #[cfg(test)]
    fn check_real_signature_full(&self) -> Result<(), RealSyntaxErrorKind> {
        let mut names = std::collections::HashSet::new();
        for symbol in &self.symbols {
            if super::heads::admitted(symbol.name.as_ref(), self).is_some()
                || !names.insert(symbol.name.as_ref())
            {
                return Err(RealSyntaxErrorKind::DuplicateDeclaration {
                    namespace: "function",
                    name: symbol.name.clone(),
                });
            }
        }
        for definition in &self.definitions {
            if super::heads::admitted(definition.name.as_ref(), self).is_some()
                || !names.insert(definition.name.as_ref())
            {
                return Err(RealSyntaxErrorKind::DuplicateDeclaration {
                    namespace: "function",
                    name: definition.name.clone(),
                });
            }
            let mut params = std::collections::HashSet::new();
            for (name, _) in &definition.params {
                if !params.insert(name.as_ref()) {
                    return Err(RealSyntaxErrorKind::DuplicateBinder { name: name.clone() });
                }
            }
        }
        let mut sorts = std::collections::HashSet::new();
        for sort in &self.sorts {
            if matches!(sort.as_ref(), "Int" | "Bool" | "Real") || !sorts.insert(sort.as_ref()) {
                return Err(RealSyntaxErrorKind::DuplicateDeclaration {
                    namespace: "sort",
                    name: sort.clone(),
                });
            }
        }
        if let Some(name) = self.uf_declaration_outside_logic() {
            return Err(RealSyntaxErrorKind::OutsideLogic { name });
        }
        let admitted = |sort| {
            matches!(
                sort,
                RealSyntaxSort::Real | RealSyntaxSort::Boolean | RealSyntaxSort::Uninterpreted(_)
            )
        };
        if self
            .symbols
            .iter()
            .any(|s| !admitted(s.result_sort) || s.arg_sorts.iter().any(|&s| !admitted(s)))
            || self
                .definitions
                .iter()
                .any(|d| !admitted(d.result_sort) || d.params.iter().any(|(_, s)| !admitted(*s)))
        {
            return Err(RealSyntaxErrorKind::OutsideLogic {
                name: Arc::from("Int"),
            });
        }
        Ok(())
    }

    /// The first declared sort or function with arguments, when the logic has no UF.
    pub(super) fn uf_declaration_outside_logic(&self) -> Option<Arc<str>> {
        if self.logic.has_uf() {
            return None;
        }
        self.sorts.first().cloned().or_else(|| {
            self.symbols
                .iter()
                .find(|symbol| !symbol.arg_sorts.is_empty())
                .map(|symbol| symbol.name.clone())
        })
    }

    fn forget_derived(&mut self) {
        self.signature_check.take();
        self.prepared_definitions.take();
    }

    fn take_valid_signature(
        &mut self,
        compatible: impl FnOnce(&Self) -> bool,
    ) -> Option<(RealSyntaxLogic, Result<(), RealSyntaxErrorKind>)> {
        self.signature_check
            .take()
            .filter(|(logic, result)| *logic == self.logic && result.is_ok() && compatible(self))
    }

    fn fresh_function_name(&self, name: &str) -> bool {
        super::heads::admitted(name, self).is_none()
            && !self.symbol_by_name.contains_key(name)
            && !self.definition_by_name.contains_key(name)
    }

    fn real_signature_sort(sort: RealSyntaxSort) -> bool {
        matches!(
            sort,
            RealSyntaxSort::Real | RealSyntaxSort::Boolean | RealSyntaxSort::Uninterpreted(_)
        )
    }

    /// The prepared definitions, kept until a declaration changes.
    pub(super) fn prepared_definitions(&self) -> Option<&DefinitionSet> {
        self.prepared_definitions.get()
    }

    pub(super) fn keep_prepared_definitions(&self, set: DefinitionSet) -> &DefinitionSet {
        self.prepared_definitions.get_or_init(|| set)
    }

    pub(crate) fn add_symbol(
        &mut self,
        name: Arc<str>,
        arg_sorts: Vec<RealSyntaxSort>,
        result_sort: RealSyntaxSort,
    ) -> usize {
        let signature = self.take_valid_signature(|env| {
            env.fresh_function_name(&name)
                && (arg_sorts.is_empty() || env.logic.has_uf())
                && Self::real_signature_sort(result_sort)
                && arg_sorts.iter().copied().all(Self::real_signature_sort)
        });
        self.forget_derived();
        let id = self.symbols.len();
        self.symbol_by_name.insert(name.clone(), id);
        self.symbols.push(RealSyntaxSymbol {
            name,
            arg_sorts,
            result_sort,
        });
        if let Some(signature) = signature {
            self.signature_check.set(signature).unwrap();
        }
        id
    }

    pub(crate) fn add_sort(&mut self, name: Arc<str>) -> usize {
        let signature = self.take_valid_signature(|env| {
            env.logic.has_uf()
                && !matches!(name.as_ref(), "Int" | "Bool" | "Real")
                && !env.sort_by_name.contains_key(&name)
        });
        self.forget_derived();
        let id = self.sorts.len();
        self.sort_by_name.insert(name.clone(), id);
        self.sorts.push(name);
        if let Some(signature) = signature {
            self.signature_check.set(signature).unwrap();
        }
        id
    }

    pub(crate) fn add_definition(
        &mut self,
        name: Arc<str>,
        params: Vec<(Arc<str>, RealSyntaxSort)>,
        result_sort: RealSyntaxSort,
        body: SExpr,
    ) -> usize {
        let signature = self.take_valid_signature(|env| {
            let mut names = std::collections::HashSet::new();
            env.fresh_function_name(&name)
                && Self::real_signature_sort(result_sort)
                && params.iter().all(|(name, sort)| {
                    Self::real_signature_sort(*sort) && names.insert(name.as_ref())
                })
        });
        self.forget_derived();
        let id = self.definitions.len();
        self.definition_by_name.insert(name.clone(), id);
        self.definitions.push(RealSyntaxDefinition {
            name,
            params,
            result_sort,
            body,
        });
        if let Some(signature) = signature {
            self.signature_check.set(signature).unwrap();
        }
        id
    }

    pub(super) fn discard_definition_bodies(&mut self) {
        let signature = self.signature_check.take().filter(|(logic, result)| {
            *logic == self.logic
                && result.is_ok()
                && (self.logic.has_uf()
                    || self
                        .definitions
                        .iter()
                        .all(|definition| definition.params.is_empty()))
        });
        for definition in std::mem::take(&mut self.definitions) {
            self.add_symbol(
                definition.name,
                definition
                    .params
                    .into_iter()
                    .map(|(_, sort)| sort)
                    .collect(),
                definition.result_sort,
            );
        }
        self.definition_by_name.clear();
        if let Some(signature) = signature {
            self.signature_check.set(signature).unwrap();
        }
    }
}

impl RealSyntaxLogic {
    pub(crate) fn is_integer(self) -> bool {
        matches!(
            self,
            Self::QfLia | Self::QfIdl | Self::QfUflia | Self::QfUfidl | Self::QfNia
        )
    }

    pub(crate) fn is_nonlinear(self) -> bool {
        matches!(self, Self::QfNia | Self::QfNra)
    }

    pub(crate) fn numeric_sort(self) -> RealSyntaxSort {
        if self.is_integer() {
            RealSyntaxSort::Integer
        } else {
            RealSyntaxSort::Real
        }
    }

    pub(crate) fn has_uf(self) -> bool {
        matches!(self, Self::QfUflia | Self::QfUfidl | Self::QfUflra)
    }

    pub(crate) fn is_integer_difference(self) -> bool {
        matches!(self, Self::QfIdl | Self::QfUfidl)
    }

    pub(crate) fn is_difference(self) -> bool {
        self.is_integer_difference() || self == Self::QfRdl
    }
}

type ConstantSummaries = HashMap<(usize, Vec<Option<ExactRational>>), Option<ExactRational>>;

#[derive(Clone, Debug)]
pub(crate) struct DefinitionSet {
    pub(crate) summaries: std::cell::RefCell<ConstantSummaries>,
    pub(crate) graph: PreparedRealSyntaxGraph,
}

impl Default for DefinitionSet {
    fn default() -> Self {
        Self {
            summaries: std::cell::RefCell::new(HashMap::new()),
            graph: PreparedRealSyntaxGraph {
                nodes: Vec::new(),
                root: 0,
                definitions: Vec::new(),
            },
        }
    }
}

#[cfg(test)]
#[path = "tests_signature_cache.rs"]
mod signature_cache_tests;
