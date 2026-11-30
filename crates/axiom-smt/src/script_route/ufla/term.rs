//! The live commands as one hash-consed term graph: `let` and `define-fun` are expanded with
//! their sharing kept, `(! t ...)` reads as `t` and a `:named` label as its term. Children are
//! interned before their parents, so ids ascend in a topological order of the graph.

use std::collections::{HashMap, HashSet};

use rug::Rational;

use crate::reader::{SExpr, SExprKind, TokenKind};

/// Sorts read by the arithmetic and mixed drivers.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum Sort {
    Bool,
    Int,
    Real,
    BitVec(u32),
    Array(Box<Sort>, Box<Sort>),
}

impl Sort {
    #[inline(always)]
    pub(super) fn array(index: Sort, element: Sort) -> Result<Self, Refusal> {
        if index != Sort::Int {
            return Err("an array index sort other than Int".into());
        }
        let admitted = match &element {
            Sort::Int => true,
            Sort::Array(_, inner) => **inner == Sort::Int,
            Sort::Bool | Sort::Real | Sort::BitVec(_) => false,
        };
        if !admitted {
            return Err(format!("an array element sort {}", element.text()));
        }
        Ok(Self::Array(Box::new(index), Box::new(element)))
    }

    pub(super) fn is_array(&self) -> bool {
        matches!(self, Sort::Array(..))
    }

    pub(super) fn element(&self) -> Option<&Sort> {
        match self {
            Sort::Array(_, element) => Some(element),
            _ => None,
        }
    }

    pub(super) fn text(&self) -> String {
        match self {
            Sort::Bool => "Bool".into(),
            Sort::Int => "Int".into(),
            Sort::Real => "Real".into(),
            Sort::BitVec(width) => format!("(_ BitVec {width})"),
            Sort::Array(index, element) => format!("(Array {} {})", index.text(), element.text()),
        }
    }
}

pub(super) type Id = u32;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum Head {
    Symbol(String),
    Indexed(String),
}

impl Head {
    pub(super) fn as_str(&self) -> &str {
        match self {
            Self::Symbol(name) | Self::Indexed(name) => name,
        }
    }

    pub(super) fn indexed_text(&self) -> Option<&str> {
        match self {
            Self::Indexed(name) => Some(name),
            Self::Symbol(_) => None,
        }
    }
}

impl From<String> for Head {
    fn from(name: String) -> Self {
        Self::Symbol(name)
    }
}

impl From<&str> for Head {
    fn from(name: &str) -> Self {
        Self::Symbol(name.into())
    }
}

impl std::ops::Deref for Head {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl std::fmt::Display for Head {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.as_str().fmt(formatter)
    }
}

impl PartialEq<str> for Head {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for Head {
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum Node {
    Number(Rational),
    Bool(bool),
    /// A declared constant, by its name in the input.
    Var(String),
    /// A fresh `Int` constant the refinement introduces (an extensionality witness): its identity is
    /// its number, never a name the input could spell.
    Fresh(u32),
    /// A function parameter while a `define-fun` body is read, by position and sort: macros
    /// whose parameters share a position but not a sort keep distinct nodes.
    Param(u32, Sort),
    /// A built-in operator or a declared function, by name.
    App(Head, Vec<Id>),
}

/// A declared function: argument sorts and result sort.
#[derive(Clone, Debug)]
pub(super) struct Signature {
    pub(super) arguments: Vec<Sort>,
    pub(super) result: Sort,
}

/// A `define-fun` with parameters: its body over `Param` nodes.
#[derive(Clone)]
struct Macro {
    sorts: Vec<Sort>,
    body: Id,
}

#[derive(Clone)]
pub(super) struct Arena {
    nodes: Vec<(Node, Sort)>,
    index: HashMap<Node, Id>,
}

impl Arena {
    pub(super) fn new() -> Self {
        Self {
            nodes: Vec::new(),
            index: HashMap::new(),
        }
    }

    pub(super) fn len(&self) -> usize {
        self.nodes.len()
    }

    pub(super) fn node(&self, id: Id) -> &Node {
        &self.nodes[id as usize].0
    }

    pub(super) fn get(&self, id: Id) -> Option<&(Node, Sort)> {
        self.nodes.get(id as usize)
    }

    pub(super) fn sort(&self, id: Id) -> &Sort {
        &self.nodes[id as usize].1
    }

    pub(super) fn lookup(&self, node: &Node) -> Option<Id> {
        self.index.get(node).copied()
    }

    pub(super) fn intern(&mut self, node: Node, sort: Sort) -> Id {
        if let Some(&id) = self.index.get(&node) {
            return id;
        }
        let id = Id::try_from(self.nodes.len()).expect("fewer than 2^32 terms");
        self.index.insert(node.clone(), id);
        self.nodes.push((node, sort));
        id
    }

    pub(super) fn truncate(&mut self, len: usize) {
        while self.nodes.len() > len {
            let (node, _) = self.nodes.pop().expect("a tail node");
            self.index.remove(&node);
        }
    }

    pub(super) fn app(&mut self, head: &str, args: Vec<Id>, sort: Sort) -> Id {
        self.intern(Node::App(head.into(), args), sort)
    }

    pub(super) fn bool_app(&mut self, head: &str, args: Vec<Id>) -> Id {
        self.app(head, args, Sort::Bool)
    }

    /// `(= a b)`, with the pair in a fixed order so that both spellings are one atom.
    pub(super) fn equal(&mut self, a: Id, b: Id) -> Id {
        let (a, b) = if a <= b { (a, b) } else { (b, a) };
        self.bool_app("=", vec![a, b])
    }

    /// `(=> (and premises) conclusion)`, or the conclusion alone.
    pub(super) fn implies(&mut self, premises: Vec<Id>, conclusion: Id) -> Id {
        match premises.len() {
            0 => conclusion,
            1 => self.bool_app("=>", vec![premises[0], conclusion]),
            _ => {
                let all = self.bool_app("and", premises);
                self.bool_app("=>", vec![all, conclusion])
            }
        }
    }
}

/// The script read so far: the graph, the asserted roots and the declarations.
#[derive(Clone)]
pub(super) struct Script {
    pub(super) arena: Arena,
    pub(super) roots: Vec<Id>,
    /// Declared constants in declaration order.
    pub(super) constants: Vec<(String, Sort)>,
    pub(super) functions: HashMap<String, Signature>,
    /// Declared functions in declaration order.
    pub(super) function_order: Vec<String>,
}

/// Why the route does not read a script.
pub(super) type Refusal = String;

pub(super) fn reserved(form: &SExpr) -> Option<&str> {
    match &form.kind {
        SExprKind::Atom(token) if token.kind == TokenKind::Reserved => Some(&token.text),
        _ => None,
    }
}

enum Task<'a> {
    Visit(&'a SExpr),
    StoreExists(&'a SExpr),
    CheckSort(&'a SExpr),
    /// Apply the head of this list to the last `n` built values.
    Apply(&'a SExpr, usize),
    /// The binding terms of this `let` are built: bind them and read the body.
    Bind(&'a SExpr),
    /// Undo the bindings of a `let` or a `:named` label scope.
    Unbind(Vec<String>),
}

pub(super) struct ReadCache {
    real: bool,
    mixed: bool,
    boolean_arguments: bool,
    prefix: Option<(usize, ReadState)>,
}

impl ReadCache {
    pub(super) fn new(real: bool) -> Self {
        Self {
            real,
            mixed: false,
            boolean_arguments: false,
            prefix: None,
        }
    }

    pub(super) fn mixed(real: bool) -> Self {
        Self {
            real,
            mixed: true,
            boolean_arguments: false,
            prefix: None,
        }
    }

    pub(super) fn datatype(real: bool) -> Self {
        Self::with_boolean_arguments(real)
    }

    pub(super) fn with_boolean_arguments(real: bool) -> Self {
        Self {
            boolean_arguments: true,
            ..Self::new(real)
        }
    }

    pub(super) fn invalidate(&mut self, unchanged_levels: usize) {
        if self
            .prefix
            .as_ref()
            .is_some_and(|(levels, _)| *levels > unchanged_levels)
        {
            self.prefix = None;
        }
    }

    pub(super) fn read(&mut self, levels: &[Vec<SExpr>]) -> Result<Script, Refusal> {
        let parents = levels.len() - 1;
        let (start, mut state) = self.prefix.as_ref().map_or_else(
            || {
                let mut state = ReadState::new(self.real);
                state.reader.mixed = self.mixed;
                state.reader.boolean_arguments = self.boolean_arguments;
                (0, state)
            },
            |(levels, state)| (*levels, state.clone()),
        );
        for (level, commands) in levels.iter().enumerate().skip(start) {
            if level == parents && start < parents {
                self.prefix = Some((parents, state.clone()));
            }
            state.extend(commands.iter())?;
        }
        Ok(state.finish())
    }
}

#[derive(Clone)]
struct ReadState {
    reader: Reader,
    roots: Vec<Id>,
}

impl ReadState {
    fn new(real: bool) -> Self {
        let reader = Reader {
            arena: Arena::new(),
            real,
            mixed: false,
            boolean_arguments: false,
            conditional_work: 0,
            constants: Vec::new(),
            constant_sorts: HashMap::new(),
            functions: HashMap::new(),
            function_order: Vec::new(),
            macros: HashMap::new(),
            defined: HashSet::new(),
            bound: HashMap::new(),
            aliases: super::sort::Aliases::default(),
        };
        Self {
            reader,
            roots: Vec::new(),
        }
    }

    fn extend<'a>(&mut self, commands: impl IntoIterator<Item = &'a SExpr>) -> Result<(), Refusal> {
        for command in commands {
            let items = list(command).ok_or("a command is not a list")?;
            let head = atom(&items[0]).ok_or("a command without a name")?;
            match head {
                "declare-fun" | "declare-const" => self.reader.declare(items)?,
                "define-fun" => self.reader.define(items)?,
                "declare-sort" => self.reader.aliases.declare(items)?,
                "define-sort" => {
                    if let Some(reason) = self.reader.aliases.define(items, self.reader.real)? {
                        return Err(reason);
                    }
                }
                "assert" => {
                    let term = items.get(1).ok_or("assert without a term")?;
                    let root = self.reader.term(term)?;
                    if *self.reader.arena.sort(root) != Sort::Bool {
                        return Err("an assertion that is not Bool".into());
                    }
                    self.roots.push(root);
                }
                other => return Err(format!("command {other}")),
            }
        }
        Ok(())
    }

    fn finish(self) -> Script {
        Script {
            arena: self.reader.arena,
            roots: self.roots,
            constants: self.reader.constants,
            functions: self.reader.functions,
            function_order: self.reader.function_order,
        }
    }
}

/// Reads the live commands. `real` reads numerals as Real (QF_UFLRA has no Int sort).
#[cfg(test)]
pub(super) fn read(commands: &[&SExpr], real: bool) -> Result<Script, Refusal> {
    let mut state = ReadState::new(real);
    state.extend(commands.iter().copied())?;
    Ok(state.finish())
}

pub(super) fn query_sorts(
    commands: &[&SExpr],
    terms: &[crate::reader::Node<'_>],
    real: bool,
) -> Result<Vec<Sort>, Refusal> {
    let mut state = ReadState::new(real);
    state.reader.mixed = true;
    state.extend(commands.iter().copied())?;
    terms
        .iter()
        .map(|term| {
            let id = state.reader.term(&term.to_sexpr())?;
            Ok(state.reader.arena.sort(id).clone())
        })
        .collect()
}

#[derive(Clone)]
struct Reader {
    aliases: super::sort::Aliases,
    arena: Arena,
    real: bool,
    mixed: bool,
    boolean_arguments: bool,
    /// One allowance per source term, shared with its macro instantiations.
    conditional_work: usize,
    constants: Vec<(String, Sort)>,
    constant_sorts: HashMap<String, Sort>,
    functions: HashMap<String, Signature>,
    function_order: Vec<String>,
    macros: HashMap<String, Macro>,
    /// Every `define-fun` name and `:named` label: with the declarations, the script's symbols.
    defined: HashSet<String>,
    /// Let-bound, parameter and nullary-definition names, innermost last.
    bound: HashMap<String, Vec<Id>>,
}

pub(super) fn list(e: &SExpr) -> Option<&[SExpr]> {
    match &e.kind {
        SExprKind::List(items) if !items.is_empty() => Some(items),
        _ => None,
    }
}

fn symbol(e: &SExpr) -> Option<&str> {
    match &e.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) =>
        {
            Some(&token.text)
        }
        _ => None,
    }
}

pub(super) fn atom(e: &SExpr) -> Option<&str> {
    match &e.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol | TokenKind::Reserved
            ) =>
        {
            Some(&token.text)
        }
        _ => None,
    }
}

pub(super) fn sort_of(e: &SExpr, real: bool) -> Result<Sort, Refusal> {
    super::sort::read(e, real, &|e| {
        Err(atom(e).map_or_else(
            || "a sort the route does not read".into(),
            |name| format!("sort {name}"),
        ))
    })
}

impl Reader {
    fn lift(&mut self, head: Head, arguments: Vec<Id>, sort: Sort) -> Result<Id, Refusal> {
        if self.mixed
            || head == "ite"
            || !arguments.iter().any(|&id| {
                self.arena.sort(id).is_array()
                    && matches!(self.arena.node(id), Node::App(name, _) if name == "ite")
            })
        {
            return Ok(self.arena.intern(Node::App(head, arguments), sort));
        }
        let mut pending = vec![(arguments.clone(), false)];
        let mut built = HashMap::new();
        while let Some((args, ready)) = pending.pop() {
            self.conditional_work = self
                .conditional_work
                .checked_sub(args.len().max(1))
                .ok_or("array conditional expansion budget")?;
            if built.contains_key(&args) {
                continue;
            }
            let split = args.iter().enumerate().find_map(|(at, &id)| {
                if !self.arena.sort(id).is_array() {
                    return None;
                }
                match self.arena.node(id) {
                    Node::App(name, branches) if name == "ite" && branches.len() == 3 => {
                        Some((at, branches.clone()))
                    }
                    _ => None,
                }
            });
            let Some((at, branches)) = split else {
                let id = if head == "=" && args.windows(2).all(|pair| pair[0] == pair[1]) {
                    self.arena.intern(Node::Bool(true), Sort::Bool)
                } else {
                    self.arena
                        .intern(Node::App(head.clone(), args.clone()), sort.clone())
                };
                built.insert(args, id);
                continue;
            };
            let mut yes = args.clone();
            yes[at] = branches[1];
            let mut no = args.clone();
            no[at] = branches[2];
            if ready {
                let id = self.arena.app(
                    "ite",
                    vec![branches[0], built[&yes], built[&no]],
                    sort.clone(),
                );
                built.insert(args, id);
            } else {
                pending.extend([(args, true), (no, false), (yes, false)]);
            }
        }
        Ok(built[&arguments])
    }

    fn sort(&self, expression: &SExpr) -> Result<Sort, Refusal> {
        if self.mixed {
            super::mixed::sort(expression, &self.aliases, self.real)
        } else {
            self.aliases.sort(expression, self.real)
        }
    }

    /// Whether `name` already names a declared, defined or labelled symbol.
    fn named(&self, name: &str) -> bool {
        self.constant_sorts.contains_key(name)
            || self.functions.contains_key(name)
            || self.defined.contains(name)
    }

    fn declare(&mut self, items: &[SExpr]) -> Result<(), Refusal> {
        let name = items
            .get(1)
            .and_then(atom)
            .ok_or("a declaration without a name")?;
        let (arguments, result) = match (atom(&items[0]), items.len()) {
            (Some("declare-const"), 3) => (Vec::new(), self.sort(&items[2])?),
            (Some("declare-fun"), 4) => {
                let arguments = match &items[2].kind {
                    SExprKind::List(sorts) => sorts.iter().map(|s| self.sort(s)).collect::<Result<
                        Vec<_>,
                        _,
                    >>(
                    )?,
                    SExprKind::Atom(_) => return Err("a malformed declaration".into()),
                };
                (arguments, self.sort(&items[3])?)
            }
            _ => return Err("a malformed declaration".into()),
        };
        if self.named(name) {
            return Err(format!("{name} declared twice"));
        }
        if !self.mixed && !self.boolean_arguments && arguments.contains(&Sort::Bool) {
            return Err(format!("{name} has a Bool argument"));
        }
        if !arguments.is_empty() && result.is_array() {
            return Err(format!("{name} is an array-valued function"));
        }
        if arguments.is_empty() {
            self.constants.push((name.to_owned(), result.clone()));
            // Every constant has a node, so the abstraction names it by id.
            self.arena
                .intern(Node::Var(name.to_owned()), result.clone());
            self.constant_sorts.insert(name.to_owned(), result);
        } else {
            self.function_order.push(name.to_owned());
            self.functions
                .insert(name.to_owned(), Signature { arguments, result });
        }
        Ok(())
    }

    fn define(&mut self, items: &[SExpr]) -> Result<(), Refusal> {
        let [_, name, params, sort, body] = items else {
            return Err("a malformed define-fun".into());
        };
        let name = atom(name).ok_or("a define-fun without a name")?;
        if self.named(name) {
            return Err(format!("define-fun {name} reuses a declared name"));
        }
        let SExprKind::List(params) = &params.kind else {
            return Err("a malformed define-fun".into());
        };
        let declared = self.sort(sort)?;
        let mut names = Vec::new();
        let mut sorts = Vec::new();
        for (i, param) in params.iter().enumerate() {
            let Some([pname, psort]) = list(param) else {
                return Err("a malformed parameter".into());
            };
            let pname = atom(pname).ok_or("a malformed parameter")?;
            let psort = self.sort(psort)?;
            let index = u32::try_from(i).map_err(|_| "too many parameters")?;
            let id = self
                .arena
                .intern(Node::Param(index, psort.clone()), psort.clone());
            names.push(pname.to_owned());
            sorts.push(psort);
            self.bound.entry(pname.to_owned()).or_default().push(id);
        }
        let built = self.term(body);
        for pname in &names {
            self.bound.get_mut(pname).and_then(Vec::pop);
        }
        let body = built?;
        if *self.arena.sort(body) != declared {
            return Err(format!("define-fun {name} body of another sort"));
        }
        self.defined.insert(name.to_owned());
        if sorts.is_empty() {
            self.bound.entry(name.to_owned()).or_default().push(body);
        } else {
            self.macros.insert(name.to_owned(), Macro { sorts, body });
        }
        Ok(())
    }

    /// Builds `e` without recursion: the nesting depth of a script is not bounded by the stack.
    fn term(&mut self, e: &SExpr) -> Result<Id, Refusal> {
        self.conditional_work = e.span.end.saturating_sub(e.span.start);
        let mut tasks = vec![Task::Visit(e)];
        let mut values: Vec<Id> = Vec::new();
        let mut undo: Vec<Vec<String>> = Vec::new();
        let result = self.run(&mut tasks, &mut values, &mut undo);
        // A refusal leaves bindings behind: drop them so the reader stays usable.
        for names in undo {
            for name in names {
                self.bound.get_mut(&name).and_then(Vec::pop);
            }
        }
        result?;
        values.pop().ok_or_else(|| "an empty term".into())
    }

    fn run<'a>(
        &mut self,
        tasks: &mut Vec<Task<'a>>,
        values: &mut Vec<Id>,
        undo: &mut Vec<Vec<String>>,
    ) -> Result<(), Refusal> {
        while let Some(task) = tasks.pop() {
            match task {
                Task::Visit(e) => match &e.kind {
                    SExprKind::Atom(token) => values.push(self.leaf(token.kind, &token.text)?),
                    SExprKind::List(items) => {
                        let head = items.first().ok_or("an empty application")?;
                        if self.mixed && reserved(head) == Some("_") {
                            if let Some((name, sort)) =
                                super::mixed::application(e, &[], &self.arena)?
                            {
                                values.push(self.arena.intern(Node::App(name, vec![]), sort));
                                continue;
                            }
                        }
                        match reserved(head) {
                            Some("exists") => {
                                let witness = super::ground::store_exists(e)
                                    .ok_or("an unsupported existential")?;
                                tasks.push(Task::StoreExists(witness.sort));
                                tasks.extend(
                                    [witness.index, witness.base, witness.array].map(Task::Visit),
                                );
                            }
                            Some("as") => {
                                let [_, value, sort] = items.as_slice() else {
                                    return Err("a malformed qualification".into());
                                };
                                symbol(value)
                                    .ok_or("a qualified identifier that is not a symbol")?;
                                tasks.push(Task::CheckSort(sort));
                                tasks.push(Task::Visit(value));
                            }
                            Some("let") => {
                                let Some([_, bindings, _body]) = list(e) else {
                                    return Err("a malformed let".into());
                                };
                                let SExprKind::List(bindings) = &bindings.kind else {
                                    return Err("a malformed let".into());
                                };
                                tasks.push(Task::Bind(e));
                                for binding in bindings.iter().rev() {
                                    let Some([_, value]) = list(binding) else {
                                        return Err("a malformed let binding".into());
                                    };
                                    tasks.push(Task::Visit(value));
                                }
                            }
                            Some("!") => {
                                let inner = items.get(1).ok_or("a malformed annotation")?;
                                let named = items[2..].iter().any(|key| {
                                    matches!(&key.kind, SExprKind::Atom(k) if k.kind == TokenKind::Keyword && k.text == ":named")
                                });
                                if named {
                                    // The label names the term for the rest of the script.
                                    tasks.push(Task::Apply(e, usize::MAX));
                                }
                                tasks.push(Task::Visit(inner));
                            }
                            _ => {
                                let args = &items[1..];
                                tasks.push(Task::Apply(e, args.len()));
                                for arg in args.iter().rev() {
                                    tasks.push(Task::Visit(arg));
                                }
                            }
                        }
                    }
                },
                Task::StoreExists(sort) => {
                    let index = values.pop().ok_or("existential index")?;
                    let base = values.pop().ok_or("existential base")?;
                    let array = values.pop().ok_or("existential array")?;
                    let Sort::Array(key, element) = self.arena.sort(array).clone() else {
                        return Err("existential equality of a non-array".into());
                    };
                    if self.arena.sort(base) != self.arena.sort(array)
                        || self.arena.sort(index) != key.as_ref()
                        || self.sort(sort)? != *element
                    {
                        return Err("existential store sorts".into());
                    }
                    let value = self.lift("select".into(), vec![array, index], *element)?;
                    let update = self.lift(
                        "store".into(),
                        vec![base, index, value],
                        self.arena.sort(array).clone(),
                    )?;
                    values.push(self.lift("=".into(), vec![array, update], Sort::Bool)?);
                }
                Task::CheckSort(sort) => {
                    let id = *values.last().ok_or("a qualification without a value")?;
                    if self.arena.sort(id) != &self.sort(sort)? {
                        return Err("a qualification with another sort".into());
                    }
                }
                Task::Bind(e) => {
                    let Some([_, bindings, body]) = list(e) else {
                        unreachable!("checked at the visit");
                    };
                    let SExprKind::List(bindings) = &bindings.kind else {
                        unreachable!("checked at the visit");
                    };
                    let start = values.len() - bindings.len();
                    let ids: Vec<Id> = values.drain(start..).collect();
                    let mut names = Vec::new();
                    for (binding, id) in bindings.iter().zip(ids) {
                        let name = list(binding)
                            .and_then(|b| symbol(&b[0]))
                            .ok_or("a malformed let binding")?;
                        self.bound.entry(name.to_owned()).or_default().push(id);
                        names.push(name.to_owned());
                    }
                    undo.push(names.clone());
                    tasks.push(Task::Unbind(names));
                    tasks.push(Task::Visit(body));
                }
                Task::Unbind(names) => {
                    for name in &names {
                        self.bound.get_mut(name).and_then(Vec::pop);
                    }
                    undo.pop();
                }
                Task::Apply(e, n) if n == usize::MAX => {
                    // A `:named` annotation: bind the label globally to the term.
                    let items = list(e).expect("an annotation is a list");
                    let mut rest = items[2..].iter();
                    while let Some(key) = rest.next() {
                        if let (SExprKind::Atom(k), Some(v)) = (&key.kind, rest.next()) {
                            if k.kind == TokenKind::Keyword && k.text == ":named" {
                                let label = symbol(v).ok_or("a malformed label")?;
                                if self.named(label) {
                                    return Err(format!("the label {label} reuses a name"));
                                }
                                self.defined.insert(label.to_owned());
                                let id = *values.last().ok_or("a label without a term")?;
                                self.bound.entry(label.to_owned()).or_default().push(id);
                            }
                        }
                    }
                }
                Task::Apply(e, n) => {
                    let items = list(e).expect("an application is a list");
                    let start = values.len() - n;
                    let args: Vec<Id> = values.drain(start..).collect();
                    let id = self.apply(&items[0], args)?;
                    values.push(id);
                }
            }
        }
        Ok(())
    }

    fn leaf(&mut self, kind: TokenKind, text: &str) -> Result<Id, Refusal> {
        if self.mixed {
            if let Some((value, width)) = super::mixed::literal(kind, text)? {
                return Ok(self.arena.intern(
                    Node::App(Head::Indexed(format!("(_ bv{value} {width})")), vec![]),
                    Sort::BitVec(width),
                ));
            }
        }
        match kind {
            TokenKind::Numeral => {
                let value: Rational = text
                    .parse::<rug::Integer>()
                    .map_err(|_| "a malformed numeral")?
                    .into();
                let sort = if self.real { Sort::Real } else { Sort::Int };
                Ok(self.arena.intern(Node::Number(value), sort))
            }
            TokenKind::Decimal if self.real => {
                let value = decimal(text).ok_or("a malformed decimal")?;
                Ok(self.arena.intern(Node::Number(value), Sort::Real))
            }
            TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => {
                if let Some(&id) = self.bound.get(text).and_then(|ids| ids.last()) {
                    return Ok(id);
                }
                if let Some(sort) = self.constant_sorts.get(text) {
                    return Ok(self.arena.intern(Node::Var(text.to_owned()), sort.clone()));
                }
                match text {
                    "true" => Ok(self.arena.intern(Node::Bool(true), Sort::Bool)),
                    "false" => Ok(self.arena.intern(Node::Bool(false), Sort::Bool)),
                    other => Err(format!("unknown symbol {other}")),
                }
            }
            _ => Err(format!("a literal {text} the route does not read")),
        }
    }

    fn apply(&mut self, head: &SExpr, args: Vec<Id>) -> Result<Id, Refusal> {
        if self.mixed {
            if let Some((name, sort)) = super::mixed::application(head, &args, &self.arena)? {
                return Ok(self.arena.intern(Node::App(name, args), sort));
            }
        }
        let name = symbol(head).ok_or("an indexed or qualified operator")?;
        let sorts: Vec<Sort> = args.iter().map(|&a| self.arena.sort(a).clone()).collect();
        let number = if self.real { Sort::Real } else { Sort::Int };
        let all = |s: &Sort| sorts.iter().all(|x| x == s);
        let sort = match name {
            "not" | "and" | "or" | "xor" | "=>" if all(&Sort::Bool) && !sorts.is_empty() => {
                if name == "not" && sorts.len() != 1 {
                    return Err("not of arity other than 1".into());
                }
                Sort::Bool
            }
            "=" | "distinct" if sorts.len() >= 2 && all(&sorts[0]) => Sort::Bool,
            "<" | "<=" | ">" | ">=" if sorts.len() >= 2 && all(&number) => Sort::Bool,
            "+" | "*" if sorts.len() >= 2 && all(&number) => number,
            "-" if !sorts.is_empty() && all(&number) => number,
            "/" if self.real && sorts.len() >= 2 && all(&number) => number,
            "div" | "mod" if !self.real && sorts.len() == 2 && all(&number) => number,
            "abs" if !self.real && sorts.len() == 1 && all(&number) => number,
            "ite" if sorts.len() == 3 && sorts[0] == Sort::Bool && sorts[1] == sorts[2] => {
                sorts[1].clone()
            }
            "select"
                if sorts.len() == 2
                    && matches!(&sorts[0], Sort::Array(index, _) if **index == sorts[1]) =>
            {
                sorts[0].element().cloned().ok_or("select of a non-array")?
            }
            "store"
                if sorts.len() == 3
                    && matches!(&sorts[0], Sort::Array(index, _) if **index == sorts[1])
                    && sorts[0].element() == Some(&sorts[2]) =>
            {
                sorts[0].clone()
            }
            _ => {
                if let Some(signature) = self.functions.get(name) {
                    if signature.arguments != sorts {
                        return Err(format!("{name} applied to other sorts"));
                    }
                    signature.result.clone()
                } else if let Some(m) = self.macros.get(name) {
                    if m.sorts != sorts {
                        return Err(format!("{name} applied to other sorts"));
                    }
                    let body = m.body;
                    return self.instantiate(body, &args);
                } else {
                    return Err(format!("operator {name} on these sorts"));
                }
            }
        };
        self.lift(Head::from(name), args, sort)
    }

    /// The macro body `body` with each parameter replaced by its argument.
    fn instantiate(&mut self, body: Id, args: &[Id]) -> Result<Id, Refusal> {
        let mut done: HashMap<Id, Id> = HashMap::new();
        let mut stack = vec![(body, false)];
        while let Some((id, ready)) = stack.pop() {
            if done.contains_key(&id) {
                continue;
            }
            match self.arena.node(id).clone() {
                Node::Param(i, _) => {
                    done.insert(id, args[i as usize]);
                }
                Node::App(head, children) => {
                    if ready {
                        let mapped = children.iter().map(|c| done[c]).collect();
                        let sort = self.arena.sort(id).clone();
                        let new = self.lift(head, mapped, sort)?;
                        done.insert(id, new);
                    } else {
                        stack.push((id, true));
                        for c in children {
                            if !done.contains_key(&c) {
                                stack.push((c, false));
                            }
                        }
                    }
                }
                _ => {
                    done.insert(id, id);
                }
            }
        }
        Ok(done[&body])
    }
}

/// An SMT-LIB decimal as an exact rational.
pub(super) fn decimal(text: &str) -> Option<Rational> {
    let (whole, fraction) = text.split_once('.')?;
    let digits = format!("{whole}{fraction}");
    let numerator: rug::Integer = digits.parse().ok()?;
    let denominator = rug::Integer::from(rug::Integer::u_pow_u(
        10,
        u32::try_from(fraction.len()).ok()?,
    ));
    Some(Rational::from((numerator, denominator)))
}
