use std::collections::HashSet;

use rug::Integer;
use std::rc::Rc;

use super::super::term::{Head, ReadCache, Signature};
use super::{Arena, Candidate, CheckControl, Id, Node, SExpr, Script, Sort};

mod circuit;
mod expansion;

pub(super) use circuit::Circuit;
pub(in crate::script_route) use expansion::literal_false_root;

pub(super) struct FrozenLive {
    levels: Vec<Vec<SExpr>>,
    original: Script,
    initial: Candidate,
    real: bool,
}

struct DerivedBinding {
    candidate: Script,
    words: HashSet<Id>,
}

pub(super) struct PendingComposite {
    live: FrozenLive,
    binding: DerivedBinding,
}

pub(super) struct AcceptedComposite {
    pending: PendingComposite,
    replay: Script,
    level: crate::certify::UnsatEvidenceLevel,
}

pub(super) struct AcceptedFalse {
    levels: Vec<Vec<SExpr>>,
    original: Script,
    terminal: super::super::refine::NativeRefutation,
}

impl FrozenLive {
    pub(super) fn capture(
        levels: &[Vec<SExpr>],
        original: &Script,
        real: bool,
        initial: &Candidate,
    ) -> Self {
        Self {
            levels: levels.to_vec(),
            original: original.clone(),
            initial: initial.clone(),
            real,
        }
    }

    pub(super) fn derive(self, control: &CheckControl) -> Result<PendingComposite, String> {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if self.levels.is_empty() {
            return Err("missing live scope".into());
        }
        let original = ReadCache::mixed(self.real).read(&self.levels)?;
        if !same_script(&original, &self.original) {
            return Err("live commands do not bind the original graph".into());
        }
        let words = Derivation::new(
            &original,
            &self.initial,
            self.real,
            source_names(&self.levels),
            control,
        )
        .check()?;
        control.poll().map_err(|e| format!("{e:?}"))?;
        let binding = DerivedBinding {
            candidate: self.initial.script.clone(),
            words,
        };
        Ok(PendingComposite {
            live: self,
            binding,
        })
    }
}

impl PendingComposite {
    pub(super) fn replay(
        self,
        levels: &[Vec<SExpr>],
        original: &Script,
        control: &Rc<CheckControl>,
    ) -> Result<AcceptedComposite, String> {
        use crate::certify::UnsatEvidenceLevel;
        if !self.live.real
            || !self.live.initial.boolean_words
            || !self.word_nodes_absent(control)?
        {
            return Err("mixed refutation outside the admitted word fragment".into());
        }
        let mut replay = self.live.initial.script.clone();
        match super::super::refine::solve(
            &mut replay,
            true,
            false,
            UnsatEvidenceLevel::Lemma,
            control,
        ) {
            super::super::refine::Outcome::Unsat(level)
                if level.satisfies(UnsatEvidenceLevel::Lemma)
                    && self.current(levels, original, control) =>
            {
                Ok(AcceptedComposite {
                    pending: self,
                    replay,
                    level,
                })
            }
            _ => Err("mixed refutation lacks a current Lemma replay".into()),
        }
    }

    fn word_nodes_absent(&self, control: &CheckControl) -> Result<bool, String> {
        let words = &self.binding.words;
        let arena = &self.live.initial.script.arena;
        let mut seen = HashSet::new();
        let mut pending = self.live.initial.script.roots.clone();
        while let Some(id) = pending.pop() {
            control.poll().map_err(|e| format!("{e:?}"))?;
            if !seen.insert(id) {
                continue;
            }
            if words.contains(&id) {
                return Ok(false);
            }
            if let Node::App(_, args) = arena.node(id) {
                pending.extend(args);
            }
        }
        Ok(true)
    }

    pub(super) fn current(
        &self,
        levels: &[Vec<SExpr>],
        original: &Script,
        control: &CheckControl,
    ) -> bool {
        control.poll().is_ok()
            && self.live.levels == levels
            && same_script(&self.live.original, original)
            && same_script(&self.live.initial.script, &self.binding.candidate)
    }
}

impl AcceptedComposite {
    pub(super) fn bound_level(
        &self,
        levels: &[Vec<SExpr>],
        control: &CheckControl,
    ) -> Option<crate::certify::UnsatEvidenceLevel> {
        self.level(levels, &self.pending.live.original, control)
    }

    pub(super) fn level(
        &self,
        levels: &[Vec<SExpr>],
        original: &Script,
        control: &CheckControl,
    ) -> Option<crate::certify::UnsatEvidenceLevel> {
        (self.pending.current(levels, original, control)
            && self.replay.roots == self.pending.binding.candidate.roots
            && self
                .level
                .satisfies(crate::certify::UnsatEvidenceLevel::Lemma))
        .then_some(self.level)
    }
}

pub(super) fn false_refutation(
    levels: &[Vec<SExpr>],
    original: &Script,
    real: bool,
    control: &Rc<CheckControl>,
) -> Result<Option<AcceptedFalse>, String> {
    if levels.is_empty() {
        return Err("missing live scope".into());
    }
    let frozen = levels.to_vec();
    let read = ReadCache::mixed(real).read(&frozen)?;
    if !same_script(original, &read) {
        return Err("false root original binding".into());
    }
    refuse_parameters(original, control)?;
    if !original
        .roots
        .iter()
        .any(|&id| original.arena.node(id) == &Node::Bool(false))
    {
        return Ok(None);
    }
    let Some(position) = expansion::false_root(&frozen, control)? else {
        return Ok(None);
    };
    let root = *original
        .roots
        .get(position)
        .ok_or("false occurrence outside originals")?;
    if original.arena.node(root) != &Node::Bool(false) {
        return Ok(None);
    }
    let mut selected = original.clone();
    selected.roots = vec![root];
    let terminal = super::super::refine::NativeRefutation::check_abstraction(
        &selected,
        "(assert false)",
        control,
    )?
    .ok_or("false root has no checked terminal")?;
    let accepted = AcceptedFalse {
        levels: frozen,
        original: original.clone(),
        terminal,
    };
    if !accepted.current(levels, original, control) {
        return Err("stale false root receipt".into());
    }
    Ok(Some(accepted))
}

impl AcceptedFalse {
    pub(super) fn bound_level(
        &self,
        levels: &[Vec<SExpr>],
        control: &CheckControl,
    ) -> Option<crate::certify::UnsatEvidenceLevel> {
        self.current(levels, &self.original, control)
            .then_some(crate::certify::UnsatEvidenceLevel::Full)
    }

    pub(super) fn current(
        &self,
        levels: &[Vec<SExpr>],
        original: &Script,
        control: &CheckControl,
    ) -> bool {
        self.levels == levels
            && same_script(&self.original, original)
            && self.terminal.current(control)
    }
}

fn refuse_parameters(original: &Script, control: &CheckControl) -> Result<(), String> {
    let mut pending = original.roots.clone();
    let mut seen = HashSet::new();
    while let Some(id) = pending.pop() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        if !seen.insert(id) {
            continue;
        }
        match original.arena.node(id) {
            Node::Param(..) => return Err("live definition parameter".into()),
            Node::App(_, args) => pending.extend(args),
            _ => {}
        }
    }
    Ok(())
}

fn same_signature(a: &Signature, b: &Signature) -> bool {
    a.arguments == b.arguments && a.result == b.result
}

fn same_script(a: &Script, b: &Script) -> bool {
    a.roots == b.roots
        && a.constants == b.constants
        && a.function_order == b.function_order
        && a.functions.len() == b.functions.len()
        && a.functions.iter().all(|(name, signature)| {
            b.functions
                .get(name.as_str())
                .is_some_and(|s| same_signature(signature, s))
        })
        && a.arena.len() == b.arena.len()
        && (0..a.arena.len()).all(|i| {
            a.arena.node(i as Id) == b.arena.node(i as Id)
                && a.arena.sort(i as Id) == b.arena.sort(i as Id)
        })
}

pub(super) fn source_names(levels: &[Vec<SExpr>]) -> HashSet<String> {
    let mut names = HashSet::new();
    let mut pending: Vec<_> = levels.iter().flatten().collect();
    while let Some(form) = pending.pop() {
        match &form.kind {
            crate::reader::SExprKind::Atom(token) => {
                names.insert(token.text.clone());
            }
            crate::reader::SExprKind::List(items) => pending.extend(items),
        }
    }
    names
}

struct Derivation<'a> {
    original: &'a Script,
    initial: &'a Candidate,
    arena: Arena,
    real: bool,
    control: &'a CheckControl,
    live: Vec<bool>,
    words_only: bool,
    roots: Vec<Id>,
    fresh: Vec<(String, Sort)>,
    names: HashSet<String>,
    bits: HashSet<(Id, u32)>,
    circuits: HashSet<Id>,
    typed: bool,
}

impl<'a> Derivation<'a> {
    fn new(
        original: &'a Script,
        initial: &'a Candidate,
        real: bool,
        source_names: HashSet<String>,
        control: &'a CheckControl,
    ) -> Self {
        Self {
            original,
            initial,
            arena: initial.script.arena.clone(),
            real,
            control,
            live: vec![false; original.arena.len()],
            words_only: false,
            roots: Vec::new(),
            fresh: Vec::new(),
            names: original
                .constants
                .iter()
                .map(|(name, _)| name.clone())
                .chain(original.functions.keys().cloned())
                .chain(source_names)
                .collect(),
            bits: HashSet::new(),
            circuits: HashSet::new(),
            typed: true,
        }
    }

    fn poll(&self) -> Result<(), String> {
        self.control.poll().map_err(|e| format!("{e:?}"))
    }

    fn sort(&self, sort: &Sort) -> Sort {
        match sort {
            Sort::BitVec(_) => self.number_sort(),
            Sort::Array(index, element) => {
                Sort::Array(Box::new(self.sort(index)), Box::new(self.sort(element)))
            }
            sort => sort.clone(),
        }
    }

    fn number_sort(&self) -> Sort {
        if self.real {
            Sort::Real
        } else {
            Sort::Int
        }
    }

    fn intern(&mut self, node: Node, sort: Sort) -> Id {
        let id = self.arena.intern(node, sort.clone());
        self.typed &= self.arena.sort(id) == &sort;
        id
    }

    fn typed_app(&mut self, head: &str, args: Vec<Id>, sort: Sort) -> Id {
        self.intern(Node::App(head.into(), args), sort)
    }

    fn bool_app(&mut self, head: &str, args: Vec<Id>) -> Id {
        self.typed_app(head, args, Sort::Bool)
    }

    fn equal(&mut self, a: Id, b: Id) -> Id {
        self.bool_app("=", if a <= b { vec![a, b] } else { vec![b, a] })
    }

    fn number(&mut self, value: Integer) -> Id {
        self.intern(Node::Number(value.into()), self.number_sort())
    }

    fn app(&mut self, head: &str, args: Vec<Id>) -> Id {
        self.typed_app(head, args, self.number_sort())
    }

    fn mapped(&self, id: Id) -> Id {
        self.initial.mapped[id as usize]
    }

    fn word_bits(&self, id: Id, width: u32) -> Result<Vec<Id>, String> {
        let bits = self
            .initial
            .bits
            .get(&(id, width))
            .ok_or("missing word bits")?;
        if bits.len() != width as usize
            || bits.iter().any(|&bit| {
                bit as usize >= self.initial.script.arena.len()
                    || self.initial.script.arena.sort(bit) != &Sort::Bool
            })
        {
            return Err("word bit width or sort".into());
        }
        Ok(bits.clone())
    }

    fn reachable(&mut self) -> Result<(), String> {
        let mut pending = self.original.roots.clone();
        for (name, _) in &self.original.constants {
            pending.push(
                self.original
                    .arena
                    .lookup(&Node::Var(name.clone()))
                    .ok_or("missing declaration node")?,
            );
        }
        while let Some(id) = pending.pop() {
            self.poll()?;
            let live = self
                .live
                .get_mut(id as usize)
                .ok_or("original root outside graph")?;
            if std::mem::replace(live, true) {
                continue;
            }
            if let Node::App(_, args) = self.original.arena.node(id) {
                if args.iter().any(|&child| child >= id) {
                    return Err("original graph is not ordered".into());
                }
                pending.extend(args);
            }
        }
        Ok(())
    }

    fn eligible(&self) -> bool {
        if !self.real || !self.original.functions.is_empty() {
            return false;
        }
        if self
            .original
            .constants
            .iter()
            .any(|(_, sort)| matches!(sort, Sort::Array(..)))
        {
            return false;
        }
        self.live.iter().enumerate().all(|(index, &live)| {
            if !live {
                return true;
            }
            let id = index as Id;
            match self.original.arena.node(id) {
                Node::App(head, args) => {
                    let word = matches!(self.original.arena.sort(id), Sort::BitVec(_));
                    let consumes_word = args
                        .iter()
                        .any(|&arg| matches!(self.original.arena.sort(arg), Sort::BitVec(_)));
                    (!word || head == "ite" || decimal_word(head).is_some())
                        && (!consumes_word || matches!(head.as_str(), "=" | "distinct" | "ite"))
                }
                Node::Number(_) | Node::Bool(_) | Node::Var(_) => true,
                Node::Param(..) | Node::Fresh(_) => false,
            }
        })
    }

    fn check(mut self) -> Result<HashSet<Id>, String> {
        if self.initial.mapped.len() != self.original.arena.len() {
            return Err("incomplete original mapping".into());
        }
        self.reachable()?;
        self.words_only = self.eligible();
        if self.initial.boolean_words != self.words_only {
            return Err("word specialization eligibility".into());
        }
        for index in 0..self.original.arena.len() {
            self.poll()?;
            let source = index as Id;
            let mapped = self.mapped(source);
            if mapped as usize >= self.initial.script.arena.len() {
                return Err("mapped term outside candidate".into());
            }
            if !self.live[index] {
                if mapped != self.number(Integer::new()) {
                    return Err("dead term mapping".into());
                }
                continue;
            }
            let sort = self.original.arena.sort(source).clone();
            if self.initial.script.arena.sort(mapped) != &self.sort(&sort) {
                return Err("mapped sort".into());
            }
            let expected = self.term(source)?;
            if expected != mapped {
                return Err(format!(
                    "original term {source} has another candidate meaning"
                ));
            }
            if let Sort::BitVec(width) = sort {
                if self.real {
                    self.derive_bits(source, mapped, width)?;
                }
                if !self.words_only {
                    let zero = self.number(Integer::new());
                    let bound = self.number(Integer::from(1) << width);
                    let nonnegative = self.bool_app("<=", vec![zero, mapped]);
                    let below = self.bool_app("<", vec![mapped, bound]);
                    self.roots.extend([nonnegative, below]);
                }
            }
        }
        self.roots.extend(
            self.original
                .roots
                .iter()
                .map(|&id| self.initial.mapped[id as usize]),
        );
        if self.roots != self.initial.script.roots
            || self.bits.len() != self.initial.bits.len()
            || self.circuits.len() != self.initial.circuits.len()
        {
            return Err("candidate crossing fact coverage".into());
        }
        if !self.typed {
            return Err("candidate auxiliary sort".into());
        }
        self.declarations()?;
        self.poll()?;
        Ok(self
            .live
            .iter()
            .enumerate()
            .filter_map(|(index, &live)| {
                (live && matches!(self.original.arena.sort(index as Id), Sort::BitVec(_)))
                    .then_some(self.initial.mapped[index])
            })
            .collect())
    }

    fn declarations(&self) -> Result<(), String> {
        let constants: Vec<_> = self
            .original
            .constants
            .iter()
            .filter(|(_, sort)| !self.words_only || !matches!(sort, Sort::BitVec(_)))
            .map(|(name, sort)| (name.clone(), self.sort(sort)))
            .chain(self.fresh.iter().cloned())
            .collect();
        let candidate = &self.initial.script;
        if candidate.constants != constants
            || candidate.function_order != self.original.function_order
            || candidate.functions.len() != self.original.functions.len()
            || self.original.functions.iter().any(|(name, source)| {
                let expected = Signature {
                    arguments: source
                        .arguments
                        .iter()
                        .map(|sort| self.sort(sort))
                        .collect(),
                    result: self.sort(&source.result),
                };
                !candidate
                    .functions
                    .get(name.as_str())
                    .is_some_and(|actual| same_signature(&expected, actual))
            })
        {
            return Err("candidate declarations".into());
        }
        let mut words = Vec::new();
        if self.words_only {
            for (name, sort) in &self.original.constants {
                if let Sort::BitVec(width) = sort {
                    let id = self
                        .original
                        .arena
                        .lookup(&Node::Var(name.clone()))
                        .ok_or("missing declaration")?;
                    let names = self
                        .word_bits(self.mapped(id), *width)?
                        .iter()
                        .map(|&id| match self.arena.node(id) {
                            Node::Var(name) => Ok(name.clone()),
                            _ => Err("constant word has a non-variable bit"),
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    words.push((name.clone(), *width, names));
                }
            }
        }
        if words != self.initial.word_constants {
            return Err("word model reconstruction".into());
        }
        Ok(())
    }

    fn term(&mut self, source: Id) -> Result<Id, String> {
        let sort = self.original.arena.sort(source);
        if self.words_only && matches!(sort, Sort::BitVec(_)) {
            return Ok(self.intern(Node::Fresh(source), Sort::Real));
        }
        Ok(match self.original.arena.node(source) {
            Node::Number(value) => self.intern(Node::Number(value.clone()), self.sort(sort)),
            Node::Bool(value) => self.intern(Node::Bool(*value), Sort::Bool),
            Node::Var(name) => self.intern(Node::Var(name.clone()), self.sort(sort)),
            Node::Fresh(_) | Node::Param(..) => return Err("non-original live leaf".into()),
            Node::App(head, args) => {
                let mapped: Vec<_> = args.iter().map(|&id| self.mapped(id)).collect();
                if let Some((value, width)) = decimal_word(head) {
                    if sort != &Sort::BitVec(width) || !args.is_empty() {
                        return Err("word numeral binding".into());
                    }
                    self.number(value)
                } else if matches!(head.as_str(), "bv2nat" | "ubv_to_int") {
                    let [arg] = args.as_slice() else {
                        return Err("conversion arity".into());
                    };
                    if !matches!(self.original.arena.sort(*arg), Sort::BitVec(_))
                        || sort != &Sort::Int
                    {
                        return Err("conversion binding".into());
                    }
                    mapped[0]
                } else if let Some(width) = integer_word(head) {
                    if args.len() != 1
                        || self.original.arena.sort(args[0]) != &Sort::Int
                        || sort != &Sort::BitVec(width)
                    {
                        return Err("integer word conversion binding".into());
                    }
                    let bound = self.number(Integer::from(1) << width);
                    self.typed_app("mod", vec![mapped[0], bound], Sort::Int)
                } else if self.words_only
                    && matches!(head.as_str(), "=" | "distinct")
                    && args
                        .first()
                        .is_some_and(|&id| matches!(self.original.arena.sort(id), Sort::BitVec(_)))
                {
                    self.word_comparison(head, args)?
                } else if args
                    .iter()
                    .any(|&id| matches!(self.original.arena.sort(id), Sort::BitVec(_)))
                    && !matches!(head.as_str(), "=" | "distinct" | "ite" | "select" | "store")
                    && !self.original.functions.contains_key(head.as_str())
                {
                    self.operation(source, head, args)?
                } else {
                    self.typed_app(head, mapped, self.sort(sort))
                }
            }
        })
    }

    fn derive_bits(&mut self, source: Id, value: Id, width: u32) -> Result<(), String> {
        let bits = self.word_bits(value, width)?;
        if !self.bits.insert((value, width)) {
            return Ok(());
        }
        if self.words_only {
            if let Node::App(head, args) = self.original.arena.node(source) {
                if head == "ite" {
                    let [condition, yes, no] = args.as_slice() else {
                        return Err("word ite arity".into());
                    };
                    if self.original.arena.sort(*condition) != &Sort::Bool
                        || self.original.arena.sort(*yes) != &Sort::BitVec(width)
                        || self.original.arena.sort(*no) != &Sort::BitVec(width)
                    {
                        return Err("word ite sorts".into());
                    }
                    let yes = self.word_bits(self.mapped(*yes), width)?;
                    let no = self.word_bits(self.mapped(*no), width)?;
                    for (index, &bit) in bits.iter().enumerate() {
                        self.poll()?;
                        let expected = self
                            .bool_app("ite", vec![self.mapped(*condition), yes[index], no[index]]);
                        if bit != expected {
                            return Err("word ite bit binding".into());
                        }
                    }
                    return Ok(());
                }
            }
        }
        for (index, &bit) in bits.iter().enumerate() {
            self.poll()?;
            let literal = match self.original.arena.node(source) {
                Node::App(head, _) => match decimal_word(head) {
                    Some((_, literal_width)) if literal_width != width => {
                        return Err("original literal width".into())
                    }
                    Some((value, _)) => Some(value),
                    None => None,
                },
                _ => None,
            };
            match literal {
                Some(number) => {
                    if number < 0 || number >= (Integer::from(1) << width) {
                        return Err("word literal range".into());
                    }
                    let expected =
                        self.intern(Node::Bool(number.get_bit(index as u32)), Sort::Bool);
                    if bit != expected {
                        return Err("word literal bit binding".into());
                    }
                }
                _ => {
                    let Node::Var(name) = self.arena.node(bit) else {
                        return Err("word bit is not fresh".into());
                    };
                    if !self.names.insert(name.clone()) {
                        return Err("word bit name collision".into());
                    }
                    self.fresh.push((name.clone(), Sort::Bool));
                }
            }
        }
        if !self.words_only {
            let sum = self.weighted(&bits);
            let same = self.equal(value, sum);
            self.roots.push(same);
        }
        Ok(())
    }

    fn weighted(&mut self, bits: &[Id]) -> Id {
        let zero = self.number(Integer::new());
        let mut terms = Vec::with_capacity(bits.len());
        for (index, &bit) in bits.iter().enumerate() {
            let weight = self.number(Integer::from(1) << index);
            terms.push(self.app("ite", vec![bit, weight, zero]));
        }
        if terms.len() == 1 {
            terms[0]
        } else {
            self.app("+", terms)
        }
    }

    fn word_comparison(&mut self, head: &str, args: &[Id]) -> Result<Id, String> {
        let Some(&first) = args.first() else {
            return Err("empty word comparison".into());
        };
        let Sort::BitVec(width) = self.original.arena.sort(first) else {
            return Err("word comparison sort".into());
        };
        let mut pairs = Vec::new();
        for left in 0..args.len() {
            for right in left + 1..args.len() {
                if head == "=" && right != left + 1 {
                    continue;
                }
                self.poll()?;
                if self.original.arena.sort(args[right]) != &Sort::BitVec(*width) {
                    return Err("word comparison widths".into());
                }
                let left = self.word_bits(self.mapped(args[left]), *width)?;
                let right = self.word_bits(self.mapped(args[right]), *width)?;
                let terms: Vec<_> = left
                    .iter()
                    .zip(right)
                    .map(|(&a, b)| self.equal(a, b))
                    .collect();
                let equal = if terms.len() == 1 {
                    terms[0]
                } else {
                    self.bool_app("and", terms)
                };
                pairs.push(if head == "distinct" {
                    self.bool_app("not", vec![equal])
                } else {
                    equal
                });
            }
        }
        Ok(if pairs.len() == 1 {
            pairs[0]
        } else {
            self.bool_app("and", pairs)
        })
    }
}

fn decimal_word(head: &Head) -> Option<(Integer, u32)> {
    let fields: Vec<_> = head
        .indexed_text()?
        .strip_prefix("(_ bv")?
        .strip_suffix(')')?
        .split_whitespace()
        .collect();
    let [digits, width] = fields.as_slice() else {
        return None;
    };
    let width: u32 = width.parse().ok()?;
    if width == 0
        || width > crate::engine::bv_query::MAX_BV_WIDTH
        || !digits.bytes().all(|b| b.is_ascii_digit())
    {
        return None;
    }
    let value = digits.parse::<Integer>().ok()?;
    Some((value % (Integer::from(1) << width), width))
}

fn integer_word(head: &Head) -> Option<u32> {
    let fields: Vec<_> = head
        .indexed_text()?
        .strip_prefix("(_ ")?
        .strip_suffix(')')?
        .split_whitespace()
        .collect();
    let ["int2bv" | "nat2bv", width] = fields.as_slice() else {
        return None;
    };
    width
        .parse()
        .ok()
        .filter(|&width| width > 0 && width <= crate::engine::bv_query::MAX_BV_WIDTH)
}

#[cfg(test)]
mod tests;
