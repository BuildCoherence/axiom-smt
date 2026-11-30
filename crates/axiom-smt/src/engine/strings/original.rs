//! Concrete evaluation of unexpanded parsed assertions, with lexical environments
//! separate from the search expansion. Internal kernel checks use their own forms.

use crate::certify::string_eval::{
    evaluate, StrEvalResult, StrKind, StrNode, StrPayload, StrSort, StrValue, WorkBudget,
};
use crate::certify::strings::Word;
use crate::check_control::{CheckControl, StopReason};
use crate::exact::ExactInteger;
use crate::regular_language::CodePoint;

use super::form::Form;
use super::script::{Declined, Lowered, MAX_EXPANDED_NODES, MAX_NESTING};
use super::source::{Definition, Originals};
use crate::engine::hash::FxHashMap;

/// The evaluator's work bound for one check.
pub(crate) const ORIGINAL_WORK: WorkBudget = WorkBudget::new(1 << 40);

/// The verdict on a model.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum OriginalVerdict {
    /// Every original assertion evaluates true.
    True,
    /// The model does not stand; the reason names why.
    Vetoed(String),
    /// The caller's control stopped the check.
    Stopped(StopReason),
}

/// The value a model gives one declared constant.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ConstantValue {
    Word(Vec<CodePoint>),
    Bool(bool),
    Int(ExactInteger),
    RegLan(Form),
}

pub(super) fn ground_truth(form: &Form, control: &CheckControl) -> Option<bool> {
    let mut table = Table::new(&[], control);
    let root = table.term(form, &FxHashMap::default()).ok()?;
    match evaluate(
        &table.nodes,
        &table.model,
        &[root],
        &[],
        control,
        ORIGINAL_WORK,
    ) {
        StrEvalResult::Valid => Some(true),
        StrEvalResult::FalseAssertion { position: 0 } => Some(false),
        _ => None,
    }
}

pub(super) struct CandidateJudge {
    nodes: Vec<StrNode>,
    model: Vec<Option<StrValue>>,
    constants: Vec<u32>,
    roots: Vec<u32>,
}

impl CandidateJudge {
    pub(super) fn new(lowered: &Lowered, control: &CheckControl) -> Option<Self> {
        let mut table = Table::new(&[], control);
        let mut constants = Vec::new();
        let mut names = FxHashMap::default();
        for declaration in &lowered.declarations {
            let node = table.dummy(parsed_sort(&declaration.sort).ok()?).ok()?;
            constants.push(node);
            names.insert(declaration.name.as_str(), node);
        }
        let roots = lowered
            .assertions
            .iter()
            .map(|form| table.term(form, &names))
            .collect::<Result<Vec<_>, _>>()
            .ok()?;
        Some(Self {
            nodes: table.nodes,
            model: table.model,
            constants,
            roots,
        })
    }

    pub(super) fn accepts(&mut self, values: &[ConstantValue], control: &CheckControl) -> bool {
        if values.len() != self.constants.len() {
            return false;
        }
        for (&node, value) in self.constants.iter().zip(values) {
            self.model[node as usize] = Some(match value {
                ConstantValue::Word(word) => StrValue::Word(word_of(word)),
                ConstantValue::Bool(value) => StrValue::Bool(*value),
                ConstantValue::Int(value) => StrValue::Int(value.clone()),
                ConstantValue::RegLan(_) => return false,
            });
        }
        evaluate(
            &self.nodes,
            &self.model,
            &self.roots,
            &[],
            control,
            ORIGINAL_WORK,
        ) == StrEvalResult::Valid
    }
}

/// Evaluates every assertion of `lowered` under `words`, one word per
/// declaration in declaration order.
pub(crate) fn check_originals(
    lowered: &Lowered,
    words: &[Vec<CodePoint>],
    control: &CheckControl,
    budget: WorkBudget,
) -> OriginalVerdict {
    let values: Vec<ConstantValue> = words.iter().cloned().map(ConstantValue::Word).collect();
    check_values(lowered, &values, control, budget)
}

/// Evaluates every assertion of `lowered` under `values`, one per
/// declaration in declaration order: a word for a String constant, a truth
/// value for a Bool constant, an integer for an Int constant.
pub(crate) fn check_values(
    lowered: &Lowered,
    values: &[ConstantValue],
    control: &CheckControl,
    budget: WorkBudget,
) -> OriginalVerdict {
    if let Some(context) = &lowered.reglan {
        if let Err(reason) = super::reglan::verify(lowered, control) {
            return match reason {
                super::script::Declined::Stopped(reason) => OriginalVerdict::Stopped(reason),
                super::script::Declined::Outside(reason) => OriginalVerdict::Vetoed(reason),
            };
        }
        if values.len() != lowered.declarations.len() {
            return OriginalVerdict::Vetoed("regular-language model declaration count".into());
        }
        let named: FxHashMap<_, _> = lowered
            .declarations
            .iter()
            .zip(values)
            .map(|(d, v)| (d.name.as_str(), v))
            .collect();
        let mut full = Vec::new();
        for d in &context.originals.declarations {
            if d.sort.sym_text() == Some("RegLan") {
                let Some(value) = context.values.get(&d.name) else {
                    return OriginalVerdict::Vetoed("missing regular-language model value".into());
                };
                full.push(ConstantValue::RegLan(value.clone()));
            } else {
                if let (Some("String"), Some(Form::Str(word))) =
                    (d.sort.sym_text(), context.values.get(&d.name))
                {
                    full.push(ConstantValue::Word(word.clone()));
                    continue;
                }
                let Some(value) = named.get(d.name.as_str()) else {
                    return OriginalVerdict::Vetoed("missing original model value".into());
                };
                full.push((*value).clone());
            }
        }
        let original = Lowered {
            declarations: context.originals.declarations.clone(),
            assertions: context.originals.assertions.clone(),
            originals: Some(context.originals.clone()),
            reglan: None,
        };
        return check_values(&original, &full, control, budget);
    }
    let (declarations, assertions, definitions, visibility) = match &lowered.originals {
        Some(originals) => {
            if originals.declarations != lowered.declarations {
                return OriginalVerdict::Vetoed(
                    "the parsed declarations do not match the model".into(),
                );
            }
            (
                &originals.declarations,
                &originals.assertions,
                originals.definitions.as_slice(),
                originals.assertion_definitions.as_slice(),
            )
        }
        None => (&lowered.declarations, &lowered.assertions, &[][..], &[][..]),
    };
    let mut table = Table::new(definitions, control);
    let mut constants = FxHashMap::default();
    if values.len() != declarations.len() {
        return OriginalVerdict::Vetoed("a model without a word for every constant".into());
    }
    for (declaration, value) in declarations.iter().zip(values) {
        let node = if let (Some("RegLan"), ConstantValue::RegLan(language)) =
            (declaration.sort.sym_text(), value)
        {
            match table.term(language, &FxHashMap::default()) {
                Ok(node) if table.sort_of(node) == Some(StrSort::RegLan) => node,
                _ => return OriginalVerdict::Vetoed("invalid regular-language model".into()),
            }
        } else {
            let (sort, value) = match (declaration.sort.sym_text(), value) {
                (Some("String"), ConstantValue::Word(word)) => {
                    (StrSort::String, StrValue::Word(word_of(word)))
                }
                (Some("Bool"), &ConstantValue::Bool(truth)) => {
                    (StrSort::Bool, StrValue::Bool(truth))
                }
                (Some("Int"), ConstantValue::Int(value)) => {
                    (StrSort::Int, StrValue::Int(value.clone()))
                }
                (_, ConstantValue::Word(_)) => {
                    return OriginalVerdict::Vetoed(format!(
                        "the constant {} is not a String",
                        declaration.name
                    ))
                }
                _ => {
                    return OriginalVerdict::Vetoed(format!(
                        "the constant {} has no value of its sort",
                        declaration.name
                    ))
                }
            };
            let node = table.push(StrNode::constant(sort));
            table.model_at(node, value);
            node
        };
        table.globals.push((declaration.name.clone(), node));
        constants.insert(declaration.name.as_str(), node);
    }
    let mut roots = Vec::with_capacity(assertions.len());
    for (position, assertion) in assertions.iter().enumerate() {
        table.available = visibility
            .get(position)
            .copied()
            .unwrap_or(definitions.len());
        match table.term(assertion, &constants) {
            Ok(root) => roots.push(root),
            Err(reason) => {
                return match control.poll() {
                    Err(stopped) => OriginalVerdict::Stopped(stopped),
                    Ok(()) => OriginalVerdict::Vetoed(reason),
                }
            }
        }
    }
    match evaluate(&table.nodes, &table.model, &roots, &[], control, budget) {
        StrEvalResult::Valid => OriginalVerdict::True,
        StrEvalResult::Stopped(reason) => OriginalVerdict::Stopped(reason),
        StrEvalResult::FalseAssertion { position } => {
            OriginalVerdict::Vetoed(format!("the original assertion {position} is false"))
        }
        other => OriginalVerdict::Vetoed(format!("the evaluator gave {other:?}")),
    }
}

pub(super) fn check_definitions(
    originals: &Originals,
    control: &CheckControl,
) -> Result<(), Declined> {
    let result = (|| -> Result<(), String> {
        let mut table = Table::new(&originals.definitions, control);
        let mut globals = FxHashMap::default();
        for declaration in &originals.declarations {
            let node = table.dummy(parsed_sort(&declaration.sort)?)?;
            table.globals.push((declaration.name.clone(), node));
            globals.insert(declaration.name.as_str(), node);
        }
        for (index, definition) in originals.definitions.iter().enumerate() {
            table.available = index;
            let visible = table
                .globals
                .get(..definition.globals)
                .ok_or("a definition has unavailable globals")?
                .to_vec();
            let mut local: FxHashMap<_, _> = visible
                .iter()
                .map(|(name, node)| (name.as_str(), *node))
                .collect();
            for parameter in &definition.parameters {
                let node = table.dummy(parsed_sort(&parameter.sort)?)?;
                local.insert(parameter.name.as_str(), node);
            }
            let node = table.term(&definition.body, &local)?;
            if table.sort_of(node) != Some(parsed_sort(&definition.sort)?) {
                return Err("a definition body has the wrong result sort".into());
            }
        }
        for (position, assertion) in originals.assertions.iter().enumerate() {
            table.available = *originals
                .assertion_definitions
                .get(position)
                .ok_or("a parsed assertion has no definition scope")?;
            let node = table.term(assertion, &globals)?;
            if table.sort_of(node) != Some(StrSort::Bool) {
                return Err("a parsed assertion is not Boolean".into());
            }
        }
        match evaluate(&table.nodes, &table.model, &[], &[], control, ORIGINAL_WORK) {
            StrEvalResult::Refused { reason, .. } => {
                Err(format!("an ill-typed definition: {reason:?}"))
            }
            StrEvalResult::Stopped(_) => Err("the definition check stopped".into()),
            _ => Ok(()),
        }
    })();
    result.map_err(|reason| match control.poll() {
        Err(stopped) => Declined::Stopped(stopped),
        Ok(()) => Declined::Outside(reason),
    })
}

fn parsed_sort(sort: &Form) -> Result<StrSort, String> {
    match sort.sym_text() {
        Some("Bool") => Ok(StrSort::Bool),
        Some("Int") => Ok(StrSort::Int),
        Some("String") => Ok(StrSort::String),
        Some("RegLan") => Ok(StrSort::RegLan),
        _ => Err("an unsupported definition sort".into()),
    }
}

fn word_of(word: &[CodePoint]) -> Word {
    let points: Vec<u32> = word.iter().map(|c| c.as_u32()).collect();
    Word::from(&points[..])
}

struct Table<'a> {
    nodes: Vec<StrNode>,
    model: Vec<Option<StrValue>>,
    globals: Vec<(String, u32)>,
    definitions: &'a [Definition],
    available: usize,
    control: &'a CheckControl,
    fuel: usize,
    depth: usize,
}

impl<'a> Table<'a> {
    fn new(definitions: &'a [Definition], control: &'a CheckControl) -> Self {
        Self {
            nodes: Vec::new(),
            model: Vec::new(),
            globals: Vec::new(),
            definitions,
            available: definitions.len(),
            control,
            fuel: MAX_EXPANDED_NODES,
            depth: 0,
        }
    }

    fn dummy(&mut self, sort: StrSort) -> Result<u32, String> {
        self.control
            .poll()
            .map_err(|_| "the definition check stopped")?;
        let value = match sort {
            StrSort::Bool => StrValue::Bool(false),
            StrSort::Int => StrValue::Int(ExactInteger::from(0)),
            StrSort::String => StrValue::Word(Word::from(&[][..])),
            StrSort::RegLan => {
                return Ok(self.push(StrNode::op(StrKind::ReNone, sort, Vec::new())))
            }
        };
        let node = self.push(StrNode::constant(sort));
        self.model_at(node, value);
        Ok(node)
    }
    fn push(&mut self, node: StrNode) -> u32 {
        self.nodes.push(node);
        self.model.push(None);
        u32::try_from(self.nodes.len() - 1).unwrap_or(u32::MAX)
    }

    fn model_at(&mut self, node: u32, value: StrValue) {
        if let Some(slot) = usize::try_from(node)
            .ok()
            .and_then(|i| self.model.get_mut(i))
        {
            *slot = Some(value);
        }
    }

    fn sort_of(&self, node: u32) -> Option<StrSort> {
        usize::try_from(node)
            .ok()
            .and_then(|i| self.nodes.get(i))
            .map(StrNode::sort)
    }

    /// The node of one term; the lowering front bounds its nesting.
    fn term(&mut self, form: &Form, constants: &FxHashMap<&str, u32>) -> Result<u32, String> {
        self.control
            .poll()
            .map_err(|_| "the original check stopped")?;
        self.fuel = self
            .fuel
            .checked_sub(1)
            .ok_or("the original check's expansion work bound")?;
        if self.depth > MAX_NESTING {
            return Err("the original check's depth bound".into());
        }
        self.depth += 1;
        let result = self.term_inner(form, constants);
        self.depth -= 1;
        result
    }

    fn term_inner(&mut self, form: &Form, constants: &FxHashMap<&str, u32>) -> Result<u32, String> {
        match form {
            Form::Str(word) => Ok(self.push(StrNode::literal(
                StrKind::WordLit,
                StrSort::String,
                StrPayload::Word(word_of(word)),
            ))),
            Form::Sym(name) => self.symbol(name, constants),
            Form::Num(name) => Ok(self.push(StrNode::literal(
                StrKind::IntLit,
                StrSort::Int,
                StrPayload::Int(numeral_value(name)?),
            ))),
            Form::OtherLiteral(_) | Form::Reserved(_) | Form::Keyword(_) => {
                Err("a non-symbol term".into())
            }
            Form::List(items) => {
                let Some((head, args)) = items.split_first() else {
                    return Err("an empty application".into());
                };
                if head.reserved("let") {
                    let [Form::List(bindings), body] = args else {
                        return Err("a parsed let without bindings and a body".into());
                    };
                    if bindings.is_empty() {
                        return Err("a parsed let without bindings".into());
                    }
                    let mut local = constants.clone();
                    let mut names = crate::engine::hash::FxHashSet::default();
                    for binding in bindings {
                        let Form::List(pair) = binding else {
                            return Err("a parsed let binding that is not a pair".into());
                        };
                        let [Form::Sym(name), value] = &pair[..] else {
                            return Err("a parsed let binding without a name and value".into());
                        };
                        if !names.insert(name) {
                            return Err("a parsed let repeats a name".into());
                        }
                        let node = self.term(value, constants)?;
                        local.insert(name.as_str(), node);
                    }
                    return self.term(body, &local);
                }
                match head {
                    Form::Sym(name) => self.application(name, args, constants),
                    Form::List(indexed) => self.indexed(indexed, args, constants),
                    Form::Str(_) => Err("a string applied as an operator".into()),
                    Form::OtherLiteral(_) | Form::Num(_) | Form::Reserved(_) | Form::Keyword(_) => {
                        Err("a non-symbol applied as an operator".into())
                    }
                }
            }
        }
    }

    fn symbol(&mut self, name: &str, constants: &FxHashMap<&str, u32>) -> Result<u32, String> {
        if let Some(node) = constants.get(name) {
            return Ok(*node);
        }
        if let Some(index) = self.definition(name) {
            return self.apply(index, &[], constants);
        }
        let re = |kind| StrNode::op(kind, StrSort::RegLan, Vec::new());
        Ok(match name {
            "true" | "false" => self.push(StrNode::literal(
                StrKind::BoolLit,
                StrSort::Bool,
                StrPayload::Bool(name == "true"),
            )),
            "re.none" => self.push(re(StrKind::ReNone)),
            "re.all" => self.push(re(StrKind::ReAll)),
            "re.allchar" => self.push(re(StrKind::ReAllChar)),
            other => return Err(format!("the original check does not read {other}")),
        })
    }

    fn application(
        &mut self,
        name: &str,
        args: &[Form],
        constants: &FxHashMap<&str, u32>,
    ) -> Result<u32, String> {
        if let Some(index) = self.definition(name) {
            if constants.contains_key(name) {
                return Err("a local value applied as a definition".into());
            }
            return self.apply(index, args, constants);
        }
        // The regular constructors whose operands are ground words.
        match name {
            "str.to_re" => {
                let [word] = args else {
                    return Err("a str.to_re with the wrong arity".into());
                };
                let node = self.term(word, constants)?;
                let word = self.word(node).ok_or("a str.to_re of a non-literal")?;
                return Ok(self.push(StrNode::op_with_payload(
                    StrKind::ReToRe,
                    StrSort::RegLan,
                    Vec::new(),
                    StrPayload::Word(word_of(&word)),
                )));
            }
            "re.range" => {
                let [lo, hi] = args else {
                    return Err("a re.range with the wrong arity".into());
                };
                let (lo, hi) = (self.term(lo, constants)?, self.term(hi, constants)?);
                let (Some(lo), Some(hi)) = (self.word(lo), self.word(hi)) else {
                    return Err("a re.range of a non-literal".into());
                };
                return Ok(self.push(StrNode::op_with_payload(
                    StrKind::ReRange,
                    StrSort::RegLan,
                    Vec::new(),
                    StrPayload::ReRange(word_of(&lo), word_of(&hi)),
                )));
            }
            _ => {}
        }
        let mut operands = Vec::with_capacity(args.len());
        for arg in args {
            operands.push(self.term(arg, constants)?);
        }
        if let Some(relation) = self.language_relation(name, &operands)? {
            return Ok(relation);
        }
        let (kind, sort) = match name {
            "not" => (StrKind::Not, StrSort::Bool),
            "and" => (StrKind::And, StrSort::Bool),
            "or" => (StrKind::Or, StrSort::Bool),
            "xor" => (StrKind::Xor, StrSort::Bool),
            "=>" => (StrKind::Implies, StrSort::Bool),
            "=" => (StrKind::Equal, StrSort::Bool),
            "distinct" => (StrKind::Distinct, StrSort::Bool),
            "ite" => {
                let sort = operands
                    .get(1)
                    .and_then(|&node| self.sort_of(node))
                    .ok_or("an ite without branches")?;
                (StrKind::Ite, sort)
            }
            "+" => (StrKind::IntAdd, StrSort::Int),
            "-" if operands.len() == 1 => (StrKind::IntNeg, StrSort::Int),
            "-" => (StrKind::IntSub, StrSort::Int),
            "*" => (StrKind::IntMul, StrSort::Int),
            "div" => (StrKind::IntDiv, StrSort::Int),
            "mod" => (StrKind::IntMod, StrSort::Int),
            "<" => (StrKind::IntLt, StrSort::Bool),
            "<=" => (StrKind::IntLe, StrSort::Bool),
            ">" => (StrKind::IntGt, StrSort::Bool),
            ">=" => (StrKind::IntGe, StrSort::Bool),
            "str.++" => (StrKind::StrConcat, StrSort::String),
            "str.len" => (StrKind::StrLen, StrSort::Int),
            "str.at" => (StrKind::StrAt, StrSort::String),
            "str.substr" => (StrKind::StrSubstr, StrSort::String),
            "str.indexof" => (StrKind::StrIndexof, StrSort::Int),
            "str.contains" => (StrKind::StrContains, StrSort::Bool),
            "str.prefixof" => (StrKind::StrPrefixof, StrSort::Bool),
            "str.suffixof" => (StrKind::StrSuffixof, StrSort::Bool),
            "str.<" => (StrKind::StrLt, StrSort::Bool),
            "str.<=" => (StrKind::StrLe, StrSort::Bool),
            "str.replace" => (StrKind::StrReplace, StrSort::String),
            "str.replace_all" => (StrKind::StrReplaceAll, StrSort::String),
            "str.is_digit" => (StrKind::StrIsDigit, StrSort::Bool),
            "str.to_int" => (StrKind::StrToInt, StrSort::Int),
            "str.from_int" => (StrKind::StrFromInt, StrSort::String),
            "str.to_code" => (StrKind::StrToCode, StrSort::Int),
            "str.from_code" => (StrKind::StrFromCode, StrSort::String),
            "str.in_re" => (StrKind::StrInRe, StrSort::Bool),
            "re.++" => (StrKind::ReConcat, StrSort::RegLan),
            "re.union" => (StrKind::ReUnion, StrSort::RegLan),
            "re.inter" => (StrKind::ReInter, StrSort::RegLan),
            "re.*" => (StrKind::ReStar, StrSort::RegLan),
            "re.+" => (StrKind::RePlus, StrSort::RegLan),
            "re.opt" => (StrKind::ReOpt, StrSort::RegLan),
            "re.comp" => (StrKind::ReComp, StrSort::RegLan),
            "re.diff" => (StrKind::ReDiff, StrSort::RegLan),
            other => return Err(format!("the original check does not read {other}")),
        };
        // These operators fold left over the evaluator's binary nodes.
        if matches!(
            kind,
            StrKind::ReDiff | StrKind::IntDiv | StrKind::IntAdd | StrKind::IntSub | StrKind::IntMul
        ) && operands.len() > 2
        {
            let mut rest = operands.into_iter();
            let (Some(first), Some(second)) = (rest.next(), rest.next()) else {
                return Err(format!("a {name} without two operands"));
            };
            let mut acc = self.push(StrNode::op(kind, sort, vec![first, second]));
            for next in rest {
                acc = self.push(StrNode::op(kind, sort, vec![acc, next]));
            }
            return Ok(acc);
        }
        Ok(self.push(StrNode::op(kind, sort, operands)))
    }

    fn definition(&self, name: &str) -> Option<usize> {
        self.definitions
            .iter()
            .take(self.available)
            .position(|definition| definition.name == name)
    }

    fn apply(
        &mut self,
        index: usize,
        arguments: &[Form],
        caller: &FxHashMap<&str, u32>,
    ) -> Result<u32, String> {
        let definitions = self.definitions;
        let definition = &definitions[index];
        if arguments.len() != definition.parameters.len() {
            return Err("a definition application has the wrong arity".into());
        }
        let mut values = Vec::with_capacity(arguments.len());
        for (parameter, argument) in definition.parameters.iter().zip(arguments) {
            let node = self.term(argument, caller)?;
            if self.sort_of(node) != Some(parsed_sort(&parameter.sort)?) {
                return Err("a definition argument has the wrong sort".into());
            }
            values.push(node);
        }
        let visible = self
            .globals
            .get(..definition.globals)
            .ok_or("a definition has unavailable globals")?
            .to_vec();
        let mut local: FxHashMap<_, _> = visible
            .iter()
            .map(|(name, node)| (name.as_str(), *node))
            .collect();
        for (parameter, value) in definition.parameters.iter().zip(values) {
            local.insert(parameter.name.as_str(), value);
        }
        let available = self.available;
        self.available = index;
        let result = self.term(&definition.body, &local);
        self.available = available;
        let node = result?;
        if self.sort_of(node) != Some(parsed_sort(&definition.sort)?) {
            return Err("a definition body has the wrong result sort".into());
        }
        Ok(node)
    }

    fn word(&self, root: u32) -> Option<Vec<CodePoint>> {
        let mut word = Vec::new();
        let mut pending = vec![root];
        while let Some(index) = pending.pop() {
            let node = self.nodes.get(index as usize)?;
            match (node.kind(), node.payload()) {
                (StrKind::WordLit, StrPayload::Word(value)) => {
                    for point in value.points() {
                        word.push(CodePoint::new(*point)?);
                    }
                }
                (StrKind::StringConst, _) => {
                    let StrValue::Word(value) = self.model.get(index as usize)?.as_ref()? else {
                        return None;
                    };
                    for point in value.points() {
                        word.push(CodePoint::new(*point)?);
                    }
                }
                (StrKind::StrConcat, _) => pending.extend(node.args().iter().rev().copied()),
                _ => return None,
            }
        }
        Some(word)
    }

    /// `((_ re.^ n) r)` and `((_ re.loop n1 n2) r)`.
    fn indexed(
        &mut self,
        indexed: &[Form],
        args: &[Form],
        constants: &FxHashMap<&str, u32>,
    ) -> Result<u32, String> {
        let [base] = args else {
            return Err("an indexed operator with the wrong arity".into());
        };
        let (kind, payload) = match indexed {
            [underscore, Form::Sym(op), Form::Num(n)]
                if underscore.reserved("_") && op == "re.^" =>
            {
                (StrKind::RePow, StrPayload::RePow(numeral_value(n)?))
            }
            [underscore, Form::Sym(op), Form::Num(lo), Form::Num(hi)]
                if underscore.reserved("_") && op == "re.loop" =>
            {
                (
                    StrKind::ReLoop,
                    StrPayload::ReLoop(numeral_value(lo)?, numeral_value(hi)?),
                )
            }
            _ => return Err("an indexed operator the original check does not read".into()),
        };
        let base = self.term(base, constants)?;
        Ok(self.push(StrNode::op_with_payload(
            kind,
            StrSort::RegLan,
            vec![base],
            payload,
        )))
    }
}

/// Whether a symbol is an SMT-LIB numeral: `0`, or digits without a
/// leading zero.
fn is_numeral(text: &str) -> bool {
    !text.is_empty()
        && text.bytes().all(|b| b.is_ascii_digit())
        && (text == "0" || !text.starts_with('0'))
}

/// The exact value of an SMT-LIB numeral.
fn numeral_value(text: &str) -> Result<ExactInteger, String> {
    if !is_numeral(text) {
        return Err(format!("{text} is not a numeral"));
    }
    ExactInteger::parse(text).map_err(|_| format!("{text} is not a numeral"))
}

#[cfg(test)]
#[path = "original_tests.rs"]
mod tests;

#[path = "original_reglan.rs"]
mod reglan;
