use rug::{ops::Pow, Integer, Rational};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, TokenKind};
use crate::term::BitVectorOperator as Op;

use super::blast::{Blast, Id};
use crate::term::floating_point::{rounding, Format, Sort, MAX_REAL_LITERAL_CHARS};

pub(crate) fn atom(expr: &SExpr) -> Option<&str> {
    match &expr.kind {
        SExprKind::Atom(t)
            if matches!(
                t.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol | TokenKind::Reserved
            ) =>
        {
            Some(&t.text)
        }
        _ => None,
    }
}

fn reserved(expr: &SExpr, text: &str) -> bool {
    matches!(&expr.kind, SExprKind::Atom(t) if t.kind == TokenKind::Reserved && t.text == text)
}

pub(crate) fn list(expr: &SExpr) -> Result<&[SExpr], String> {
    match &expr.kind {
        SExprKind::List(xs) => Ok(xs),
        _ => Err("expected a list".into()),
    }
}

pub(crate) fn name(expr: &SExpr) -> Result<&str, String> {
    match &expr.kind {
        SExprKind::Atom(t)
            if matches!(t.kind, TokenKind::SimpleSymbol | TokenKind::QuotedSymbol) =>
        {
            Ok(&t.text)
        }
        _ => Err("expected a symbol".into()),
    }
}

pub(crate) fn count(expr: &SExpr) -> Result<u32, String> {
    match &expr.kind {
        SExprKind::Atom(t) if t.kind == TokenKind::Numeral => {
            t.text.parse().map_err(|_| "expected an index".into())
        }
        _ => Err("expected an index".into()),
    }
}

pub(crate) fn sort(expr: &SExpr, aliases: &HashMap<String, Sort>) -> Result<Sort, String> {
    if let Ok(n) = name(expr) {
        if let Some(&s) = aliases.get(n) {
            return Ok(s);
        }
        return match n {
            "Bool" => Ok(Sort::Bool),
            "Real" => Ok(Sort::Real),
            "RoundingMode" => Ok(Sort::Rounding),
            "Float16" => Ok(Sort::Float(Format::new(5, 11)?)),
            "Float32" => Ok(Sort::Float(Format::new(8, 24)?)),
            "Float64" => Ok(Sort::Float(Format::new(11, 53)?)),
            "Float128" => Ok(Sort::Float(Format::new(15, 113)?)),
            _ => Err(format!("unsupported sort {n}")),
        };
    }
    let xs = list(expr)?;
    if let [head, index, element] = xs {
        if atom(head) == Some("Array") {
            return match sort(index, aliases)? {
                Sort::Bits(i) => Sort::array(i, sort(element, aliases)?),
                _ => Err("FP arrays require bit-vector indices".into()),
            };
        }
    }
    if !xs.first().is_some_and(|x| reserved(x, "_")) {
        return Err("unsupported sort".into());
    }
    match xs.iter().map(atom).collect::<Vec<_>>().as_slice() {
        [Some("_"), Some("FloatingPoint"), _, _] => {
            Ok(Sort::Float(Format::new(count(&xs[2])?, count(&xs[3])?)?))
        }
        [Some("_"), Some("BitVec"), _] => {
            let width = count(&xs[2])?;
            if (1..=128).contains(&width) {
                Ok(Sort::Bits(width))
            } else {
                Err("unsupported bit-vector width".into())
            }
        }
        _ => Err("unsupported sort".into()),
    }
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
pub(crate) struct Value {
    pub(crate) sort: Sort,
    pub(crate) id: Id,
}

#[derive(Clone)]
struct CompletedCall {
    value: Value,
    requirements: Vec<Id>,
}

#[derive(Clone)]
struct Definition {
    parameters: Vec<(String, Sort)>,
    result: Sort,
    body: SExpr,
    completed: RefCell<HashMap<Vec<Value>, CompletedCall>>,
}

pub(crate) struct Input {
    pub(crate) blast: Blast,
    pub(crate) constants: Vec<(String, Sort, Id)>,
    pub(crate) roots: Vec<Id>,
    symbols: HashMap<String, Value>,
    definitions: HashMap<String, Definition>,
    aliases: HashMap<String, Sort>,
    calls: RefCell<HashSet<String>>,
    allow_reals: bool,
    #[cfg(test)]
    cache_calls: bool,
}

#[derive(Clone, Copy, Default)]
pub(crate) struct RootCheckpoint {
    roots: usize,
    requirements: usize,
}

impl Default for Input {
    fn default() -> Self {
        Self {
            blast: Blast::default(),
            constants: Vec::new(),
            roots: Vec::new(),
            symbols: HashMap::new(),
            definitions: HashMap::new(),
            aliases: HashMap::new(),
            calls: RefCell::new(HashSet::new()),
            allow_reals: false,
            #[cfg(test)]
            cache_calls: true,
        }
    }
}

impl Input {
    pub(crate) fn checkpoint(&self) -> RootCheckpoint {
        RootCheckpoint {
            roots: self.roots.len(),
            requirements: self.blast.requirements.borrow().len(),
        }
    }

    pub(crate) fn truncate(&mut self, checkpoint: RootCheckpoint) {
        self.roots.truncate(checkpoint.roots);
        self.blast
            .requirements
            .borrow_mut()
            .truncate(checkpoint.requirements);
    }

    pub(crate) fn assert_between(
        &self,
        checkpoint: RootCheckpoint,
        end: RootCheckpoint,
        session: &mut crate::session::Session,
        terms: &[crate::term::Term],
        control: &CheckControl,
    ) -> Result<(), String> {
        for root in self.roots[checkpoint.roots..end.roots].iter().chain(
            self.blast.requirements.borrow()[checkpoint.requirements..end.requirements].iter(),
        ) {
            control.poll().map_err(|e| format!("stopped: {e:?}"))?;
            session
                .assert(Blast::term(*root, terms), None)
                .map_err(|e| format!("BV assertion: {e:?}"))?;
        }
        Ok(())
    }

    pub(crate) fn read(commands: &[&SExpr], control: &CheckControl) -> Result<Self, String> {
        let mut input = Self::default();
        for command in commands {
            input.command(command, control)?;
        }
        Ok(input)
    }

    pub(crate) fn read_reals(commands: &[&SExpr], control: &CheckControl) -> Result<Self, String> {
        let mut input = Self {
            allow_reals: true,
            ..Self::default()
        };
        for command in commands {
            let xs = list(command)?;
            if xs.first().and_then(atom) != Some("assert") {
                input.command(command, control)?;
            }
        }
        for command in commands {
            let xs = list(command)?;
            if xs.first().and_then(atom) != Some("assert") || xs.len() != 2 {
                continue;
            }
            let Ok(equality) = list(&xs[1]) else {
                continue;
            };
            if equality.len() != 3 || atom(&equality[0]) != Some("=") {
                continue;
            }
            for (left, right) in [(&equality[1], &equality[2]), (&equality[2], &equality[1])] {
                let Some(name) = atom(left) else {
                    continue;
                };
                let Some(sort) = input
                    .constants
                    .iter()
                    .find_map(|(n, sort, _)| (n == name).then_some(*sort))
                    .filter(|sort| matches!(sort, Sort::Real | Sort::Float(_) | Sort::Rounding))
                else {
                    continue;
                };
                if sort == Sort::Rounding && atom(right).is_none_or(|n| rounding(n).is_none()) {
                    continue;
                }
                let value = input.term(right, &HashMap::new(), control)?;
                if value.sort == sort
                    && (input.blast.real_value(value.id).is_some()
                        || matches!(sort, Sort::Float(_) | Sort::Rounding)
                            && input.blast.is_literal(value.id))
                {
                    input.symbols.insert(name.into(), value);
                    for (n, _, id) in &mut input.constants {
                        if n == name {
                            *id = value.id;
                        }
                    }
                }
            }
        }
        for command in commands {
            if list(command)?.first().and_then(atom) == Some("assert") {
                input.command(command, control)?;
            }
        }
        Ok(input)
    }

    fn read_sort(&self, expr: &SExpr) -> Result<Sort, String> {
        let result = sort(expr, &self.aliases)?;
        if result.nested_parts().is_some() {
            return Err("nested FP arrays are searched only after flattening".into());
        }
        if result == Sort::Real && !self.allow_reals {
            return Err("Real requires an FP/Real logic".into());
        }
        Ok(result)
    }

    fn vacant(&self, symbol: &str) -> Result<(), String> {
        if self.symbols.contains_key(symbol)
            || self.definitions.contains_key(symbol)
            || rounding(symbol).is_some()
            || matches!(symbol, "true" | "false")
        {
            Err(format!("duplicate symbol {symbol}"))
        } else {
            Ok(())
        }
    }

    pub(crate) fn command(
        &mut self,
        command: &SExpr,
        control: &CheckControl,
    ) -> Result<(), String> {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let xs = list(command)?;
        let Some(head) = xs.first().and_then(atom) else {
            return Err("missing command".into());
        };
        match (head, xs.len()) {
            ("declare-const", 3) | ("declare-fun", 4) => {
                if head == "declare-fun" && !list(&xs[2])?.is_empty() {
                    return Err("FP functions are unsupported".into());
                }
                let n = name(&xs[1])?;
                self.vacant(n)?;
                let sort = self.read_sort(xs.last().unwrap())?;
                let id = self.blast.variable(self.constants.len(), sort);
                if sort == Sort::Rounding {
                    self.roots
                        .push(self.blast.op(Op::Ule, &[id, self.blast.literal(4, 3)]));
                }
                self.constants.push((n.into(), sort, id));
                self.symbols.insert(n.into(), Value { sort, id });
            }
            ("define-sort", 4) => {
                if !list(&xs[2])?.is_empty() {
                    return Err("parametric sort alias".into());
                }
                let s = self.read_sort(&xs[3])?;
                if self.aliases.insert(name(&xs[1])?.into(), s).is_some() {
                    return Err("duplicate sort alias".into());
                }
            }
            ("define-fun", 5) => {
                let n = name(&xs[1])?;
                self.vacant(n)?;
                let mut parameters = Vec::new();
                for param in list(&xs[2])? {
                    let pair = list(param)?;
                    if pair.len() != 2 {
                        return Err("invalid function parameter".into());
                    }
                    let key = name(&pair[0])?.to_owned();
                    if parameters.iter().any(|(n, _)| n == &key) {
                        return Err("duplicate parameter".into());
                    }
                    parameters.push((key, self.read_sort(&pair[1])?));
                }
                let result = self.read_sort(&xs[3])?;
                let arguments = parameters
                    .iter()
                    .enumerate()
                    .map(|(index, (_, sort))| Value {
                        sort: *sort,
                        id: match sort {
                            Sort::Real => self.blast.op(
                                Op::Concat,
                                &[self.blast.literal(0, 2), self.blast.literal(1, 2)],
                            ),
                            Sort::Array(_, _) | Sort::FloatArray(_, _) | Sort::BoolArray(_) => {
                                self.blast.variable(usize::MAX - index, *sort)
                            }
                            _ => match sort.width() {
                                Some(w) => self.blast.literal(0, w),
                                None => self.blast.boolean(false),
                            },
                        },
                    })
                    .collect::<Vec<_>>();
                self.definitions.insert(
                    n.into(),
                    Definition {
                        parameters,
                        result,
                        body: xs[4].clone(),
                        completed: RefCell::new(HashMap::new()),
                    },
                );
                let checkpoint = self.blast.requirements.borrow().len();
                let checked = self.call(n, &arguments, control);
                self.blast.requirements.borrow_mut().truncate(checkpoint);
                checked?;
            }
            ("assert", 2) => {
                let value = self.term(&xs[1], &HashMap::new(), control)?;
                if value.sort != Sort::Bool {
                    return Err("assertion is not Boolean".into());
                }
                self.roots.push(value.id);
            }
            _ => return Err(format!("unsupported FP command {head}")),
        }
        Ok(())
    }

    pub(crate) fn term(
        &self,
        expr: &SExpr,
        locals: &HashMap<String, Value>,
        control: &CheckControl,
    ) -> Result<Value, String> {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let b = &self.blast;
        if let SExprKind::Atom(token) = &expr.kind {
            match token.kind {
                TokenKind::Binary | TokenKind::Hexadecimal => {
                    let (radix, factor) = if token.kind == TokenKind::Binary {
                        (2, 1)
                    } else {
                        (16, 4)
                    };
                    let digits = &token.text[2..];
                    let width = u32::try_from(digits.len())
                        .ok()
                        .and_then(|n| n.checked_mul(factor))
                        .filter(|n| (1..=128).contains(n))
                        .ok_or("unsupported bit-vector literal width")?;
                    let value = u128::from_str_radix(digits, radix)
                        .map_err(|_| "invalid bit-vector literal")?;
                    return Ok(Value {
                        sort: Sort::Bits(width),
                        id: b.literal(value, width),
                    });
                }
                TokenKind::Numeral | TokenKind::Decimal if self.allow_reals => {
                    if token.text.len() > MAX_REAL_LITERAL_CHARS {
                        return Err("Real literal is too large".into());
                    }
                    let (whole, fraction) = token.text.split_once('.').unwrap_or((&token.text, ""));
                    let numerator = Integer::from_str_radix(&format!("{whole}{fraction}"), 10)
                        .map_err(|_| "invalid Real literal")?;
                    let denominator = Integer::from(10).pow(fraction.len() as u32);
                    return Ok(Value {
                        sort: Sort::Real,
                        id: b.real_literal(&Rational::from((numerator, denominator)))?,
                    });
                }
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol => {}
                _ => return Err("unsupported atom".into()),
            }
        }
        if let Some(n) = atom(expr) {
            if let Some(&v) = locals.get(n).or_else(|| self.symbols.get(n)) {
                return Ok(v);
            }
            if self.definitions.contains_key(n) {
                return self.call(n, &[], control);
            }
            if let Some(rm) = rounding(n) {
                return Ok(Value {
                    sort: Sort::Rounding,
                    id: b.literal(rm, 3),
                });
            }
            if matches!(n, "true" | "false") {
                return Ok(Value {
                    sort: Sort::Bool,
                    id: b.boolean(n == "true"),
                });
            }
            return Err(format!("unsupported FP term {n}"));
        }
        let xs = list(expr)?;
        let Some(head) = xs.first() else {
            return Err("empty term".into());
        };
        if reserved(head, "let") {
            if xs.len() != 3 {
                return Err("invalid let".into());
            }
            let mut next = locals.clone();
            let mut seen = HashMap::new();
            for binding in list(&xs[1])? {
                let pair = list(binding)?;
                if pair.len() != 2 {
                    return Err("invalid let binding".into());
                }
                let n = name(&pair[0])?.to_owned();
                if seen.insert(n.clone(), ()).is_some() {
                    return Err("duplicate let binding".into());
                }
                next.insert(n, self.term(&pair[1], locals, control)?);
            }
            return self.term(&xs[2], &next, control);
        }
        if reserved(head, "!") {
            if xs.len() < 2 {
                return Err("invalid annotation".into());
            }
            return self.term(&xs[1], locals, control);
        }
        if reserved(head, "_") {
            if xs.len() == 4 {
                let f = Format::new(count(&xs[2])?, count(&xs[3])?)?;
                let n = atom(&xs[1]).ok_or("invalid FP special value")?;
                if matches!(n, "+zero" | "-zero" | "+oo" | "-oo" | "NaN") {
                    return Ok(Value {
                        sort: Sort::Float(f),
                        id: b.special(f, n),
                    });
                }
            }
            if xs.len() == 3 {
                if let Some(digits) = atom(&xs[1]).and_then(|s| s.strip_prefix("bv")) {
                    let width = count(&xs[2])?;
                    if !(1..=128).contains(&width) {
                        return Err("unsupported bit-vector width".into());
                    }
                    let number = digits
                        .parse::<u128>()
                        .map_err(|_| "invalid decimal bit-vector")?;
                    let value = if width == 128 {
                        number
                    } else {
                        number & ((1 << width) - 1)
                    };
                    return Ok(Value {
                        sort: Sort::Bits(width),
                        id: b.literal(value, width),
                    });
                }
            }
            return Err("unsupported indexed value".into());
        }
        let args: Vec<Value> = xs[1..]
            .iter()
            .map(|x| self.term(x, locals, control))
            .collect::<Result<_, _>>()?;
        if let Some(n) = atom(head) {
            if self.definitions.contains_key(n) {
                return self.call(n, &args, control);
            }
            return self.apply(n, &args, control);
        }
        let indexed = list(head)?;
        if !indexed.first().is_some_and(|x| reserved(x, "_")) || indexed.len() < 3 {
            return Err("invalid indexed operator".into());
        }
        let n = atom(&indexed[1]).ok_or("invalid indexed operator")?;
        if matches!(n, "to_fp" | "to_fp_unsigned") && indexed.len() == 4 {
            let target = Format::new(count(&indexed[2])?, count(&indexed[3])?)?;
            let id = match args.as_slice() {
                [Value {
                    sort: Sort::Bits(w),
                    id,
                }] if n == "to_fp" && *w == target.width() => *id,
                [Value {
                    sort: Sort::Rounding,
                    id: rm,
                }, Value {
                    sort: Sort::Float(from),
                    id,
                }] if n == "to_fp" => b.convert(*from, target, *rm, *id),
                [Value {
                    sort: Sort::Rounding,
                    id: rm,
                }, Value {
                    sort: Sort::Bits(_),
                    id,
                }] => b.convert_bits(target, *rm, *id, n == "to_fp"),
                [Value {
                    sort: Sort::Rounding,
                    id: rm,
                }, Value {
                    sort: Sort::Real,
                    id,
                }] if n == "to_fp" => b.real_to_fp(target, *rm, *id),
                _ => return Err("unsupported to_fp overload".into()),
            };
            return Ok(Value {
                sort: Sort::Float(target),
                id,
            });
        }
        if matches!(n, "fp.to_sbv" | "fp.to_ubv") && indexed.len() == 3 {
            let width = count(&indexed[2])?;
            if !(1..=128).contains(&width) {
                return Err("unsupported FP integer conversion width".into());
            }
            let [Value {
                sort: Sort::Rounding,
                id: rm,
            }, Value {
                sort: Sort::Float(format),
                id,
            }] = args.as_slice()
            else {
                return Err("invalid FP integer conversion arguments".into());
            };
            return Ok(Value {
                sort: Sort::Bits(width),
                id: b.to_bits(*format, *rm, *id, width, n == "fp.to_sbv"),
            });
        }
        let op = match (n, indexed.len()) {
            ("extract", 4) => Op::Extract(count(&indexed[2])?, count(&indexed[3])?),
            ("zero_extend", 3) => Op::ZeroExtend(count(&indexed[2])?),
            ("sign_extend", 3) => Op::SignExtend(count(&indexed[2])?),
            ("repeat", 3) => Op::Repeat(count(&indexed[2])?),
            ("rotate_left", 3) => Op::RotateLeft(count(&indexed[2])?),
            ("rotate_right", 3) => Op::RotateRight(count(&indexed[2])?),
            _ => return Err(format!("unsupported FP operator {n}")),
        };
        self.bv_apply(op, &args)
    }

    fn call(&self, n: &str, args: &[Value], control: &CheckControl) -> Result<Value, String> {
        #[cfg(test)]
        let cache_calls = self.cache_calls;
        #[cfg(not(test))]
        let cache_calls = true;
        let def = &self.definitions[n];
        if def.parameters.len() != args.len()
            || def
                .parameters
                .iter()
                .zip(args)
                .any(|((_, s), v)| *s != v.sort)
        {
            return Err("function argument mismatch".into());
        }
        if self.calls.borrow().contains(n) {
            return Err("recursive FP definition".into());
        }
        // Real commands can rebind globals during expansion.
        if !self.allow_reals && cache_calls {
            if let Some(completed) = def.completed.borrow().get(args) {
                control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                let mut requirements = self.blast.requirements.borrow_mut();
                requirements
                    .try_reserve(completed.requirements.len())
                    .map_err(|_| "FP call requirements allocation")?;
                for &guard in &completed.requirements {
                    control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                    requirements.push(guard);
                }
                return Ok(completed.value);
            }
        }
        let locals = def
            .parameters
            .iter()
            .zip(args)
            .map(|((n, _), v)| (n.clone(), *v))
            .collect();
        self.calls.borrow_mut().insert(n.into());
        let checkpoint = self.blast.requirements.borrow().len();
        let result = self.term(&def.body, &locals, control);
        self.calls.borrow_mut().remove(n);
        let result = result?;
        if result.sort != def.result {
            return Err("function result mismatch".into());
        }
        if !self.allow_reals && cache_calls {
            let requirements = self.blast.requirements.borrow();
            let mut guards = Vec::new();
            guards
                .try_reserve(requirements.len() - checkpoint)
                .map_err(|_| "FP call requirements allocation")?;
            let mut seen = HashSet::new();
            seen.try_reserve(requirements.len() - checkpoint)
                .map_err(|_| "FP call requirements allocation")?;
            for &guard in &requirements[checkpoint..] {
                control.poll().map_err(|e| format!("stopped: {e:?}"))?;
                if seen.insert(guard) {
                    guards.push(guard);
                }
            }
            def.completed.borrow_mut().insert(
                args.to_vec(),
                CompletedCall {
                    value: result,
                    requirements: guards,
                },
            );
        }
        Ok(result)
    }

    fn apply(&self, n: &str, a: &[Value], control: &CheckControl) -> Result<Value, String> {
        let b = &self.blast;
        let ids: Vec<Id> = a.iter().map(|v| v.id).collect();
        if matches!(n, "select" | "store") {
            if let Some(array) = a.first() {
                if let Some((index, element)) = array.sort.array_parts() {
                    if n == "select" && a.len() == 2 && a[1].sort == Sort::Bits(index) {
                        let value =
                            b.select(ids[0], ids[1], element.packed_width().unwrap(), control)?;
                        return Ok(Value {
                            sort: element,
                            id: b.unpack_element(element, value),
                        });
                    }
                    if n == "store"
                        && a.len() == 3
                        && a[1].sort == Sort::Bits(index)
                        && a[2].sort == element
                    {
                        return Ok(Value {
                            sort: array.sort,
                            id: b.store(ids[0], ids[1], b.pack_element(element, ids[2])),
                        });
                    }
                }
            }
            return Err("invalid FP array operation".into());
        }
        if n == "fp" {
            if let [Value {
                sort: Sort::Bits(1),
                ..
            }, Value {
                sort: Sort::Bits(e),
                ..
            }, Value {
                sort: Sort::Bits(m),
                ..
            }] = a
            {
                let f = Format::new(*e, m + 1)?;
                return Ok(Value {
                    sort: Sort::Float(f),
                    id: b.op(Op::Concat, &[ids[0], b.op(Op::Concat, &ids[1..])]),
                });
            }
            return Err("invalid fp triple".into());
        }
        if n == "fp.to_real" && self.allow_reals {
            if let [Value {
                sort: Sort::Float(f),
                id,
            }] = a
            {
                return Ok(Value {
                    sort: Sort::Real,
                    id: b.fp_to_real(*f, *id)?,
                });
            }
            return Err("invalid fp.to_real".into());
        }
        if a.first().is_some_and(|v| v.sort == Sort::Real)
            && matches!(n, "+" | "-" | "*" | "/" | "<" | "<=" | ">" | ">=")
        {
            if a.iter().any(|v| v.sort != Sort::Real) || a.is_empty() {
                return Err("invalid Real operands".into());
            }
            let comparison = matches!(n, "<" | "<=" | ">" | ">=");
            let id = if a.len() == 1 {
                b.real_apply(n, &ids)?
            } else if comparison {
                let parts = ids
                    .windows(2)
                    .map(|v| b.real_apply(n, v))
                    .collect::<Result<Vec<_>, _>>()?;
                b.op(Op::And, &parts)
            } else {
                let mut result = ids[0];
                for id in &ids[1..] {
                    result = b.real_apply(n, &[result, *id])?;
                }
                result
            };
            return Ok(Value {
                sort: if comparison { Sort::Bool } else { Sort::Real },
                id,
            });
        }
        if n == "ite" {
            if a.len() != 3 || a[0].sort != Sort::Bool || a[1].sort != a[2].sort {
                return Err("invalid ite".into());
            }
            return Ok(Value {
                sort: a[1].sort,
                id: if a[1].sort == Sort::Real {
                    b.real_ite(ids[0], ids[1], ids[2])
                } else {
                    b.op(Op::Ite, &ids)
                },
            });
        }
        if matches!(n, "=" | "distinct") {
            if a.len() < 2 || a.iter().any(|x| x.sort != a[0].sort) {
                return Err("invalid equality".into());
            }
            let mut parts = Vec::new();
            for i in 0..a.len() {
                for j in i + 1..a.len() {
                    let equal = match a[0].sort {
                        Sort::Float(f) => b.equal(f, ids[i], ids[j], false),
                        Sort::Real => b.real_apply("=", &[ids[i], ids[j]])?,
                        _ => b.op(Op::Equal, &[ids[i], ids[j]]),
                    };
                    parts.push(if n == "distinct" {
                        b.op(Op::Not, &[equal])
                    } else {
                        equal
                    });
                }
            }
            return Ok(Value {
                sort: Sort::Bool,
                id: b.op(Op::And, &parts),
            });
        }
        if let Some(Value {
            sort: Sort::Float(f),
            ..
        }) = a.first()
        {
            if a.iter().all(|v| v.sort == Sort::Float(*f)) {
                let id = match (n, a.len()) {
                    ("fp.abs", 1) => b.op(
                        Op::Concat,
                        &[b.literal(0, 1), b.op(Op::Extract(f.width() - 2, 0), &ids)],
                    ),
                    ("fp.neg", 1) => b.op(
                        Op::XorBits,
                        &[ids[0], b.literal(1 << (f.width() - 1), f.width())],
                    ),
                    (
                        "fp.isNaN" | "fp.isInfinite" | "fp.isZero" | "fp.isNormal"
                        | "fp.isSubnormal" | "fp.isPositive" | "fp.isNegative",
                        1,
                    ) => {
                        return Ok(Value {
                            sort: Sort::Bool,
                            id: b.classify(*f, ids[0], n),
                        })
                    }
                    ("fp.eq" | "fp.lt" | "fp.leq" | "fp.gt" | "fp.geq", 2) => {
                        let (x, y) = if matches!(n, "fp.gt" | "fp.geq") {
                            (ids[1], ids[0])
                        } else {
                            (ids[0], ids[1])
                        };
                        let equal = b.equal(*f, x, y, true);
                        let less = b.less(*f, x, y);
                        return Ok(Value {
                            sort: Sort::Bool,
                            id: match n {
                                "fp.eq" => equal,
                                "fp.leq" | "fp.geq" => b.op(Op::Or, &[less, equal]),
                                _ => less,
                            },
                        });
                    }
                    ("fp.min" | "fp.max", 2) => {
                        let take_a = if n == "fp.min" {
                            b.less(*f, ids[0], ids[1])
                        } else {
                            b.less(*f, ids[1], ids[0])
                        };
                        let ordered = b.op(Op::Ite, &[take_a, ids[0], ids[1]]);
                        b.op(
                            Op::Ite,
                            &[
                                b.classify(*f, ids[0], "fp.isNaN"),
                                ids[1],
                                b.op(
                                    Op::Ite,
                                    &[b.classify(*f, ids[1], "fp.isNaN"), ids[0], ordered],
                                ),
                            ],
                        )
                    }
                    _ => return Err(format!("unsupported FP operator {n}")),
                };
                return Ok(Value {
                    sort: Sort::Float(*f),
                    id,
                });
            }
        }
        if let [Value {
            sort: Sort::Rounding,
            id: rm,
        }, Value {
            sort: Sort::Float(f),
            id: x,
        }] = a
        {
            let id = match n {
                "fp.sqrt" => Some(b.sqrt(*f, *rm, *x)),
                "fp.roundToIntegral" => Some(b.round_integral(*f, *rm, *x)),
                _ => None,
            };
            if let Some(id) = id {
                return Ok(Value {
                    sort: Sort::Float(*f),
                    id,
                });
            }
        }
        if let [Value {
            sort: Sort::Rounding,
            id: rm,
        }, Value {
            sort: Sort::Float(f),
            id: x,
        }, Value {
            sort: Sort::Float(g),
            id: y,
        }] = a
        {
            if f == g && matches!(n, "fp.add" | "fp.sub" | "fp.mul" | "fp.div") {
                return Ok(Value {
                    sort: Sort::Float(*f),
                    id: b.arithmetic(*f, n, *rm, *x, *y),
                });
            }
        }
        if let [Value {
            sort: Sort::Rounding,
            id: rm,
        }, Value {
            sort: Sort::Float(f),
            id: x,
        }, Value {
            sort: Sort::Float(g),
            id: y,
        }, Value {
            sort: Sort::Float(h),
            id: z,
        }] = a
        {
            if n == "fp.fma" && f == g && f == h {
                return Ok(Value {
                    sort: Sort::Float(*f),
                    id: b.fma(*f, *rm, *x, *y, *z),
                });
            }
        }
        let op = Op::parse(n).ok_or_else(|| format!("unsupported FP operator {n}"))?;
        self.bv_apply(op, a)
    }

    fn bv_apply(&self, op: Op, args: &[Value]) -> Result<Value, String> {
        if args.is_empty() {
            return Err("empty operator application".into());
        }
        let (min, max) = op.arity();
        if args.len() < min || max.is_some_and(|n| args.len() > n) {
            return Err("BV operator arity".into());
        }
        let sorts = args
            .iter()
            .map(|v| match v.sort {
                Sort::Bool => Ok(crate::elaboration::bv_syntax::Sort::Bool),
                Sort::Bits(w) => crate::elaboration::bv_syntax::Sort::bits(w)
                    .ok_or("zero bit-vector width".to_owned()),
                _ => Err("non-BV operand".into()),
            })
            .collect::<Result<Vec<_>, String>>()?;
        let result = op
            .result(&sorts)
            .map_err(|e| format!("BV operand mismatch: {e:?}"))?;
        let sort = match result {
            crate::elaboration::bv_syntax::Sort::Bool => Sort::Bool,
            crate::elaboration::bv_syntax::Sort::BitVector(w) if w.get() <= 128 => {
                Sort::Bits(w.get())
            }
            _ => return Err("unsupported BV sort".into()),
        };
        Ok(Value {
            sort,
            id: self
                .blast
                .op(op, &args.iter().map(|v| v.id).collect::<Vec<_>>()),
        })
    }
}

#[cfg(test)]
mod call_cache_tests;

#[cfg(test)]
// Nullary definitions may be evaluated in source order because validation forbids forward references.
pub(super) fn read_with_nullary_aliases(
    commands: &[&SExpr],
    control: &CheckControl,
) -> Result<Input, String> {
    let mut input = Input {
        cache_calls: false,
        ..Input::default()
    };
    for command in commands {
        input.command(command, control)?;
        let xs = list(command)?;
        if xs.first().and_then(atom) == Some("define-fun") && list(&xs[2])?.is_empty() {
            let n = name(&xs[1])?;
            let value = input.call(n, &[], control)?;
            input.symbols.insert(n.into(), value);
        }
    }
    Ok(input)
}

#[cfg(test)]
impl Input {
    pub(super) fn read_without_call_cache(
        commands: &[&SExpr],
        control: &CheckControl,
        real: bool,
    ) -> Result<Self, String> {
        if real {
            return Self::read_reals(commands, control);
        }
        let mut input = Self {
            cache_calls: false,
            ..Self::default()
        };
        for command in commands {
            input.command(command, control)?;
        }
        Ok(input)
    }
}
