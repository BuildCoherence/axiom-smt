use std::collections::{BTreeMap, HashMap, HashSet};
use std::rc::Rc;

use super::model::{self, Model, Table, Value};
use super::term::{self, Id, Node, Script, Sort};
use crate::check_control::CheckControl;
use crate::reader::{FormReader, ReadOutcome, SExpr, SExprKind, Token, TokenKind};

mod binding;
mod publishing;

pub(super) fn refutation(
    commands: &[&SExpr],
    mode: Mode,
    control: &Rc<CheckControl>,
) -> Option<crate::certify::UnsatEvidenceLevel> {
    publishing::unsat(commands, mode, control)
}

pub(super) fn native_refutation(
    commands: &[&SExpr],
    source: &crate::query::QuerySnapshot,
    control: &Rc<CheckControl>,
) -> Option<crate::certify::UnsatEvidenceLevel> {
    publishing::native_unsat(commands, source, control)
}

#[derive(Clone, Copy)]
pub(super) enum Mode {
    Integer,
    Real,
    Nonlinear,
    BitVector,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Ty {
    Bool,
    Int,
    Real,
    BitVec(u32),
    Named(String),
    Array(u32, u32),
}

impl Ty {
    fn text(&self) -> String {
        match self {
            Self::Bool => "Bool".into(),
            Self::Int => "Int".into(),
            Self::Real => "Real".into(),
            Self::BitVec(w) => format!("(_ BitVec {w})"),
            Self::Named(n) => quote(n),
            Self::Array(index, element) => {
                format!("(Array (_ BitVec {index}) (_ BitVec {element}))")
            }
        }
    }
}

#[derive(Clone)]
enum Kind {
    Function,
    Constructor,
    Selector,
    Tester,
}

#[derive(Clone)]
struct Signature {
    arguments: Vec<Ty>,
    result: Ty,
    kind: Kind,
}

#[derive(Default)]
struct Schema {
    code_width: u32,
    array_sorts: bool,
    sorts: BTreeMap<String, Vec<String>>,
    symbols: BTreeMap<String, Signature>,
    testers: HashMap<String, String>,
    fields: HashMap<String, Vec<String>>,
    aliases: HashMap<String, Ty>,
}

fn quote(name: &str) -> String {
    format!("|{name}|")
}

fn application(head: &str, arguments: &[String]) -> String {
    if arguments.is_empty() {
        head.to_owned()
    } else {
        format!("({head} {})", arguments.join(" "))
    }
}

fn name(expr: &SExpr) -> Result<&str, String> {
    match &expr.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) =>
        {
            Ok(&token.text)
        }
        _ => Err("a symbol expected".into()),
    }
}

fn list(expr: &SExpr) -> Result<&[SExpr], String> {
    match &expr.kind {
        SExprKind::List(items) => Ok(items),
        _ => Err("a list expected".into()),
    }
}

fn parse(text: &str) -> Result<Vec<SExpr>, String> {
    let mut reader = FormReader::new("datatype-candidate");
    reader.feed(text.as_bytes()).map_err(|e| format!("{e:?}"))?;
    reader.finish();
    let mut forms = Vec::new();
    loop {
        match reader.next_form().map_err(|e| format!("{e:?}"))? {
            ReadOutcome::Item(form) => forms.push(form.to_sexpr()),
            ReadOutcome::Eof => return Ok(forms),
            ReadOutcome::NeedMore => return Err("incomplete candidate".into()),
        }
    }
}

fn atom_like(expr: &SExpr, text: String) -> SExpr {
    SExpr {
        span: expr.span.clone(),
        kind: SExprKind::Atom(Token {
            kind: TokenKind::QuotedSymbol,
            text,
            span: expr.span.clone(),
        }),
    }
}

impl Schema {
    fn ty(&self, expr: &SExpr) -> Result<Ty, String> {
        if let Ok(n) = name(expr) {
            return Ok(match n {
                "Bool" => Ty::Bool,
                "Int" => Ty::Int,
                "Real" => Ty::Real,
                _ if self.sorts.contains_key(n) => Ty::Named(n.into()),
                _ => self.aliases.get(n).cloned().ok_or("unknown sort")?,
            });
        }
        let items = list(expr)?;
        if let [a, b, w] = items {
            if term::reserved(a) == Some("_") && name(b)? == "BitVec" {
                if let SExprKind::Atom(token) = &w.kind {
                    if token.kind != TokenKind::Numeral {
                        return Err("a BV width that is not a numeral".into());
                    }
                    let width = token.text.parse().map_err(|_| "invalid BV width")?;
                    if width > 0 && width <= crate::engine::bv_query::MAX_BV_WIDTH {
                        return Ok(Ty::BitVec(width));
                    }
                }
            }
        }
        if self.array_sorts {
            if let [head, index, element] = items {
                if term::atom(head) == Some("Array") {
                    if let (Ty::BitVec(index), Ty::BitVec(element)) =
                        (self.ty(index)?, self.ty(element)?)
                    {
                        return Ok(Ty::Array(index, element));
                    }
                }
            }
        }
        Err("unsupported datatype field sort".into())
    }

    fn insert(&mut self, n: &str, signature: Signature) -> Result<(), String> {
        if self.symbols.insert(n.into(), signature).is_some() {
            return Err("duplicate datatype or function symbol".into());
        }
        Ok(())
    }

    fn read(commands: &[&SExpr]) -> Result<Self, String> {
        Self::read_with_arrays(commands, false)
    }

    fn read_with_arrays(commands: &[&SExpr], array_sorts: bool) -> Result<Self, String> {
        let mut schema = Self {
            array_sorts,
            ..Self::default()
        };
        let mut used = HashSet::new();
        let mut nodes = 0usize;
        for command in commands {
            let mut pending = vec![*command];
            while let Some(expr) = pending.pop() {
                nodes = nodes.saturating_add(1);
                match &expr.kind {
                    SExprKind::Atom(t) => {
                        used.insert(t.text.clone());
                    }
                    SExprKind::List(items) => pending.extend(items),
                }
            }
        }
        schema.code_width = (usize::BITS - nodes.saturating_sub(1).leading_zeros()).max(1);
        for command in commands {
            let items = list(command)?;
            match items.first().and_then(term::reserved) {
                Some("declare-sort") => {
                    let [_, n, arity] = items else {
                        return Err("malformed sort".into());
                    };
                    if !matches!(&arity.kind, SExprKind::Atom(t) if t.kind == TokenKind::Numeral && t.text == "0")
                    {
                        return Err("a parameterized declared sort".into());
                    }
                    if schema.sorts.insert(name(n)?.into(), Vec::new()).is_some() {
                        return Err("duplicate sort".into());
                    }
                }
                Some("declare-datatypes") => {
                    let [_, sorts, _] = items else {
                        return Err("malformed datatypes".into());
                    };
                    for sort in list(sorts)? {
                        let [n, arity] = list(sort)? else {
                            return Err("malformed datatype sort".into());
                        };
                        if !matches!(&arity.kind, SExprKind::Atom(t) if t.kind == TokenKind::Numeral && t.text == "0")
                        {
                            return Err("a parameterized datatype".into());
                        }
                        if schema.sorts.insert(name(n)?.into(), Vec::new()).is_some() {
                            return Err("duplicate sort".into());
                        }
                    }
                }
                Some("declare-datatype") => {
                    let [_, n, _] = items else {
                        return Err("malformed datatype".into());
                    };
                    if schema.sorts.insert(name(n)?.into(), Vec::new()).is_some() {
                        return Err("duplicate sort".into());
                    }
                }
                _ => {}
            }
        }
        for command in commands {
            let items = list(command)?;
            match items.first().and_then(term::reserved) {
                Some("define-sort") => {
                    let [_, n, parameters, body] = items else {
                        return Err("malformed sort alias".into());
                    };
                    if !list(parameters)?.is_empty() {
                        return Err("parameterized sort alias".into());
                    }
                    schema.aliases.insert(name(n)?.into(), schema.ty(body)?);
                }
                Some("declare-datatypes") => {
                    let sorts = list(&items[1])?;
                    let bodies = list(&items[2])?;
                    if sorts.len() != bodies.len() {
                        return Err("datatype count mismatch".into());
                    }
                    for (sort, body) in sorts.iter().zip(bodies) {
                        schema.constructors(name(&list(sort)?[0])?, list(body)?, &mut used)?;
                    }
                }
                Some("declare-datatype") => {
                    schema.constructors(name(&items[1])?, list(&items[2])?, &mut used)?
                }
                Some("declare-const" | "declare-fun") => {
                    let n = name(items.get(1).ok_or("missing declaration name")?)?;
                    let (arguments, result) = if items.len() == 3
                        && term::reserved(&items[0]) == Some("declare-const")
                    {
                        (Vec::new(), schema.ty(&items[2])?)
                    } else if items.len() == 4 && term::reserved(&items[0]) == Some("declare-fun") {
                        (
                            list(&items[2])?
                                .iter()
                                .map(|s| schema.ty(s))
                                .collect::<Result<_, _>>()?,
                            schema.ty(&items[3])?,
                        )
                    } else {
                        return Err("malformed declaration".into());
                    };
                    schema.insert(
                        n,
                        Signature {
                            arguments,
                            result,
                            kind: Kind::Function,
                        },
                    )?;
                }
                _ => {}
            }
        }
        Ok(schema)
    }

    fn constructors(
        &mut self,
        sort: &str,
        bodies: &[SExpr],
        used: &mut HashSet<String>,
    ) -> Result<(), String> {
        if bodies.is_empty() {
            return Err("empty datatype".into());
        }
        for body in bodies {
            let items = list(body)?;
            let ctor = name(items.first().ok_or("empty constructor")?)?;
            let mut arguments = Vec::new();
            let mut selectors = Vec::new();
            for field in &items[1..] {
                let [selector, ty] = list(field)? else {
                    return Err("malformed selector".into());
                };
                let ty = self.ty(ty)?;
                self.insert(
                    name(selector)?,
                    Signature {
                        arguments: vec![Ty::Named(sort.into())],
                        result: ty.clone(),
                        kind: Kind::Selector,
                    },
                )?;
                selectors.push(name(selector)?.to_owned());
                arguments.push(ty);
            }
            self.fields.insert(ctor.into(), selectors);
            self.insert(
                ctor,
                Signature {
                    arguments,
                    result: Ty::Named(sort.into()),
                    kind: Kind::Constructor,
                },
            )?;
            self.sorts
                .get_mut(sort)
                .ok_or("missing datatype sort")?
                .push(ctor.into());
            let mut tester = format!("datatype!is!{ctor}");
            while !used.insert(tester.clone()) {
                tester.push('!');
            }
            self.testers.insert(ctor.into(), tester.clone());
            self.insert(
                &tester,
                Signature {
                    arguments: vec![Ty::Named(sort.into())],
                    result: Ty::Bool,
                    kind: Kind::Tester,
                },
            )?;
        }
        Ok(())
    }

    fn lower_ty(&self, ty: &Ty, mode: Mode) -> String {
        match ty {
            Ty::Named(_) => match mode {
                Mode::Real => "Real".into(),
                Mode::BitVector => format!("(_ BitVec {})", self.code_width),
                _ => "Int".into(),
            },
            Ty::Int if matches!(mode, Mode::Real) => "Real".into(),
            _ => ty.text(),
        }
    }

    fn expression(&self, expr: &SExpr) -> Result<SExpr, String> {
        let SExprKind::List(items) = &expr.kind else {
            return Ok(expr.clone());
        };
        if items.is_empty() {
            return Ok(expr.clone());
        }
        if let [head, constructor, _] = items.as_slice() {
            if term::reserved(head) == Some("as")
                && self
                    .symbols
                    .get(name(constructor)?)
                    .is_some_and(|s| matches!(s.kind, Kind::Constructor))
            {
                return Ok(constructor.clone());
            }
        }
        if let Some([underscore, is, constructor]) = items.first().and_then(term::list) {
            if term::reserved(underscore) == Some("_") && name(is)? == "is" {
                let tester = self
                    .testers
                    .get(name(constructor)?)
                    .ok_or("unknown tester")?;
                let mut result = items
                    .iter()
                    .map(|e| self.expression(e))
                    .collect::<Result<Vec<_>, _>>()?;
                result[0] = atom_like(&items[0], tester.clone());
                return Ok(SExpr {
                    span: expr.span.clone(),
                    kind: SExprKind::List(result),
                });
            }
        }
        if term::atom(&items[0]) == Some("to_real") && items.len() == 2 {
            return self.expression(&items[1]);
        }
        if term::atom(&items[0]) == Some("distinct") && items.len() > 3 {
            let mut conjunction = vec![atom_like(expr, "and".into())];
            for (position, left) in items[1..].iter().enumerate() {
                for right in &items[position + 2..] {
                    let equality = SExpr {
                        span: expr.span.clone(),
                        kind: SExprKind::List(vec![
                            atom_like(expr, "=".into()),
                            self.expression(left)?,
                            self.expression(right)?,
                        ]),
                    };
                    conjunction.push(SExpr {
                        span: expr.span.clone(),
                        kind: SExprKind::List(vec![atom_like(expr, "not".into()), equality]),
                    });
                }
            }
            return Ok(SExpr {
                span: expr.span.clone(),
                kind: SExprKind::List(conjunction),
            });
        }
        Ok(SExpr {
            span: expr.span.clone(),
            kind: SExprKind::List(
                items
                    .iter()
                    .map(|e| self.expression(e))
                    .collect::<Result<_, _>>()?,
            ),
        })
    }

    fn lower(&self, commands: &[&SExpr], mode: Mode) -> Result<Vec<SExpr>, String> {
        let mut result = String::new();
        for (n, signature) in &self.symbols {
            let arguments: Vec<_> = signature
                .arguments
                .iter()
                .map(|s| self.lower_ty(s, mode))
                .collect();
            result.push_str(&format!(
                "(declare-fun {} ({}) {})\n",
                quote(n),
                arguments.join(" "),
                self.lower_ty(&signature.result, mode)
            ));
        }
        let mut forms = parse(&result)?;
        for command in commands {
            let items = list(command)?;
            match items.first().and_then(term::reserved) {
                Some("assert") => forms.push(self.expression(command)?),
                Some("define-fun") => {
                    let [_, n, params, ty, body] = items else {
                        return Err("malformed definition".into());
                    };
                    let mut parameters = Vec::new();
                    for p in list(params)? {
                        let [n, ty] = list(p)? else {
                            return Err("malformed parameter".into());
                        };
                        parameters.push(format!(
                            "({} {})",
                            quote(name(n)?),
                            self.lower_ty(&self.ty(ty)?, mode)
                        ));
                    }
                    let mut lowered = parse(&format!(
                        "(define-fun {} ({}) {} true)",
                        quote(name(n)?),
                        parameters.join(" "),
                        self.lower_ty(&self.ty(ty)?, mode)
                    ))?
                    .remove(0);
                    let SExprKind::List(parts) = &mut lowered.kind else {
                        unreachable!()
                    };
                    parts[4] = self.expression(body)?;
                    forms.push(lowered);
                }
                Some(
                    "declare-fun" | "declare-const" | "declare-sort" | "declare-datatypes"
                    | "declare-datatype" | "define-sort",
                ) => {}
                _ => return Err("unsupported datatype combination command".into()),
            }
        }
        Ok(forms)
    }

    fn constrain(
        &self,
        commands: &[SExpr],
        script: &Script,
        control: &CheckControl,
    ) -> Result<Vec<SExpr>, String> {
        let mut used = HashSet::new();
        for command in commands {
            let mut pending = vec![command];
            while let Some(expr) = pending.pop() {
                match &expr.kind {
                    SExprKind::Atom(token) => {
                        used.insert(token.text.clone());
                    }
                    SExprKind::List(items) => pending.extend(items),
                }
            }
        }
        let mut prefix = "datatype!term!".to_owned();
        while used.iter().any(|name| name.starts_with(&prefix)) {
            prefix.push('!');
        }
        let mut names: Vec<String> = Vec::new();
        let mut ground = Vec::new();
        let mut sorts: Vec<Option<String>> = Vec::new();
        let mut definitions = String::new();
        for index in 0..script.arena.len() {
            control.poll().map_err(|e| format!("{e:?}"))?;
            let id = index as Id;
            let (body, sort) = match script.arena.node(id) {
                Node::Param(..) | Node::Fresh(_) => (None, None),
                Node::Var(name) => (
                    Some(quote(name)),
                    self.symbols
                        .get(name)
                        .and_then(|signature| match &signature.result {
                            Ty::Named(sort) => Some(sort.clone()),
                            _ => None,
                        }),
                ),
                Node::Number(number) => (
                    Some(model::print_value(
                        &Value::Number(number.clone()),
                        script.arena.sort(id),
                    )?),
                    None,
                ),
                Node::Bool(value) => (Some(value.to_string()), None),
                Node::App(head, arguments)
                    if arguments.iter().all(|&argument| ground[argument as usize]) =>
                {
                    let sort = self
                        .symbols
                        .get(head.as_str())
                        .and_then(|signature| match &signature.result {
                            Ty::Named(sort) => Some(sort.clone()),
                            _ => None,
                        })
                        .or_else(|| {
                            if head == "ite"
                                && arguments.len() == 3
                                && sorts[arguments[1] as usize] == sorts[arguments[2] as usize]
                            {
                                sorts[arguments[1] as usize].clone()
                            } else {
                                None
                            }
                        });
                    let head = if script.functions.contains_key(head.as_str()) {
                        quote(head)
                    } else {
                        head.to_string()
                    };
                    (
                        Some(application(
                            &head,
                            &arguments
                                .iter()
                                .map(|&argument| quote(&names[argument as usize]))
                                .collect::<Vec<_>>(),
                        )),
                        sort,
                    )
                }
                Node::App(..) => (None, None),
            };
            let name = format!("{prefix}{index}");
            if let Some(body) = &body {
                definitions.push_str(&format!(
                    "(define-fun {} () {} {body})\n",
                    quote(&name),
                    script.arena.sort(id).text()
                ));
            }
            names.push(name);
            ground.push(body.is_some());
            sorts.push(sort);
        }
        let mut assertions = String::new();
        for (index, sort) in sorts.iter().enumerate() {
            let Some(sort) = sort else {
                continue;
            };
            if !ground[index] {
                continue;
            }
            let constructors = &self.sorts[sort];
            if constructors.is_empty() {
                continue;
            }
            let value = quote(&names[index]);
            let tests: Vec<_> = constructors
                .iter()
                .map(|constructor| format!("({} {value})", quote(&self.testers[constructor])))
                .collect();
            let coverage = if tests.len() == 1 {
                tests[0].clone()
            } else {
                format!("(or {})", tests.join(" "))
            };
            assertions.push_str(&format!("(assert {coverage})\n"));
            for (position, test) in tests.iter().enumerate() {
                for previous in &tests[..position] {
                    assertions.push_str(&format!("(assert (not (and {test} {previous})))\n"));
                }
                if self.symbols[&constructors[position]].arguments.is_empty() {
                    assertions.push_str(&format!(
                        "(assert (=> {test} (= {value} {})))\n",
                        quote(&constructors[position])
                    ));
                }
            }
            let (constructor, arguments) = match script.arena.node(index as Id) {
                Node::Var(name) => (name.as_str(), &[][..]),
                Node::App(name, arguments) => (name.as_str(), arguments.as_slice()),
                _ => continue,
            };
            if !self
                .symbols
                .get(constructor)
                .is_some_and(|signature| matches!(signature.kind, Kind::Constructor))
            {
                continue;
            }
            for (candidate, test) in constructors.iter().zip(tests) {
                assertions.push_str(&format!(
                    "(assert {})\n",
                    if candidate == constructor {
                        test
                    } else {
                        format!("(not {test})")
                    }
                ));
            }
            for (selector, argument) in self.fields[constructor].iter().zip(arguments) {
                assertions.push_str(&format!(
                    "(assert (= ({} {value}) {}))\n",
                    quote(selector),
                    quote(&names[*argument as usize])
                ));
            }
        }
        let mut forms = commands.to_vec();
        forms.extend(parse(&definitions)?);
        forms.extend(parse(&assertions)?);
        Ok(forms)
    }
}

#[derive(Clone, Copy)]
enum Rounding {
    AwayFromZero,
    Floor,
    Ceil,
    Nearest,
}

fn round_value(value: &rug::Rational, strategy: Rounding) -> rug::Rational {
    match strategy {
        Rounding::AwayFromZero => {
            if *value > 0 {
                value.clone().ceil()
            } else {
                value.clone().floor()
            }
        }
        Rounding::Floor => value.clone().floor(),
        Rounding::Ceil => value.clone().ceil(),
        Rounding::Nearest => {
            if *value >= 0 {
                (value.clone() + rug::Rational::from((1, 2))).floor()
            } else {
                (value.clone() - rug::Rational::from((1, 2))).ceil()
            }
        }
    }
}

/// Round fractional `Int` constants (and `Int`-resulting function entries) of a
/// Real-relaxation candidate to integers. The caller must re-validate.
fn round_integer_constants(schema: &Schema, candidate: &mut model::Model, strategy: Rounding) {
    for (name, signature) in &schema.symbols {
        if signature.arguments.is_empty() && matches!(signature.result, Ty::Int) {
            if let Some(model::Value::Number(value)) = candidate.constants.get_mut(name) {
                if value.denom() != &1 {
                    *value = round_value(value, strategy);
                }
            }
        }
        if matches!(signature.result, Ty::Int) {
            if let Some(table) = candidate.functions.get_mut(name) {
                for (_, value) in &mut table.rows {
                    if let model::Value::Number(v) = value {
                        if v.denom() != &1 {
                            *v = round_value(v, strategy);
                        }
                    }
                }
                if let Some(model::Value::Number(v)) = &mut table.default {
                    if v.denom() != &1 {
                        *v = round_value(v, strategy);
                    }
                }
            }
        }
    }
}

pub(super) fn solve(
    commands: &[&SExpr],
    mode: Mode,
    control: &Rc<CheckControl>,
) -> Result<String, String> {
    let schema = Schema::read(commands)?;
    let lowered = schema.lower(commands, mode)?;
    let mut cache = if matches!(mode, Mode::BitVector) {
        term::ReadCache::mixed(false)
    } else {
        term::ReadCache::datatype(matches!(mode, Mode::Real))
    };
    let script = cache.read(std::slice::from_ref(&lowered))?;
    let lowered = schema.constrain(&lowered, &script, control)?;
    let mut script = cache.read(std::slice::from_ref(&lowered))?;
    if matches!(mode, Mode::Integer) {
        let refs = lowered.iter().collect::<Vec<_>>();
        if let Some(candidate) =
            super::refine::combination::predicate_candidate(&refs, &script, control)
        {
            #[cfg(test)]
            let candidate = tamper::apply(candidate);
            if let Ok(printed) = reconstruct(&schema, &candidate, control) {
                if super::judge::judge(commands, &printed).is_ok() {
                    control.poll().map_err(|e| format!("{e:?}"))?;
                    return Ok(printed);
                }
            }
        }
    }
    let candidate = if matches!(mode, Mode::BitVector) {
        let refs: Vec<_> = lowered.iter().collect();
        let printed = super::mixed::native(&refs, crate::query::Logic::QfUfBv, control)?
            .map_err(|_| "datatype candidate refuted without original evidence")?;
        sampled_model(&lowered, &script, &printed, control)?
    } else {
        match super::refine::solve(
            &mut script,
            matches!(mode, Mode::Real),
            matches!(mode, Mode::Nonlinear),
            crate::certify::UnsatEvidenceLevel::Lemma,
            control,
        ) {
            super::refine::Outcome::Sat(model) => model,
            super::refine::Outcome::Unsat(_) => {
                return Err("datatype candidate refuted without original evidence".into())
            }
            super::refine::Outcome::Unknown(reason) => return Err(reason),
        }
    };
    let printed = match reconstruct(&schema, &candidate, control) {
        Ok(p) => p,
        Err(e) if matches!(mode, Mode::Real) && e == "nonintegral reconstructed Int" => {
            // The Real relaxation may price an Int constant fractionally (e.g. 1/2,
            // which every `= 0` test reads as nonzero). Rounding to an integer is
            // only a candidate: it is returned solely if reconstruction and the
            // original judge accept it.
            for strategy in [
                Rounding::AwayFromZero,
                Rounding::Floor,
                Rounding::Ceil,
                Rounding::Nearest,
            ] {
                let mut repaired = candidate.clone();
                round_integer_constants(&schema, &mut repaired, strategy);
                if let Ok(printed) = reconstruct(&schema, &repaired, control) {
                    if super::judge::judge(commands, &printed).is_ok() {
                        control.poll().map_err(|e| format!("{e:?}"))?;
                        return Ok(printed);
                    }
                }
            }
            return Err(e);
        }
        Err(e) => return Err(e),
    };
    super::judge::judge(commands, &printed)
        .map_err(|e| format!("datatype model refused by original judge: {e}"))?;
    control.poll().map_err(|e| format!("{e:?}"))?;
    Ok(printed)
}

pub(super) fn free_sort_model(
    commands: &[&SExpr],
    real: bool,
    control: &Rc<CheckControl>,
) -> Result<super::PrintedModel, String> {
    let schema = Schema::read(commands)?;
    if schema.symbols.keys().any(|name| {
        super::boolean_arguments::theory_function(name, false)
            || super::boolean_arguments::theory_function(name, true)
    }) {
        return Err("theory function shadowing".into());
    }
    let mode = if real { Mode::Real } else { Mode::Integer };
    let printed = solve(commands, mode, control)?;
    let names = schema
        .symbols
        .iter()
        .filter(|(_, signature)| {
            matches!(signature.kind, Kind::Function) && signature.arguments.is_empty()
        })
        .map(|(name, _)| name.clone())
        .collect::<Vec<_>>();
    let terms = parse(
        &names
            .iter()
            .map(|name| quote(name))
            .collect::<Vec<_>>()
            .join(" "),
    )?;
    let syntax = terms
        .iter()
        .map(crate::reader::Syntax::from_tree)
        .collect::<Vec<_>>();
    let nodes = syntax
        .iter()
        .map(|syntax| syntax.root())
        .collect::<Vec<_>>();
    let constants = values(commands, &printed, &nodes, control)?;
    Ok((printed, names.into_iter().zip(constants).collect()))
}

pub(super) fn values(
    commands: &[&SExpr],
    printed: &str,
    terms: &[crate::reader::Node<'_>],
    control: &CheckControl,
) -> Result<Vec<String>, String> {
    let schema = Schema::read(commands)?;
    let candidate = Model::default();
    let reconstruction = Reconstruction {
        schema: &schema,
        candidate: &candidate,
        constructors: HashMap::new(),
        values: HashMap::new(),
        visiting: HashSet::new(),
        defaults: HashMap::new(),
        control,
    };
    let terms = terms.iter().map(|t| t.to_sexpr()).collect::<Vec<_>>();
    let values = super::judge::evaluate(commands, printed, &terms)?;
    let printed = values
        .iter()
        .map(|v| {
            let ty = match v {
                Value::Datatype(ctor, _) => schema
                    .symbols
                    .get(ctor)
                    .ok_or("unknown value constructor")?
                    .result
                    .clone(),
                Value::Uninterpreted(sort, _) => Ty::Named(sort.clone()),
                Value::Bool(_) => Ty::Bool,
                Value::Number(n) => {
                    if n.denom() == &1 {
                        Ty::Int
                    } else {
                        Ty::Real
                    }
                }
                Value::BitVec(_, width) => Ty::BitVec(*width),
                Value::Array(_) => return Err("array datatype values unsupported".into()),
            };
            reconstruction.print_value(v, &ty)
        })
        .collect::<Result<_, _>>()?;
    control.poll().map_err(|e| format!("{e:?}"))?;
    Ok(printed)
}

fn sampled_model(
    commands: &[SExpr],
    script: &Script,
    printed: &str,
    control: &CheckControl,
) -> Result<Model, String> {
    let mut queries = commands.to_vec();
    let mut names: Vec<String> = Vec::new();
    let mut ground = Vec::new();
    let mut used = HashSet::new();
    for command in commands {
        let mut pending = vec![command];
        while let Some(e) = pending.pop() {
            match &e.kind {
                SExprKind::Atom(t) => {
                    used.insert(t.text.clone());
                }
                SExprKind::List(items) => pending.extend(items),
            }
        }
    }
    let mut prefix = "datatype!value!".to_owned();
    while used.iter().any(|n| n.starts_with(&prefix)) {
        prefix.push('!');
    }
    for i in 0..script.arena.len() {
        control.poll().map_err(|e| format!("{e:?}"))?;
        let id = i as Id;
        let n = format!("{prefix}{i}");
        let body = match script.arena.node(id) {
            Node::Param(..) | Node::Fresh(_) => None,
            Node::Var(n) => Some(quote(n)),
            Node::Number(n) => Some(model::print_value(
                &Value::Number(n.clone()),
                script.arena.sort(id),
            )?),
            Node::Bool(b) => Some(b.to_string()),
            Node::App(head, args) if args.iter().all(|&a| ground[a as usize]) => {
                let head = if script.functions.contains_key(head.as_str()) {
                    quote(head)
                } else {
                    head.to_string()
                };
                Some(application(
                    &head,
                    &args
                        .iter()
                        .map(|&a| quote(&names[a as usize]))
                        .collect::<Vec<_>>(),
                ))
            }
            Node::App(..) => None,
        };
        ground.push(body.is_some());
        names.push(n.clone());
        if let Some(body) = body {
            queries.extend(parse(&format!(
                "(define-fun {} () {} {body})",
                quote(&n),
                script.arena.sort(id).text()
            ))?);
        }
    }
    let selected: Vec<_> = names
        .iter()
        .zip(&ground)
        .filter(|(_, g)| **g)
        .map(|(n, _)| parse(&quote(n)).map(|mut v| v.remove(0)))
        .collect::<Result<_, _>>()?;
    let refs: Vec<_> = queries.iter().collect();
    let values = super::judge::evaluate(&refs, printed, &selected)?;
    let mut values = values.into_iter();
    let nodes: Vec<_> = ground
        .iter()
        .map(|g| if *g { values.next() } else { None })
        .collect();
    let mut model = Model::default();
    for (n, _) in &script.constants {
        let id = script
            .arena
            .lookup(&Node::Var(n.clone()))
            .ok_or("missing constant")?;
        model.constants.insert(
            n.clone(),
            nodes[id as usize].clone().ok_or("missing constant value")?,
        );
    }
    for n in &script.function_order {
        model.functions.insert(n.clone(), Table::default());
    }
    for i in 0..script.arena.len() {
        if let Node::App(n, args) = script.arena.node(i as Id) {
            if let (Some(table), Some(result)) = (model.functions.get_mut(n.as_str()), &nodes[i]) {
                let args = args
                    .iter()
                    .map(|&a| nodes[a as usize].clone().ok_or("missing argument value"))
                    .collect::<Result<_, _>>()?;
                table.rows.push((args, result.clone()));
            }
        }
    }
    Ok(model)
}

struct Reconstruction<'a> {
    schema: &'a Schema,
    candidate: &'a Model,
    constructors: HashMap<(String, Value), (String, Vec<Value>)>,
    values: HashMap<(String, Value), Value>,
    visiting: HashSet<(String, Value)>,
    defaults: HashMap<String, Value>,
    control: &'a CheckControl,
}

impl Reconstruction<'_> {
    fn default(&mut self, ty: &Ty) -> Result<Value, String> {
        Ok(match ty {
            Ty::Bool => Value::Bool(false),
            Ty::Int | Ty::Real => Value::Number(0.into()),
            Ty::BitVec(w) => Value::BitVec(0.into(), *w),
            Ty::Array(..) => return Err("array model reconstruction is unavailable".into()),
            Ty::Named(n) => self
                .defaults
                .get(n)
                .cloned()
                .ok_or("datatype without finite default")?,
        })
    }

    fn value(&mut self, ty: &Ty, code: &Value) -> Result<Value, String> {
        self.control.poll().map_err(|e| format!("{e:?}"))?;
        let Ty::Named(n) = ty else {
            return match (ty, code) {
                (Ty::Int, Value::Number(v)) if v.denom() != &1 => {
                    Err("nonintegral reconstructed Int".into())
                }
                _ => Ok(code.clone()),
            };
        };
        let key = (n.clone(), code.clone());
        if let Some(v) = self.values.get(&key) {
            return Ok(v.clone());
        }
        if !self.visiting.insert(key.clone()) {
            return Err("cyclic datatype candidate".into());
        }
        let value = if self.schema.sorts[n].is_empty() {
            Value::Uninterpreted(n.clone(), format!("@datatype!{}", self.values.len()))
        } else if let Some((ctor, args)) = self.constructors.get(&key).cloned() {
            let signature = &self.schema.symbols[&ctor];
            let fields = args
                .iter()
                .zip(&signature.arguments)
                .map(|(a, t)| self.value(t, a))
                .collect::<Result<_, _>>()?;
            Value::Datatype(ctor, fields)
        } else {
            let constructors = &self.schema.sorts[n];
            let selected = constructors.iter().find(|constructor| {
                self.candidate
                    .functions
                    .get(&self.schema.testers[*constructor])
                    .is_some_and(|table| {
                        table
                            .rows
                            .iter()
                            .find(|(arguments, _)| {
                                arguments.as_slice() == std::slice::from_ref(code)
                            })
                            .map(|(_, value)| value)
                            .or(table.default.as_ref())
                            == Some(&Value::Bool(true))
                    })
            });
            let constructor = selected
                .or_else(|| {
                    let Value::Datatype(default, _) = &self.defaults[n] else {
                        return None;
                    };
                    constructors
                        .iter()
                        .find(|constructor| *constructor == default)
                })
                .ok_or("datatype without selected finite constructor")?
                .clone();
            let signature = &self.schema.symbols[&constructor];
            let selectors = &self.schema.fields[&constructor];
            let mut fields = Vec::new();
            for (selector, ty) in selectors.iter().zip(&signature.arguments) {
                let field = self
                    .candidate
                    .functions
                    .get(selector)
                    .and_then(|table| {
                        table.rows.iter().find(|(arguments, _)| {
                            arguments.as_slice() == std::slice::from_ref(code)
                        })
                    })
                    .map(|(_, value)| value.clone());
                fields.push(match field {
                    Some(code) => self.value(ty, &code)?,
                    None => self.default(ty)?,
                });
            }
            Value::Datatype(constructor, fields)
        };
        self.visiting.remove(&key);
        self.values.insert(key, value.clone());
        Ok(value)
    }

    fn print_value(&self, value: &Value, ty: &Ty) -> Result<String, String> {
        match (value, ty) {
            (Value::Datatype(ctor, fields), Ty::Named(sort)) => {
                let sig = self
                    .schema
                    .symbols
                    .get(ctor)
                    .ok_or("unknown model constructor")?;
                if sig.result != Ty::Named(sort.clone()) || fields.len() != sig.arguments.len() {
                    return Err("constructor type mismatch".into());
                }
                if fields.is_empty() {
                    return Ok(quote(ctor));
                }
                let fields = fields
                    .iter()
                    .zip(&sig.arguments)
                    .map(|(v, t)| self.print_value(v, t))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(format!("({} {})", quote(ctor), fields.join(" ")))
            }
            (Value::Uninterpreted(sort, element), Ty::Named(expected)) if sort == expected => {
                Ok(format!("(as {element} {})", quote(sort)))
            }
            (_, Ty::Bool) => model::print_value(value, &Sort::Bool),
            (_, Ty::Int) => model::print_value(value, &Sort::Int),
            (_, Ty::Real) => model::print_value(value, &Sort::Real),
            (_, Ty::BitVec(w)) => model::print_value(value, &Sort::BitVec(*w)),
            _ => Err("model value has another datatype sort".into()),
        }
    }
}

fn reconstruct(
    schema: &Schema,
    candidate: &Model,
    control: &CheckControl,
) -> Result<String, String> {
    let mut r = Reconstruction {
        schema,
        candidate,
        constructors: HashMap::new(),
        values: HashMap::new(),
        visiting: HashSet::new(),
        defaults: HashMap::new(),
        control,
    };
    for (sort, ctors) in &schema.sorts {
        if ctors.is_empty() {
            r.defaults.insert(
                sort.clone(),
                Value::Uninterpreted(
                    sort.clone(),
                    format!("@datatype!default{}", r.defaults.len()),
                ),
            );
        }
    }
    loop {
        let before = r.defaults.len();
        for (sort, ctors) in &schema.sorts {
            if r.defaults.contains_key(sort) {
                continue;
            }
            for ctor in ctors {
                let sig = &schema.symbols[ctor];
                if let Ok(fields) = sig
                    .arguments
                    .iter()
                    .map(|t| r.default(t))
                    .collect::<Result<_, _>>()
                {
                    r.defaults
                        .insert(sort.clone(), Value::Datatype(ctor.clone(), fields));
                    break;
                }
            }
        }
        if r.defaults.len() == schema.sorts.len() {
            break;
        }
        if r.defaults.len() == before {
            return Err("datatype has no finite default".into());
        }
    }
    for (ctor, sig) in &schema.symbols {
        if !matches!(sig.kind, Kind::Constructor) {
            continue;
        }
        let Ty::Named(sort) = &sig.result else {
            return Err("constructor result".into());
        };
        let rows = if sig.arguments.is_empty() {
            vec![(
                Vec::new(),
                candidate
                    .constants
                    .get(ctor)
                    .cloned()
                    .ok_or("constructor value missing")?,
            )]
        } else {
            candidate
                .functions
                .get(ctor)
                .ok_or("constructor table missing")?
                .rows
                .clone()
        };
        for (args, code) in rows {
            let key = (sort.clone(), code);
            if let Some(previous) = r.constructors.insert(key, (ctor.clone(), args.clone())) {
                if previous != (ctor.clone(), args) {
                    return Err("inconsistent datatype constructor candidate".into());
                }
            }
        }
    }
    let mut parameter_prefix = "datatype!argument!".to_owned();
    while schema
        .symbols
        .keys()
        .any(|n| n.starts_with(&parameter_prefix))
    {
        parameter_prefix.push('!');
    }
    let mut printed = String::from("(");
    for (n, sig) in &schema.symbols {
        if matches!(sig.kind, Kind::Constructor | Kind::Tester) {
            continue;
        }
        if sig.arguments.is_empty() {
            let code = candidate
                .constants
                .get(n)
                .ok_or("candidate constant missing")?;
            let value = r.value(&sig.result, code)?;
            printed.push_str(&format!(
                "\n (define-fun {} () {} {})",
                quote(n),
                sig.result.text(),
                r.print_value(&value, &sig.result)?
            ));
        } else {
            let table = candidate
                .functions
                .get(n)
                .ok_or("candidate function missing")?;
            let params: Vec<_> = (0..sig.arguments.len())
                .map(|i| format!("{parameter_prefix}{i}"))
                .collect();
            let mut seen = HashMap::new();
            let mut body = String::new();
            for (args, code) in &table.rows {
                let args: Vec<_> = args
                    .iter()
                    .zip(&sig.arguments)
                    .map(|(a, t)| r.value(t, a))
                    .collect::<Result<_, _>>()?;
                let value = r.value(&sig.result, code)?;
                if let Some(previous) = seen.insert(args.clone(), value.clone()) {
                    if previous != value {
                        return Err("reconstructed function is inconsistent".into());
                    }
                    continue;
                }
                let tests = args
                    .iter()
                    .zip(&sig.arguments)
                    .zip(&params)
                    .map(|((a, t), p)| r.print_value(a, t).map(|a| format!("(= {p} {a})")))
                    .collect::<Result<Vec<_>, _>>()?;
                let test = if tests.len() == 1 {
                    tests[0].clone()
                } else {
                    format!("(and {})", tests.join(" "))
                };
                body.push_str(&format!(
                    "(ite {test} {} ",
                    r.print_value(&value, &sig.result)?
                ));
            }
            let default = r.default(&sig.result)?;
            body.push_str(&r.print_value(&default, &sig.result)?);
            body.push_str(&")".repeat(seen.len()));
            let parameters = params
                .iter()
                .zip(&sig.arguments)
                .map(|(p, t)| format!("({p} {})", t.text()))
                .collect::<Vec<_>>()
                .join(" ");
            printed.push_str(&format!(
                "\n (define-fun {} ({parameters}) {} {body})",
                quote(n),
                sig.result.text()
            ));
        }
    }
    for table in &candidate.exceptional {
        printed.push_str(&format!("\n {}", table.definition()));
    }
    printed.push_str("\n)");
    Ok(printed)
}

#[cfg(test)]
mod tamper {
    use std::cell::Cell;

    use super::Model;

    type Tamper = fn(&mut Model);

    thread_local! {
        static TAMPER: Cell<Option<Tamper>> = const { Cell::new(None) };
    }

    pub(super) fn set(tamper: Option<Tamper>) {
        TAMPER.with(|slot| slot.set(tamper));
    }

    pub(super) fn apply(mut candidate: Model) -> Model {
        if let Some(tamper) = TAMPER.with(Cell::get) {
            tamper(&mut candidate);
        }
        candidate
    }
}

#[cfg(test)]
mod tests;
