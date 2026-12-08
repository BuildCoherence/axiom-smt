use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::check_control::CheckControl;
use crate::reader::{SExpr, SExprKind, TokenKind};

use super::{poll, Result};

// Bound stack use while expanding definitions and nested binders.
const MAX_DEPTH: usize = 176;

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum Sort {
    Bool,
    Int,
    Real,
    BitVec(u32),
    // Exponent and significand widths.
    Float(u32, u32),
    RoundingMode,
    Array(Box<Sort>, Box<Sort>),
    Declared(usize),
}

// The named floating-point sorts with their exponent and significand widths.
const FLOAT_SORTS: [(&str, u32, u32); 4] = [
    ("Float16", 5, 11),
    ("Float32", 8, 24),
    ("Float64", 11, 53),
    ("Float128", 15, 113),
];

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Signature {
    pub(super) arguments: Vec<Sort>,
    pub(super) result: Sort,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) enum Operator {
    Bool(bool),
    Core(String),
    Declared(usize),
    Tester(usize),
    Theory(String, Vec<u32>),
    Literal(String),
    Bound(usize),
    Quantifier(bool, Vec<(usize, Sort)>),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(super) struct Term {
    pub(super) operator: Operator,
    pub(super) arguments: Vec<usize>,
    pub(super) sort: Sort,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Assertion {
    pub(super) occurrence: (usize, usize),
    pub(super) name: Option<String>,
    pub(super) root: usize,
}

pub(super) struct Snapshot {
    pub(super) owner: Rc<()>,
    pub(super) revision: u64,
    pub(super) terms: Vec<Term>,
    pub(super) declarations: Vec<Signature>,
    pub(super) constructors: HashSet<usize>,
    pub(super) assertions: Vec<Assertion>,
}

#[derive(Clone)]
enum Symbol {
    Declared(usize),
    Value(usize),
    Definition(Rc<Definition>),
}

struct Definition {
    parameters: Vec<(String, Sort)>,
    result: Sort,
    body: SExpr,
    symbols: HashMap<String, Symbol>,
}

struct Reader<'a> {
    snapshot: Snapshot,
    symbols: HashMap<String, Symbol>,
    sorts: HashMap<String, Sort>,
    index: HashMap<Term, usize>,
    next_sort: usize,
    next_binder: usize,
    real_numerals: bool,
    // Floating-point sorts and operators are read only in a floating-point logic.
    floating: bool,
    control: &'a CheckControl,
}

fn symbol(form: &SExpr) -> Result<&str> {
    match &form.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::QuotedSymbol
            ) =>
        {
            Ok(&token.text)
        }
        _ => Err("expected a symbol".into()),
    }
}

fn word(form: &SExpr) -> Result<&str> {
    match &form.kind {
        SExprKind::Atom(token)
            if matches!(
                token.kind,
                TokenKind::SimpleSymbol | TokenKind::Reserved | TokenKind::Keyword
            ) =>
        {
            Ok(&token.text)
        }
        _ => Err("expected an unquoted word".into()),
    }
}

fn user_symbol(form: &SExpr) -> Result<&str> {
    let name = symbol(form)?;
    if matches!(&form.kind, SExprKind::Atom(token) if token.kind == TokenKind::QuotedSymbol)
        || !builtin(name)
    {
        Ok(name)
    } else {
        Err("unquoted theory symbol".into())
    }
}

fn builtin(name: &str) -> bool {
    matches!(
        name,
        "true"
            | "false"
            | "and"
            | "or"
            | "not"
            | "xor"
            | "=>"
            | "="
            | "distinct"
            | "ite"
            | "+"
            | "*"
            | "-"
            | "<"
            | ">"
            | "<="
            | ">="
            | "/"
            | "div"
            | "mod"
            | "abs"
            | "to_real"
            | "to_int"
            | "is_int"
            | "ubv_to_int"
            | "int_to_bv"
            | "divisible"
            | "select"
            | "store"
            | "concat"
            | "extract"
            | "zero_extend"
            | "sign_extend"
            | "repeat"
            | "rotate_left"
            | "rotate_right"
            | "bvnot"
            | "bvneg"
            | "bvand"
            | "bvor"
            | "bvxor"
            | "bvnand"
            | "bvnor"
            | "bvxnor"
            | "bvadd"
            | "bvsub"
            | "bvmul"
            | "bvudiv"
            | "bvurem"
            | "bvsdiv"
            | "bvsrem"
            | "bvsmod"
            | "bvshl"
            | "bvlshr"
            | "bvashr"
            | "bvult"
            | "bvule"
            | "bvugt"
            | "bvuge"
            | "bvslt"
            | "bvsle"
            | "bvsgt"
            | "bvsge"
    )
}

fn list(form: &SExpr) -> Result<&[SExpr]> {
    match &form.kind {
        SExprKind::List(items) => Ok(items),
        _ => Err("expected a list".into()),
    }
}

fn numeral(form: &SExpr) -> Result<u32> {
    match &form.kind {
        SExprKind::Atom(token) if token.kind == TokenKind::Numeral => {
            token.text.parse().map_err(|_| "index capacity".into())
        }
        _ => Err("expected a numeral index".into()),
    }
}

pub(super) fn capture(
    owner: Rc<()>,
    revision: u64,
    logic: &str,
    levels: &[Vec<SExpr>],
    control: &CheckControl,
) -> Result<Snapshot> {
    poll(control)?;
    let mut reader = Reader {
        snapshot: Snapshot {
            owner,
            revision,
            terms: Vec::new(),
            declarations: Vec::new(),
            constructors: HashSet::new(),
            assertions: Vec::new(),
        },
        symbols: HashMap::new(),
        sorts: HashMap::from([
            ("Bool".into(), Sort::Bool),
            ("Int".into(), Sort::Int),
            ("Real".into(), Sort::Real),
        ]),
        index: HashMap::new(),
        next_sort: 0,
        next_binder: 0,
        real_numerals: logic.contains('R') && !logic.contains('I'),
        floating: logic.contains("FP"),
        control,
    };
    if reader.floating {
        for (name, exponent, significand) in FLOAT_SORTS {
            reader
                .sorts
                .insert(name.into(), Sort::Float(exponent, significand));
        }
        reader
            .sorts
            .insert("RoundingMode".into(), Sort::RoundingMode);
    }
    for (level, commands) in levels.iter().enumerate() {
        for (ordinal, command) in commands.iter().enumerate() {
            poll(control)?;
            reader.command(command, (level, ordinal))?;
        }
    }
    Ok(reader.snapshot)
}

impl Reader<'_> {
    fn sort(&self, form: &SExpr, depth: usize) -> Result<Sort> {
        poll(self.control)?;
        if depth > MAX_DEPTH {
            return Err("sort depth exceeded".into());
        }
        if let Ok(name) = symbol(form) {
            return self
                .sorts
                .get(name)
                .cloned()
                .ok_or_else(|| format!("unknown sort {name}"));
        }
        match list(form)? {
            [head, index, element] if word(head)? == "Array" => Ok(Sort::Array(
                Box::new(self.sort(index, depth + 1)?),
                Box::new(self.sort(element, depth + 1)?),
            )),
            [head, name, width] if word(head)? == "_" && word(name)? == "BitVec" => {
                let width = numeral(width)?;
                if width == 0 {
                    return Err("zero bit-vector width".into());
                }
                Ok(Sort::BitVec(width))
            }
            [head, name, exponent, significand]
                if self.floating && word(head)? == "_" && word(name)? == "FloatingPoint" =>
            {
                float_format(numeral(exponent)?, numeral(significand)?)
                    .ok_or_else(|| "floating-point format".into())
            }
            _ => Err("unsupported sort".into()),
        }
    }

    fn intern(&mut self, term: Term) -> Result<usize> {
        poll(self.control)?;
        if let Some(&id) = self.index.get(&term) {
            return Ok(id);
        }
        let id = self.snapshot.terms.len();
        self.index.insert(term.clone(), id);
        self.snapshot.terms.push(term);
        Ok(id)
    }

    fn intern_application(&mut self, term: Term) -> Result<usize> {
        if let Operator::Core(name) = &term.operator {
            let arguments = &term.arguments;
            if arguments.len() > 2 {
                match name.as_str() {
                    "=>" => {
                        let mut operands = arguments.iter().rev();
                        let mut result = *operands.next().ok_or("missing implication operand")?;
                        for &left in operands {
                            result = self.intern(Term {
                                operator: term.operator.clone(),
                                arguments: vec![left, result],
                                sort: Sort::Bool,
                            })?;
                        }
                        return Ok(result);
                    }
                    "xor" => {
                        let mut operands = arguments.iter();
                        let mut result = *operands.next().ok_or("missing xor operand")?;
                        for &right in operands {
                            result = self.intern(Term {
                                operator: term.operator.clone(),
                                arguments: vec![result, right],
                                sort: Sort::Bool,
                            })?;
                        }
                        return Ok(result);
                    }
                    "=" => {
                        let mut pairs = Vec::new();
                        for pair in arguments.windows(2) {
                            pairs.push(self.intern(Term {
                                operator: term.operator.clone(),
                                arguments: pair.to_vec(),
                                sort: Sort::Bool,
                            })?);
                        }
                        return self.intern(Term {
                            operator: Operator::Core("and".into()),
                            arguments: pairs,
                            sort: Sort::Bool,
                        });
                    }
                    _ => {}
                }
            }
        }
        self.intern(term)
    }

    fn available(&self, name: &str) -> Result<()> {
        if self.symbols.contains_key(name) {
            return Err(format!("duplicate symbol {name}"));
        }
        Ok(())
    }

    fn declare(&mut self, name: &str, arguments: Vec<Sort>, result: Sort) -> Result<()> {
        self.available(name)?;
        let id = self.snapshot.declarations.len();
        self.snapshot
            .declarations
            .push(Signature { arguments, result });
        self.symbols.insert(name.into(), Symbol::Declared(id));
        Ok(())
    }

    fn declared_sort(&mut self, name: &str) -> Result<()> {
        if self.sorts.contains_key(name) {
            return Err("duplicate sort".into());
        }
        let id = self.next_sort;
        self.next_sort += 1;
        self.sorts.insert(name.into(), Sort::Declared(id));
        Ok(())
    }

    fn command(&mut self, form: &SExpr, occurrence: (usize, usize)) -> Result<()> {
        let fields = list(form)?;
        let Some(head) = fields.first() else {
            return Err("empty command".into());
        };
        match (word(head)?, &fields[1..]) {
            ("declare-sort", [name, arity]) if numeral(arity)? == 0 => {
                self.declared_sort(symbol(name)?)
            }
            ("define-sort", [name, parameters, value]) if list(parameters)?.is_empty() => {
                let name = symbol(name)?;
                if self.sorts.contains_key(name) {
                    return Err("duplicate sort alias".into());
                }
                let sort = self.sort(value, 0)?;
                self.sorts.insert(name.into(), sort);
                Ok(())
            }
            ("declare-const", [name, result]) => {
                self.declare(user_symbol(name)?, Vec::new(), self.sort(result, 0)?)
            }
            ("declare-fun", [name, arguments, result]) => {
                let arguments = list(arguments)?
                    .iter()
                    .map(|a| self.sort(a, 0))
                    .collect::<Result<Vec<_>>>()?;
                self.declare(user_symbol(name)?, arguments, self.sort(result, 0)?)
            }
            ("declare-datatype", [name, body]) => {
                self.declared_sort(symbol(name)?)?;
                self.datatype(self.sort(name, 0)?, body)
            }
            ("declare-datatypes", [names, bodies]) => {
                let names = list(names)?;
                let bodies = list(bodies)?;
                if names.len() != bodies.len() {
                    return Err("datatype count mismatch".into());
                }
                let mut sorts = Vec::new();
                for name in names {
                    let [name, arity] = list(name)? else {
                        return Err("malformed datatype sort".into());
                    };
                    if numeral(arity)? != 0 {
                        return Err("parametric datatype".into());
                    }
                    self.declared_sort(symbol(name)?)?;
                    sorts.push(self.sort(name, 0)?);
                }
                for (sort, body) in sorts.into_iter().zip(bodies) {
                    self.datatype(sort, body)?;
                }
                Ok(())
            }
            ("define-fun", [name, parameters, result, body]) => {
                let name = user_symbol(name)?;
                self.available(name)?;
                let parameters = self.parameters(parameters)?;
                let result = self.sort(result, 0)?;
                let mut environment = HashMap::new();
                for (name, sort) in &parameters {
                    let id = self.bound(sort.clone())?;
                    environment.insert(name.clone(), id);
                }
                let symbols = self.symbols.clone();
                self.term(body, &environment, &symbols, Some(&result), 0)?;
                self.symbols.insert(
                    name.into(),
                    Symbol::Definition(Rc::new(Definition {
                        parameters,
                        result,
                        body: body.clone(),
                        symbols,
                    })),
                );
                Ok(())
            }
            ("assert", [body]) => {
                let root = self.term(
                    body,
                    &HashMap::new(),
                    &self.symbols.clone(),
                    Some(&Sort::Bool),
                    0,
                )?;
                let name = self.named(body)?;
                if let Some(name) = &name {
                    self.available(name)?;
                    self.symbols.insert(name.clone(), Symbol::Value(root));
                }
                self.snapshot.assertions.push(Assertion {
                    occurrence,
                    name,
                    root,
                });
                Ok(())
            }
            _ => Err(format!("unsupported equality command {}", word(head)?)),
        }
    }

    fn named(&self, body: &SExpr) -> Result<Option<String>> {
        let Ok(fields) = list(body) else {
            return Ok(None);
        };
        if fields.first().and_then(|f| word(f).ok()) != Some("!") {
            return Ok(None);
        }
        let mut name = None;
        let mut attributes = fields.get(2..).ok_or("malformed annotation")?.iter();
        while let Some(key) = attributes.next() {
            let value = attributes.next().ok_or("missing annotation value")?;
            if word(key)? == ":named" {
                if name.is_some() {
                    return Err("duplicate assertion name".into());
                }
                name = Some(user_symbol(value)?.to_owned());
            }
        }
        Ok(name)
    }

    fn datatype(&mut self, sort: Sort, body: &SExpr) -> Result<()> {
        for constructor in list(body)? {
            let fields = list(constructor)?;
            let name = user_symbol(fields.first().ok_or("empty constructor")?)?;
            let mut arguments = Vec::new();
            let mut selectors = Vec::new();
            for field in &fields[1..] {
                let [name, value] = list(field)? else {
                    return Err("malformed selector".into());
                };
                let result = self.sort(value, 0)?;
                arguments.push(result.clone());
                selectors.push((user_symbol(name)?.to_owned(), result));
            }
            self.declare(name, arguments, sort.clone())?;
            self.snapshot
                .constructors
                .insert(self.snapshot.declarations.len() - 1);
            for (name, result) in selectors {
                self.declare(&name, vec![sort.clone()], result)?;
            }
        }
        Ok(())
    }

    fn parameters(&self, form: &SExpr) -> Result<Vec<(String, Sort)>> {
        let mut names = HashSet::new();
        list(form)?
            .iter()
            .map(|parameter| {
                let [name, sort] = list(parameter)? else {
                    return Err("malformed binder".into());
                };
                let name = user_symbol(name)?.to_owned();
                if !names.insert(name.clone()) {
                    return Err("duplicate binder".into());
                }
                Ok((name, self.sort(sort, 0)?))
            })
            .collect()
    }

    fn bound(&mut self, sort: Sort) -> Result<usize> {
        let id = self.next_binder;
        self.next_binder += 1;
        self.intern(Term {
            operator: Operator::Bound(id),
            arguments: Vec::new(),
            sort,
        })
    }

    fn hint(
        &self,
        form: &SExpr,
        environment: &HashMap<String, usize>,
        symbols: &HashMap<String, Symbol>,
    ) -> Option<Sort> {
        self.hint_at(form, environment, symbols, 0)
    }

    fn hint_at(
        &self,
        form: &SExpr,
        environment: &HashMap<String, usize>,
        symbols: &HashMap<String, Symbol>,
        depth: usize,
    ) -> Option<Sort> {
        if depth > MAX_DEPTH {
            return None;
        }
        if let SExprKind::Atom(token) = &form.kind {
            if token.kind == TokenKind::Decimal {
                return Some(Sort::Real);
            }
        }
        if word(form).is_ok_and(|name| matches!(name, "true" | "false")) {
            return Some(Sort::Bool);
        }
        if let Ok(name) = user_symbol(form) {
            if let Some(&id) = environment.get(name) {
                return Some(self.snapshot.terms[id].sort.clone());
            }
            return match symbols.get(name)? {
                Symbol::Declared(id) => Some(self.snapshot.declarations[*id].result.clone()),
                Symbol::Value(id) => Some(self.snapshot.terms[*id].sort.clone()),
                Symbol::Definition(definition) => Some(definition.result.clone()),
            };
        }
        let fields = list(form).ok()?;
        let head = fields.first()?;
        let args = &fields[1..];
        if let Some(symbol) = user_symbol(head).ok().and_then(|name| symbols.get(name)) {
            return match symbol {
                Symbol::Declared(id) => Some(self.snapshot.declarations[*id].result.clone()),
                Symbol::Value(id) => Some(self.snapshot.terms[*id].sort.clone()),
                Symbol::Definition(definition) => Some(definition.result.clone()),
            };
        }
        match word(head).ok()? {
            "to_real" | "/" => Some(Sort::Real),
            "to_int" | "div" | "mod" | "abs" | "ubv_to_int" => Some(Sort::Int),
            "=" | "distinct" | "and" | "or" | "not" | "xor" | "=>" | "forall" | "exists" | "<"
            | ">" | "<=" | ">=" | "is_int" => Some(Sort::Bool),
            "!" | "store" => self.hint_at(args.first()?, environment, symbols, depth + 1),
            "select" => match self.hint_at(args.first()?, environment, symbols, depth + 1)? {
                Sort::Array(_, element) => Some(*element),
                _ => None,
            },
            "+" | "-" | "*" | "ite" => {
                let args = if word(head).ok()? == "ite" {
                    args.get(1..)?
                } else {
                    args
                };
                let hints = args
                    .iter()
                    .filter_map(|a| self.hint_at(a, environment, symbols, depth + 1))
                    .collect::<Vec<_>>();
                if hints.contains(&Sort::Real) {
                    Some(Sort::Real)
                } else {
                    hints.into_iter().next()
                }
            }
            _ => None,
        }
    }

    fn term(
        &mut self,
        form: &SExpr,
        environment: &HashMap<String, usize>,
        symbols: &HashMap<String, Symbol>,
        expected: Option<&Sort>,
        depth: usize,
    ) -> Result<usize> {
        poll(self.control)?;
        if depth > MAX_DEPTH {
            return Err("term expansion depth exceeded".into());
        }
        let id = self.raw(form, environment, symbols, expected, depth + 1)?;
        let sort = &self.snapshot.terms[id].sort;
        if expected.is_some_and(|expected| expected != sort) {
            if sort == &Sort::Int && expected == Some(&Sort::Real) {
                return self.intern(Term {
                    operator: Operator::Theory("to_real".into(), Vec::new()),
                    arguments: vec![id],
                    sort: Sort::Real,
                });
            }
            return Err("term sort mismatch".into());
        }
        Ok(id)
    }

    fn raw(
        &mut self,
        form: &SExpr,
        environment: &HashMap<String, usize>,
        symbols: &HashMap<String, Symbol>,
        expected: Option<&Sort>,
        depth: usize,
    ) -> Result<usize> {
        if let SExprKind::Atom(token) = &form.kind {
            if let Ok(name) = user_symbol(form) {
                if let Some(&id) = environment.get(name) {
                    return Ok(id);
                }
                if let Some(symbol) = symbols.get(name) {
                    return self.apply(symbol, &[], environment, symbols, depth);
                }
            }
            if self.floating && token.kind == TokenKind::SimpleSymbol {
                if let Some(id) = self.rounding_constant(&token.text)? {
                    return Ok(id);
                }
            }
            let (operator, sort) = match token.kind {
                TokenKind::Numeral | TokenKind::Decimal => (
                    Operator::Literal(token.text.clone()),
                    if token.kind == TokenKind::Decimal
                        || expected == Some(&Sort::Real)
                        || (self.real_numerals && expected != Some(&Sort::Int))
                    {
                        Sort::Real
                    } else {
                        Sort::Int
                    },
                ),
                TokenKind::Binary | TokenKind::Hexadecimal => {
                    let factor = if token.kind == TokenKind::Binary {
                        1
                    } else {
                        4
                    };
                    let width = u32::try_from(token.text.len().saturating_sub(2))
                        .ok()
                        .and_then(|w| w.checked_mul(factor))
                        .ok_or("literal width capacity")?;
                    (Operator::Literal(token.text.clone()), Sort::BitVec(width))
                }
                TokenKind::SimpleSymbol if matches!(token.text.as_str(), "true" | "false") => {
                    (Operator::Bool(token.text == "true"), Sort::Bool)
                }
                _ => return Err(format!("unknown equality symbol {}", token.text)),
            };
            return self.intern(Term {
                operator,
                arguments: Vec::new(),
                sort,
            });
        }
        let fields = list(form)?;
        let head = fields.first().ok_or("empty term")?;
        let args = &fields[1..];
        if let Ok(qualified) = list(head) {
            match qualified {
                [keyword, tester, constructor]
                    if word(keyword)? == "_" && word(tester)? == "is" =>
                {
                    let Some(Symbol::Declared(id)) = symbols.get(user_symbol(constructor)?) else {
                        return Err("unknown tester constructor".into());
                    };
                    if !self.snapshot.constructors.contains(id) || args.len() != 1 {
                        return Err("tester signature".into());
                    }
                    let sort = self.snapshot.declarations[*id].result.clone();
                    let argument = self.term(&args[0], environment, symbols, Some(&sort), depth)?;
                    return self.intern(Term {
                        operator: Operator::Tester(*id),
                        arguments: vec![argument],
                        sort: Sort::Bool,
                    });
                }
                [keyword, name, sort] if word(keyword)? == "as" && word(name)? == "const" => {
                    let sort = self.sort(sort, 0)?;
                    let Sort::Array(_, element) = &sort else {
                        return Err("constant array sort".into());
                    };
                    let [argument] = args else {
                        return Err("constant array arity".into());
                    };
                    let argument =
                        self.term(argument, environment, symbols, Some(element), depth)?;
                    return self.intern(Term {
                        operator: Operator::Theory("const-array".into(), Vec::new()),
                        arguments: vec![argument],
                        sort,
                    });
                }
                _ => {}
            }
        }
        if let Ok(name) = word(head) {
            match (name, args) {
                ("_", [value, width]) if word(value)?.starts_with("bv") => {
                    let value = word(value)?;
                    if value.len() == 2 || !value[2..].bytes().all(|c| c.is_ascii_digit()) {
                        return Err("bit-vector literal".into());
                    }
                    let width = numeral(width)?;
                    if width == 0 {
                        return Err("zero bit-vector width".into());
                    }
                    return self.intern(Term {
                        operator: Operator::Literal(value.to_owned()),
                        arguments: Vec::new(),
                        sort: Sort::BitVec(width),
                    });
                }
                ("_", [value, exponent, significand])
                    if self.floating
                        && matches!(word(value)?, "+zero" | "-zero" | "+oo" | "-oo" | "NaN") =>
                {
                    return self.special_value(value, exponent, significand);
                }
                ("!", [body, ..]) => {
                    self.named(form)?;
                    return self.term(body, environment, symbols, expected, depth);
                }
                ("let", [bindings, body]) => {
                    let mut inner = environment.clone();
                    let mut names = HashSet::new();
                    for binding in list(bindings)? {
                        let [name, value] = list(binding)? else {
                            return Err("malformed let binding".into());
                        };
                        let name = user_symbol(name)?.to_owned();
                        if !names.insert(name.clone()) {
                            return Err("duplicate let binding".into());
                        }
                        let value = self.term(value, environment, symbols, None, depth)?;
                        inner.insert(name, value);
                    }
                    return self.term(body, &inner, symbols, expected, depth);
                }
                ("forall" | "exists", [binders, body]) => {
                    let parameters = self.parameters(binders)?;
                    if parameters.is_empty() {
                        return Err("empty quantifier".into());
                    }
                    let mut inner = environment.clone();
                    let mut binders = Vec::new();
                    for (name, sort) in parameters {
                        let id = self.bound(sort.clone())?;
                        let Operator::Bound(binder) = self.snapshot.terms[id].operator else {
                            unreachable!()
                        };
                        binders.push((binder, sort));
                        inner.insert(name, id);
                    }
                    let body = self.term(body, &inner, symbols, Some(&Sort::Bool), depth)?;
                    return self.intern(Term {
                        operator: Operator::Quantifier(name == "forall", binders),
                        arguments: vec![body],
                        sort: Sort::Bool,
                    });
                }
                ("as", [value, sort]) => {
                    return self.term(
                        value,
                        environment,
                        symbols,
                        Some(&self.sort(sort, 0)?),
                        depth,
                    )
                }
                _ => {}
            }
            if matches!(name, "select" | "store") {
                let required = if name == "select" { 2 } else { 3 };
                if args.len() != required {
                    return Err("array operation arity".into());
                }
                let array = self.term(&args[0], environment, symbols, None, depth)?;
                let sort = self.snapshot.terms[array].sort.clone();
                let Sort::Array(index, element) = &sort else {
                    return Err("array operand sort".into());
                };
                let index = self.term(&args[1], environment, symbols, Some(index), depth)?;
                let mut arguments = vec![array, index];
                let result = if name == "store" {
                    arguments.push(self.term(
                        &args[2],
                        environment,
                        symbols,
                        Some(element),
                        depth,
                    )?);
                    sort
                } else {
                    *element.clone()
                };
                return self.intern(Term {
                    operator: Operator::Theory(name.to_owned(), Vec::new()),
                    arguments,
                    sort: result,
                });
            }
        }
        if let Some(symbol) = user_symbol(head).ok().and_then(|name| symbols.get(name)) {
            return self.apply(symbol, args, environment, symbols, depth);
        }
        let (name, indices) = if let Ok(name) = word(head) {
            (name.to_owned(), Vec::new())
        } else {
            let [underscore, name, indices @ ..] = list(head)? else {
                return Err("malformed indexed operator".into());
            };
            if word(underscore)? != "_" {
                return Err("unsupported qualified operator".into());
            }
            (
                word(name)?.to_owned(),
                indices.iter().map(numeral).collect::<Result<Vec<_>>>()?,
            )
        };
        let common_hint = args
            .iter()
            .filter_map(|a| self.hint(a, environment, symbols))
            .find(|s| *s == Sort::Real)
            .or_else(|| args.iter().find_map(|a| self.hint(a, environment, symbols)));
        let common = common_hint.clone().unwrap_or(if self.real_numerals {
            Sort::Real
        } else {
            Sort::Int
        });
        let operand = match name.as_str() {
            "and" | "or" | "not" | "xor" | "=>" => Some(Sort::Bool),
            "=" | "distinct" => common_hint,
            "<" | ">" | "<=" | ">=" => Some(common.clone()),
            "+" | "-" | "*" => Some(match expected {
                Some(sort @ (Sort::Int | Sort::Real)) => sort.clone(),
                _ => common.clone(),
            }),
            "div" | "mod" | "abs" | "to_real" | "divisible" | "int_to_bv" => Some(Sort::Int),
            "/" | "to_int" | "is_int" => Some(Sort::Real),
            _ => None,
        };
        let branch_sort = if name == "ite" {
            expected.cloned().or_else(|| {
                let hints = args
                    .iter()
                    .skip(1)
                    .filter_map(|a| self.hint(a, environment, symbols))
                    .collect::<Vec<_>>();
                if hints.contains(&Sort::Real) {
                    Some(Sort::Real)
                } else {
                    hints.into_iter().next()
                }
            })
        } else {
            None
        };
        let mut arguments = Vec::new();
        for (index, argument) in args.iter().enumerate() {
            let expected = if name == "ite" && index == 0 {
                Some(&Sort::Bool)
            } else if name == "ite" {
                branch_sort.as_ref()
            } else {
                operand.as_ref()
            };
            arguments.push(self.term(argument, environment, symbols, expected, depth)?);
        }
        let sorts = arguments
            .iter()
            .map(|&id| self.snapshot.terms[id].sort.clone())
            .collect::<Vec<_>>();
        if !self.floating && floating_operator(&name) {
            return Err("floating-point operator outside a floating-point logic".into());
        }
        let (core, sort) = signature(&name, &indices, &sorts)?;
        let operator = if core {
            Operator::Core(name)
        } else {
            Operator::Theory(name, indices)
        };
        self.intern_application(Term {
            operator,
            arguments,
            sort,
        })
    }

    // The floating-point leaves stay out of `raw`, whose frame bounds definition recursion.
    fn rounding_constant(&mut self, name: &str) -> Result<Option<usize>> {
        let Some(mode) = rounding_mode(name) else {
            return Ok(None);
        };
        self.intern(Term {
            operator: Operator::Theory(mode.into(), Vec::new()),
            arguments: Vec::new(),
            sort: Sort::RoundingMode,
        })
        .map(Some)
    }

    fn special_value(
        &mut self,
        value: &SExpr,
        exponent: &SExpr,
        significand: &SExpr,
    ) -> Result<usize> {
        let name = word(value)?;
        let indices = vec![numeral(exponent)?, numeral(significand)?];
        let (_, sort) = signature(name, &indices, &[])?;
        self.intern(Term {
            operator: Operator::Theory(name.to_owned(), indices),
            arguments: Vec::new(),
            sort,
        })
    }

    fn apply(
        &mut self,
        symbol: &Symbol,
        args: &[SExpr],
        environment: &HashMap<String, usize>,
        symbols: &HashMap<String, Symbol>,
        depth: usize,
    ) -> Result<usize> {
        let (parameters, result) = match symbol {
            Symbol::Value(id) => {
                return if args.is_empty() {
                    Ok(*id)
                } else {
                    Err("value applied as function".into())
                }
            }
            Symbol::Declared(id) => {
                let signature = &self.snapshot.declarations[*id];
                (signature.arguments.clone(), signature.result.clone())
            }
            Symbol::Definition(definition) => (
                definition
                    .parameters
                    .iter()
                    .map(|(_, s)| s.clone())
                    .collect(),
                definition.result.clone(),
            ),
        };
        if args.len() != parameters.len() {
            return Err("application arity mismatch".into());
        }
        let arguments = args
            .iter()
            .zip(&parameters)
            .map(|(a, s)| self.term(a, environment, symbols, Some(s), depth))
            .collect::<Result<Vec<_>>>()?;
        match symbol {
            Symbol::Declared(id) => self.intern(Term {
                operator: Operator::Declared(*id),
                arguments,
                sort: result,
            }),
            Symbol::Definition(definition) => {
                let inner = definition
                    .parameters
                    .iter()
                    .zip(arguments)
                    .map(|((name, _), id)| (name.clone(), id))
                    .collect();
                self.term(
                    &definition.body,
                    &inner,
                    &definition.symbols,
                    Some(&result),
                    depth,
                )
            }
            Symbol::Value(_) => unreachable!(),
        }
    }
}

fn float_format(exponent: u32, significand: u32) -> Option<Sort> {
    (exponent > 1 && significand > 1).then_some(Sort::Float(exponent, significand))
}

/// The canonical name of a rounding-mode constant.
fn rounding_mode(name: &str) -> Option<&'static str> {
    Some(match name {
        "RNE" | "roundNearestTiesToEven" => "RNE",
        "RNA" | "roundNearestTiesToAway" => "RNA",
        "RTP" | "roundTowardPositive" => "RTP",
        "RTN" | "roundTowardNegative" => "RTN",
        "RTZ" | "roundTowardZero" => "RTZ",
        _ => return None,
    })
}

fn floating_operator(name: &str) -> bool {
    name.starts_with("fp.")
        || rounding_mode(name).is_some()
        || matches!(
            name,
            "fp" | "to_fp" | "to_fp_unsigned" | "+zero" | "-zero" | "+oo" | "-oo" | "NaN"
        )
}

/// The result sort of a floating-point operator. The abstraction keeps every one of them
/// uninterpreted, so a refutation never depends on floating-point semantics.
fn float_signature(name: &str, indices: &[u32], arguments: &[Sort]) -> Option<Sort> {
    use Sort::*;
    let float = |sort: &Sort| matches!(sort, Float(..));
    let uniform = |sorts: &[Sort]| {
        sorts
            .first()
            .is_some_and(|first| float(first) && sorts.iter().all(|s| s == first))
    };
    match (name, indices, arguments) {
        (mode, [], []) if rounding_mode(mode) == Some(mode) => Some(RoundingMode),
        ("+zero" | "-zero" | "+oo" | "-oo" | "NaN", [exponent, significand], []) => {
            float_format(*exponent, *significand)
        }
        ("fp", [], [BitVec(1), BitVec(exponent), BitVec(trailing)]) => {
            float_format(*exponent, trailing.checked_add(1)?)
        }
        ("fp.abs" | "fp.neg", [], [x]) if float(x) => Some(x.clone()),
        ("fp.rem" | "fp.min" | "fp.max", [], [_, _]) if uniform(arguments) => {
            Some(arguments[0].clone())
        }
        ("fp.add" | "fp.sub" | "fp.mul" | "fp.div", [], [RoundingMode, rest @ ..])
            if rest.len() == 2 && uniform(rest) =>
        {
            Some(rest[0].clone())
        }
        ("fp.fma", [], [RoundingMode, rest @ ..]) if rest.len() == 3 && uniform(rest) => {
            Some(rest[0].clone())
        }
        ("fp.sqrt" | "fp.roundToIntegral", [], [RoundingMode, x]) if float(x) => Some(x.clone()),
        ("fp.leq" | "fp.lt" | "fp.geq" | "fp.gt" | "fp.eq", [], _)
            if arguments.len() >= 2 && uniform(arguments) =>
        {
            Some(Bool)
        }
        (
            "fp.isNormal" | "fp.isSubnormal" | "fp.isZero" | "fp.isInfinite" | "fp.isNaN"
            | "fp.isNegative" | "fp.isPositive",
            [],
            [x],
        ) if float(x) => Some(Bool),
        ("fp.to_real", [], [x]) if float(x) => Some(Real),
        ("fp.to_ubv" | "fp.to_sbv", [width], [RoundingMode, x]) if *width > 0 && float(x) => {
            Some(BitVec(*width))
        }
        ("to_fp", [exponent, significand], [BitVec(width)])
            if exponent.checked_add(*significand) == Some(*width) =>
        {
            float_format(*exponent, *significand)
        }
        ("to_fp", [exponent, significand], [RoundingMode, Float(..) | Real | Int | BitVec(_)])
        | ("to_fp_unsigned", [exponent, significand], [RoundingMode, BitVec(_)]) => {
            float_format(*exponent, *significand)
        }
        _ => None,
    }
}

pub(super) fn signature(name: &str, indices: &[u32], arguments: &[Sort]) -> Result<(bool, Sort)> {
    use Sort::*;
    if let Some(result) = float_signature(name, indices, arguments) {
        return Ok((false, result));
    }
    let same = arguments
        .first()
        .is_some_and(|a| arguments.iter().all(|b| a == b));
    let numeric = same && matches!(arguments.first(), Some(Int | Real));
    let boolean = arguments.iter().all(|s| *s == Bool);
    let (core, result) = match name {
        "and" | "or" if boolean => (true, Bool),
        "not" if boolean && arguments.len() == 1 => (true, Bool),
        "xor" | "=>" if boolean && arguments.len() >= 2 => (true, Bool),
        "=" | "distinct" if same && arguments.len() >= 2 => (true, Bool),
        "ite" if arguments.len() == 3 && arguments[0] == Bool && arguments[1] == arguments[2] => {
            (true, arguments[1].clone())
        }
        "+" | "*" if numeric && arguments.len() >= 2 => (false, arguments[0].clone()),
        "-" if numeric => (false, arguments[0].clone()),
        "<" | ">" | "<=" | ">=" if numeric && arguments.len() >= 2 => (false, Bool),
        "/" if same && arguments.len() >= 2 && arguments[0] == Real => (false, Real),
        "div" | "mod" if arguments == [Int, Int] => (false, Int),
        "abs" if arguments == [Int] => (false, Int),
        "to_real" if arguments == [Int] => (false, Real),
        "to_int" if arguments == [Real] => (false, Int),
        "is_int" if arguments == [Real] => (false, Bool),
        "ubv_to_int" if matches!(arguments, [BitVec(width)] if *width > 0) => (false, Int),
        "int_to_bv" if arguments == [Int] => {
            let [width] = indices else {
                return Err("integer to bit-vector index".into());
            };
            if *width == 0 {
                return Err("integer to bit-vector width".into());
            }
            return Ok((false, BitVec(*width)));
        }
        "divisible" if arguments == [Int] && indices.len() == 1 && indices[0] != 0 => {
            return Ok((false, Bool))
        }
        "select" if arguments.len() == 2 => match &arguments[0] {
            Array(index, element) if **index == arguments[1] => (false, *element.clone()),
            _ => return Err("select signature".into()),
        },
        "store" if arguments.len() == 3 => match &arguments[0] {
            Array(index, element) if **index == arguments[1] && **element == arguments[2] => {
                (false, arguments[0].clone())
            }
            _ => return Err("store signature".into()),
        },
        "concat" if arguments.len() == 2 => match (&arguments[0], &arguments[1]) {
            (BitVec(a), BitVec(b)) => (
                false,
                BitVec(a.checked_add(*b).ok_or("bit-vector width capacity")?),
            ),
            _ => return Err("concat signature".into()),
        },
        "extract" | "zero_extend" | "sign_extend" | "repeat" | "rotate_left" | "rotate_right"
            if arguments.len() == 1 =>
        {
            let BitVec(width) = arguments[0] else {
                return Err("indexed bit-vector operand".into());
            };
            let result = match (name, indices) {
                ("extract", [high, low]) if low <= high && *high < width => high - low + 1,
                ("zero_extend" | "sign_extend", [extra]) => width
                    .checked_add(*extra)
                    .ok_or("bit-vector width capacity")?,
                ("repeat", [count]) if *count > 0 => width
                    .checked_mul(*count)
                    .ok_or("bit-vector width capacity")?,
                ("rotate_left" | "rotate_right", [_]) => width,
                _ => return Err("indexed bit-vector signature".into()),
            };
            return Ok((false, BitVec(result)));
        }
        "bvnot" | "bvneg" if arguments.len() == 1 && matches!(arguments[0], BitVec(_)) => {
            (false, arguments[0].clone())
        }
        "bvand" | "bvor" | "bvxor" | "bvnand" | "bvnor" | "bvxnor" | "bvadd" | "bvsub"
        | "bvmul" | "bvudiv" | "bvurem" | "bvsdiv" | "bvsrem" | "bvsmod" | "bvshl" | "bvlshr"
        | "bvashr"
            if same && arguments.len() == 2 && matches!(arguments[0], BitVec(_)) =>
        {
            (false, arguments[0].clone())
        }
        "bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt" | "bvsle" | "bvsgt" | "bvsge"
            if same && arguments.len() == 2 && matches!(arguments[0], BitVec(_)) =>
        {
            (false, Bool)
        }
        _ => return Err(format!("unsupported operator or signature {name}")),
    };
    if !indices.is_empty() {
        return Err("unexpected operator indices".into());
    }
    Ok((core, result))
}
