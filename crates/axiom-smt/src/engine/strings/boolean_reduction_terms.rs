//! Typed normal forms for independent eager-reduction checking.

use super::{Checker, Result, Sort};
use crate::certify::strings::{self, Word, WordBudget};
use crate::engine::hash::FxHashMap;
use crate::engine::strings::form::Form;
use crate::exact::ExactInteger;
use crate::regular_language::CodePoint;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Type {
    Bool,
    Int,
    String,
}

impl From<Sort> for Type {
    fn from(sort: Sort) -> Self {
        match sort {
            Sort::Bool => Self::Bool,
            Sort::Int => Self::Int,
            Sort::String => Self::String,
        }
    }
}

pub(super) fn s(name: &str) -> Form {
    Form::Sym(name.into())
}
pub(super) fn app(head: &str, args: impl IntoIterator<Item = Form>) -> Form {
    Form::List(std::iter::once(s(head)).chain(args).collect())
}
pub(super) fn number(value: &ExactInteger) -> Form {
    if value.is_negative() {
        app("-", [Form::Num(value.neg().to_string())])
    } else {
        Form::Num(value.to_string())
    }
}
pub(super) fn n(value: i64) -> Form {
    number(&ExactInteger::from(value))
}
pub(super) fn eq(a: Form, b: Form) -> Form {
    app("=", [a, b])
}
pub(super) fn neg(a: Form) -> Form {
    app("not", [a])
}
pub(super) fn len(a: Form) -> Form {
    app("str.len", [a])
}
pub(super) fn relation(head: &str, a: Form, b: Form) -> Form {
    app(head, [a, b])
}
pub(super) fn order(forms: &mut [Form]) {
    forms.sort_by_cached_key(|form| format!("{form:?}"));
}
pub(super) fn integer(form: &Form) -> Option<ExactInteger> {
    match form {
        Form::Num(text) => ExactInteger::parse(text).ok(),
        _ if form.head() == Some("-") => match form.args()? {
            [arg] => Some(integer(arg)?.neg()),
            _ => None,
        },
        _ => None,
    }
}

#[derive(Clone)]
struct Polynomial {
    terms: FxHashMap<Form, ExactInteger>,
    constant: ExactInteger,
}
impl Polynomial {
    fn scalar(value: ExactInteger) -> Self {
        Self {
            terms: FxHashMap::default(),
            constant: value,
        }
    }
    fn variable(form: Form) -> Self {
        Self {
            terms: FxHashMap::from_iter([(form, ExactInteger::from(1))]),
            constant: ExactInteger::from(0),
        }
    }
    fn add(mut self, other: Self) -> Self {
        self.constant = self.constant.add(&other.constant);
        for (term, coefficient) in other.terms {
            let entry = self
                .terms
                .entry(term)
                .or_insert_with(|| ExactInteger::from(0));
            *entry = entry.add(&coefficient);
        }
        self.terms.retain(|_, coefficient| !coefficient.is_zero());
        self
    }
    fn scale(mut self, factor: &ExactInteger) -> Self {
        self.constant = self.constant.mul(factor);
        for coefficient in self.terms.values_mut() {
            *coefficient = coefficient.mul(factor);
        }
        self.terms.retain(|_, coefficient| !coefficient.is_zero());
        self
    }
    fn read(form: &Form) -> Option<Self> {
        if let Some(value) = integer(form) {
            return Some(Self::scalar(value));
        }
        match form {
            Form::Sym(_) => Some(Self::variable(form.clone())),
            _ if matches!(
                form.head(),
                Some("str.len" | "str.indexof" | "str.to_int" | "ite")
            ) =>
            {
                Some(Self::variable(form.clone()))
            }
            _ => {
                let parts = form
                    .args()?
                    .iter()
                    .map(Self::read)
                    .collect::<Option<Vec<_>>>()?;
                Some(match (form.head()?, parts.as_slice()) {
                    ("+", _) => parts
                        .into_iter()
                        .fold(Self::scalar(ExactInteger::from(0)), Self::add),
                    ("-", [one]) => one.clone().scale(&ExactInteger::from(-1)),
                    ("-", [first, rest @ ..]) => rest.iter().fold(first.clone(), |sum, next| {
                        sum.add(next.clone().scale(&ExactInteger::from(-1)))
                    }),
                    ("*", _) => {
                        let mut product = Self::scalar(ExactInteger::from(1));
                        for part in parts {
                            if product.terms.is_empty() {
                                product = part.scale(&product.constant);
                            } else if part.terms.is_empty() {
                                product = product.scale(&part.constant);
                            } else {
                                return None;
                            }
                        }
                        product
                    }
                    _ => return None,
                })
            }
        }
    }
    fn form(&self) -> Form {
        let mut terms: Vec<Form> = self
            .terms
            .iter()
            .map(|(term, coefficient)| {
                if *coefficient == ExactInteger::from(1) {
                    term.clone()
                } else {
                    app("*", [number(coefficient), term.clone()])
                }
            })
            .collect();
        order(&mut terms);
        if !self.constant.is_zero() {
            terms.push(number(&self.constant));
        }
        match terms.len() {
            0 => n(0),
            1 => terms.remove(0),
            _ => app("+", terms),
        }
    }
}

impl Checker<'_> {
    fn boolean_and(&self, mut args: Vec<Form>) -> Form {
        if args.contains(&s("false")) {
            return s("false");
        }
        let mut flat = Vec::new();
        for arg in args.drain(..) {
            if arg == s("true") {
                continue;
            }
            if arg.head() == Some("and") {
                flat.extend(arg.args().unwrap_or_default().iter().cloned());
            } else {
                flat.push(arg);
            }
        }
        order(&mut flat);
        flat.dedup();
        match flat.len() {
            0 => s("true"),
            1 => flat.remove(0),
            _ => app("and", flat),
        }
    }
    fn compare(&self, head: &str, a: Form, b: Form) -> Result<Form> {
        let mut difference = Polynomial::read(&a).ok_or("nonlinear comparison")?.add(
            Polynomial::read(&b)
                .ok_or("nonlinear comparison")?
                .scale(&ExactInteger::from(-1)),
        );
        if matches!(head, ">" | ">=") {
            difference = difference.scale(&ExactInteger::from(-1));
        }
        if matches!(head, "<" | ">") {
            difference.constant = difference.constant.add(&ExactInteger::from(1));
        }
        if difference.terms.is_empty() {
            let truth = if head == "=" {
                difference.constant.is_zero()
            } else {
                difference.constant <= ExactInteger::from(0)
            };
            return Ok(s(if truth { "true" } else { "false" }));
        }
        if head == "=" {
            let mut keys: Vec<_> = difference.terms.keys().cloned().collect();
            order(&mut keys);
            if difference.terms[&keys[0]].is_negative() {
                difference = difference.scale(&ExactInteger::from(-1));
            }
        }
        Ok(relation(
            if head == "=" { "=" } else { "<=" },
            difference.form(),
            n(0),
        ))
    }
    pub(super) fn not(&self, form: Form) -> Result<Form> {
        if form == s("true") {
            return Ok(s("false"));
        }
        if form == s("false") {
            return Ok(s("true"));
        }
        if form.head() == Some("not") {
            return Ok(form.args().ok_or("invalid negation")?[0].clone());
        }
        if let (Some("<="), Some([a, b])) = (form.head(), form.args()) {
            return self.compare("<", b.clone(), a.clone());
        }
        Ok(neg(form))
    }
    pub(super) fn term(&mut self, form: &Form, depth: usize) -> Result<(Type, Form)> {
        self.tick(depth)?;
        if let Some(value) = self.term_cache.get(form) {
            return Ok(value.clone());
        }
        let answer = self.term_inner(form, depth)?;
        self.term_cache.insert(form.clone(), answer.clone());
        Ok(answer)
    }
    fn term_inner(&mut self, form: &Form, depth: usize) -> Result<(Type, Form)> {
        if let Some(value) = integer(form) {
            return Ok((Type::Int, number(&value)));
        }
        match form {
            Form::Str(_) => return Ok((Type::String, form.clone())),
            Form::Sym(name) => {
                if matches!(name.as_str(), "true" | "false") {
                    return Ok((Type::Bool, form.clone()));
                }
                let sort = *self.sorts.get(name).ok_or("undeclared term identity")?;
                if let Some(definition) = self.definitions.get(name).copied() {
                    if !self.visiting.insert(name.clone()) {
                        return Err("cyclic term definition");
                    }
                    let answer = self.term(&definition.term, depth + 1)?;
                    self.visiting.remove(name);
                    if answer.0 != sort {
                        return Err("definition changes sort");
                    }
                    return Ok(answer);
                }
                return Ok((sort, form.clone()));
            }
            _ => {}
        }
        let head = form.head().ok_or("unsupported indexed term")?;
        let raw = form.args().unwrap_or_default();
        if head == "str.in_re" {
            let [subject, regex] = raw else {
                return Err("membership arity");
            };
            self.regex(regex, depth + 1)?;
            let (sort, subject) = self.term(subject, depth + 1)?;
            if sort != Type::String {
                return Err("membership subject sort");
            }
            let literal = matches!(subject, Form::Str(_));
            let membership = app(head, [subject, regex.clone()]);
            if literal {
                if let Some(truth) =
                    crate::engine::strings::original::ground_truth(&membership, self.control)
                {
                    return Ok((Type::Bool, s(if truth { "true" } else { "false" })));
                }
            }
            return Ok((Type::Bool, membership));
        }
        if matches!(head, "str.replace_re" | "str.replace_re_all") {
            let [subject, regex, replacement] = raw else {
                return Err("regex replacement arity");
            };
            self.regex(regex, depth + 1)?;
            let (subject_sort, subject) = self.term(subject, depth + 1)?;
            let (replacement_sort, replacement) = self.term(replacement, depth + 1)?;
            if subject_sort != Type::String || replacement_sort != Type::String {
                return Err("regex replacement sort");
            }
            return Ok((
                Type::String,
                app(head, [subject, regex.clone(), replacement]),
            ));
        }
        let terms = raw
            .iter()
            .map(|arg| self.term(arg, depth + 1))
            .collect::<Result<Vec<_>>>()?;
        let types: Vec<_> = terms.iter().map(|(sort, _)| *sort).collect();
        let args: Vec<_> = terms.into_iter().map(|(_, form)| form).collect();
        let all = |sort| types.iter().all(|actual| *actual == sort);
        let same = || {
            types
                .first()
                .is_some_and(|first| types.iter().all(|sort| sort == first))
        };
        Ok(match (head, args.as_slice()) {
            ("not", [arg]) if all(Type::Bool) => (Type::Bool, self.not(arg.clone())?),
            ("and", _) if all(Type::Bool) => (Type::Bool, self.boolean_and(args)),
            ("or", _) if all(Type::Bool) => {
                let args = args
                    .into_iter()
                    .map(|arg| self.not(arg))
                    .collect::<Result<_>>()?;
                (Type::Bool, self.not(self.boolean_and(args))?)
            }
            ("=>", [_, ..]) if all(Type::Bool) => {
                let mut args = args;
                let last = args.pop().ok_or("implication arity")?;
                args.push(self.not(last)?);
                (Type::Bool, self.not(self.boolean_and(args))?)
            }
            ("xor", [_, ..]) if all(Type::Bool) => {
                let mut args = args;
                let first = args.remove(0);
                let value = args.into_iter().fold(first, |left, right| {
                    if left == s("false") {
                        right
                    } else if right == s("false") {
                        left
                    } else if left == right {
                        s("false")
                    } else {
                        app("xor", [left, right])
                    }
                });
                (Type::Bool, value)
            }
            ("ite", [c, a, b]) if types[0] == Type::Bool && types[1] == types[2] => {
                let value = if c == &s("true") {
                    a.clone()
                } else if c == &s("false") || a == b {
                    b.clone()
                } else {
                    app(head, args.clone())
                };
                (types[1], value)
            }
            ("=" | "distinct", [_, _, ..]) if same() => {
                let mut pairs = Vec::new();
                for i in 0..args.len() - 1 {
                    let end = if head == "=" { i + 2 } else { args.len() };
                    for j in i + 1..end {
                        let value = match types[0] {
                            Type::Int => self.compare("=", args[i].clone(), args[j].clone())?,
                            Type::Bool => {
                                let xor = self
                                    .term(
                                        &app("xor", [args[i].clone(), args[j].clone()]),
                                        depth + 1,
                                    )?
                                    .1;
                                self.not(xor)?
                            }
                            Type::String => {
                                if args[i] == args[j] {
                                    s("true")
                                } else if matches!(
                                    (&args[i], &args[j]),
                                    (Form::Str(_), Form::Str(_))
                                ) {
                                    s("false")
                                } else {
                                    let mut pair = vec![args[i].clone(), args[j].clone()];
                                    order(&mut pair);
                                    app("=", pair)
                                }
                            }
                        };
                        pairs.push(if head == "distinct" {
                            self.not(value)?
                        } else {
                            value
                        });
                    }
                }
                (Type::Bool, self.boolean_and(pairs))
            }
            ("<" | "<=" | ">" | ">=", [_, _, ..]) if all(Type::Int) => {
                let mut pairs = Vec::new();
                for pair in args.windows(2) {
                    pairs.push(self.compare(head, pair[0].clone(), pair[1].clone())?);
                }
                (Type::Bool, self.boolean_and(pairs))
            }
            ("+" | "*", _) | ("-", [_, ..]) if all(Type::Int) => {
                let polynomial =
                    Polynomial::read(&app(head, args)).ok_or("nonlinear arithmetic")?;
                (Type::Int, polynomial.form())
            }
            ("str.++", _) if all(Type::String) => {
                let mut flat = Vec::new();
                for arg in args {
                    if arg.head() == Some("str.++") {
                        flat.extend(arg.args().unwrap_or_default().iter().cloned());
                    } else if arg != Form::Str(Vec::new()) {
                        flat.push(arg);
                    }
                }
                let mut merged: Vec<Form> = Vec::new();
                for part in flat {
                    if let (Some(Form::Str(previous)), Form::Str(word)) = (merged.last_mut(), &part)
                    {
                        previous.extend(word);
                    } else {
                        merged.push(part);
                    }
                }
                let value = match merged.len() {
                    0 => Form::Str(Vec::new()),
                    1 => merged.remove(0),
                    _ => app(head, merged),
                };
                (Type::String, value)
            }
            ("str.len", [arg]) if all(Type::String) => {
                let value = match arg {
                    Form::Str(word) => {
                        n(i64::try_from(word.len()).map_err(|_| "word length overflow")?)
                    }
                    _ if arg.head() == Some("str.++") => {
                        let lengths = arg.args().unwrap_or_default().iter().cloned().map(len);
                        self.term(&app("+", lengths), depth + 1)?.1
                    }
                    _ => len(arg.clone()),
                };
                (Type::Int, value)
            }
            ("str.to_int", [_]) if all(Type::String) => (
                Type::Int,
                self.conversion(head, &args)?
                    .unwrap_or_else(|| app(head, args)),
            ),
            ("str.from_int", [_]) if all(Type::Int) => (
                Type::String,
                self.conversion(head, &args)?
                    .unwrap_or_else(|| app(head, args)),
            ),
            ("str.at", [subject, index]) if types == [Type::String, Type::Int] => {
                if integer(index).is_some_and(|index| index.is_zero()) {
                    if let (Some("str.substr"), Some([base, start, count])) =
                        (subject.head(), subject.args())
                    {
                        let guard = app(
                            "and",
                            [
                                relation(">=", start.clone(), n(0)),
                                relation(">", count.clone(), n(0)),
                            ],
                        );
                        return self.term(
                            &app(
                                "ite",
                                [
                                    guard,
                                    app("str.at", [base.clone(), start.clone()]),
                                    Form::Str(Vec::new()),
                                ],
                            ),
                            depth + 1,
                        );
                    }
                }
                (
                    Type::String,
                    self.concrete(head, &args)?
                        .unwrap_or_else(|| app(head, args)),
                )
            }
            ("str.substr", [_, _, _]) if types == [Type::String, Type::Int, Type::Int] => (
                Type::String,
                self.concrete(head, &args)?
                    .unwrap_or_else(|| app(head, args)),
            ),
            ("str.indexof", [_, _, _]) if types == [Type::String, Type::String, Type::Int] => (
                Type::Int,
                self.concrete(head, &args)?
                    .unwrap_or_else(|| app(head, args)),
            ),
            ("str.replace" | "str.replace_all", [subject, pattern, replacement])
                if all(Type::String) =>
            {
                let value = if pattern == &Form::Str(Vec::new()) {
                    if head == "str.replace_all" {
                        subject.clone()
                    } else {
                        self.term(
                            &app("str.++", [replacement.clone(), subject.clone()]),
                            depth + 1,
                        )?
                        .1
                    }
                } else if pattern == replacement {
                    subject.clone()
                } else {
                    self.concrete(head, &args)?
                        .unwrap_or_else(|| app(head, args))
                };
                (Type::String, value)
            }
            ("str.contains" | "str.prefixof" | "str.suffixof", [a, b]) if all(Type::String) => {
                if let Some(value) = self.concrete(head, &args)? {
                    (Type::Bool, value)
                } else {
                    let (subject, pattern) = if head == "str.contains" {
                        (a, b)
                    } else {
                        (b, a)
                    };
                    let Form::Str(_) = pattern else {
                        fn single_alphabet(form: &Form, found: &mut Option<CodePoint>) -> bool {
                            match form {
                                Form::Str(word) => {
                                    for &point in word {
                                        if found.is_some_and(|previous| previous != point) {
                                            return false;
                                        }
                                        *found = Some(point);
                                    }
                                    true
                                }
                                _ if form.head() == Some("str.++") => {
                                    form.args().is_some_and(|parts| {
                                        parts.iter().all(|part| single_alphabet(part, found))
                                    })
                                }
                                _ => match (form.head(), form.args()) {
                                    (
                                        Some("str.replace" | "str.replace_all"),
                                        Some([source, _, replacement]),
                                    ) => {
                                        single_alphabet(source, found)
                                            && single_alphabet(replacement, found)
                                    }
                                    _ => false,
                                },
                            }
                        }
                        if single_alphabet(subject, &mut None) {
                            return Ok((
                                Type::Bool,
                                app("str.prefixof", [pattern.clone(), subject.clone()]),
                            ));
                        }
                        return Ok((Type::Bool, app(head, args)));
                    };
                    let piece = app("str.to_re", [pattern.clone()]);
                    let regex = match head {
                        "str.contains" => app("re.++", [s("re.all"), piece, s("re.all")]),
                        "str.prefixof" => app("re.++", [piece, s("re.all")]),
                        _ => app("re.++", [s("re.all"), piece]),
                    };
                    (Type::Bool, app("str.in_re", [subject.clone(), regex]))
                }
            }
            _ => return Err("unsupported term or wrong sort"),
        })
    }
    /// The value of a conversion of a literal, by the independent string
    /// functions.
    fn conversion(&self, head: &str, args: &[Form]) -> Result<Option<Form>> {
        let failed = |_| "concrete evaluation refused";
        match (head, args) {
            ("str.to_int", [Form::Str(points)]) => {
                let word = Word::try_from_codepoints(points.iter().map(|c| c.as_u32()))
                    .map_err(|_| "invalid word")?;
                Ok(Some(number(
                    &strings::to_int(&word, self.control).map_err(failed)?,
                )))
            }
            ("str.from_int", [value]) => {
                let Some(value) = integer(value) else {
                    return Ok(None);
                };
                let budget = WordBudget::new(crate::engine::strings::script::MAX_EXPANDED_NODES);
                let word = strings::from_int(&value, &budget, self.control).map_err(failed)?;
                let points = word
                    .points()
                    .iter()
                    .map(|&point| CodePoint::new(point).ok_or("invalid evaluated code point"))
                    .collect::<Result<Vec<_>>>()?;
                Ok(Some(Form::Str(points)))
            }
            _ => Ok(None),
        }
    }
    fn concrete(&self, head: &str, args: &[Form]) -> Result<Option<Form>> {
        let word = |form: &Form| -> Result<Option<Word>> {
            match form {
                Form::Str(points) => Word::try_from_codepoints(points.iter().map(|c| c.as_u32()))
                    .map(Some)
                    .map_err(|_| "invalid word"),
                _ => Ok(None),
            }
        };
        let budget = WordBudget::new(crate::engine::strings::script::MAX_EXPANDED_NODES);
        let output = |word: Word| -> Result<Option<Form>> {
            let points = word
                .points()
                .iter()
                .map(|&point| CodePoint::new(point).ok_or("invalid evaluated code point"))
                .collect::<Result<Vec<_>>>()?;
            Ok(Some(Form::Str(points)))
        };
        let failed = |_| "concrete evaluation refused";
        let Some(first) = word(&args[0])? else {
            return Ok(None);
        };
        match head {
            "str.at" => match integer(&args[1]) {
                Some(index) => {
                    output(strings::at(&first, &index, &budget, self.control).map_err(failed)?)
                }
                None => Ok(None),
            },
            "str.substr" => match (integer(&args[1]), integer(&args[2])) {
                (Some(index), Some(count)) => output(
                    strings::substr(&first, &index, &count, &budget, self.control)
                        .map_err(failed)?,
                ),
                _ => Ok(None),
            },
            _ => {
                let Some(second) = word(&args[1])? else {
                    return Ok(None);
                };
                Ok(match head {
                    "str.indexof" => match integer(&args[2]) {
                        Some(start) => Some(number(
                            &strings::indexof(&first, &second, &start, self.control)
                                .map_err(failed)?,
                        )),
                        None => None,
                    },
                    "str.replace" | "str.replace_all" => {
                        if !strings::contains(&first, &second, self.control).map_err(failed)? {
                            return output(first);
                        }
                        let Some(third) = word(&args[2])? else {
                            return Ok(None);
                        };
                        return output(
                            (if head == "str.replace" {
                                strings::replace(&first, &second, &third, &budget, self.control)
                            } else {
                                strings::replace_all(&first, &second, &third, &budget, self.control)
                            })
                            .map_err(failed)?,
                        );
                    }
                    _ => {
                        let truth = match head {
                            "str.contains" => strings::contains(&first, &second, self.control),
                            "str.prefixof" => strings::prefixof(&first, &second, self.control),
                            "str.suffixof" => strings::suffixof(&first, &second, self.control),
                            _ => return Err("unsupported concrete operation"),
                        }
                        .map_err(failed)?;
                        Some(s(if truth { "true" } else { "false" }))
                    }
                })
            }
        }
    }
    fn regex(&mut self, regex: &Form, depth: usize) -> Result<()> {
        self.tick(depth)?;
        if let Form::List(items) = regex {
            if let [Form::List(indexed), base] = items.as_slice() {
                let valid = match indexed.as_slice() {
                    [Form::Reserved(underscore), Form::Sym(op), count]
                        if underscore == "_" && op == "re.^" =>
                    {
                        integer(count).is_some_and(|value| !value.is_negative())
                    }
                    [Form::Reserved(underscore), Form::Sym(op), lower, upper]
                        if underscore == "_" && op == "re.loop" =>
                    {
                        [lower, upper]
                            .iter()
                            .all(|value| integer(value).is_some_and(|value| !value.is_negative()))
                    }
                    _ => false,
                };
                if !valid {
                    return Err("indexed regex syntax");
                }
                return self.regex(base, depth + 1);
            }
        }
        if matches!(regex.sym_text(), Some("re.all" | "re.none" | "re.allchar")) {
            return Ok(());
        }
        match (regex.head(), regex.args().unwrap_or_default()) {
            (Some("str.to_re"), [word]) => match self.term(word, depth + 1)? {
                (Type::String, Form::Str(_)) => Ok(()),
                _ => Err("nonconstant regex word"),
            },
            (Some("re.range"), [Form::Str(_), Form::Str(_)]) => Ok(()),
            (Some("re.*" | "re.+" | "re.opt" | "re.comp"), [inner]) => self.regex(inner, depth + 1),
            (Some("re.++" | "re.union" | "re.inter" | "re.diff"), parts) if parts.len() >= 2 => {
                for part in parts {
                    self.regex(part, depth + 1)?;
                }
                Ok(())
            }
            _ => Err("unsupported regex syntax"),
        }
    }
}
