//! The extended skeleton's terms: integer atoms over lengths and integer
//! constants, and the extended string functions purified. Each distinct
//! extended term is replaced by one fresh variable, and its reduction is
//! added as lemma clauses over new atoms: equations of concatenations,
//! memberships of variables, and linear integer comparisons. A predicate
//! with a constant pattern splits its subject around the pattern when it
//! holds and is the complement membership when not; `str.substr`,
//! `str.at`, a term `ite` and the bounds of `str.indexof` are reduced
//! eagerly, and `str.indexof`, `str.replace`, `str.to_int` and
//! `str.from_int` lazily, on the first assignment whose query mentions
//! their variable and does not fix their arguments. A term whose arguments are literals folds to its value. The
//! equivalence reductions follow cvc5's (`theory_strings_preprocess.cpp`).
//! Additional bounded division candidates restrict model search; the independent
//! source-root checker does not admit them as refutations.

use super::{
    reductions::{Definition, LazyBundle, Occurrence, Reading, Reduction},
    Encoder, Lazy, Sort,
};
use crate::engine::hash::FxHashMap;
use crate::engine::lit::Lit;
use crate::engine::strings::form::Form;
use crate::engine::strings::script::Lowered;
use crate::exact::ExactInteger;
use crate::regular_language::CodePoint;

fn sym(text: &str) -> Form {
    Form::Sym(text.into())
}

fn list(head: &str, args: Vec<Form>) -> Form {
    let mut items = Vec::with_capacity(args.len() + 1);
    items.push(sym(head));
    items.extend(args);
    Form::List(items)
}

/// The integer constant `value` as a term: a numeral, or the negation of
/// one.
fn integer(value: &ExactInteger) -> Form {
    if value.is_negative() {
        list("-", vec![Form::Num(value.neg().to_string())])
    } else {
        Form::Num(value.to_string())
    }
}

fn numeral(value: i64) -> Form {
    integer(&ExactInteger::from(value))
}

/// The digits a conversion's reduction reads one by one: a word of digits
/// up to this long gets its exact value, a longer one only its sign. Each
/// digit adds 25 atoms to a search without theory propagation; three cover
/// the octets and small counters of the conversion benchmarks.
const CONVERSION_DIGITS: usize = 3;

/// The word of one ASCII byte.
fn letter(byte: u8) -> Form {
    Form::Str(CodePoint::new(u32::from(byte)).into_iter().collect())
}

/// `re.range "0" "9"`: the one-letter words of a decimal digit.
fn digit() -> Form {
    list("re.range", vec![letter(b'0'), letter(b'9')])
}

/// The value of a ground integer term of numerals, negation, sums,
/// differences, products and Euclidean division; `None` for any other term.
pub(super) fn constant(form: &Form) -> Option<ExactInteger> {
    match form {
        Form::Num(text) => ExactInteger::parse(text).ok(),
        Form::List(_) => {
            let args = form.args()?;
            let values: Vec<ExactInteger> = args.iter().map(constant).collect::<Option<_>>()?;
            match (form.head()?, &values[..]) {
                ("-", [single]) => Some(single.neg()),
                ("-", [first, rest @ ..]) => {
                    Some(rest.iter().fold(first.clone(), |acc, v| acc.sub(v)))
                }
                ("+", _) => Some(
                    values
                        .iter()
                        .fold(ExactInteger::from(0), |acc, v| acc.add(v)),
                ),
                ("*", _) => Some(
                    values
                        .iter()
                        .fold(ExactInteger::from(1), |acc, v| acc.mul(v)),
                ),
                ("div", [first, rest @ ..]) if !rest.is_empty() => {
                    rest.iter().try_fold(first.clone(), |a, b| {
                        if b.is_zero() {
                            None
                        } else {
                            Some(ExactInteger::from_rug(
                                a.into_rug().div_rem_euc(b.to_rug()).0,
                            ))
                        }
                    })
                }
                ("mod", [a, b]) if !b.is_zero() => {
                    Some(ExactInteger::from_rug(a.to_rug().div_rem_euc(b.to_rug()).1))
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// The value of a ground term.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Ground {
    Word(Vec<CodePoint>),
    Int(ExactInteger),
    Bool(bool),
}

impl Ground {
    /// The value as a form: a literal word, an integer term, or a truth
    /// value.
    pub(super) fn form(&self) -> Form {
        match self {
            Ground::Word(word) => Form::Str(word.clone()),
            Ground::Int(value) => integer(value),
            Ground::Bool(truth) => sym(if *truth { "true" } else { "false" }),
        }
    }
}

/// A position or count of a ground term, when it fits a machine word.
fn small(value: Option<Ground>) -> Option<i64> {
    match value? {
        Ground::Int(value) => value.as_small(),
        _ => None,
    }
}

fn word_of(value: Option<Ground>) -> Option<Vec<CodePoint>> {
    match value? {
        Ground::Word(word) => Some(word),
        _ => None,
    }
}

/// Where `needle` first occurs in `word` at or after `from`.
fn find(word: &[CodePoint], needle: &[CodePoint], from: usize) -> Option<usize> {
    if from > word.len() {
        return None;
    }
    if needle.is_empty() {
        return Some(from);
    }
    let mut failure = vec![0; needle.len()];
    let mut matched = 0;
    for index in 1..needle.len() {
        while matched > 0 && needle[index] != needle[matched] {
            matched = failure[matched - 1];
        }
        if needle[index] == needle[matched] {
            matched += 1;
        }
        failure[index] = matched;
    }
    matched = 0;
    for (index, point) in word.iter().enumerate().skip(from) {
        while matched > 0 && *point != needle[matched] {
            matched = failure[matched - 1];
        }
        if *point == needle[matched] {
            matched += 1;
        }
        if matched == needle.len() {
            return Some(index + 1 - matched);
        }
    }
    None
}

/// The value of a ground term of literals, numerals and the string and
/// integer functions the extended skeleton reduces, by the SMT-LIB
/// definitions; `None` for any other term.
pub(super) fn ground(form: &Form) -> Option<Ground> {
    if let Form::Str(word) = form {
        return Some(Ground::Word(word.clone()));
    }
    if let Some(value) = constant(form) {
        return Some(Ground::Int(value));
    }
    let (head, args) = (form.head()?, form.args()?);
    let length = |word: &[CodePoint]| i64::try_from(word.len()).ok();
    Some(match (head, args) {
        ("str.++", parts) => {
            let mut out = Vec::new();
            for part in parts {
                out.extend(word_of(ground(part))?);
            }
            Ground::Word(out)
        }
        ("str.len", [s]) => Ground::Int(ExactInteger::from(length(&word_of(ground(s))?)?)),
        ("str.substr", [s, i, _]) | ("str.at", [s, i]) => {
            let s = word_of(ground(s))?;
            let i = small(ground(i))?;
            let n = match args {
                [_, _, n] => small(ground(n))?,
                _ => 1,
            };
            let len = length(&s)?;
            Ground::Word(if i < 0 || i >= len || n <= 0 {
                Vec::new()
            } else {
                let end = i.saturating_add(n).min(len);
                s[usize::try_from(i).ok()?..usize::try_from(end).ok()?].to_vec()
            })
        }
        ("str.indexof", [s, t, i]) => {
            let (s, t) = (word_of(ground(s))?, word_of(ground(t))?);
            let i = small(ground(i))?;
            let at = if i < 0 || i > length(&s)? {
                None
            } else {
                find(&s, &t, usize::try_from(i).ok()?)
            };
            Ground::Int(match at {
                Some(at) => ExactInteger::from(i64::try_from(at).ok()?),
                None => ExactInteger::from(-1),
            })
        }
        (head @ ("str.replace" | "str.replace_all"), [s, t, u]) => {
            let (s, t, u) = (
                word_of(ground(s))?,
                word_of(ground(t))?,
                word_of(ground(u))?,
            );
            if head == "str.replace_all" {
                if t.is_empty() {
                    return Some(Ground::Word(s));
                }
                let mut result = Vec::new();
                let mut from = 0;
                while let Some(at) = find(&s, &t, from) {
                    let next = result.len().checked_add(at - from)?.checked_add(u.len())?;
                    if next > super::super::script::MAX_EXPANDED_NODES {
                        return None;
                    }
                    result.extend_from_slice(&s[from..at]);
                    result.extend_from_slice(&u);
                    from = at + t.len();
                }
                if result.len().checked_add(s.len() - from)?
                    > super::super::script::MAX_EXPANDED_NODES
                {
                    return None;
                }
                result.extend_from_slice(&s[from..]);
                return Some(Ground::Word(result));
            }
            Ground::Word(match find(&s, &t, 0) {
                Some(at) => {
                    let mut out = s[..at].to_vec();
                    out.extend(u);
                    out.extend_from_slice(&s[at + t.len()..]);
                    out
                }
                None => s,
            })
        }
        ("str.contains", [s, t]) => {
            let (s, t) = (word_of(ground(s))?, word_of(ground(t))?);
            Ground::Bool(find(&s, &t, 0).is_some())
        }
        ("str.prefixof", [p, s]) => {
            let (p, s) = (word_of(ground(p))?, word_of(ground(s))?);
            Ground::Bool(s.starts_with(&p))
        }
        ("str.suffixof", [p, s]) => {
            let (p, s) = (word_of(ground(p))?, word_of(ground(s))?);
            Ground::Bool(s.ends_with(&p))
        }
        ("str.to_int", [s]) => {
            let digits: Option<String> = word_of(ground(s))?
                .iter()
                .map(|c| char::from_u32(c.as_u32()).filter(char::is_ascii_digit))
                .collect();
            Ground::Int(match digits.filter(|digits| !digits.is_empty()) {
                Some(digits) => ExactInteger::parse(&digits).ok()?,
                None => ExactInteger::from(-1),
            })
        }
        ("str.from_int", [n]) => {
            let Ground::Int(n) = ground(n)? else {
                return None;
            };
            Ground::Word(if n.is_negative() {
                Vec::new()
            } else {
                n.to_string()
                    .bytes()
                    .map(|b| CodePoint::new(u32::from(b)))
                    .collect::<Option<_>>()?
            })
        }
        _ => return None,
    })
}

/// A linear integer term: unknowns with their coefficients, in the order
/// of their spelling, and a constant.
#[derive(Clone, Debug)]
pub(super) struct Linear {
    pub(super) terms: Vec<(Form, ExactInteger)>,
    pub(super) constant: ExactInteger,
}

impl Linear {
    fn form(self) -> Form {
        let one = ExactInteger::from(1);
        let mut terms: Vec<Form> = self
            .terms
            .into_iter()
            .filter(|(_, coefficient)| !coefficient.is_zero())
            .map(|(term, coefficient)| {
                if coefficient == one {
                    term
                } else {
                    list("*", vec![integer(&coefficient), term])
                }
            })
            .collect();
        terms.sort_by_cached_key(|term| format!("{term:?}"));
        if !self.constant.is_zero() || terms.is_empty() {
            terms.push(integer(&self.constant));
        }
        match terms.len() {
            1 => terms.remove(0),
            _ => list("+", terms),
        }
    }

    fn zero() -> Self {
        Linear {
            terms: Vec::new(),
            constant: ExactInteger::from(0),
        }
    }

    fn scaled(mut self, by: &ExactInteger) -> Self {
        for (_, c) in &mut self.terms {
            *c = c.mul(by);
        }
        self.constant = self.constant.mul(by);
        self
    }

    fn plus(mut self, other: Linear) -> Self {
        for (unknown, c) in other.terms {
            match self.terms.iter_mut().find(|(u, _)| *u == unknown) {
                Some((_, mine)) => *mine = mine.add(&c),
                None => self.terms.push((unknown, c)),
            }
        }
        self.constant = self.constant.add(&other.constant);
        self.terms.retain(|(_, c)| !c.is_zero());
        self.terms
            .sort_by_cached_key(|(unknown, _)| format!("{unknown:?}"));
        self
    }

    /// `self - other`, as its terms and its constant.
    fn minus(self, other: &Linear) -> (Vec<(Form, ExactInteger)>, ExactInteger) {
        let difference = self.plus(other.clone().scaled(&ExactInteger::from(-1)));
        (difference.terms, difference.constant)
    }
}

/// The linear form of an integer term of numerals, unknowns (integer
/// constants and lengths), sums, differences and products with at most
/// one factor that is not constant; `None` for any other term.
pub(super) fn linear(form: &Form) -> Option<Linear> {
    if let Some(value) = constant(form) {
        return Some(Linear {
            terms: Vec::new(),
            constant: value,
        });
    }
    let unknown = || Linear {
        terms: vec![(form.clone(), ExactInteger::from(1))],
        constant: ExactInteger::from(0),
    };
    match form {
        Form::Sym(_) => Some(unknown()),
        Form::List(_) => {
            let (head, args) = (form.head()?, form.args()?);
            let parts: Vec<Linear> = match head {
                "str.len" | "str.indexof" | "str.to_int" | "ite" => return Some(unknown()),
                "+" | "-" | "*" => args.iter().map(linear).collect::<Option<_>>()?,
                _ => return None,
            };
            let minus_one = ExactInteger::from(-1);
            Some(match (head, &parts[..]) {
                ("+", _) => parts.into_iter().fold(Linear::zero(), Linear::plus),
                ("-", [single]) => single.clone().scaled(&minus_one),
                ("-", [first, rest @ ..]) => rest
                    .iter()
                    .fold(first.clone().plus(Linear::zero()), |acc, p| {
                        acc.plus(p.clone().scaled(&minus_one))
                    }),
                _ => {
                    let mut product = Linear {
                        terms: Vec::new(),
                        constant: ExactInteger::from(1),
                    };
                    for part in parts {
                        if !part.terms.is_empty() && !product.terms.is_empty() {
                            return None;
                        }
                        product = if part.terms.is_empty() {
                            product.scaled(&part.constant)
                        } else {
                            part.scaled(&product.constant)
                        };
                    }
                    product
                }
            })
        }
        Form::OtherLiteral(_)
        | Form::Num(_)
        | Form::Reserved(_)
        | Form::Keyword(_)
        | Form::Str(_) => None,
    }
}

/// The concatenation of `parts`, empty literals dropped: one part alone,
/// or the empty literal when none is left.
fn concat(parts: Vec<Form>) -> Form {
    let mut parts: Vec<Form> = parts
        .into_iter()
        .filter(|part| part.str_chars().is_none_or(|w| !w.is_empty()))
        .collect();
    match parts.len() {
        0 => Form::Str(Vec::new()),
        1 => parts.remove(0),
        _ => list("str.++", parts),
    }
}

/// `re.all`, the word, then `re.all`: the words containing `word`.
fn containing(word: &[CodePoint]) -> Form {
    list(
        "re.++",
        vec![
            sym("re.all"),
            list("str.to_re", vec![Form::Str(word.to_vec())]),
            sym("re.all"),
        ],
    )
}

/// The constant pattern of a predicate or function, or why it is refused.
fn pattern<'f>(form: &'f Form, head: &str) -> Result<&'f [CodePoint], String> {
    form.str_chars()
        .ok_or_else(|| format!("a {head} of a non-constant pattern"))
}

pub(super) fn identity_term(form: &Form, depth: usize) -> Option<Form> {
    if depth > super::SKELETON_DEPTH {
        return None;
    }
    let Form::List(parts) = form else {
        return Some(form.clone());
    };
    let head = form.head()?;
    let args = parts[1..]
        .iter()
        .map(|arg| identity_term(arg, depth + 1))
        .collect::<Option<Vec<_>>>()?;
    if head == "str.++" {
        let mut merged: Vec<Form> = Vec::new();
        for arg in args {
            let flat = if arg.head() == Some("str.++") {
                arg.args()?.to_vec()
            } else {
                vec![arg]
            };
            for arg in flat {
                if let (Some(Form::Str(previous)), Form::Str(word)) = (merged.last_mut(), &arg) {
                    previous.extend(word);
                } else if arg != Form::Str(Vec::new()) {
                    merged.push(arg);
                }
            }
        }
        return Some(concat(merged));
    }
    if let ("str.replace" | "str.replace_all", [subject, pattern, replacement]) =
        (head, args.as_slice())
    {
        if pattern == &Form::Str(Vec::new()) {
            return if head == "str.replace_all" {
                Some(subject.clone())
            } else {
                identity_term(
                    &list("str.++", vec![replacement.clone(), subject.clone()]),
                    depth + 1,
                )
            };
        }
        if pattern == replacement {
            return Some(subject.clone());
        }
        if let (Form::Str(word), Form::Str(needle)) = (subject, pattern) {
            if find(word, needle, 0).is_none() {
                return Some(subject.clone());
            }
        }
    }
    Some(list(head, args))
}

fn unary_subject(form: &Form, alphabet: &mut Option<CodePoint>, depth: usize) -> bool {
    if depth > super::SKELETON_DEPTH {
        return false;
    }
    match form {
        Form::Str(word) => word.iter().all(|point| match alphabet {
            Some(previous) => previous == point,
            None => {
                *alphabet = Some(*point);
                true
            }
        }),
        _ => match (form.head(), form.args()) {
            (Some("str.++"), Some(parts)) => parts
                .iter()
                .all(|part| unary_subject(part, alphabet, depth + 1)),
            (Some("str.replace" | "str.replace_all"), Some([subject, _, replacement])) => {
                unary_subject(subject, alphabet, depth + 1)
                    && unary_subject(replacement, alphabet, depth + 1)
            }
            _ => false,
        },
    }
}

fn args_for_predicate(head: &str, subject: Form, needle: Form) -> Vec<Form> {
    if head == "str.contains" {
        vec![subject, needle]
    } else {
        vec![needle, subject]
    }
}

pub(super) fn source_pins(lowered: &Lowered) -> FxHashMap<String, Vec<CodePoint>> {
    let mut result = FxHashMap::default();
    let mut pending: Vec<_> = lowered.assertions.iter().collect();
    while let Some(form) = pending.pop() {
        match (form.head(), form.args()) {
            (Some("and"), Some(args)) => pending.extend(args),
            (Some("="), Some([Form::Sym(name), Form::Str(word)]))
            | (Some("="), Some([Form::Str(word), Form::Sym(name)])) => {
                result.entry(name.clone()).or_insert_with(|| word.clone());
            }
            _ => {}
        }
    }
    result
}

fn pinned_term(
    form: &Form,
    pins: &FxHashMap<String, Vec<CodePoint>>,
    used: &mut Vec<String>,
    fuel: &mut usize,
) -> Option<Form> {
    *fuel = fuel.checked_sub(1)?;
    match form {
        Form::Sym(name) => {
            let word = pins.get(name)?;
            if !used.contains(name) {
                used.push(name.clone());
            }
            Some(Form::Str(word.clone()))
        }
        Form::Str(_) => Some(form.clone()),
        _ if form.head() == Some("str.++") => Some(list(
            "str.++",
            form.args()?
                .iter()
                .map(|arg| pinned_term(arg, pins, used, fuel))
                .collect::<Option<_>>()?,
        )),
        _ => None,
    }
}

impl Encoder<'_> {
    fn term_key(&mut self, form: &Form, depth: usize) -> Result<Form, String> {
        if depth > super::SKELETON_DEPTH {
            return Err("a term past the nesting bound".into());
        }
        if let Some(key) = self.term_keys.get(form) {
            return Ok(key.clone());
        }
        let key = match form {
            Form::List(items) => {
                let mut parts = Vec::with_capacity(items.len());
                for part in items {
                    parts.push(self.term_key(part, depth + 1)?);
                }
                let rebuilt = Form::List(parts);
                if matches!(rebuilt.head(), Some("+" | "-" | "*")) {
                    linear(&rebuilt).map_or(rebuilt, Linear::form)
                } else {
                    rebuilt
                }
            }
            _ => form.clone(),
        };
        self.term_keys.insert(form.clone(), key.clone());
        Ok(key)
    }

    /// A fresh variable of `sort`, by a name no declaration can spell: a
    /// symbol never holds a bar inside it.
    fn fresh_variable(&mut self, sort: Sort) -> Form {
        let name = format!("fresh|{}", self.fresh_names);
        self.fresh_names += 1;
        match sort {
            Sort::String => {
                let index = u32::try_from(self.strings.len()).unwrap_or(u32::MAX);
                self.strings.insert(name.clone(), index);
                self.skeleton.fresh_strings.push(name.clone());
            }
            _ => self.skeleton.fresh_ints.push(name.clone()),
        }
        self.skeleton.evidence.fresh.push((name.clone(), sort));
        self.fresh_sorts.insert(name.clone(), sort);
        Form::Sym(name)
    }

    /// Adds a lemma clause: to the lazy reduction being built, or to the
    /// eager lemmas.
    fn lemma(&mut self, clause: Vec<Lit>) {
        match &mut self.lazy {
            Some(clauses) => clauses.push(clause),
            None => self.skeleton.lemmas.push(clause),
        }
    }

    /// The literal of the integer comparison `(relation a b)` of two linear
    /// terms; one whose sides differ by a constant, so that no unknown is
    /// left, folds to its truth value.
    pub(super) fn comparison_atom(
        &mut self,
        relation: &str,
        a: Form,
        b: Form,
    ) -> Result<Lit, String> {
        let (Some(left), Some(right)) = (linear(&a), linear(&b)) else {
            return Err("an integer term that is not linear".into());
        };
        let (terms, constant) = left.minus(&right);
        if terms.is_empty() {
            let zero = ExactInteger::from(0);
            let truth = match relation {
                "=" => constant == zero,
                "<" => constant < zero,
                "<=" => constant <= zero,
                ">" => constant > zero,
                _ => constant >= zero,
            };
            return Ok(self.top.lit(!truth));
        }
        let form = list(relation, vec![a.clone(), b.clone()]);
        let negative = negated_comparison(relation, a, b);
        self.atom_of(&form, Some(negative), true)
    }

    /// The comparisons of an integer `=`, `distinct`, `<`, `<=`, `>` or
    /// `>=` over its arguments: each adjacent pair, or for `distinct`
    /// every pair negated as an equality.
    pub(super) fn comparison(
        &mut self,
        head: &str,
        args: &[Form],
        depth: usize,
    ) -> Result<Lit, String> {
        if args.len() < 2 {
            return Err(format!("a {head} with fewer than two arguments"));
        }
        let terms = args
            .iter()
            .map(|a| self.int_term(a, depth + 1))
            .collect::<Result<Vec<_>, _>>()?;
        let mut pairs = Vec::new();
        if head == "distinct" {
            for (i, a) in terms.iter().enumerate() {
                for b in &terms[i + 1..] {
                    pairs.push(!self.comparison_atom("=", a.clone(), b.clone())?);
                }
            }
        } else {
            for pair in terms.windows(2) {
                let bound = self.comparison_atom(head, pair[0].clone(), pair[1].clone())?;
                self.empty_bound(head, &pair[0], &pair[1], bound)?;
                pairs.push(bound);
            }
        }
        self.and(&pairs)
    }

    /// The linear integer term of `form`: numerals, integer constants,
    /// lengths of string terms, sums, differences and products with at
    /// most one factor that is not constant, and purified `str.indexof`,
    /// `str.to_int` and `ite` terms.
    pub(super) fn int_term(&mut self, form: &Form, depth: usize) -> Result<Form, String> {
        if depth > super::SKELETON_DEPTH {
            return Err("a term past the nesting bound".into());
        }
        if matches!(form, Form::Num(_)) {
            return Ok(form.clone());
        }
        if let Form::Sym(name) = form {
            if self.sort_of_name(name) == Some(Sort::Int) {
                return Ok(form.clone());
            }
            return Err(format!("a name that is not an Int: {name}"));
        }
        let (Some(head), Some(args)) = (form.head(), form.args()) else {
            return Err("a term where an integer was expected".into());
        };
        match head {
            "+" | "-" | "*" => {
                let terms = args
                    .iter()
                    .map(|a| self.int_term(a, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                if head == "*" && terms.iter().filter(|t| constant(t).is_none()).count() > 1 {
                    return Err("a nonlinear integer term".into());
                }
                Ok(list(head, terms))
            }
            "str.len" => match args {
                [s] => {
                    let s = self.string_term(s, depth + 1)?;
                    Ok(self.length_of(&s))
                }
                _ => Err("a str.len without one argument".into()),
            },
            "div" if args.len() > 2 => {
                let term = args[1..]
                    .iter()
                    .fold(args[0].clone(), |a, b| list("div", vec![a, b.clone()]));
                self.int_term(&term, depth + 1)
            }
            "str.indexof" | "str.to_int" | "ite" | "div" | "mod" => match ground(form) {
                Some(value) => Ok(value.form()),
                None => self.purify(form, Sort::Int, depth),
            },
            other => Err(format!(
                "an integer term the Boolean layer does not read: {other}"
            )),
        }
    }

    fn empty_bound(&mut self, head: &str, a: &Form, b: &Form, bound: Lit) -> Result<(), String> {
        let (length, zero) = match head {
            "<=" => (a, b),
            ">=" => (b, a),
            _ => return Ok(()),
        };
        if !constant(zero).is_some_and(|value| value.is_zero()) {
            return Ok(());
        }
        let (Some("str.len"), Some([Form::Sym(name)])) = (length.head(), length.args()) else {
            return Ok(());
        };
        if self.sort_of_name(name) != Some(Sort::String)
            || self
                .skeleton
                .evidence
                .empty_bounds
                .iter()
                .any(|(previous, literal)| previous == name && *literal == bound)
        {
            return Ok(());
        }
        self.skeleton
            .evidence
            .empty_bounds
            .push((name.clone(), bound));
        let empty = self.equation_atom(&Form::Sym(name.clone()), &Form::Str(Vec::new()))?;
        self.skeleton.lemmas.push(vec![!bound, empty]);
        Ok(())
    }

    /// The concatenation standing for the string term `form`, its extended
    /// subterms purified.
    pub(super) fn string_term(&mut self, form: &Form, depth: usize) -> Result<Form, String> {
        if depth > super::SKELETON_DEPTH {
            return Err("a term past the nesting bound".into());
        }
        if self.concatenation(form) {
            return Ok(form.clone());
        }
        if let (Some("str.at"), Some([subject, index])) = (form.head(), form.args()) {
            if constant(index).is_some_and(|index| index.is_zero()) {
                if let (Some("str.substr"), Some([base, start, count])) =
                    (subject.head(), subject.args())
                {
                    let guard = list(
                        "and",
                        vec![
                            list(">=", vec![start.clone(), numeral(0)]),
                            list(">", vec![count.clone(), numeral(0)]),
                        ],
                    );
                    let direct = list("str.at", vec![base.clone(), start.clone()]);
                    return self.string_term(
                        &list("ite", vec![guard, direct, Form::Str(Vec::new())]),
                        depth + 1,
                    );
                }
            }
        }
        if let (
            Some(head @ ("str.replace" | "str.replace_all")),
            Some([subject, pattern, replacement]),
        ) = (form.head(), form.args())
        {
            let subject = self.string_term(subject, depth + 1)?;
            let pattern = self.string_term(pattern, depth + 1)?;
            let replacement = self.string_term(replacement, depth + 1)?;
            if pattern == Form::Str(Vec::new()) && head == "str.replace_all" {
                return Ok(subject);
            }
            if pattern == replacement {
                return Ok(subject);
            }
            if let (Form::Str(word), Form::Str(needle)) = (&subject, &pattern) {
                if find(word, needle, 0).is_none() {
                    return Ok(subject);
                }
            }
        }
        match (form.head(), form.args()) {
            (Some("str.++"), Some(args)) => {
                let parts = args
                    .iter()
                    .map(|a| self.string_term(a, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                Ok(list("str.++", parts))
            }
            (
                Some(
                    "str.substr" | "str.at" | "str.replace" | "str.replace_all" | "str.replace_re"
                    | "str.replace_re_all" | "str.from_int" | "ite",
                ),
                Some(_),
            ) => match ground(form) {
                Some(value) => Ok(value.form()),
                None => self.purify(form, Sort::String, depth),
            },
            (Some(other), _) => Err(format!(
                "a string term the Boolean layer does not read: {other}"
            )),
            (None, _) => {
                Err("a term that is not a concatenation of variables and constants".into())
            }
        }
    }

    /// The length of a concatenation as a linear term.
    fn length_of(&self, form: &Form) -> Form {
        match form {
            Form::Str(word) => numeral(i64::try_from(word.len()).unwrap_or(i64::MAX)),
            Form::Sym(_) => list("str.len", vec![form.clone()]),
            Form::OtherLiteral(_) | Form::Num(_) | Form::Reserved(_) | Form::Keyword(_) => {
                list("str.len", vec![form.clone()])
            }
            Form::List(_) => list(
                "+",
                form.args()
                    .unwrap_or_default()
                    .iter()
                    .map(|part| self.length_of(part))
                    .collect(),
            ),
        }
    }

    /// A variable standing for the concatenation `form`: the variable
    /// itself, or a fresh one defined equal to it.
    fn variable_of(&mut self, form: &Form) -> Result<Form, String> {
        if let Form::Sym(_) = form {
            return Ok(form.clone());
        }
        if let Some(var) = self.purified.get(form) {
            return Ok(var.clone());
        }
        let var = self.fresh_variable(Sort::String);
        self.skeleton.evidence.definitions.push(Definition {
            name: var.sym_text().unwrap().into(),
            term: form.clone(),
            sort: Sort::String,
            alias: true,
        });
        let defined = self.equation_atom(&var, form)?;
        self.skeleton.lemmas.push(vec![defined]);
        self.purified.insert(form.clone(), var.clone());
        Ok(var)
    }

    /// The membership of the concatenation `form` in the language `expr`.
    pub(super) fn membership_of(&mut self, form: &Form, expr: Form) -> Result<Lit, String> {
        let var = self.variable_of(form)?;
        let atom = list("str.in_re", vec![var, expr]);
        let negative = list("not", vec![atom.clone()]);
        self.atom_of(&atom, Some(negative), false)
    }

    /// The constant-pattern reduction, or a concatenation witness whose
    /// truth is checked on the parsed assertions.
    pub(super) fn predicate(
        &mut self,
        head: &str,
        args: &[Form],
        depth: usize,
    ) -> Result<Lit, String> {
        let [first, second] = args else {
            return Err(format!("a {head} without two arguments"));
        };
        if let Some(Ground::Bool(truth)) = ground(&list(head, args.to_vec())) {
            return Ok(self.top.lit(!truth));
        }
        let (subject, needle) = match head {
            "str.contains" => (first, second),
            _ => (second, first),
        };
        let Some(word) = needle.str_chars() else {
            if unary_subject(subject, &mut None, 0) {
                return self.atom_of(
                    &list("str.prefixof", vec![needle.clone(), subject.clone()]),
                    None,
                    false,
                );
            }
            let mut used = Vec::new();
            let mut fuel = super::super::script::MAX_EXPANDED_NODES;
            let fixed = pinned_term(subject, &self.source_pins, &mut used, &mut fuel)
                .zip(pinned_term(needle, &self.source_pins, &mut used, &mut fuel));
            if let Some((fixed_subject, fixed_needle)) = fixed {
                let args = if head == "str.contains" {
                    vec![fixed_subject, fixed_needle]
                } else {
                    vec![fixed_needle, fixed_subject]
                };
                if let Some(Ground::Bool(truth)) = ground(&list(head, args)) {
                    let result = self.atom_of(
                        &list(
                            head,
                            args_for_predicate(head, subject.clone(), needle.clone()),
                        ),
                        None,
                        false,
                    )?;
                    let mut fixing = Vec::new();
                    for name in used {
                        let word = self.source_pins[&name].clone();
                        fixing.push(self.equation_atom(&sym(&name), &Form::Str(word))?);
                    }
                    let mut clause: Vec<_> = fixing.iter().map(|&literal| !literal).collect();
                    clause.push(if truth { result } else { !result });
                    self.skeleton
                        .evidence
                        .reductions
                        .push(Reduction::GroundPredicate {
                            result,
                            fixing,
                            truth,
                        });
                    self.skeleton.lemmas.push(clause);
                    return Ok(result);
                }
            }
            let subject = self.string_term(subject, depth + 1)?;
            let found = self.string_term(needle, depth + 1)?;
            let rest = self.fresh_variable(Sort::String);
            let parts = match head {
                "str.contains" => vec![rest, found, self.fresh_variable(Sort::String)],
                "str.prefixof" => vec![found, rest],
                _ => vec![rest, found],
            };
            // Source-root admission rejects these witness equations as refutations.
            return self.equation_atom(&subject, &concat(parts));
        };
        let subject = self.string_term(subject, depth + 1)?;
        let found = Form::Str(word.to_vec());
        let piece = list("str.to_re", vec![found.clone()]);
        let (expr, parts) = match head {
            "str.contains" => {
                let (k1, k2) = (
                    self.fresh_variable(Sort::String),
                    self.fresh_variable(Sort::String),
                );
                (containing(word), vec![k1, found, k2])
            }
            "str.prefixof" => (
                list("re.++", vec![piece, sym("re.all")]),
                vec![found, self.fresh_variable(Sort::String)],
            ),
            _ => (
                list("re.++", vec![sym("re.all"), piece]),
                vec![self.fresh_variable(Sort::String), found],
            ),
        };
        let holds = self.split_literal(&subject, expr)?;
        match (head, parts.as_slice()) {
            ("str.contains", [prefix, _, suffix]) => {
                self.skeleton
                    .evidence
                    .reductions
                    .push(Reduction::Predicate {
                        subject: subject.clone(),
                        pattern: word.to_vec(),
                        prefix: Some(prefix.clone()),
                        suffix: suffix.clone(),
                        holds,
                    })
            }
            ("str.prefixof", [_, suffix]) => {
                self.skeleton
                    .evidence
                    .reductions
                    .push(Reduction::Predicate {
                        subject: subject.clone(),
                        pattern: word.to_vec(),
                        prefix: None,
                        suffix: suffix.clone(),
                        holds,
                    })
            }
            _ => {}
        }
        let split = self.equation_atom(&subject, &concat(parts))?;
        self.lemma(vec![!holds, split]);
        Ok(holds)
    }

    /// A fresh literal for the membership of `form` in `expr`: false only
    /// with the membership's negation. Its truth is given by the split the
    /// caller adds, never by the membership itself, whose automaton grows
    /// with each positive membership intersected with it.
    fn split_literal(&mut self, form: &Form, expr: Form) -> Result<Lit, String> {
        let member = self.membership_of(form, expr)?;
        let holds = self.fresh()?.pos();
        self.skeleton
            .evidence
            .proxies
            .push((holds.var(), member, self.lazy.is_none()));
        self.lemma(vec![holds, !member]);
        Ok(holds)
    }

    /// The fresh variable of an extended term, made and reduced on its
    /// first occurrence.
    fn purify(&mut self, form: &Form, sort: Sort, depth: usize) -> Result<Form, String> {
        let key = self.term_key(form, depth)?;
        if let Some(var) = self.purified.get(&key) {
            return Ok(var.clone());
        }
        let (Some(head), Some(args)) = (form.head(), form.args()) else {
            return Err("an extended term without arguments".into());
        };
        let var = self.fresh_variable(sort);
        self.skeleton.evidence.definitions.push(Definition {
            name: var.sym_text().unwrap().into(),
            term: form.clone(),
            sort,
            alias: false,
        });
        match (head, args) {
            ("str.substr", [s, i, n]) => {
                let n = self.int_term(n, depth + 1)?;
                self.substring(&var, s, i, n, depth)?;
            }
            ("str.at", [s, i]) => self.substring(&var, s, i, numeral(1), depth)?,
            ("str.replace", [x, y, z]) => self.replace(&var, x, y, z, depth)?,
            ("str.replace_all", [x, y, z]) => {
                self.string_term(x, depth + 1)?;
                self.string_term(y, depth + 1)?;
                self.string_term(z, depth + 1)?;
            }
            ("str.replace_re" | "str.replace_re_all", [x, regex, z]) => {
                let subject = self.string_term(x, depth + 1)?;
                super::read_expr(regex, 0)
                    .map_err(|reason| format!("replacement regex: {reason}"))?;
                self.string_term(z, depth + 1)?;
                let language = list("re.++", vec![sym("re.all"), regex.clone(), sym("re.all")]);
                let occurs = self.membership_of(&subject, language)?;
                let unchanged = self.equation_atom(&var, &subject)?;
                self.skeleton
                    .evidence
                    .reductions
                    .push(Reduction::ReplacementAbsence {
                        result: var.clone(),
                        occurs,
                    });
                self.skeleton.lemmas.push(vec![occurs, unchanged]);
            }
            ("str.indexof", [x, y, n]) => self.index_of(&var, x, y, n, depth)?,
            ("str.to_int", [s]) => self.read_int(&var, s, depth)?,
            ("str.from_int", [n]) => self.write_int(&var, n, depth)?,
            ("div" | "mod", [a, b]) => self.division(&var, head, a, b, depth)?,
            ("ite", [c, a, b]) => self.choice(&var, sort, c, a, b, depth)?,
            _ => return Err(format!("a {head} with the wrong arguments")),
        }
        self.purified.insert(key, var.clone());
        Ok(var)
    }

    /// A nonzero constant divisor gives linear quotient and remainder
    /// constraints. These candidates still require parsed-assertion evaluation;
    /// the source-root checker does not admit division refutations.
    fn division(
        &mut self,
        result: &Form,
        head: &str,
        a: &Form,
        b: &Form,
        depth: usize,
    ) -> Result<(), String> {
        let a = self.int_term(a, depth + 1)?;
        let b = self.int_term(b, depth + 1)?;
        let divisor = constant(&b);
        if divisor.as_ref().is_some_and(ExactInteger::is_zero) {
            return Err("an integer division by zero".into());
        }
        let other = self.fresh_variable(Sort::Int);
        let (quotient, remainder) = if head == "div" {
            (result.clone(), other)
        } else {
            (other, result.clone())
        };
        let nonnegative = self.comparison_atom(">=", remainder.clone(), numeral(0))?;
        self.lemma(vec![nonnegative]);
        if let Some(divisor) = divisor {
            let product = list("*", vec![integer(&divisor), quotient]);
            let sum = list("+", vec![product, remainder.clone()]);
            let equation = self.comparison_atom("=", a, sum)?;
            let bounded = self.comparison_atom("<", remainder, integer(&divisor.abs()))?;
            self.lemma(vec![equation]);
            self.lemma(vec![bounded]);
            Ok(())
        } else {
            self.division_candidates(&a, &b, &quotient, &remainder)
        }
    }

    /// Enumerating small quotients keeps a variable divisor's candidates linear.
    /// Missing quotients supply no refutation; every proposed model is evaluated.
    fn division_candidates(
        &mut self,
        numerator: &Form,
        divisor: &Form,
        quotient: &Form,
        remainder: &Form,
    ) -> Result<(), String> {
        const QUOTIENT_BOUND: i64 = 8;
        let positive = self.comparison_atom(">", divisor.clone(), numeral(0))?;
        let negative = self.comparison_atom("<", divisor.clone(), numeral(0))?;
        let below_positive = self.comparison_atom("<", remainder.clone(), divisor.clone())?;
        let below_negative =
            self.comparison_atom("<", remainder.clone(), list("-", vec![divisor.clone()]))?;
        self.lemma(vec![positive, negative]);
        self.lemma(vec![!positive, below_positive]);
        self.lemma(vec![!negative, below_negative]);
        let mut choices = Vec::new();
        for value in -QUOTIENT_BOUND..=QUOTIENT_BOUND {
            let chosen = self.comparison_atom("=", quotient.clone(), numeral(value))?;
            let product = list("*", vec![numeral(value), divisor.clone()]);
            let sum = list("+", vec![product, remainder.clone()]);
            let equation = self.comparison_atom("=", numerator.clone(), sum)?;
            self.lemma(vec![!chosen, equation]);
            choices.push(chosen);
        }
        self.lemma(choices);
        Ok(())
    }

    /// `w = (str.substr s i n)`: when `0 <= i < |s|` and `n > 0`,
    /// `s = k1 ++ w ++ k2` with `|k1| = i`, `|w| <= n`, and `|k2|` either
    /// `|s| - (i + n)` or zero; otherwise `w` is empty.
    fn substring(
        &mut self,
        w: &Form,
        s: &Form,
        i: &Form,
        n: Form,
        depth: usize,
    ) -> Result<(), String> {
        let s = self.string_term(s, depth + 1)?;
        let i = self.int_term(i, depth + 1)?;
        let len_s = self.length_of(&s);
        let (k1, k2) = (
            self.fresh_variable(Sort::String),
            self.fresh_variable(Sort::String),
        );
        self.skeleton
            .evidence
            .reductions
            .push(Reduction::Substring {
                result: w.clone(),
                prefix: k1.clone(),
                suffix: k2.clone(),
            });
        let guards = [
            self.comparison_atom(">=", i.clone(), numeral(0))?,
            self.comparison_atom(">", len_s.clone(), i.clone())?,
            self.comparison_atom(">", n.clone(), numeral(0))?,
        ];
        let inside = self.and(&guards)?;
        let split = self.equation_atom(&s, &concat(vec![k1.clone(), w.clone(), k2.clone()]))?;
        let prefix = self.comparison_atom("=", self.length_of(&k1), i.clone())?;
        let rest = list("-", vec![len_s, list("+", vec![i, n.clone()])]);
        let short = self.comparison_atom("=", self.length_of(&k2), rest)?;
        let last = self.comparison_atom("=", self.length_of(&k2), numeral(0))?;
        let bounded = self.comparison_atom("<=", self.length_of(w), n)?;
        let empty = self.equation_atom(w, &Form::Str(Vec::new()))?;
        self.lemma(vec![!inside, split]);
        self.lemma(vec![!inside, prefix]);
        self.lemma(vec![!inside, short, last]);
        self.lemma(vec![!inside, bounded]);
        self.lemma(vec![inside, empty]);
        Ok(())
    }

    /// `w = (str.replace x y z)` for a constant `y`, lazily: `z ++ x` when
    /// `y` is empty; when `x` contains `y`, `x = k1 ++ y ++ k2` and
    /// `w = k1 ++ z ++ k2` with no earlier `y` in `k1` and all of `y` but
    /// its last letter; otherwise `x`.
    fn replace(
        &mut self,
        w: &Form,
        x: &Form,
        y: &Form,
        z: &Form,
        depth: usize,
    ) -> Result<(), String> {
        if y.str_chars().is_none() {
            return self.replace_candidates(w, x, y, z, depth);
        }
        let y = pattern(y, "str.replace")?.to_vec();
        let x = self.string_term(x, depth + 1)?;
        let z = self.string_term(z, depth + 1)?;
        self.lazy = Some(Vec::new());
        let built = self.replace_lemmas(w, &x, &y, &z);
        let clauses = self.lazy.take().unwrap_or_default();
        let occurrence = built?;
        self.skeleton.evidence.lazy.push(LazyBundle::Replace {
            result: w.clone(),
            occurrence,
        });
        let term = list("str.replace", vec![x, Form::Str(y), z]);
        self.push_lazy(w, term, false, clauses);
        Ok(())
    }

    /// Candidate splits for a symbolic pattern. Earliest-occurrence and
    /// absent-pattern cases still require evaluation of the parsed source.
    fn replace_candidates(
        &mut self,
        w: &Form,
        x: &Form,
        y: &Form,
        z: &Form,
        depth: usize,
    ) -> Result<(), String> {
        let x = self.string_term(x, depth + 1)?;
        let y = self.string_term(y, depth + 1)?;
        let z = self.string_term(z, depth + 1)?;
        self.lazy = Some(Vec::new());
        let built = (|| -> Result<(), String> {
            let empty = self.equation_atom(&y, &Form::Str(Vec::new()))?;
            let prepended = self.equation_atom(w, &concat(vec![z.clone(), x.clone()]))?;
            let (prefix, suffix) = (
                self.fresh_variable(Sort::String),
                self.fresh_variable(Sort::String),
            );
            let occurs =
                self.equation_atom(&x, &concat(vec![prefix.clone(), y.clone(), suffix.clone()]))?;
            let replaced = self.equation_atom(w, &concat(vec![prefix, z.clone(), suffix]))?;
            let unchanged = self.equation_atom(w, &x)?;
            self.lemma(vec![!empty, prepended]);
            self.lemma(vec![empty, !occurs, replaced]);
            self.lemma(vec![empty, occurs, unchanged]);
            Ok(())
        })();
        let clauses = self.lazy.take().unwrap_or_default();
        built?;
        self.push_lazy(w, list("str.replace", vec![x, y, z]), false, clauses);
        Ok(())
    }

    fn replace_lemmas(
        &mut self,
        w: &Form,
        x: &Form,
        y: &[CodePoint],
        z: &Form,
    ) -> Result<Option<Occurrence>, String> {
        if y.is_empty() {
            let prepended = self.equation_atom(w, &concat(vec![z.clone(), x.clone()]))?;
            self.lemma(vec![prepended]);
            return Ok(None);
        }
        let occurs = self.split_literal(x, containing(y))?;
        let (k1, k2) = (
            self.fresh_variable(Sort::String),
            self.fresh_variable(Sort::String),
        );
        let found = Form::Str(y.to_vec());
        let split = self.equation_atom(x, &concat(vec![k1.clone(), found, k2.clone()]))?;
        let replaced = self.equation_atom(w, &concat(vec![k1.clone(), z.clone(), k2.clone()]))?;
        let (first, before) = self.first_occurrence(&k1, y)?;
        let unchanged = self.equation_atom(w, x)?;
        self.lemma(vec![!occurs, split]);
        self.lemma(vec![!occurs, replaced]);
        self.lemma(vec![!occurs, first]);
        self.lemma(vec![occurs, unchanged]);
        Ok(Some(Occurrence {
            holds: occurs,
            prefix: k1,
            suffix: k2,
            before,
        }))
    }

    /// The literal stating that `k1` followed by all of `y` but its last
    /// letter does not contain `y`: no occurrence of `y` starts in `k1`;
    /// with the fresh variable standing for that concatenation.
    fn first_occurrence(&mut self, k1: &Form, y: &[CodePoint]) -> Result<(Lit, Form), String> {
        let head = Form::Str(y[..y.len() - 1].to_vec());
        let before = self.fresh_variable(Sort::String);
        let defined = self.equation_atom(&before, &concat(vec![k1.clone(), head]))?;
        self.lemma(vec![defined]);
        Ok((!self.membership_of(&before, containing(y))?, before))
    }

    /// `r = (str.indexof x y n)` for a constant `y`. Eagerly, `r` is `-1`
    /// or at least `n`, at most `|x|`, and at least `-1`. Lazily: `-1`
    /// unless `0 <= n <= |x|`; then, with `x = p ++ x'` and `|p| = n`, `n`
    /// when `y` is empty, and otherwise `n + |k1|` for the first
    /// `x' = k1 ++ y ++ k2` when `x'` contains `y`, and `-1` when not.
    fn index_of(
        &mut self,
        r: &Form,
        x: &Form,
        y: &Form,
        n: &Form,
        depth: usize,
    ) -> Result<(), String> {
        if y.str_chars().is_none() {
            return self.index_candidates(r, x, y, n, depth);
        }
        let y = pattern(y, "str.indexof")?.to_vec();
        let x = self.string_term(x, depth + 1)?;
        let n = self.int_term(n, depth + 1)?;
        self.skeleton
            .evidence
            .reductions
            .push(Reduction::Index(r.clone()));
        let len_x = self.length_of(&x);
        let missing = self.comparison_atom("=", r.clone(), numeral(-1))?;
        let after = self.comparison_atom(">=", r.clone(), n.clone())?;
        let within = self.comparison_atom("<=", r.clone(), len_x.clone())?;
        let above = self.comparison_atom(">=", r.clone(), numeral(-1))?;
        self.lemma(vec![missing, after]);
        self.lemma(vec![within]);
        self.lemma(vec![above]);
        self.lazy = Some(Vec::new());
        let built = self.index_lemmas(r, &x, &y, &n, len_x, missing);
        let clauses = self.lazy.take().unwrap_or_default();
        self.skeleton.evidence.lazy.push(built?);
        let term = list("str.indexof", vec![x, Form::Str(y), n]);
        self.push_lazy(r, term, true, clauses);
        Ok(())
    }

    /// Candidate positions for a symbolic pattern. A split can select a
    /// later occurrence; only the parsed-source evaluator can publish SAT.
    fn index_candidates(
        &mut self,
        r: &Form,
        x: &Form,
        y: &Form,
        n: &Form,
        depth: usize,
    ) -> Result<(), String> {
        let x = self.string_term(x, depth + 1)?;
        let y = self.string_term(y, depth + 1)?;
        let n = self.int_term(n, depth + 1)?;
        self.lazy = Some(Vec::new());
        let built = (|| -> Result<(), String> {
            let missing = self.comparison_atom("=", r.clone(), numeral(-1))?;
            let bounds = [
                self.comparison_atom(">=", n.clone(), numeral(0))?,
                self.comparison_atom("<=", n.clone(), self.length_of(&x))?,
            ];
            let inside = self.and(&bounds)?;
            let empty = self.equation_atom(&y, &Form::Str(Vec::new()))?;
            let (skipped, rest, prefix, suffix) = (
                self.fresh_variable(Sort::String),
                self.fresh_variable(Sort::String),
                self.fresh_variable(Sort::String),
                self.fresh_variable(Sort::String),
            );
            let split = self.equation_atom(&x, &concat(vec![skipped.clone(), rest.clone()]))?;
            let start = self.comparison_atom("=", self.length_of(&skipped), n.clone())?;
            let at_start = self.comparison_atom("=", r.clone(), n.clone())?;
            let occurs =
                self.equation_atom(&rest, &concat(vec![prefix.clone(), y.clone(), suffix]))?;
            let at_match = self.comparison_atom(
                "=",
                r.clone(),
                list("+", vec![n.clone(), self.length_of(&prefix)]),
            )?;
            self.lemma(vec![inside, missing]);
            self.lemma(vec![!inside, split]);
            self.lemma(vec![!inside, start]);
            self.lemma(vec![!inside, !empty, at_start]);
            self.lemma(vec![!inside, empty, !occurs, at_match]);
            self.lemma(vec![!inside, empty, occurs, missing]);
            Ok(())
        })();
        let clauses = self.lazy.take().unwrap_or_default();
        built?;
        self.push_lazy(r, list("str.indexof", vec![x, y, n]), true, clauses);
        Ok(())
    }

    fn index_lemmas(
        &mut self,
        r: &Form,
        x: &Form,
        y: &[CodePoint],
        n: &Form,
        len_x: Form,
        missing: Lit,
    ) -> Result<LazyBundle, String> {
        let mut start = None;
        let (inside, suffix) = if constant(n).is_some_and(|v| v.is_zero()) {
            (self.top.pos(), x.clone())
        } else {
            let bounds = [
                self.comparison_atom(">=", n.clone(), numeral(0))?,
                self.comparison_atom("<=", n.clone(), len_x)?,
            ];
            let inside = self.and(&bounds)?;
            let (p, rest) = (
                self.fresh_variable(Sort::String),
                self.fresh_variable(Sort::String),
            );
            let split = self.equation_atom(x, &concat(vec![p.clone(), rest.clone()]))?;
            let skipped = self.comparison_atom("=", self.length_of(&p), n.clone())?;
            self.lemma(vec![!inside, split]);
            self.lemma(vec![!inside, skipped]);
            self.lemma(vec![inside, missing]);
            start = Some((p, rest.clone()));
            (inside, rest)
        };
        if y.is_empty() {
            let at_n = self.comparison_atom("=", r.clone(), n.clone())?;
            self.lemma(vec![!inside, at_n]);
            return Ok(LazyBundle::Index {
                result: r.clone(),
                start,
                occurrence: None,
            });
        }
        let occurs = self.split_literal(&suffix, containing(y))?;
        let (k1, k2) = (
            self.fresh_variable(Sort::String),
            self.fresh_variable(Sort::String),
        );
        let found = Form::Str(y.to_vec());
        let split = self.equation_atom(&suffix, &concat(vec![k1.clone(), found, k2.clone()]))?;
        let position = list("+", vec![n.clone(), self.length_of(&k1)]);
        let at = self.comparison_atom("=", r.clone(), position)?;
        let (first, before) = self.first_occurrence(&k1, y)?;
        self.lemma(vec![!inside, occurs, missing]);
        self.lemma(vec![!inside, !occurs, split]);
        self.lemma(vec![!inside, !occurs, at]);
        self.lemma(vec![!inside, !occurs, first]);
        Ok(LazyBundle::Index {
            result: r.clone(),
            start,
            occurrence: Some(Occurrence {
                holds: occurs,
                prefix: k1,
                suffix: k2,
                before,
            }),
        })
    }

    /// `n = (str.to_int s)`, lazily: `-1` unless `s` is a nonempty word of
    /// digits, and then at least `0`. A letter `(str.at ..)` is split into
    /// its ten digits; any other `s` is `c1 ++ .. ++ cK ++ t`, each `ci` a
    /// digit or empty, `t` empty unless no `ci` is, and `n` the digits'
    /// value, read in order, when `t` is empty.
    fn read_int(&mut self, n: &Form, s: &Form, depth: usize) -> Result<(), String> {
        let single = s.head() == Some("str.at");
        let upper = match (s.head(), s.args()) {
            (Some("str.at"), Some([_, _])) => Some(ExactInteger::from(9)),
            (Some("str.substr"), Some([_, _, count])) => constant(count).and_then(|count| {
                if count <= ExactInteger::from(0) {
                    Some(ExactInteger::from(-1))
                } else {
                    let digits = count
                        .as_small()
                        .and_then(|v| u32::try_from(v).ok())
                        .filter(|&v| v as usize <= CONVERSION_DIGITS)?;
                    Some(
                        ExactInteger::from(10)
                            .pow(digits)
                            .sub(&ExactInteger::from(1)),
                    )
                }
            }),
            _ => None,
        };
        self.skeleton
            .evidence
            .reductions
            .push(Reduction::ToIntBounds {
                result: n.clone(),
                upper: upper.clone(),
            });
        let lower = self.comparison_atom(">=", n.clone(), numeral(-1))?;
        self.skeleton.lemmas.push(vec![lower]);
        if let Some(upper) = upper {
            let high = self.comparison_atom("<=", n.clone(), integer(&upper))?;
            self.skeleton.lemmas.push(vec![high]);
        }
        let s = self.string_term(s, depth + 1)?;
        self.lazy = Some(Vec::new());
        let built = self.read_int_lemmas(n, &s, single);
        let clauses = self.lazy.take().unwrap_or_default();
        self.skeleton.evidence.lazy.push(LazyBundle::ToInt {
            result: n.clone(),
            reading: built?,
        });
        self.push_lazy(n, list("str.to_int", vec![s]), true, clauses);
        Ok(())
    }

    fn read_int_lemmas(
        &mut self,
        n: &Form,
        s: &Form,
        single: bool,
    ) -> Result<Option<Reading>, String> {
        let digits = self.membership_of(s, list("re.+", vec![digit()]))?;
        let invalid = self.comparison_atom("=", n.clone(), numeral(-1))?;
        let valued = self.comparison_atom(">=", n.clone(), numeral(0))?;
        self.lemma(vec![digits, invalid]);
        self.lemma(vec![!digits, valued]);
        if single {
            self.digit_lemmas(n, s, digits, None)?;
            return Ok(None);
        }
        let nothing = Form::Str(Vec::new());
        let mut parts = Vec::new();
        let mut empties = Vec::new();
        let mut positions = Vec::new();
        let mut value = numeral(0);
        for _ in 0..CONVERSION_DIGITS {
            let c = self.fresh_variable(Sort::String);
            let d = self.fresh_variable(Sort::Int);
            let read = self.fresh_variable(Sort::Int);
            let empty = self.equation_atom(&c, &nothing)?;
            self.digit_lemmas(&d, &c, digits, Some(empty))?;
            let kept = self.comparison_atom("=", read.clone(), value.clone())?;
            let shifted = list(
                "+",
                vec![list("*", vec![numeral(10), value.clone()]), d.clone()],
            );
            let next = self.comparison_atom("=", read.clone(), shifted)?;
            self.lemma(vec![!empty, kept]);
            self.lemma(vec![empty, next]);
            positions.push((c.clone(), d, read.clone()));
            parts.push(c);
            empties.push(empty);
            value = read;
        }
        let rest = self.fresh_variable(Sort::String);
        parts.push(rest.clone());
        let split = self.equation_atom(s, &concat(parts))?;
        let ended = self.equation_atom(&rest, &nothing)?;
        let read = self.comparison_atom("=", n.clone(), value)?;
        self.lemma(vec![!digits, split]);
        for empty in empties {
            self.lemma(vec![ended, !empty]);
        }
        self.lemma(vec![!digits, !ended, read]);
        Ok(Some(Reading { positions, rest }))
    }

    /// `d` is the digit the letter `c` spells, between `0` and `9`: when
    /// `digits` holds, `c` is one of the ten digit words, or empty when
    /// `empty` is given and holds.
    fn digit_lemmas(
        &mut self,
        d: &Form,
        c: &Form,
        digits: Lit,
        empty: Option<Lit>,
    ) -> Result<(), String> {
        let high = self.comparison_atom("<=", d.clone(), numeral(9))?;
        let mut cases = vec![!digits];
        cases.extend(empty);
        for (byte, value) in (b'0'..=b'9').zip(0..) {
            let spelled = self.equation_atom(c, &letter(byte))?;
            let valued = self.comparison_atom("=", d.clone(), numeral(value))?;
            self.lemma(vec![!spelled, valued]);
            let mut back = vec![!digits, !valued, spelled];
            back.extend(empty);
            self.lemma(back);
            cases.push(spelled);
        }
        self.lemma(cases);
        match empty {
            Some(_) => {
                let low = self.comparison_atom(">=", d.clone(), numeral(0))?;
                self.lemma(vec![low]);
                self.lemma(vec![high]);
            }
            None => self.lemma(vec![!digits, high]),
        }
        Ok(())
    }

    /// `s = (str.from_int n)`, lazily: empty when `n` is negative, and
    /// otherwise `0` or a word of digits with no leading zero, whose value
    /// as `str.to_int` reads it is `n`.
    fn write_int(&mut self, s: &Form, n: &Form, depth: usize) -> Result<(), String> {
        let n = self.int_term(n, depth + 1)?;
        self.lazy = Some(Vec::new());
        let built = self.write_int_lemmas(s, &n);
        let clauses = self.lazy.take().unwrap_or_default();
        let (read, reading) = built?;
        self.skeleton.evidence.lazy.push(LazyBundle::FromInt {
            result: s.clone(),
            read,
            reading,
        });
        self.push_lazy(s, list("str.from_int", vec![n]), false, clauses);
        Ok(())
    }

    fn write_int_lemmas(&mut self, s: &Form, n: &Form) -> Result<(Form, Reading), String> {
        let valued = self.comparison_atom(">=", n.clone(), numeral(0))?;
        let empty = self.equation_atom(s, &Form::Str(Vec::new()))?;
        let leading = list(
            "re.++",
            vec![
                list("re.range", vec![letter(b'1'), letter(b'9')]),
                list("re.*", vec![digit()]),
            ],
        );
        let zero = list("str.to_re", vec![letter(b'0')]);
        let canonical = self.membership_of(s, list("re.union", vec![zero, leading]))?;
        let read = self.fresh_variable(Sort::Int);
        let reading = self
            .read_int_lemmas(&read, s, false)?
            .ok_or("a str.from_int reading of one letter")?;
        let same = self.comparison_atom("=", read.clone(), n.clone())?;
        self.lemma(vec![valued, empty]);
        self.lemma(vec![!valued, canonical]);
        self.lemma(vec![!valued, same]);
        Ok((read, reading))
    }

    /// `v = (ite c a b)`: `v = a` when `c` holds and `v = b` when not.
    fn choice(
        &mut self,
        v: &Form,
        sort: Sort,
        c: &Form,
        a: &Form,
        b: &Form,
        depth: usize,
    ) -> Result<(), String> {
        self.skeleton
            .evidence
            .reductions
            .push(Reduction::Choice(v.clone()));
        let condition = self.encode(c, depth + 1)?;
        let (then, otherwise) = match sort {
            Sort::Int => {
                let (a, b) = (self.int_term(a, depth + 1)?, self.int_term(b, depth + 1)?);
                (
                    self.comparison_atom("=", v.clone(), a)?,
                    self.comparison_atom("=", v.clone(), b)?,
                )
            }
            _ => {
                let (a, b) = (
                    self.string_term(a, depth + 1)?,
                    self.string_term(b, depth + 1)?,
                );
                (self.equation_atom(v, &a)?, self.equation_atom(v, &b)?)
            }
        };
        self.lemma(vec![!condition, then]);
        self.lemma(vec![condition, otherwise]);
        Ok(())
    }

    fn push_lazy(&mut self, variable: &Form, term: Form, integer: bool, clauses: Vec<Vec<Lit>>) {
        if let Form::Sym(name) = variable {
            self.skeleton.lazy.push(Lazy {
                variable: name.clone(),
                term,
                integer,
                clauses,
            });
        }
    }

    pub(super) fn conversion_range_lemmas(&mut self, lowered: &Lowered) -> Result<(), String> {
        let conversions: Vec<_> = self
            .skeleton
            .evidence
            .definitions
            .iter()
            .filter_map(|definition| {
                if definition.alias {
                    return None;
                }
                let (Some("str.to_int"), Some([at])) =
                    (definition.term.head(), definition.term.args())
                else {
                    return None;
                };
                let (Some("str.at"), Some([Form::Sym(subject), _])) = (at.head(), at.args()) else {
                    return None;
                };
                Some((sym(&definition.name), subject.clone()))
            })
            .collect();
        if conversions.is_empty() {
            return Ok(());
        }
        let sources: FxHashMap<_, _> = conversions
            .iter()
            .map(|(_, source)| (source.as_str(), ()))
            .collect();
        let members: FxHashMap<_, _> = self.skeleton.atoms.iter().filter(|atom| {
            matches!((atom.positive.head(), atom.positive.args()),
                (Some("str.in_re"), Some([Form::Sym(name), _])) if sources.contains_key(name.as_str()))
        }).map(|atom| (&atom.positive, atom.var.pos())).collect();
        if members.is_empty() {
            return Ok(());
        }
        let mut observed: FxHashMap<String, Vec<(Lit, u8)>> = FxHashMap::default();
        let mut pending: Vec<_> = lowered.assertions.iter().collect();
        while let Some(form) = pending.pop() {
            if let (Some("str.in_re"), Some([Form::Sym(name), regex])) = (form.head(), form.args())
            {
                if sources.contains_key(name.as_str())
                    && self
                        .declarations
                        .get(name.as_str())
                        .is_some_and(|(_, sort)| *sort == Sort::String)
                {
                    if let (Some("re.+" | "re.*"), Some([range])) = (regex.head(), regex.args()) {
                        if let (Some("re.range"), Some([Form::Str(low), Form::Str(high)])) =
                            (range.head(), range.args())
                        {
                            if let ([low], [high]) = (low.as_slice(), high.as_slice()) {
                                if low.as_u32() >= u32::from(b'0')
                                    && low <= high
                                    && high.as_u32() <= u32::from(b'9')
                                {
                                    if let Some(&guard) = members.get(form) {
                                        let item = (guard, (high.as_u32() - u32::from(b'0')) as u8);
                                        let group = observed.entry(name.clone()).or_default();
                                        if !group.contains(&item) {
                                            group.push(item);
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if let Form::List(items) = form {
                pending.extend(items.iter().skip(1));
            }
        }
        for (result, subject) in conversions {
            for (guard, upper) in observed.get(&subject).into_iter().flatten() {
                let bound =
                    self.comparison_atom("<=", result.clone(), numeral(i64::from(*upper)))?;
                self.skeleton
                    .evidence
                    .reductions
                    .push(Reduction::DigitRange {
                        result: result.clone(),
                        guard: *guard,
                        upper: *upper,
                    });
                self.skeleton.lemmas.push(vec![!*guard, bound]);
            }
        }
        Ok(())
    }

    /// Lemmas between atoms on one unknown, so the search meets no conflict
    /// a single value decides: an atom fixing an integer unknown, a length,
    /// or a word implies the truth of every integer atom over that unknown
    /// alone, and two atoms fixing different words exclude each other.
    pub(super) fn value_lemmas(&mut self) {
        let mut over: FxHashMap<Form, Vec<usize>> = FxHashMap::default();
        let mut fixing: Vec<(usize, Form, Form)> = Vec::new();
        let mut words: FxHashMap<Form, Vec<(usize, Form)>> = FxHashMap::default();
        for (index, atom) in self.skeleton.atoms.iter().enumerate() {
            let (Some(relation), Some([a, b])) = (atom.positive.head(), atom.positive.args())
            else {
                continue;
            };
            if atom.integer {
                let mut found = Vec::new();
                unknowns(&atom.positive, &mut found);
                if let [unknown] = &found[..] {
                    over.entry(unknown.clone()).or_default().push(index);
                    if relation == "=" {
                        for (side, other) in [(a, b), (b, a)] {
                            if side == unknown {
                                if let Some(value) = constant(other) {
                                    fixing.push((index, unknown.clone(), integer(&value)));
                                }
                            }
                        }
                    }
                }
            } else if relation == "=" {
                for (side, other) in [(a, b), (b, a)] {
                    if let (Form::Sym(_), Some(Ground::Word(word))) = (side, ground(other)) {
                        let length = list("str.len", vec![side.clone()]);
                        let size = numeral(i64::try_from(word.len()).unwrap_or(i64::MAX));
                        fixing.push((index, length, size));
                        words
                            .entry(side.clone())
                            .or_default()
                            .push((index, other.clone()));
                    }
                }
            }
        }
        let mut lemmas = Vec::new();
        for (fixed, unknown, value) in &fixing {
            let known = FxHashMap::from_iter([(unknown.clone(), value.clone())]);
            for &other in over.get(unknown).map(Vec::as_slice).unwrap_or_default() {
                if other == *fixed {
                    continue;
                }
                let atom = &self.skeleton.atoms[other];
                if let Some(truth) = comparison_value(&atom.positive, &known) {
                    let implied = atom.var.lit(!truth);
                    lemmas.push(vec![self.skeleton.atoms[*fixed].var.neg(), implied]);
                }
            }
        }
        for fixed in words.values() {
            for (i, (a, word_a)) in fixed.iter().enumerate() {
                for (b, word_b) in &fixed[i + 1..] {
                    if ground(word_a) != ground(word_b) {
                        let (a, b) = (self.skeleton.atoms[*a].var, self.skeleton.atoms[*b].var);
                        lemmas.push(vec![a.neg(), b.neg()]);
                    }
                }
            }
        }
        self.skeleton.lemmas.extend(lemmas);
    }
}

/// The unknowns of an integer form: its symbols that are not numerals,
/// and its lengths, each once.
fn unknowns(form: &Form, out: &mut Vec<Form>) {
    match form {
        Form::Sym(_) if constant(form).is_none() => {
            if !out.contains(form) {
                out.push(form.clone());
            }
        }
        Form::List(_) if form.head() == Some("str.len") => {
            if !out.contains(form) {
                out.push(form.clone());
            }
        }
        Form::List(items) => {
            for item in &items[1..] {
                unknowns(item, out);
            }
        }
        _ => {}
    }
}

/// The truth of the comparison `form` once each known unknown is replaced
/// by its value, when both sides are then constant.
pub(super) fn comparison_value(form: &Form, known: &FxHashMap<Form, Form>) -> Option<bool> {
    let (relation, [a, b]) = (form.head()?, form.args()?) else {
        return None;
    };
    let (a, b) = (
        constant(&replaced(a, known))?,
        constant(&replaced(b, known))?,
    );
    Some(match relation {
        "=" => a == b,
        "<" => a < b,
        "<=" => a <= b,
        ">" => a > b,
        _ => a >= b,
    })
}

/// The form with each known subterm replaced by its value.
fn replaced(form: &Form, known: &FxHashMap<Form, Form>) -> Form {
    if let Some(value) = known.get(form) {
        return value.clone();
    }
    match form {
        Form::List(items) => Form::List(items.iter().map(|i| replaced(i, known)).collect()),
        _ => form.clone(),
    }
}

/// The negation of the comparison `relation` of `a` and `b`: the opposite
/// strict or non-strict order, which the integer step solves directly, or
/// for `=` its negation, a disequality the length step takes lazily.
pub(super) fn negated_comparison(relation: &str, a: Form, b: Form) -> Form {
    let opposite = match relation {
        "<" => ">=",
        "<=" => ">",
        ">" => "<=",
        ">=" => "<",
        _ => return list("not", vec![list(relation, vec![a, b])]),
    };
    list(opposite, vec![a, b])
}
