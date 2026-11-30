//! Independent admission of the extended skeleton's eager reductions and
//! of its lazy `str.indexof`, `str.replace`, `str.to_int` and
//! `str.from_int` groups.

use super::{Skeleton, Sort};

#[path = "boolean_reduction_terms.rs"]
mod terms;
use crate::check_control::CheckControl;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::lit::{Lit, Var};
use crate::engine::strings::form::Form;
use crate::engine::strings::script::{Declaration, Lowered};
use crate::exact::ExactInteger;
use crate::regular_language::CodePoint;
use terms::*;

#[derive(Clone, Debug)]
pub(super) enum Gate {
    And(Var, Vec<Lit>),
    Xor(Var, Lit, Lit),
    Choice(Var, Lit, Lit, Lit),
}

#[derive(Clone, Debug)]
pub(super) struct Definition {
    pub(super) name: String,
    pub(super) term: Form,
    pub(super) sort: Sort,
    pub(super) alias: bool,
}

#[derive(Clone, Debug)]
pub(super) struct CheckedMeanings {
    positive: FxHashMap<Var, Form>,
    definitions: FxHashMap<String, Definition>,
    declarations: Vec<Declaration>,
}

impl CheckedMeanings {
    pub(super) fn positive(&self, literal: Lit) -> Option<&Form> {
        self.positive.get(&literal.var())
    }

    pub(super) fn signed(&self, literal: Lit) -> Result<Form> {
        let positive = self.positive(literal).ok_or("unknown checked atom")?;
        if !literal.is_negated() {
            return Ok(positive.clone());
        }
        match (positive.head(), positive.args()) {
            (Some("str.in_re"), Some([_, _])) => Ok(neg(positive.clone())),
            (Some("="), Some([Form::Sym(name), word @ Form::Str(_)]))
            | (Some("="), Some([word @ Form::Str(_), Form::Sym(name)])) => Ok(neg(app(
                "str.in_re",
                [s(name), app("str.to_re", [word.clone()])],
            ))),
            _ => Err("unsupported negative string atom"),
        }
    }

    pub(super) fn definition(&self, name: &str) -> Option<&Definition> {
        self.definitions.get(name)
    }

    pub(super) fn declarations(&self) -> &[Declaration] {
        &self.declarations
    }
}

#[derive(Clone, Debug)]
pub(super) enum Reduction {
    GroundPredicate {
        result: Lit,
        fixing: Vec<Lit>,
        truth: bool,
    },
    ReplacementAbsence {
        result: Form,
        occurs: Lit,
    },
    Substring {
        result: Form,
        prefix: Form,
        suffix: Form,
    },
    Choice(Form),
    Index(Form),
    ToIntBounds {
        result: Form,
        upper: Option<ExactInteger>,
    },
    DigitRange {
        result: Form,
        guard: Lit,
        upper: u8,
    },
    Predicate {
        subject: Form,
        pattern: Vec<CodePoint>,
        prefix: Option<Form>,
        suffix: Form,
        holds: Lit,
    },
}

/// A first-occurrence split of a subject around a constant pattern: the
/// proxy `holds`, the witnesses around the match, and the witness standing
/// for `prefix` followed by all of the pattern but its last letter.
#[derive(Clone, Debug)]
pub(super) struct Occurrence {
    pub(super) holds: Lit,
    pub(super) prefix: Form,
    pub(super) suffix: Form,
    pub(super) before: Form,
}

/// The witnesses of a word read as a number position by position: each
/// position's letter, digit and value so far, and the rest after the last
/// position.
#[derive(Clone, Debug)]
pub(super) struct Reading {
    pub(super) positions: Vec<(Form, Form, Form)>,
    pub(super) rest: Form,
}

/// The witnesses of a lazy group: for `str.indexof`, the split of the
/// subject at a start that is not the constant zero, and the occurrence
/// unless the pattern is empty; for `str.replace`, the occurrence unless the
/// pattern is empty; for `str.to_int`, the reading unless the argument is a
/// `str.at` term; for `str.from_int`, the number read back and its reading.
#[derive(Clone, Debug)]
pub(super) enum LazyBundle {
    Index {
        result: Form,
        start: Option<(Form, Form)>,
        occurrence: Option<Occurrence>,
    },
    Replace {
        result: Form,
        occurrence: Option<Occurrence>,
    },
    ToInt {
        result: Form,
        reading: Option<Reading>,
    },
    FromInt {
        result: Form,
        read: Form,
        reading: Reading,
    },
}

#[derive(Clone, Debug, Default)]
pub(super) struct Evidence {
    pub(super) gates: Vec<Gate>,
    pub(super) roots: Vec<Lit>,
    pub(super) fresh: Vec<(String, Sort)>,
    pub(super) definitions: Vec<Definition>,
    pub(super) proxies: Vec<(Var, Lit, bool)>,
    pub(super) empty_bounds: Vec<(String, Lit)>,
    pub(super) reductions: Vec<Reduction>,
    pub(super) lazy: Vec<LazyBundle>,
}

/// The positions a conversion reading may claim: a bound on the checker's
/// work, never on its soundness.
const READING_POSITIONS: usize = 32;

/// The letter of the decimal digit `value`.
fn digit_point(value: u8) -> Result<CodePoint> {
    CodePoint::new(u32::from(b'0' + value)).ok_or("digit code point")
}

/// `re.range "0" "9"`.
fn digits_range() -> Result<Form> {
    Ok(app(
        "re.range",
        [
            Form::Str(vec![digit_point(0)?]),
            Form::Str(vec![digit_point(9)?]),
        ],
    ))
}

fn clause_key(clause: &[Lit]) -> Vec<Lit> {
    let mut key = clause.to_vec();
    key.sort_unstable();
    key.dedup();
    key
}
struct Checker<'a> {
    skeleton: &'a Skeleton,
    control: &'a CheckControl,
    sorts: FxHashMap<String, Type>,
    originals: FxHashSet<String>,
    definitions: FxHashMap<String, &'a Definition>,
    meanings: FxHashMap<Var, Form>,
    literal_cache: FxHashMap<Lit, Form>,
    term_cache: FxHashMap<Form, (Type, Form)>,
    visiting: FxHashSet<String>,
    visiting_literals: FxHashSet<Var>,
    witnesses: FxHashSet<String>,
    fuel: usize,
}

type Result<T> = std::result::Result<T, &'static str>;

impl<'a> Checker<'a> {
    fn tick(&mut self, depth: usize) -> Result<()> {
        self.fuel = self.fuel.checked_sub(1).ok_or("reduction work bound")?;
        if depth > super::SKELETON_DEPTH || self.control.poll().is_err() {
            return Err("reduction check stopped");
        }
        Ok(())
    }
    fn assign(&mut self, var: Var, meaning: Form) -> Result<()> {
        if var.0 >= self.skeleton.variables || self.meanings.insert(var, meaning).is_some() {
            return Err("reused Boolean identity");
        }
        Ok(())
    }
    fn literal(&mut self, literal: Lit, depth: usize) -> Result<Form> {
        self.tick(depth)?;
        if let Some(form) = self.literal_cache.get(&literal) {
            return Ok(form.clone());
        }
        if !self.visiting_literals.insert(literal.var()) {
            return Err("cyclic Boolean definition");
        }
        let meaning = self
            .meanings
            .get(&literal.var())
            .cloned()
            .ok_or("unbound literal")?;
        let meaning = self.expand_literals(&meaning, depth + 1)?;
        let (sort, form) = self.term(&meaning, depth + 1)?;
        if sort != Type::Bool {
            return Err("non-Boolean literal");
        }
        let form = if literal.is_negated() {
            self.not(form)?
        } else {
            form
        };
        self.visiting_literals.remove(&literal.var());
        self.literal_cache.insert(literal, form.clone());
        Ok(form)
    }
    fn reference(literal: Lit) -> Form {
        app("#literal", [s(&literal.index().to_string())])
    }
    fn expand_literals(&mut self, form: &Form, depth: usize) -> Result<Form> {
        self.tick(depth)?;
        if form.head() == Some("#literal") {
            let [Form::Sym(index)] = form.args().ok_or("malformed literal reference")? else {
                return Err("malformed literal reference");
            };
            let index: u32 = index.parse().map_err(|_| "literal overflow")?;
            return self.literal(Lit(index), depth + 1);
        }
        match form {
            Form::List(items) => Ok(Form::List(
                items
                    .iter()
                    .map(|item| self.expand_literals(item, depth + 1))
                    .collect::<Result<_>>()?,
            )),
            _ => Ok(form.clone()),
        }
    }
    fn normalized(&mut self, form: Form) -> Result<Form> {
        Ok(self.term(&form, 0)?.1)
    }
    fn semantic_clause(&mut self, clause: &[Lit]) -> Result<Vec<Form>> {
        let mut forms = clause
            .iter()
            .map(|&literal| self.literal(literal, 0))
            .collect::<Result<Vec<_>>>()?;
        order(&mut forms);
        forms.dedup();
        Ok(forms)
    }
    fn expected_clause(&mut self, forms: Vec<Form>) -> Result<Vec<Form>> {
        let mut forms = forms
            .into_iter()
            .map(|form| self.normalized(form))
            .collect::<Result<Vec<_>>>()?;
        order(&mut forms);
        forms.dedup();
        Ok(forms)
    }
    fn own_witness(&mut self, form: &Form) -> Result<()> {
        self.own_witness_of(form, Type::String)
    }
    /// Registers `form` as a fresh witness of `sort` that no other reduction
    /// owns.
    fn own_witness_of(&mut self, form: &Form, sort: Type) -> Result<()> {
        let Form::Sym(name) = form else {
            return Err("non-variable witness");
        };
        if self.sorts.get(name) != Some(&sort)
            || self.originals.contains(name)
            || self.definitions.contains_key(name)
            || !self.witnesses.insert(name.clone())
        {
            return Err("reused or nonfresh witness");
        }
        Ok(())
    }
    fn original_term(&self, form: &Form) -> Result<Form> {
        let Form::Sym(name) = form else {
            return Err("non-variable result");
        };
        let definition = self
            .definitions
            .get(name)
            .ok_or("unbound reduction result")?;
        if definition.alias {
            return Err("alias used as result");
        }
        Ok(definition.term.clone())
    }
    fn source_only(&mut self, form: &Form) -> Result<()> {
        let form = self.normalized(form.clone())?;
        let mut pending = vec![&form];
        while let Some(form) = pending.pop() {
            match form {
                Form::Sym(name)
                    if self.sorts.contains_key(name) && !self.originals.contains(name) =>
                {
                    return Err("witness in reduction source")
                }
                Form::List(items) => pending.extend(items.iter().skip(1)),
                _ => {}
            }
        }
        Ok(())
    }
    fn schemas(&mut self) -> Result<Vec<Vec<Form>>> {
        let mut expected = Vec::new();
        let mut empty_bounds = FxHashSet::default();
        for (name, bound) in &self.skeleton.evidence.empty_bounds {
            self.tick(0)?;
            if self.sorts.get(name) != Some(&Type::String)
                || bound.is_negated()
                || !empty_bounds.insert((name.as_str(), *bound))
            {
                return Err("invalid empty-length bound");
            }
            let upper = self.normalized(relation("<=", len(s(name)), n(0)))?;
            if self.literal(*bound, 0)? != upper {
                return Err("empty-length premise mismatch");
            }
            let empty = eq(s(name), Form::Str(Vec::new()));
            expected.push(vec![neg(upper), empty]);
        }
        for &(proxy, member, eager) in &self.skeleton.evidence.proxies {
            if eager {
                expected.push(vec![Self::reference(proxy.pos()), Self::reference(!member)]);
            }
        }
        for definition in &self.skeleton.evidence.definitions {
            if definition.alias {
                expected.push(vec![eq(s(&definition.name), definition.term.clone())]);
            } else {
                self.source_only(&definition.term)?;
            }
        }
        for reduction in &self.skeleton.evidence.reductions {
            match reduction {
                Reduction::ReplacementAbsence { result, occurs } => {
                    let source = self.original_term(result)?;
                    let (Some("str.replace_re" | "str.replace_re_all"), Some([subject, regex, _])) =
                        (source.head(), source.args())
                    else {
                        return Err("regex replacement origin");
                    };
                    let occurrence = app(
                        "str.in_re",
                        [
                            subject.clone(),
                            app("re.++", [s("re.all"), regex.clone(), s("re.all")]),
                        ],
                    );
                    if self.literal(*occurs, 0)? != self.normalized(occurrence)? {
                        return Err("replacement occurrence mismatch");
                    }
                    expected.push(vec![
                        Self::reference(*occurs),
                        eq(result.clone(), subject.clone()),
                    ]);
                }
                Reduction::GroundPredicate {
                    result,
                    fixing,
                    truth,
                } => {
                    let mut known = FxHashMap::default();
                    let mut clause = Vec::new();
                    for &literal in fixing {
                        if literal.is_negated() {
                            return Err("negative ground premise");
                        }
                        let source = self.literal(literal, 0)?;
                        let (Some("="), Some([a, b])) = (source.head(), source.args()) else {
                            return Err("ground premise shape");
                        };
                        let (name, word) = match (a, b) {
                            (Form::Sym(name), Form::Str(word))
                            | (Form::Str(word), Form::Sym(name)) => (name, word),
                            _ => return Err("ground premise value"),
                        };
                        if known.insert(name.clone(), word.clone()).is_some() {
                            return Err("duplicate ground premise");
                        }
                        clause.push(neg(source));
                    }
                    let target = self.literal(*result, 0)?;
                    if !matches!(
                        target.head(),
                        Some("str.contains" | "str.prefixof" | "str.suffixof")
                    ) {
                        return Err("ground predicate origin");
                    }
                    fn substitute(
                        form: &Form,
                        known: &FxHashMap<String, Vec<CodePoint>>,
                        control: &CheckControl,
                    ) -> Result<Form> {
                        control.poll().map_err(|_| "ground check stopped")?;
                        match form {
                            Form::Sym(name) => known
                                .get(name)
                                .cloned()
                                .map(Form::Str)
                                .ok_or("unfixed ground symbol"),
                            Form::Str(_) => Ok(form.clone()),
                            Form::List(items) => {
                                let mut parts =
                                    vec![items.first().ok_or("empty ground application")?.clone()];
                                for item in &items[1..] {
                                    parts.push(substitute(item, known, control)?);
                                }
                                Ok(Form::List(parts))
                            }
                            _ => Err("unsupported ground term"),
                        }
                    }
                    let fixed = substitute(&target, &known, self.control)?;
                    if super::super::original::ground_truth(&fixed, self.control) != Some(*truth) {
                        return Err("ground predicate truth");
                    }
                    clause.push(if *truth { target } else { neg(target) });
                    expected.push(clause);
                }
                Reduction::Substring {
                    result,
                    prefix,
                    suffix,
                } => {
                    self.own_witness(prefix)?;
                    self.own_witness(suffix)?;
                    let source = self.original_term(result)?;
                    let (subject, start, count) = match (source.head(), source.args()) {
                        (Some("str.substr"), Some([subject, start, count])) => {
                            (subject.clone(), start.clone(), count.clone())
                        }
                        (Some("str.at"), Some([subject, start])) => {
                            (subject.clone(), start.clone(), n(1))
                        }
                        _ => return Err("substring origin"),
                    };
                    let guard = app(
                        "and",
                        [
                            relation(">=", start.clone(), n(0)),
                            relation(">", len(subject.clone()), start.clone()),
                            relation(">", count.clone(), n(0)),
                        ],
                    );
                    expected.extend([
                        vec![
                            neg(guard.clone()),
                            eq(
                                subject.clone(),
                                app("str.++", [prefix.clone(), result.clone(), suffix.clone()]),
                            ),
                        ],
                        vec![neg(guard.clone()), eq(len(prefix.clone()), start.clone())],
                        vec![
                            neg(guard.clone()),
                            eq(
                                len(suffix.clone()),
                                app("-", [len(subject), app("+", [start, count.clone()])]),
                            ),
                            eq(len(suffix.clone()), n(0)),
                        ],
                        vec![
                            neg(guard.clone()),
                            relation("<=", len(result.clone()), count),
                        ],
                        vec![guard, eq(result.clone(), Form::Str(Vec::new()))],
                    ]);
                }
                Reduction::Choice(result) => {
                    let source = self.original_term(result)?;
                    let (Some("ite"), Some([condition, a, b])) = (source.head(), source.args())
                    else {
                        return Err("choice origin");
                    };
                    expected.extend([
                        vec![neg(condition.clone()), eq(result.clone(), a.clone())],
                        vec![condition.clone(), eq(result.clone(), b.clone())],
                    ]);
                }
                Reduction::Index(result) => {
                    let source = self.original_term(result)?;
                    let (Some("str.indexof"), Some([subject, Form::Str(_), start])) =
                        (source.head(), source.args())
                    else {
                        return Err("index origin");
                    };
                    expected.extend([
                        vec![
                            eq(result.clone(), n(-1)),
                            relation(">=", result.clone(), start.clone()),
                        ],
                        vec![relation("<=", result.clone(), len(subject.clone()))],
                        vec![relation(">=", result.clone(), n(-1))],
                    ]);
                }
                Reduction::ToIntBounds { result, upper } => {
                    let source = self.original_term(result)?;
                    let (Some("str.to_int"), Some([subject])) = (source.head(), source.args())
                    else {
                        return Err("conversion bound origin");
                    };
                    expected.push(vec![relation(">=", result.clone(), n(-1))]);
                    if let Some(upper) = upper {
                        let count = match (subject.head(), subject.args()) {
                            (Some("str.at"), Some([_, _])) => ExactInteger::from(1),
                            (Some("str.substr"), Some([_, _, count])) => {
                                let normalized = self.normalized(count.clone())?;
                                integer(&normalized).ok_or("conversion bound count")?
                            }
                            _ => return Err("conversion bound subject"),
                        };
                        let actual = if count <= ExactInteger::from(0) {
                            ExactInteger::from(-1)
                        } else {
                            let digits = count
                                .as_small()
                                .and_then(|v| u32::try_from(v).ok())
                                .filter(|&v| v as usize <= READING_POSITIONS)
                                .ok_or("conversion bound work")?;
                            ExactInteger::from(10)
                                .pow(digits)
                                .sub(&ExactInteger::from(1))
                        };
                        if *upper != actual {
                            return Err("conversion upper mismatch");
                        }
                        expected.push(vec![relation("<=", result.clone(), number(upper))]);
                    }
                }
                Reduction::DigitRange {
                    result,
                    guard,
                    upper,
                } => {
                    if guard.is_negated() {
                        return Err("negative digit-range guard");
                    }
                    let source = self.original_term(result)?;
                    let (Some("str.to_int"), Some([at])) = (source.head(), source.args()) else {
                        return Err("digit-range conversion origin");
                    };
                    let (Some("str.at"), Some([subject @ Form::Sym(_), _])) =
                        (at.head(), at.args())
                    else {
                        return Err("digit-range letter origin");
                    };
                    let member = self.literal(*guard, 0)?;
                    let (Some("str.in_re"), Some([base, regex])) = (member.head(), member.args())
                    else {
                        return Err("digit-range membership");
                    };
                    if base != subject {
                        return Err("digit-range source mismatch");
                    }
                    let (Some("re.+" | "re.*"), Some([range])) = (regex.head(), regex.args())
                    else {
                        return Err("digit-range repetition");
                    };
                    let (Some("re.range"), Some([Form::Str(low), Form::Str(high)])) =
                        (range.head(), range.args())
                    else {
                        return Err("digit-range alphabet");
                    };
                    let ([low], [high]) = (low.as_slice(), high.as_slice()) else {
                        return Err("digit-range endpoints");
                    };
                    if low.as_u32() < u32::from(b'0')
                        || low > high
                        || high.as_u32() > u32::from(b'9')
                        || high.as_u32() - u32::from(b'0') != u32::from(*upper)
                    {
                        return Err("digit-range upper mismatch");
                    }
                    expected.push(vec![
                        neg(member),
                        relation("<=", result.clone(), n(i64::from(*upper))),
                    ]);
                }
                Reduction::Predicate {
                    subject,
                    pattern,
                    prefix,
                    suffix,
                    holds,
                } => {
                    if !self
                        .skeleton
                        .evidence
                        .proxies
                        .iter()
                        .any(|&(proxy, _, eager)| eager && proxy.pos() == *holds)
                    {
                        return Err("predicate without eager proxy");
                    }
                    self.source_only(subject)?;
                    self.own_witness(suffix)?;
                    let pattern = Form::Str(pattern.clone());
                    let (head, args, parts) = if let Some(prefix) = prefix {
                        self.own_witness(prefix)?;
                        (
                            "str.contains",
                            vec![subject.clone(), pattern.clone()],
                            vec![prefix.clone(), pattern, suffix.clone()],
                        )
                    } else {
                        (
                            "str.prefixof",
                            vec![pattern.clone(), subject.clone()],
                            vec![pattern, suffix.clone()],
                        )
                    };
                    let predicate = self.normalized(app(head, args))?;
                    if self.literal(*holds, 0)? != predicate {
                        return Err("predicate proxy mismatch");
                    }
                    expected.push(vec![
                        neg(predicate),
                        eq(subject.clone(), app("str.++", parts)),
                    ]);
                }
            }
        }
        expected
            .into_iter()
            .map(|forms| {
                let forms = forms
                    .into_iter()
                    .map(|form| self.expand_literals(&form, 0))
                    .collect::<Result<Vec<_>>>()?;
                self.expected_clause(forms)
            })
            .collect()
    }
    /// The clauses of an occurrence of `pattern` in `subject`, each but the
    /// definition of `before` and the proxy's implication guarded by
    /// `outside`, and the proxy's literal.
    fn occurrence(
        &mut self,
        subject: &Form,
        pattern: &[CodePoint],
        occurrence: &Occurrence,
        outside: &[Form],
        expected: &mut Vec<Vec<Form>>,
    ) -> Result<Form> {
        let Occurrence {
            holds,
            prefix,
            suffix,
            before,
        } = occurrence;
        self.own_witness(prefix)?;
        self.own_witness(suffix)?;
        self.own_witness(before)?;
        let member = self
            .skeleton
            .evidence
            .proxies
            .iter()
            .find(|&&(proxy, _, eager)| !eager && proxy.pos() == *holds)
            .map(|&(_, member, _)| member)
            .ok_or("occurrence without lazy proxy")?;
        let word = Form::Str(pattern.to_vec());
        let contains = |subject: &Form| app("str.contains", [subject.clone(), word.clone()]);
        let predicate = self.normalized(contains(subject))?;
        if self.literal(*holds, 0)? != predicate {
            return Err("occurrence proxy mismatch");
        }
        let holds = Self::reference(*holds);
        let head = Form::Str(pattern[..pattern.len() - 1].to_vec());
        let guarded = |forms: Vec<Form>| [outside.to_vec(), forms].concat();
        expected.extend([
            vec![holds.clone(), Self::reference(!member)],
            guarded(vec![
                neg(holds.clone()),
                eq(
                    subject.clone(),
                    app("str.++", [prefix.clone(), word.clone(), suffix.clone()]),
                ),
            ]),
            guarded(vec![neg(holds.clone()), neg(contains(before))]),
            vec![eq(before.clone(), app("str.++", [prefix.clone(), head]))],
        ]);
        Ok(holds)
    }
    /// The clauses of a lazy group, re-derived from its result's origin.
    fn lazy_schema(&mut self, bundle: &LazyBundle) -> Result<Vec<Vec<Form>>> {
        let mut expected = Vec::new();
        match bundle {
            LazyBundle::Replace { result, occurrence } => {
                let source = self.original_term(result)?;
                let (Some("str.replace"), Some([subject, Form::Str(pattern), with])) =
                    (source.head(), source.args())
                else {
                    return Err("replace origin");
                };
                match (pattern.is_empty(), occurrence) {
                    (true, None) => expected.push(vec![eq(
                        result.clone(),
                        app("str.++", [with.clone(), subject.clone()]),
                    )]),
                    (false, Some(occurrence)) => {
                        let holds =
                            self.occurrence(subject, pattern, occurrence, &[], &mut expected)?;
                        expected.extend([
                            vec![
                                neg(holds.clone()),
                                eq(
                                    result.clone(),
                                    app(
                                        "str.++",
                                        [
                                            occurrence.prefix.clone(),
                                            with.clone(),
                                            occurrence.suffix.clone(),
                                        ],
                                    ),
                                ),
                            ],
                            vec![holds, eq(result.clone(), subject.clone())],
                        ]);
                    }
                    _ => return Err("replace occurrence shape"),
                }
            }
            LazyBundle::Index {
                result,
                start,
                occurrence,
            } => {
                let source = self.original_term(result)?;
                let (Some("str.indexof"), Some([subject, Form::Str(pattern), from])) =
                    (source.head(), source.args())
                else {
                    return Err("index origin");
                };
                let missing = eq(result.clone(), n(-1));
                let from_zero =
                    integer(&self.normalized(from.clone())?).is_some_and(|v| v.is_zero());
                let (outside, suffix) = match (from_zero, start) {
                    // The guard of a start at constant zero is the true literal.
                    (true, None) => (self.literal(Var(0).neg(), 0)?, subject.clone()),
                    (false, Some((skipped, rest))) => {
                        self.own_witness(skipped)?;
                        self.own_witness(rest)?;
                        let inside = app(
                            "and",
                            [
                                relation(">=", from.clone(), n(0)),
                                relation("<=", from.clone(), len(subject.clone())),
                            ],
                        );
                        expected.extend([
                            vec![
                                neg(inside.clone()),
                                eq(
                                    subject.clone(),
                                    app("str.++", [skipped.clone(), rest.clone()]),
                                ),
                            ],
                            vec![neg(inside.clone()), eq(len(skipped.clone()), from.clone())],
                            vec![inside.clone(), missing.clone()],
                        ]);
                        (neg(inside), rest.clone())
                    }
                    _ => return Err("index start shape"),
                };
                match (pattern.is_empty(), occurrence) {
                    (true, None) => {
                        expected.push(vec![outside, eq(result.clone(), from.clone())]);
                    }
                    (false, Some(occurrence)) => {
                        let holds = self.occurrence(
                            &suffix,
                            pattern,
                            occurrence,
                            std::slice::from_ref(&outside),
                            &mut expected,
                        )?;
                        let position = app("+", [from.clone(), len(occurrence.prefix.clone())]);
                        expected.extend([
                            vec![outside.clone(), holds.clone(), missing],
                            vec![outside, neg(holds), eq(result.clone(), position)],
                        ]);
                    }
                    _ => return Err("index occurrence shape"),
                }
            }
            LazyBundle::ToInt { result, reading } => {
                let source = self.original_term(result)?;
                let (Some("str.to_int"), Some([subject])) = (source.head(), source.args()) else {
                    return Err("conversion origin");
                };
                // A letter only when the original argument is a `str.at` term.
                let letter = subject.head() == Some("str.at");
                self.reading(result, subject, letter, reading.as_ref(), &mut expected)?;
            }
            LazyBundle::FromInt {
                result,
                read,
                reading,
            } => {
                let source = self.original_term(result)?;
                let (Some("str.from_int"), Some([number])) = (source.head(), source.args()) else {
                    return Err("conversion origin");
                };
                self.own_witness_of(read, Type::Int)?;
                let valued = relation(">=", number.clone(), n(0));
                let canonical = app(
                    "re.union",
                    [
                        app("str.to_re", [Form::Str(vec![digit_point(0)?])]),
                        app(
                            "re.++",
                            [
                                app(
                                    "re.range",
                                    [
                                        Form::Str(vec![digit_point(1)?]),
                                        Form::Str(vec![digit_point(9)?]),
                                    ],
                                ),
                                app("re.*", [digits_range()?]),
                            ],
                        ),
                    ],
                );
                expected.extend([
                    vec![valued.clone(), eq(result.clone(), Form::Str(Vec::new()))],
                    vec![
                        neg(valued.clone()),
                        app("str.in_re", [result.clone(), canonical]),
                    ],
                    vec![neg(valued), eq(read.clone(), number.clone())],
                ]);
                self.reading(read, result, false, Some(reading), &mut expected)?;
            }
        }
        expected
            .into_iter()
            .map(|forms| {
                let forms = forms
                    .into_iter()
                    .map(|form| self.expand_literals(&form, 0))
                    .collect::<Result<Vec<_>>>()?;
                self.expected_clause(forms)
            })
            .collect()
    }
    /// The clauses reading `subject` as the number `value`: `-1` unless it is
    /// a nonempty word of digits; a `letter` is one of the ten digit words,
    /// any other word is read position by position.
    fn reading(
        &mut self,
        value: &Form,
        subject: &Form,
        letter: bool,
        reading: Option<&Reading>,
        expected: &mut Vec<Vec<Form>>,
    ) -> Result<()> {
        let digits = app(
            "str.in_re",
            [subject.clone(), app("re.+", [digits_range()?])],
        );
        expected.extend([
            vec![digits.clone(), eq(value.clone(), n(-1))],
            vec![neg(digits.clone()), relation(">=", value.clone(), n(0))],
        ]);
        let reading = match (letter, reading) {
            (true, None) => {
                Self::digit_cases(value, subject, &digits, None, expected)?;
                expected.push(vec![neg(digits), relation("<=", value.clone(), n(9))]);
                return Ok(());
            }
            (false, Some(reading)) => reading,
            _ => return Err("conversion reading shape"),
        };
        if reading.positions.is_empty() || reading.positions.len() > READING_POSITIONS {
            return Err("conversion reading length");
        }
        let nothing = Form::Str(Vec::new());
        let mut parts = Vec::new();
        let mut previous = n(0);
        for (letter, digit, read) in &reading.positions {
            self.own_witness(letter)?;
            self.own_witness_of(digit, Type::Int)?;
            self.own_witness_of(read, Type::Int)?;
            let empty = eq(letter.clone(), nothing.clone());
            Self::digit_cases(digit, letter, &digits, Some(&empty), expected)?;
            expected.extend([
                vec![relation(">=", digit.clone(), n(0))],
                vec![relation("<=", digit.clone(), n(9))],
                vec![neg(empty.clone()), eq(read.clone(), previous.clone())],
                vec![
                    empty.clone(),
                    eq(
                        read.clone(),
                        app("+", [app("*", [n(10), previous]), digit.clone()]),
                    ),
                ],
            ]);
            parts.push(letter.clone());
            previous = read.clone();
        }
        self.own_witness(&reading.rest)?;
        let ended = eq(reading.rest.clone(), nothing);
        parts.push(reading.rest.clone());
        expected.push(vec![
            neg(digits.clone()),
            eq(subject.clone(), app("str.++", parts)),
        ]);
        for (letter, _, _) in &reading.positions {
            expected.push(vec![
                ended.clone(),
                neg(eq(letter.clone(), Form::Str(Vec::new()))),
            ]);
        }
        expected.push(vec![neg(digits), neg(ended), eq(value.clone(), previous)]);
        Ok(())
    }
    /// `digit` is the value of the letter `letter` spells: each digit word
    /// gives its value, and when `digits` holds, a value gives its word and
    /// `letter` is a digit word, or empty when `empty` holds.
    fn digit_cases(
        digit: &Form,
        letter: &Form,
        digits: &Form,
        empty: Option<&Form>,
        expected: &mut Vec<Vec<Form>>,
    ) -> Result<()> {
        let mut cases = vec![neg(digits.clone())];
        cases.extend(empty.cloned());
        for value in 0..10 {
            let spelled = eq(letter.clone(), Form::Str(vec![digit_point(value)?]));
            let valued = eq(digit.clone(), n(i64::from(value)));
            expected.push(vec![neg(spelled.clone()), valued.clone()]);
            let mut back = vec![neg(digits.clone()), neg(valued), spelled.clone()];
            back.extend(empty.cloned());
            expected.push(back);
            cases.push(spelled);
        }
        expected.push(cases);
        Ok(())
    }
    /// Admits every lazy group: its clauses are exactly those its bundle
    /// re-derives, each as often.
    fn lazy_groups(&mut self) -> Result<()> {
        let skeleton = self.skeleton;
        let mut bundles: FxHashMap<&str, &LazyBundle> = FxHashMap::default();
        for bundle in &skeleton.evidence.lazy {
            let (LazyBundle::Index { result, .. }
            | LazyBundle::Replace { result, .. }
            | LazyBundle::ToInt { result, .. }
            | LazyBundle::FromInt { result, .. }) = bundle;
            let Form::Sym(name) = result else {
                return Err("non-variable result");
            };
            if bundles.insert(name, bundle).is_some() {
                return Err("repeated lazy evidence");
            }
        }
        for group in &skeleton.lazy {
            let bundle = bundles
                .remove(group.variable.as_str())
                .ok_or("lazy group without evidence")?;
            let mut counts = FxHashMap::<Vec<Form>, isize>::default();
            for expected in self.lazy_schema(bundle)? {
                *counts.entry(expected).or_default() += 1;
            }
            for clause in &group.clauses {
                *counts.entry(self.semantic_clause(clause)?).or_default() -= 1;
            }
            if counts.values().any(|&count| count != 0) {
                return Err("unadmitted lazy group");
            }
        }
        if !bundles.is_empty() {
            return Err("lazy evidence without group");
        }
        Ok(())
    }
    fn value_lemma(&mut self, clause: &[Lit]) -> Result<bool> {
        if clause.len() != 2 {
            return Ok(false);
        }
        for (premise, conclusion) in [(clause[0], clause[1]), (clause[1], clause[0])] {
            if !premise.is_negated() {
                continue;
            }
            let Some(fixed) = self
                .skeleton
                .atoms
                .iter()
                .find(|atom| atom.var == premise.var())
            else {
                continue;
            };
            let Some(target) = self
                .skeleton
                .atoms
                .iter()
                .find(|atom| atom.var == conclusion.var())
            else {
                continue;
            };
            let (Some("="), Some([a, b])) = (fixed.positive.head(), fixed.positive.args()) else {
                continue;
            };
            for (variable, value) in [(a, b), (b, a)] {
                let value = self.normalized(value.clone())?;
                if fixed.integer && integer(&value).is_some() && target.integer {
                    if !matches!(variable, Form::Sym(_)) && variable.head() != Some("str.len") {
                        continue;
                    }
                    if self.integer_implication(variable, &value, target, conclusion)? {
                        return Ok(true);
                    }
                } else if !fixed.integer {
                    let (Form::Sym(_), Form::Str(word)) = (variable, &value) else {
                        continue;
                    };
                    if target.integer {
                        let key = len(variable.clone());
                        let value =
                            n(i64::try_from(word.len()).map_err(|_| "word length overflow")?);
                        if self.integer_implication(&key, &value, target, conclusion)? {
                            return Ok(true);
                        }
                    } else if conclusion.is_negated() {
                        let (Some("="), Some([c, d])) =
                            (target.positive.head(), target.positive.args())
                        else {
                            continue;
                        };
                        for (other, word_b) in [(c, d), (d, c)] {
                            if other == variable {
                                let word_b = self.normalized(word_b.clone())?;
                                if matches!(word_b, Form::Str(_)) && word_b != value {
                                    return Ok(true);
                                }
                            }
                        }
                    }
                }
            }
        }
        Ok(false)
    }
    fn integer_implication(
        &mut self,
        variable: &Form,
        value: &Form,
        target: &super::Atom,
        conclusion: Lit,
    ) -> Result<bool> {
        fn replace(form: &Form, variable: &Form, value: &Form) -> Option<Form> {
            if form == variable {
                return Some(value.clone());
            }
            if integer(form).is_some() {
                return Some(form.clone());
            }
            let (head, args) = (form.head()?, form.args()?);
            if !matches!(head, "=" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*") {
                return None;
            }
            Some(app(
                head,
                args.iter()
                    .map(|arg| replace(arg, variable, value))
                    .collect::<Option<Vec<_>>>()?,
            ))
        }
        let Some(replaced) = replace(&target.positive, variable, value) else {
            return Ok(false);
        };
        let result = self.normalized(replaced)?;
        Ok(result
            == s(if conclusion.is_negated() {
                "false"
            } else {
                "true"
            }))
    }
    fn check(mut self, lowered: &Lowered) -> Result<()> {
        let mut expected = vec![vec![Var(0).pos()]];
        self.assign(Var(0), s("true"))?;
        for (&position, &var) in &self.skeleton.booleans {
            let declaration = lowered
                .declarations
                .get(position)
                .ok_or("Boolean declaration position")?;
            if declaration.sort.sym_text() != Some("Bool") {
                return Err("Boolean declaration sort");
            }
            self.assign(var, s(&declaration.name))?;
        }
        for atom in &self.skeleton.atoms {
            self.assign(atom.var, atom.positive.clone())?;
        }
        for gate in &self.skeleton.evidence.gates {
            let (var, meaning) = match gate {
                Gate::And(var, inputs) => {
                    if inputs.len() < 2 {
                        return Err("conjunction gate arity");
                    }
                    let mut long = vec![var.pos()];
                    for &input in inputs {
                        expected.push(vec![var.neg(), input]);
                        long.push(!input);
                    }
                    expected.push(long);
                    (
                        *var,
                        app("and", inputs.iter().copied().map(Self::reference)),
                    )
                }
                Gate::Xor(var, a, b) => {
                    expected.extend([
                        vec![var.neg(), *a, *b],
                        vec![var.neg(), !*a, !*b],
                        vec![var.pos(), !*a, *b],
                        vec![var.pos(), *a, !*b],
                    ]);
                    (*var, app("xor", [Self::reference(*a), Self::reference(*b)]))
                }
                Gate::Choice(var, c, a, b) => {
                    expected.extend([
                        vec![var.neg(), !*c, *a],
                        vec![var.neg(), *c, *b],
                        vec![var.pos(), !*c, !*a],
                        vec![var.pos(), *c, !*b],
                    ]);
                    (
                        *var,
                        app(
                            "ite",
                            [
                                Self::reference(*c),
                                Self::reference(*a),
                                Self::reference(*b),
                            ],
                        ),
                    )
                }
            };
            let inputs: Vec<Lit> = match gate {
                Gate::And(_, inputs) => inputs.clone(),
                Gate::Xor(_, a, b) => vec![*a, *b],
                Gate::Choice(_, c, a, b) => vec![*c, *a, *b],
            };
            if inputs.iter().any(|input| input.var().0 >= var.0) {
                return Err("future gate reference");
            }
            self.assign(var, meaning)?;
        }
        for &(proxy, member, _) in &self.skeleton.evidence.proxies {
            if member.var().0 >= proxy.0
                || member.is_negated()
                || !self.skeleton.atoms.iter().any(|atom| {
                    atom.var == member.var() && atom.positive.head() == Some("str.in_re")
                })
            {
                return Err("proxy without membership");
            }
            self.assign(proxy, Self::reference(member))?;
        }
        for &(proxy, member, eager) in &self.skeleton.evidence.proxies {
            if eager
                && !self
                    .skeleton
                    .lemmas
                    .iter()
                    .any(|clause| clause_key(clause) == clause_key(&[proxy.pos(), !member]))
            {
                return Err("predicate implication mismatch");
            }
        }
        let variables: Vec<_> = self.meanings.keys().copied().collect();
        for variable in variables {
            self.literal(variable.pos(), 0)?;
        }
        if self.skeleton.evidence.roots.len() != lowered.assertions.len() {
            return Err("missing assertion root");
        }
        for (&root, assertion) in self.skeleton.evidence.roots.iter().zip(&lowered.assertions) {
            let (sort, source) = self.term(assertion, 0)?;
            if sort != Type::Bool || self.literal(root, 0)? != source {
                return Err("source root mismatch");
            }
            expected.push(vec![root]);
        }
        let mut expected: Vec<_> = expected.iter().map(|clause| clause_key(clause)).collect();
        let mut actual: Vec<_> = self
            .skeleton
            .clauses
            .iter()
            .map(|clause| clause_key(clause))
            .collect();
        expected.sort_unstable();
        actual.sort_unstable();
        if expected != actual {
            return Err("gate clause mismatch");
        }
        for definition in &self.skeleton.evidence.definitions {
            self.term(&s(&definition.name), 0)?;
        }
        for atom in &self.skeleton.atoms {
            let (sort, positive) = self.term(&atom.positive, 0)?;
            if sort != Type::Bool {
                return Err("atom sort");
            }
            let integer = match atom.positive.args() {
                Some([a, _]) if atom.positive.head() != Some("str.in_re") => {
                    self.term(a, 0)?.0 == Type::Int
                }
                _ => false,
            };
            if atom.integer != integer {
                return Err("atom integer flag");
            }
            if let Some(negative) = &atom.negative {
                let (_, negative) = self.term(negative, 0)?;
                let expected = self.not(positive)?;
                if negative != expected && !self.negative_equation(atom, negative)? {
                    return Err("negative atom mismatch");
                }
            }
        }
        let schemas = self.schemas()?;
        let allowed: FxHashSet<_> = schemas.iter().cloned().collect();
        let mut counts = FxHashMap::<Vec<Form>, usize>::default();
        for clause in &self.skeleton.lemmas {
            let key = self.semantic_clause(clause)?;
            *counts.entry(key.clone()).or_default() += 1;
            if key == vec![s("true")] || allowed.contains(&key) || self.value_lemma(clause)? {
                continue;
            }
            return Err("unadmitted eager lemma");
        }
        for expected in schemas {
            let count = counts
                .get_mut(&expected)
                .ok_or("incomplete reduction bundle")?;
            *count = count.checked_sub(1).ok_or("incomplete reduction bundle")?;
        }
        self.lazy_groups()?;
        self.control.poll().map_err(|_| "reduction check stopped")?;
        Ok(())
    }
    fn negative_equation(&mut self, atom: &super::Atom, negative: Form) -> Result<bool> {
        let (Some("="), Some([a, b])) = (atom.positive.head(), atom.positive.args()) else {
            return Ok(false);
        };
        for (variable, word) in [(a, b), (b, a)] {
            if let (Form::Sym(_), Form::Str(_)) = (variable, word) {
                let expected = neg(app(
                    "str.in_re",
                    [variable.clone(), app("str.to_re", [word.clone()])],
                ));
                if self.normalized(expected)? == negative {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }
}

pub(super) fn check(lowered: &Lowered, skeleton: &Skeleton, control: &CheckControl) -> Result<()> {
    let mut sorts = FxHashMap::default();
    let mut originals = FxHashSet::default();
    for declaration in &lowered.declarations {
        if matches!(declaration.name.as_str(), "true" | "false") {
            return Err("declaration named as a constant");
        }
        let sort = match declaration.sort.sym_text() {
            Some("Bool") => Type::Bool,
            Some("Int") => Type::Int,
            Some("String") => Type::String,
            _ => return Err("unsupported declaration"),
        };
        if sorts.insert(declaration.name.clone(), sort).is_some() {
            return Err("repeated declaration");
        }
        originals.insert(declaration.name.clone());
    }
    for (names, sort) in [
        (&skeleton.fresh_strings, Type::String),
        (&skeleton.fresh_ints, Type::Int),
    ] {
        for name in names {
            if sorts.insert(name.clone(), sort).is_some() {
                return Err("reused fresh identity");
            }
        }
    }
    let mut ranks = FxHashMap::default();
    let mut fresh_strings = Vec::new();
    let mut fresh_ints = Vec::new();
    for (rank, (name, sort)) in skeleton.evidence.fresh.iter().enumerate() {
        if ranks.insert(name, rank).is_some() {
            return Err("repeated fresh registration");
        }
        match sort {
            Sort::String => fresh_strings.push(name.clone()),
            Sort::Int => fresh_ints.push(name.clone()),
            Sort::Bool => return Err("fresh term has Boolean sort"),
        }
    }
    if fresh_strings != skeleton.fresh_strings || fresh_ints != skeleton.fresh_ints {
        return Err("fresh registration mismatch");
    }
    let mut definitions = FxHashMap::default();
    for definition in &skeleton.evidence.definitions {
        if originals.contains(&definition.name)
            || sorts.get(&definition.name) != Some(&Type::from(definition.sort))
            || definitions
                .insert(definition.name.clone(), definition)
                .is_some()
        {
            return Err("reused or ill-typed definition");
        }
        let rank = *ranks
            .get(&definition.name)
            .ok_or("unregistered definition")?;
        let mut pending = vec![&definition.term];
        while let Some(form) = pending.pop() {
            match form {
                Form::Sym(name) if ranks.get(name).is_some_and(|other| *other >= rank) => {
                    return Err("future term reference")
                }
                Form::List(items) => pending.extend(items.iter().skip(1)),
                _ => {}
            }
        }
        if definition.alias && definition.sort != Sort::String {
            return Err("nonstring alias");
        }
    }
    Checker {
        skeleton,
        control,
        sorts,
        originals,
        definitions,
        meanings: FxHashMap::default(),
        literal_cache: FxHashMap::default(),
        term_cache: FxHashMap::default(),
        visiting: FxHashSet::default(),
        visiting_literals: FxHashSet::default(),
        witnesses: FxHashSet::default(),
        fuel: super::super::script::MAX_EXPANDED_NODES,
    }
    .check(lowered)
}

pub(super) fn checked_meanings(
    lowered: &Lowered,
    skeleton: &Skeleton,
    control: &CheckControl,
) -> Result<CheckedMeanings> {
    check(lowered, skeleton, control)?;
    let mut positive = FxHashMap::default();
    for atom in &skeleton.atoms {
        control.poll().map_err(|_| "reduction check stopped")?;
        positive.insert(atom.var, atom.positive.clone());
    }
    let mut definitions = FxHashMap::default();
    for definition in &skeleton.evidence.definitions {
        control.poll().map_err(|_| "reduction check stopped")?;
        definitions.insert(definition.name.clone(), definition.clone());
    }
    let mut declarations = lowered.declarations.clone();
    for (names, sort) in [
        (&skeleton.fresh_strings, "String"),
        (&skeleton.fresh_ints, "Int"),
    ] {
        for name in names {
            control.poll().map_err(|_| "reduction check stopped")?;
            declarations.push(Declaration {
                name: name.clone(),
                sort: s(sort),
            });
        }
    }
    Ok(CheckedMeanings {
        positive,
        definitions,
        declarations,
    })
}

#[cfg(test)]
#[path = "boolean_reduction_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "boolean_conversion_bounds_tests.rs"]
mod conversion_bounds_tests;
