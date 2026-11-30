//! The Boolean layer over the conjunctive string kernels: the lazy
//! (lemmas-on-demand) loop of DPLL(T). The assertions are abstracted to a
//! propositional skeleton: free Booleans and connectives, with each string
//! equation and membership one propositional atom. The owned SAT engine
//! finds an assignment; the assigned string literals go to today's
//! conjunctive path as one query; a refuted query adds a blocking clause
//! and the search goes on.
//!
//! A SAT stands only after the original assertions evaluate true under the
//! kernel's words and the assignment's Boolean values. A blocking clause is
//! justified only by a stabilization closure the closure checker accepted
//! for exactly the memberships the clause negates; any other assignment is
//! blocked without a justification, and then no UNSAT is published. The
//! final refutation is checked inside the SAT engine by reverse unit
//! propagation over the skeleton's clauses and the justified blocking
//! clauses (`boolean_check`).
//!
//! Every blocking clause is false under the assignment it blocks, so no
//! assignment of the k string atoms is checked twice: at most 2^k rounds.
//! The caller's control is polled
//! before every round and inside every search.
//!
//! A script this skeleton does not read goes to the extended skeleton:
//! integer atoms, and extended terms purified with their reductions as
//! lemmas. An independent checker binds the original roots and re-derives
//! the initial clauses before they can justify a refutation. An integer or
//! length conflict's clause is justified at the refutation, when an
//! independent check refutes its negated literals (`boolean_integer`).
//! The lazy groups are admitted with the initial clauses. Folded closures
//! require independently bound query positions and fixing premises.
//! Alignment exclusions require independently checked character positions.
//! An assignment with integer literals is decided by lengths and then words
//! (`boolean_lengths`); its query keeps only the atoms the clauses need.
//! A word conflict is learned as a clause over the clashing equations and
//! new integer atoms for the length conditions that place the clash.

use std::cell::RefCell;
use std::rc::Rc;

use super::boolean_check::{Receipt, RefutationSink, Shape};
use super::decide::{StringDecision, StringUnsat};
use super::driver::{
    decide_problem, model_words, LengthSearch, Recovery, ScriptAnswer, UnknownWhy,
};
use super::form::Form;
use super::length::LengthCache;
use super::original::{check_values, ConstantValue, OriginalVerdict, ORIGINAL_WORK};
use super::script::{Declaration, Declined, Lowered};
use super::stab_reader::{problem_of, read_expr};
use crate::check_control::CheckControl;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::lit::{Lit, Var};
use crate::engine::nfa::NfaError;
use crate::engine::sat::{SolveResult, Solver};
use crate::engine::theory::NoTheory;
use crate::exact::ExactInteger;
use crate::regular_language::CodePoint;
pub(super) use lengths::Deferred;
use lengths::{lengths_round, Queried, Round};

#[path = "boolean_terms.rs"]
mod boolean_terms;
#[path = "boolean_integer.rs"]
mod integer;
#[path = "boolean_lengths.rs"]
mod lengths;
#[path = "boolean_pin.rs"]
pub(super) mod pin;
#[path = "boolean_reductions.rs"]
mod reductions;

/// The minimum assignments one check may examine.
const MINIMUM_ROUNDS: usize = 4096;

/// The bound on the skeleton's propositional variables.
const SKELETON_VARIABLES: u32 = 1 << 20;

/// The bound on connective nesting the encoder follows.
const SKELETON_DEPTH: usize = super::script::MAX_NESTING;

/// The minimum alphabet for the extended skeleton's free positions.
const FRESH_LETTERS: usize = 64;

/// One atom: its form as asserted, and its form in the kernel query under
/// each polarity. A disequation the kernels do not read has no negative
/// query form: it is left out of the query and judged by the original
/// check. An integer atom compares two linear integer terms.
#[derive(Clone, Debug)]
pub(super) struct Atom {
    pub(super) var: Var,
    pub(super) positive: Form,
    pub(super) negative: Option<Form>,
    pub(super) integer: bool,
}

/// A lazy reduction: its clauses, added on the first assignment whose
/// query mentions its term's fresh variable and does not fix the term's
/// arguments. The term is kept with its arguments purified, to fold it
/// under an assignment that fixes them.
#[derive(Clone, Debug)]
pub(super) struct Lazy {
    pub(super) variable: String,
    pub(super) term: Form,
    /// Whether the term is an integer.
    pub(super) integer: bool,
    pub(super) clauses: Vec<Vec<Lit>>,
}

/// The propositional skeleton of a script.
#[derive(Clone, Debug)]
pub(super) struct Skeleton {
    pub(super) clauses: Vec<Vec<Lit>>,
    pub(super) atoms: Vec<Atom>,
    /// The variable of each Bool declaration, by declaration position.
    pub(super) booleans: FxHashMap<usize, Var>,
    pub(super) variables: u32,
    /// The extended skeleton's eager lemmas: reductions and definitions of
    /// its fresh variables.
    pub(super) lemmas: Vec<Vec<Lit>>,
    pub(super) lazy: Vec<Lazy>,
    /// The fresh String and Int variables, by name, in order.
    pub(super) fresh_strings: Vec<String>,
    pub(super) fresh_ints: Vec<String>,
    /// Whether the initial clauses require independent reduction admission.
    pub(super) extended: bool,
    evidence: reductions::Evidence,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Sort {
    Bool,
    String,
    Int,
}

struct Encoder<'a> {
    declarations: FxHashMap<&'a str, (usize, Sort)>,
    strings: FxHashMap<String, u32>,
    interned: FxHashMap<Form, usize>,
    skeleton: Skeleton,
    top: Var,
    /// Whether integer atoms are taken and extended terms purified.
    extended: bool,
    /// The fresh variable of each purified term or defined concatenation.
    purified: FxHashMap<Form, Form>,
    term_keys: FxHashMap<Form, Form>,
    fresh_sorts: FxHashMap<String, Sort>,
    fresh_names: u64,
    /// The clauses of the lazy reduction being built, if one is.
    lazy: Option<Vec<Vec<Lit>>>,
    source_pins: FxHashMap<String, Vec<CodePoint>>,
}

/// The skeleton of `lowered`, or why the Boolean layer does not read it:
/// the script's own propositional structure over its string atoms.
pub(super) fn skeleton(lowered: &Lowered) -> Result<Skeleton, String> {
    encode_skeleton(lowered, false)
}

/// The extended skeleton of `lowered`: integer atoms taken, and extended
/// terms purified with their reductions as lemmas; or why the Boolean
/// layer does not read it.
pub(super) fn extended_skeleton(lowered: &Lowered) -> Result<Skeleton, String> {
    encode_skeleton(lowered, true)
}

fn encode_skeleton(lowered: &Lowered, extended: bool) -> Result<Skeleton, String> {
    let mut declarations = FxHashMap::default();
    let mut strings = FxHashMap::default();
    for (position, Declaration { name, sort }) in lowered.declarations.iter().enumerate() {
        let sort = match sort.sym_text() {
            Some("String") => {
                let index =
                    u32::try_from(strings.len()).map_err(|_| "too many string variables")?;
                strings.insert(name.clone(), index);
                Sort::String
            }
            Some("Bool") => Sort::Bool,
            Some("Int") if extended => Sort::Int,
            Some(other) => return Err(format!("a declaration with the sort {other}")),
            None => return Err("a declaration with an indexed sort".into()),
        };
        declarations.insert(name.as_str(), (position, sort));
    }
    let mut encoder = Encoder {
        declarations,
        strings,
        interned: FxHashMap::default(),
        skeleton: Skeleton {
            clauses: Vec::new(),
            atoms: Vec::new(),
            booleans: FxHashMap::default(),
            variables: 1,
            lemmas: Vec::new(),
            lazy: Vec::new(),
            fresh_strings: Vec::new(),
            fresh_ints: Vec::new(),
            extended,
            evidence: reductions::Evidence::default(),
        },
        top: Var(0),
        extended,
        purified: FxHashMap::default(),
        term_keys: FxHashMap::default(),
        fresh_sorts: FxHashMap::default(),
        fresh_names: 0,
        lazy: None,
        source_pins: boolean_terms::source_pins(lowered),
    };
    let top = encoder.top;
    encoder.skeleton.clauses.push(vec![top.pos()]);
    for assertion in &lowered.assertions {
        let literal = encoder.encode(assertion, 0)?;
        encoder.skeleton.clauses.push(vec![literal]);
        encoder.skeleton.evidence.roots.push(literal);
    }
    if extended {
        encoder.conversion_range_lemmas(lowered)?;
        encoder.value_lemmas();
        link_shared_memberships(&mut encoder.skeleton);
    }
    Ok(encoder.skeleton)
}

/// Link lazy occurrences to an eager predicate for the same membership literal. Using
/// its proxy preserves the existing choice of positive membership queries.
fn link_shared_memberships(skeleton: &mut Skeleton) {
    let mut eager_members = FxHashMap::default();
    for &(proxy, member, eager) in &skeleton.evidence.proxies {
        if eager {
            eager_members.entry(member).or_insert(proxy);
        }
    }
    skeleton
        .lemmas
        .extend(
            skeleton
                .evidence
                .proxies
                .iter()
                .filter_map(|&(proxy, member, eager)| {
                    if eager {
                        None
                    } else {
                        eager_members
                            .get(&member)
                            .map(|predicate| vec![proxy.neg(), predicate.pos()])
                    }
                }),
        );
}

impl<'a> Encoder<'a> {
    fn fresh(&mut self) -> Result<Var, String> {
        let var = Var(self.skeleton.variables);
        if self.skeleton.variables >= SKELETON_VARIABLES {
            return Err("a Boolean structure past the size bound".into());
        }
        self.skeleton.variables += 1;
        Ok(var)
    }

    fn clause(&mut self, literals: Vec<Lit>) {
        self.skeleton.clauses.push(literals);
    }

    fn sort(&self, form: &Form) -> Result<Sort, String> {
        Ok(match form {
            Form::Str(_) => Sort::String,
            Form::Num(_) if self.extended => Sort::Int,
            Form::OtherLiteral(_) | Form::Num(_) | Form::Reserved(_) | Form::Keyword(_) => {
                return Err("a non-symbol term".into())
            }
            Form::Sym(name) => match name.as_str() {
                "true" | "false" => Sort::Bool,
                _ if self.extended && boolean_terms::constant(form).is_some() => Sort::Int,
                name => self
                    .sort_of_name(name)
                    .ok_or_else(|| format!("a name that is not declared: {name}"))?,
            },
            Form::List(_) => match form.head() {
                Some("ite") => match form.args() {
                    Some([_, then, _]) => self.sort(then)?,
                    _ => return Err("an ite without three arguments".into()),
                },
                Some("not" | "and" | "or" | "=>" | "xor" | "=" | "distinct" | "str.in_re") => {
                    Sort::Bool
                }
                Some(
                    "<" | "<=" | ">" | ">=" | "str.contains" | "str.prefixof" | "str.suffixof",
                ) if self.extended => Sort::Bool,
                Some(
                    "+" | "-" | "*" | "div" | "mod" | "str.len" | "str.indexof" | "str.to_int",
                ) if self.extended => Sort::Int,
                _ => Sort::String,
            },
        })
    }

    /// The sort of a declared or fresh name.
    fn sort_of_name(&self, name: &str) -> Option<Sort> {
        self.declarations
            .get(name)
            .map(|&(_, sort)| sort)
            .or_else(|| self.fresh_sorts.get(name).copied())
    }

    /// The literal standing for the Boolean form `form`.
    fn encode(&mut self, form: &Form, depth: usize) -> Result<Lit, String> {
        if depth > SKELETON_DEPTH {
            return Err("a Boolean structure past the nesting bound".into());
        }
        if let Form::Sym(name) = form {
            return match name.as_str() {
                "true" => Ok(self.top.pos()),
                "false" => Ok(self.top.neg()),
                name => match self.declarations.get(name) {
                    Some(&(position, Sort::Bool)) => Ok(self.boolean(position)?.pos()),
                    _ => Err(format!("a name that is not a Bool: {name}")),
                },
            };
        }
        let (Some(head), Some(args)) = (form.head(), form.args()) else {
            return Err("a term where a Boolean was expected".into());
        };
        let mut operands = || -> Result<Vec<Lit>, String> {
            args.iter().map(|a| self.encode(a, depth + 1)).collect()
        };
        match head {
            "not" => match args {
                [inner] => Ok(!self.encode(inner, depth + 1)?),
                _ => Err("a not without one argument".into()),
            },
            "and" => {
                let operands = operands()?;
                self.and(&operands)
            }
            "or" => {
                let operands: Vec<Lit> = operands()?.into_iter().map(|l| !l).collect();
                Ok(!self.and(&operands)?)
            }
            "=>" => {
                let mut operands = operands()?;
                let last = operands.pop().ok_or("an implication without arguments")?;
                let mut negated: Vec<Lit> = operands.into_iter().collect();
                negated.push(!last);
                Ok(!self.and(&negated)?)
            }
            "xor" => {
                let operands = operands()?;
                let (first, rest) = operands.split_first().ok_or("an xor without arguments")?;
                let mut acc = *first;
                for &next in rest {
                    acc = self.xor(acc, next)?;
                }
                Ok(acc)
            }
            "ite" => match args {
                [c, a, b] if self.sort(a)? == Sort::Bool => {
                    let (c, a, b) = (
                        self.encode(c, depth + 1)?,
                        self.encode(a, depth + 1)?,
                        self.encode(b, depth + 1)?,
                    );
                    let g = self.fresh()?.pos();
                    self.skeleton
                        .evidence
                        .gates
                        .push(reductions::Gate::Choice(g.var(), c, a, b));
                    self.clause(vec![!g, !c, a]);
                    self.clause(vec![!g, c, b]);
                    self.clause(vec![g, !c, !a]);
                    self.clause(vec![g, c, !b]);
                    Ok(g)
                }
                _ => Err("an ite where a Boolean was expected".into()),
            },
            "=" | "distinct" => {
                if args.len() < 2 {
                    return Err(format!("a {head} with fewer than two arguments"));
                }
                let sort = self.sort(&args[0])?;
                if sort == Sort::Int {
                    return self.comparison(head, args, depth);
                }
                let boolean = sort == Sort::Bool;
                let mut pairs = Vec::new();
                if head == "=" {
                    for pair in args.windows(2) {
                        pairs.push(if boolean {
                            let (a, b) = (
                                self.encode(&pair[0], depth + 1)?,
                                self.encode(&pair[1], depth + 1)?,
                            );
                            !self.xor(a, b)?
                        } else {
                            self.equation(&pair[0], &pair[1], depth)?
                        });
                    }
                } else {
                    for (i, a) in args.iter().enumerate() {
                        for b in &args[i + 1..] {
                            pairs.push(if boolean {
                                let (a, b) =
                                    (self.encode(a, depth + 1)?, self.encode(b, depth + 1)?);
                                self.xor(a, b)?
                            } else {
                                !self.equation(a, b, depth)?
                            });
                        }
                    }
                }
                self.and(&pairs)
            }
            "str.in_re" => match args {
                [Form::Sym(name), expr] if self.strings.contains_key(name.as_str()) => {
                    read_expr(expr, 0)?;
                    let negative = Form::List(vec![Form::Sym("not".into()), form.clone()]);
                    self.atom(form, Some(negative))
                }
                [term, expr] if self.extended => {
                    let language = read_expr(expr, 0).map(|_| expr.clone())?;
                    let term = self.string_term(term, depth + 1)?;
                    self.membership_of(&term, language)
                }
                _ => Err("a membership of a term".into()),
            },
            "<" | "<=" | ">" | ">=" if self.extended => self.comparison(head, args, depth),
            "str.contains" | "str.prefixof" | "str.suffixof" if self.extended => {
                self.predicate(head, args, depth)
            }
            other => Err(format!("a Boolean structure over {other}")),
        }
    }

    fn boolean(&mut self, position: usize) -> Result<Var, String> {
        if let Some(&var) = self.skeleton.booleans.get(&position) {
            return Ok(var);
        }
        let var = self.fresh()?;
        self.skeleton.booleans.insert(position, var);
        Ok(var)
    }

    /// A gate true exactly when every literal is.
    fn and(&mut self, literals: &[Lit]) -> Result<Lit, String> {
        match literals {
            [] => Ok(self.top.pos()),
            [single] => Ok(*single),
            _ => {
                let g = self.fresh()?.pos();
                self.skeleton
                    .evidence
                    .gates
                    .push(reductions::Gate::And(g.var(), literals.to_vec()));
                let mut all = vec![g];
                for &literal in literals {
                    self.clause(vec![!g, literal]);
                    all.push(!literal);
                }
                self.clause(all);
                Ok(g)
            }
        }
    }

    fn xor(&mut self, a: Lit, b: Lit) -> Result<Lit, String> {
        let g = self.fresh()?.pos();
        self.skeleton
            .evidence
            .gates
            .push(reductions::Gate::Xor(g.var(), a, b));
        self.clause(vec![!g, a, b]);
        self.clause(vec![!g, !a, !b]);
        self.clause(vec![g, !a, b]);
        self.clause(vec![g, a, !b]);
        Ok(g)
    }

    /// The atom of a string equation between two concatenations. A
    /// disequation of a variable and a literal is queried as a negative
    /// membership; any other is left to the original check.
    fn equation(&mut self, a: &Form, b: &Form, depth: usize) -> Result<Lit, String> {
        if self.extended {
            if let Some(left) = boolean_terms::identity_term(a, depth + 1) {
                if boolean_terms::identity_term(b, depth + 1).as_ref() == Some(&left) {
                    return Ok(self.top.pos());
                }
            }
            let (a, b) = (
                self.string_term(a, depth + 1)?,
                self.string_term(b, depth + 1)?,
            );
            return self.equation_atom(&a, &b);
        }
        for side in [a, b] {
            if !self.concatenation(side) {
                return Err("a term that is not a concatenation of variables and constants".into());
            }
        }
        self.equation_atom(a, b)
    }

    /// The atom of the equation of two concatenations.
    fn equation_atom(&mut self, a: &Form, b: &Form) -> Result<Lit, String> {
        if a == b {
            return Ok(self.top.pos());
        }
        if matches!((a, b), (Form::Str(_), Form::Str(_))) {
            return Ok(self.top.neg());
        }
        let form = Form::List(vec![Form::Sym("=".into()), a.clone(), b.clone()]);
        let negative = match (a, b) {
            (Form::Sym(v), Form::Str(word)) | (Form::Str(word), Form::Sym(v)) => {
                Some(Form::List(vec![
                    Form::Sym("not".into()),
                    Form::List(vec![
                        Form::Sym("str.in_re".into()),
                        Form::Sym(v.clone()),
                        Form::List(vec![Form::Sym("str.to_re".into()), Form::Str(word.clone())]),
                    ]),
                ]))
            }
            _ => None,
        };
        self.atom(&form, negative)
    }

    fn concatenation(&self, form: &Form) -> bool {
        let mut pending = vec![form];
        while let Some(form) = pending.pop() {
            match form {
                Form::Str(_) => {}
                Form::OtherLiteral(_) | Form::Num(_) | Form::Reserved(_) | Form::Keyword(_) => {
                    return false
                }
                Form::Sym(name) => {
                    if !self.strings.contains_key(name.as_str()) {
                        return false;
                    }
                }
                Form::List(_) => match (form.head(), form.args()) {
                    (Some("str.++"), Some(args)) => pending.extend(args),
                    _ => return false,
                },
            }
        }
        true
    }

    fn atom(&mut self, form: &Form, negative: Option<Form>) -> Result<Lit, String> {
        self.atom_of(form, negative, false)
    }

    fn atom_of(
        &mut self,
        form: &Form,
        negative: Option<Form>,
        integer: bool,
    ) -> Result<Lit, String> {
        if let Some(&index) = self.interned.get(form) {
            return Ok(self.skeleton.atoms[index].var.pos());
        }
        let var = self.fresh()?;
        self.interned
            .insert(form.clone(), self.skeleton.atoms.len());
        self.skeleton.atoms.push(Atom {
            var,
            positive: form.clone(),
            negative,
            integer,
        });
        Ok(var.pos())
    }
}

/// The membership a query form stands for, as the kernel reads it.
fn shape(form: &Form, strings: &FxHashMap<&str, u32>) -> Option<Shape> {
    let (inner, positive) = match form.head() {
        Some("not") => (form.args()?.first()?, false),
        _ => (form, true),
    };
    match (inner.head(), inner.args()?) {
        (Some("str.in_re"), [Form::Sym(name), expr]) => Some((
            *strings.get(name.as_str())?,
            read_expr(expr, 0).ok()?,
            positive,
        )),
        _ => None,
    }
}

fn bound_query(skeleton: &Skeleton, query: &Lowered, literals: &[Lit]) -> bool {
    if query.assertions.len() != literals.len() {
        return false;
    }
    query
        .assertions
        .iter()
        .zip(literals)
        .all(|(form, literal)| {
            skeleton
                .atoms
                .iter()
                .find(|atom| atom.var == literal.var())
                .is_some_and(|atom| {
                    let expected = if literal.is_negated() {
                        atom.negative.as_ref()
                    } else {
                        Some(&atom.positive)
                    };
                    expected == Some(form)
                })
        })
}

/// Decides `lowered` through the Boolean layer; `refused` is the reason the
/// conjunctive readers gave, kept when this layer does not read the script
/// either. The script's own skeleton is tried first; a script it does not
/// read goes to the extended skeleton, whose initial reductions are checked.
pub(super) fn decide(
    lowered: &Lowered,
    refused: String,
    control: &Rc<CheckControl>,
    lengths: &LengthSearch<'_>,
) -> Result<ScriptAnswer, NfaError> {
    let skeleton = match skeleton(lowered) {
        Ok(skeleton) => skeleton,
        Err(_) => match extended_skeleton(lowered) {
            Ok(skeleton) => skeleton,
            Err(_) => return Ok(ScriptAnswer::Unknown(UnknownWhy::Outside(refused))),
        },
    };
    search_with_lengths(lowered, &skeleton, control, lengths)
}

pub(super) fn conjunctive_candidate(
    lowered: &Lowered,
    control: &Rc<CheckControl>,
    search: &LengthSearch<'_>,
) -> Option<Recovery> {
    let subset = match super::binding::conjunctive_subset(lowered, control) {
        Ok(subset) => subset,
        Err(Declined::Stopped(reason)) => return Some(Recovery::Stopped(reason)),
        Err(Declined::Outside(_)) => return None,
    };
    let queried: Vec<Queried> = subset
        .assertions
        .into_iter()
        .map(|form| Queried {
            literals: Vec::new(),
            form,
            integer: false,
        })
        .collect();
    let (round, _) = lengths_round(
        &subset.declarations,
        &[],
        &queried,
        &fresh_letters(lowered),
        &RefCell::new(LengthCache::default()),
        search,
        control,
    );
    match round {
        Round::Model { words, integers } => {
            match publish(lowered, words, &integers, &FxHashMap::default(), control) {
                OriginalVerdict::True => Some(Recovery::Sat),
                OriginalVerdict::Stopped(reason) => Some(Recovery::Stopped(reason)),
                OriginalVerdict::Vetoed(_) => None,
            }
        }
        Round::Recovered(recovery) => Some(recovery),
        Round::Stopped => control.poll().err().map(Recovery::Stopped),
        Round::Conflict(_) | Round::Exclusion { .. } | Round::Declined(_) => None,
    }
}

/// The declarations of `sort`, then the fresh variables `fresh` of it.
fn declarations_of(lowered: &Lowered, sort: &str, fresh: &[String]) -> Vec<Declaration> {
    let mut declarations: Vec<Declaration> = lowered
        .declarations
        .iter()
        .filter(|d| d.sort.sym_text() == Some(sort))
        .cloned()
        .collect();
    declarations.extend(fresh.iter().map(|name| Declaration {
        name: name.clone(),
        sort: Form::Sym(sort.into()),
    }));
    declarations
}

/// The letters a free position of the extended skeleton's words prefers:
/// ASCII letters and digits the script's literals do not use, or letters
/// past them when it uses all.
fn fresh_letters(lowered: &Lowered) -> Vec<CodePoint> {
    let mut used = FxHashSet::default();
    let mut pending: Vec<&Form> = lowered.assertions.iter().collect();
    while let Some(form) = pending.pop() {
        match form {
            Form::Str(word) => used.extend(word.iter().copied()),
            Form::List(items) => pending.extend(items),
            Form::OtherLiteral(_)
            | Form::Num(_)
            | Form::Reserved(_)
            | Form::Keyword(_)
            | Form::Sym(_) => {}
        }
    }
    let ascii = ('a'..='z').chain('A'..='Z').chain('0'..='9').map(u32::from);
    let wide = (0x100..=crate::regular_language::MAX_STRING_CODE_POINT).chain((0..0x100).filter(
        |&point| !char::from_u32(point).is_some_and(|letter| letter.is_ascii_alphanumeric()),
    ));
    let count = FRESH_LETTERS.max(lowered.declarations.len().saturating_add(used.len()));
    let mut letters: Vec<CodePoint> = ascii
        .chain(wide)
        .filter_map(CodePoint::new)
        .filter(|c| !used.contains(c))
        .take(count)
        .collect();
    letters.sort_unstable();
    letters
}

/// The atom literals an assignment needs: a literal is dropped when every
/// clause of `structure` it makes true has another true literal, the
/// atoms tried last first. A dropped atom is left out of the query.
fn relevant(structure: &[Vec<Lit>], skeleton: &Skeleton, value: impl Fn(Lit) -> bool) -> Vec<bool> {
    let atom_of: FxHashMap<Var, usize> = skeleton
        .atoms
        .iter()
        .enumerate()
        .map(|(i, atom)| (atom.var, i))
        .collect();
    let mut count = vec![0usize; structure.len()];
    let mut supports: Vec<Vec<usize>> = vec![Vec::new(); skeleton.atoms.len()];
    for (c, clause) in structure.iter().enumerate() {
        for &literal in clause {
            if value(literal) {
                count[c] += 1;
                if let Some(&atom) = atom_of.get(&literal.var()) {
                    supports[atom].push(c);
                }
            }
        }
    }
    let mut kept = vec![true; skeleton.atoms.len()];
    for atom in (0..skeleton.atoms.len()).rev() {
        if supports[atom].iter().all(|&c| count[c] >= 2) {
            kept[atom] = false;
            for &c in &supports[atom] {
                count[c] -= 1;
            }
        }
    }
    kept
}

/// The values an assignment fixes: a variable's word or integer, from each
/// kept true atom equating it with a literal or a numeral, with that
/// atom's literal.
fn fixed_values<'s>(
    skeleton: &'s Skeleton,
    literals: &[Lit],
    kept: &[bool],
) -> FxHashMap<&'s str, (Form, Lit)> {
    let mut fixed = FxHashMap::default();
    for ((atom, &literal), _) in skeleton
        .atoms
        .iter()
        .zip(literals)
        .zip(kept)
        .filter(|(_, &kept)| kept)
    {
        if literal.is_negated() {
            continue;
        }
        if let (Some("="), Some([a, b])) = (atom.positive.head(), atom.positive.args()) {
            for (variable, value) in [(a, b), (b, a)] {
                let unfixed = boolean_terms::ground(variable).is_none();
                if let (Form::Sym(name), Some(_), true) =
                    (variable, boolean_terms::ground(value), unfixed)
                {
                    fixed
                        .entry(name.as_str())
                        .or_insert((value.clone(), literal));
                }
            }
        }
    }
    fixed
}

/// The form with each fixed variable replaced by its value, and the
/// literals that fixed the ones it replaced.
fn substitute(form: &Form, fixed: &FxHashMap<&str, (Form, Lit)>, basis: &mut Vec<Lit>) -> Form {
    match form {
        Form::Sym(name) => match fixed.get(name.as_str()) {
            Some((value, literal)) => {
                basis.push(*literal);
                value.clone()
            }
            None => form.clone(),
        },
        Form::List(items) => Form::List(
            items
                .iter()
                .map(|item| substitute(item, fixed, basis))
                .collect(),
        ),
        Form::OtherLiteral(_)
        | Form::Num(_)
        | Form::Reserved(_)
        | Form::Keyword(_)
        | Form::Str(_) => form.clone(),
    }
}

/// A lazy term folded under the fixed values, before its reduction: the
/// query form equating its variable with the term's value, whether it is
/// an integer form, and the literals that fixed the arguments; `None`
/// when the values do not fix every argument.
fn fold(
    lazy: &Lazy,
    term: &Form,
    fixed: &FxHashMap<&str, (Form, Lit)>,
) -> Option<(Form, bool, Vec<Lit>)> {
    let mut basis = Vec::new();
    let value = boolean_terms::ground(&substitute(term, fixed, &mut basis))?;
    let form = Form::List(vec![
        Form::Sym("=".into()),
        Form::Sym(lazy.variable.clone()),
        value.form(),
    ]);
    basis.sort_unstable();
    basis.dedup();
    Some((form, lazy.integer, basis))
}

/// Points the search at an integer model: each integer atom whose
/// unknowns `known` all values gets its truth there as its first
/// polarity. Without theory propagation, the next assignment then starts
/// from integer atoms that one model satisfies together.
fn guide(
    solver: &mut Solver<NoTheory, RefutationSink>,
    skeleton: &Skeleton,
    known: &FxHashMap<Form, Form>,
) {
    if known.is_empty() {
        return;
    }
    for atom in skeleton.atoms.iter().filter(|atom| atom.integer) {
        if let Some(truth) = boolean_terms::comparison_value(&atom.positive, known) {
            solver.set_phase(atom.var, truth);
        }
    }
}

/// The lazy reductions each atom's form mentions, by their variable.
fn mentions(skeleton: &Skeleton) -> Vec<Vec<usize>> {
    let by_name: FxHashMap<&str, usize> = skeleton
        .lazy
        .iter()
        .enumerate()
        .map(|(i, lazy)| (lazy.variable.as_str(), i))
        .collect();
    skeleton
        .atoms
        .iter()
        .map(|atom| {
            let mut found = Vec::new();
            let mut pending = vec![&atom.positive];
            while let Some(form) = pending.pop() {
                match form {
                    Form::Sym(name) => found.extend(by_name.get(name.as_str()).copied()),
                    Form::List(items) => pending.extend(items),
                    Form::OtherLiteral(_)
                    | Form::Num(_)
                    | Form::Reserved(_)
                    | Form::Keyword(_)
                    | Form::Str(_) => {}
                }
            }
            found
        })
        .collect()
}

/// The answer a checked refutation publishes: `unsat` once the empty clause
/// was accepted with every seed justified. An extended refutation also needs
/// `admitted`, the independent check of its initial clauses and of its
/// pending integer-conflict clauses, run only here so that a search which
/// never refutes never pays for it, and a live check.
fn checked_refutation(
    receipt: &Receipt,
    extended: bool,
    control: &CheckControl,
    admitted: impl FnOnce() -> bool,
) -> Option<ScriptAnswer> {
    if !(if extended {
        receipt.refutes_pending()
    } else {
        receipt.refutes()
    }) {
        return None;
    }
    if !admitted() {
        return control.poll().err().map(ScriptAnswer::Stopped);
    }
    match control.poll() {
        Err(reason) => Some(ScriptAnswer::Stopped(reason)),
        Ok(()) => Some(ScriptAnswer::Unsat),
    }
}

#[cfg(test)]
pub(super) fn search(
    lowered: &Lowered,
    skeleton: &Skeleton,
    control: &Rc<CheckControl>,
) -> Result<ScriptAnswer, NfaError> {
    search_with_lengths(
        lowered,
        skeleton,
        control,
        &LengthSearch::new(lowered, control),
    )
}

/// The lazy loop over a skeleton.
fn search_with_lengths(
    lowered: &Lowered,
    skeleton: &Skeleton,
    control: &Rc<CheckControl>,
    lengths: &LengthSearch<'_>,
) -> Result<ScriptAnswer, NfaError> {
    let string_declarations = declarations_of(lowered, "String", &skeleton.fresh_strings);
    let int_declarations = declarations_of(lowered, "Int", &skeleton.fresh_ints);
    let strings: FxHashMap<&str, u32> = string_declarations
        .iter()
        .zip(0u32..)
        .map(|(d, i)| (d.name.as_str(), i))
        .collect();
    let literal_count = usize::try_from(skeleton.variables)
        .unwrap_or(usize::MAX)
        .saturating_mul(2);
    let mut shapes = vec![None; literal_count];
    for atom in &skeleton.atoms {
        shapes[atom.var.pos().index()] = shape(&atom.positive, &strings);
        if let Some(negative) = &atom.negative {
            shapes[atom.var.neg().index()] = shape(negative, &strings);
        }
    }
    let issuer = Rc::new(());
    let sink = RefutationSink::with_issuer(shapes, issuer.clone());
    let receipt = sink.receipt();
    let mut solver = Solver::new_with_certificate(NoTheory, sink);
    for _ in 0..skeleton.variables {
        solver.new_var();
    }
    for clause in skeleton.clauses.iter().chain(&skeleton.lemmas) {
        solver.certificate.seed_input(clause);
        solver.add_clause(clause);
    }
    let initial = skeleton;
    let mut structure: Vec<Vec<Lit>> = Vec::new();
    let (mut mentions, mut reduced, fresh) = if skeleton.extended {
        structure.extend(skeleton.clauses.iter().cloned());
        structure.extend(skeleton.lemmas.iter().cloned());
        (
            mentions(skeleton),
            vec![false; skeleton.lazy.len()],
            fresh_letters(lowered),
        )
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };
    let cache = RefCell::new(LengthCache::default());
    // The skeleton grows by the length conditions word conflicts learn.
    let mut grown = skeleton.clone();
    let skeleton = &mut grown;
    let mut conditions: FxHashMap<Form, Var> = skeleton
        .atoms
        .iter()
        .filter(|atom| atom.integer)
        .map(|atom| (atom.positive.clone(), atom.var))
        .collect();
    let mut last = String::from("no assignment was undecided");
    let bound = skeleton
        .atoms
        .len()
        .saturating_add(skeleton.clauses.len())
        .saturating_add(skeleton.lemmas.len())
        .max(MINIMUM_ROUNDS);
    let mut rounds = 0;
    let mut checked_context = None;
    let mut context_refused = false;
    while rounds < bound {
        if let Err(reason) = control.poll() {
            return Ok(ScriptAnswer::Stopped(reason));
        }
        match solver.solve(&[], &mut || control.poll().is_err()) {
            SolveResult::Unsat => {
                let pending = receipt.borrow().pending.clone();
                let admitted = || {
                    reductions::check(lowered, initial, control).is_ok()
                        && integer::justified_extension(
                            lowered, initial, skeleton, &pending, control,
                        )
                };
                if let Some(answer) =
                    checked_refutation(&receipt.borrow(), skeleton.extended, control, admitted)
                {
                    return Ok(answer);
                }
                return Ok(if skeleton.extended {
                    ScriptAnswer::Unknown(UnknownWhy::Boolean(format!(
                        "a refutation of the extended skeleton, which no check covers: {last}"
                    )))
                } else if receipt.borrow().unjustified > 0 {
                    ScriptAnswer::Unknown(UnknownWhy::Boolean(format!(
                        "an assignment the kernels did not refute: {last}"
                    )))
                } else {
                    ScriptAnswer::Unknown(UnknownWhy::Boolean(
                        "a Boolean refutation without a checked terminal".into(),
                    ))
                });
            }
            SolveResult::Unknown => {
                return Ok(match control.poll() {
                    Err(reason) => ScriptAnswer::Stopped(reason),
                    Ok(()) => ScriptAnswer::Unknown(UnknownWhy::Boolean(
                        "the propositional search gave no answer".into(),
                    )),
                })
            }
            SolveResult::Sat => {}
        }
        let literals: Vec<Lit> = skeleton
            .atoms
            .iter()
            .map(|atom| {
                let value = solver.model_value(atom.var.pos()).is_true();
                atom.var.lit(!value)
            })
            .collect();
        let kept = if skeleton.extended {
            relevant(&structure, skeleton, |l| solver.model_value(l).is_true())
        } else {
            vec![true; literals.len()]
        };
        let mut folds: Vec<(Form, bool, Vec<Lit>)> = Vec::new();
        if skeleton.extended {
            let mut due: Vec<usize> = (0..skeleton.atoms.len())
                .filter(|&a| kept[a])
                .flat_map(|a| mentions[a].iter().copied())
                .filter(|&g| !reduced[g])
                .collect();
            due.sort_unstable();
            due.dedup();
            let fixed = fixed_values(skeleton, &literals, &kept);
            let mut added = false;
            for group in due {
                let lazy = &skeleton.lazy[group];
                let term = skeleton
                    .evidence
                    .definitions
                    .iter()
                    .find(|definition| definition.name == lazy.variable)
                    .map_or(&lazy.term, |definition| &definition.term);
                if let Some(fold) = fold(lazy, term, &fixed) {
                    folds.push(fold);
                    continue;
                }
                reduced[group] = true;
                added = true;
                // Admitted with the initial clauses, at the refutation.
                for clause in &lazy.clauses {
                    solver.certificate.seed_input(clause);
                    solver.add_clause(clause);
                    structure.push(clause.clone());
                }
            }
            if added {
                continue;
            }
        }
        rounds += 1;
        let booleans: FxHashMap<usize, bool> = skeleton
            .booleans
            .iter()
            .map(|(&position, var)| (position, solver.model_value(var.pos()).is_true()))
            .collect();
        let mut query = Lowered {
            originals: None,
            reglan: None,
            declarations: string_declarations.clone(),
            assertions: Vec::new(),
        };
        let mut queried = Vec::new();
        let mut integers: Vec<(Vec<Lit>, Form)> = Vec::new();
        let mut folded: Vec<Vec<Lit>> = Vec::new();
        let mut blocking = Vec::new();
        // An extended skeleton's integer conflict is justified at the
        // refutation, by an independent check of its clause.
        let mut integer_conflict = false;
        for ((atom, &literal), _) in skeleton
            .atoms
            .iter()
            .zip(&literals)
            .zip(&kept)
            .filter(|(_, &kept)| kept)
        {
            blocking.push(!literal);
            let form = if literal.is_negated() {
                atom.negative.as_ref()
            } else {
                Some(&atom.positive)
            };
            if let Some(form) = form {
                if atom.integer {
                    integers.push((vec![literal], form.clone()));
                } else if !matches!(
                    form.head(),
                    Some("str.contains" | "str.prefixof" | "str.suffixof")
                ) {
                    query.assertions.push(form.clone());
                    queried.push(literal);
                }
            }
        }
        for (form, integer, basis) in folds {
            if integer {
                integers.push((basis, form));
            } else {
                query.assertions.push(form);
                folded.push(basis);
            }
        }
        let prepare_pin = integers.is_empty() || pin_candidate(&query, !folded.is_empty(), control);
        if prepare_pin && checked_context.is_none() && !context_refused {
            match pin::Context::check(lowered, initial, issuer.clone(), control) {
                Ok(context) => checked_context = Some(context),
                Err(_) => context_refused = true,
            }
        }
        let bound = if prepare_pin {
            checked_context
                .as_ref()
                .and_then(|context| context.bind(&query, &queried, &folded, control).ok())
        } else {
            None
        };
        let mut deferred_pin = None;
        if let Some(bound) = &bound {
            let checked =
                bound
                    .pin(super::driver::STAB_BUDGET, control)
                    .and_then(|pin| match pin {
                        Some(checked) => Ok(Some(checked)),
                        None => bound.folded_literals(control),
                    });
            if let Ok(Some(checked)) = checked {
                // Let the length search minimize independently refuted integer
                // assignments before a broad pin clause enumerates their
                // unrelated Boolean choices.
                let refuted_integer_assignment = !checked.folded()
                    && !integers.is_empty()
                    && integer::justified(
                        lowered,
                        initial,
                        std::slice::from_ref(&blocking),
                        control,
                    );
                if refuted_integer_assignment {
                    deferred_pin = Some(checked);
                } else if solver.certificate.seed_checked(&checked).is_ok() {
                    solver.add_clause(checked.clause());
                    structure.push(checked.clause().to_vec());
                    continue;
                }
            }
        }
        let found = if integers.is_empty() {
            let decision: Result<Option<StringDecision>, String> = if query.assertions.is_empty() {
                Ok(None)
            } else {
                match problem_of(&query) {
                    Ok(problem) => match super::binding::problem(&query, &problem, control) {
                        Ok(()) => Ok(Some(decide_problem(&problem, control)?)),
                        Err(reason) => Err(format!("query binding: {reason:?}")),
                    },
                    Err(reason) => Err(reason),
                }
            };
            match decision {
                Err(reason) => {
                    last = format!("the readers refused a query: {reason}");
                    None
                }
                Ok(Some(StringDecision::Stopped)) => {
                    return Ok(match control.poll() {
                        Err(reason) => ScriptAnswer::Stopped(reason),
                        Ok(()) => {
                            ScriptAnswer::Unknown(UnknownWhy::Boolean("a decider stopped".into()))
                        }
                    })
                }
                Ok(Some(StringDecision::Unknown { stab, length })) => {
                    if matches!(
                        stab,
                        super::decide::StabDeclined::Incomplete(
                            super::stab::IncompleteReason::NotChainFree
                        )
                    ) {
                        if let Some(recovery) = conjunctive_candidate(lowered, control, lengths) {
                            return Ok(match recovery {
                                Recovery::Sat => ScriptAnswer::Sat,
                                Recovery::Stopped(reason) => ScriptAnswer::Stopped(reason),
                            });
                        }
                    }
                    last = format!("the kernels declined: {stab:?}, {length:?}");
                    None
                }
                Ok(Some(StringDecision::Unsat(StringUnsat::Stab { certificate, .. }))) => {
                    if let Some(bound) = &bound {
                        if let Ok(checked) = bound.closure(&certificate, control) {
                            if solver.certificate.seed_checked(&checked).is_ok() {
                                solver.add_clause(checked.clause());
                                structure.push(checked.clause().to_vec());
                                continue;
                            }
                        }
                    }
                    if let Err(reason) =
                        super::binding::checked_rewrite(&query, &certificate, control)
                    {
                        return Ok(match reason {
                            Declined::Stopped(reason) => ScriptAnswer::Stopped(reason),
                            Declined::Outside(reason) => ScriptAnswer::Unknown(UnknownWhy::Vetoed(
                                format!("letter query binding: {reason}"),
                            )),
                        });
                    }
                    if !skeleton.extended && !bound_query(skeleton, &query, &queried) {
                        return Ok(ScriptAnswer::Unknown(UnknownWhy::Vetoed(
                            "Boolean string query binding mismatch".into(),
                        )));
                    }
                    let clause = closure_clause(&solver.certificate, &certificate, &queried);
                    // Extended queries may contain assignment-fixed folds whose
                    // equality basis has not been independently checked.
                    let seeded = if skeleton.extended {
                        solver
                            .certificate
                            .seed_unjustified_closure(&clause, &certificate, &queried)
                    } else {
                        solver
                            .certificate
                            .seed_closure(&clause, &certificate, &queried)
                    };
                    match seeded {
                        Ok(()) => {
                            solver.add_clause(&clause);
                            structure.push(clause);
                            continue;
                        }
                        Err(refusal) => {
                            last = format!("a closure clause was refused: {refusal:?}");
                            None
                        }
                    }
                }
                #[cfg(test)]
                Ok(Some(StringDecision::Unsat(_))) => {
                    last = "an UNSAT without a closure certificate".into();
                    None
                }
                Ok(found) => Some(match found {
                    Some(StringDecision::Sat(model)) => {
                        model_words(&model, string_declarations.len())
                    }
                    _ => vec![Vec::new(); string_declarations.len()],
                }),
            }
            .map(|words| (words, Vec::new()))
        } else {
            let strings = queried.iter().map(|&literal| vec![literal]).chain(folded);
            let items: Vec<Queried> = strings
                .zip(&query.assertions)
                .map(|(literals, form)| Queried {
                    literals,
                    form: form.clone(),
                    integer: false,
                })
                .chain(integers.into_iter().map(|(literals, form)| Queried {
                    literals,
                    form,
                    integer: true,
                }))
                .collect();
            let local = lengths::local_conflict(
                lowered,
                initial,
                &string_declarations,
                &items,
                lengths.policy,
                &issuer,
                control,
            );
            if let Some(lengths::LocalConflict::Membership(checked)) = &local {
                if solver.certificate.seed_checked(checked).is_ok() {
                    solver.add_clause(checked.clause());
                    structure.push(checked.clause().to_vec());
                    continue;
                }
            }
            let (round, hint) = match local {
                Some(lengths::LocalConflict::Integer(cores)) => {
                    (Round::Conflict(cores), FxHashMap::default())
                }
                _ => lengths_round(
                    &string_declarations,
                    &int_declarations,
                    &items,
                    &fresh,
                    &cache,
                    lengths,
                    control,
                ),
            };
            guide(&mut solver, skeleton, &hint);
            if let Some(checked) = deferred_pin {
                let prefer_integer = match &round {
                    Round::Conflict(cores) => {
                        let clauses: Vec<Vec<Lit>> = cores
                            .iter()
                            .map(|core| core.iter().map(|&literal| !literal).collect())
                            .collect();
                        !clauses.is_empty()
                            && integer::justified(lowered, initial, &clauses, control)
                    }
                    Round::Recovered(_) | Round::Stopped => true,
                    _ => false,
                };
                if !prefer_integer && solver.certificate.seed_checked(&checked).is_ok() {
                    solver.add_clause(checked.clause());
                    structure.push(checked.clause().to_vec());
                    continue;
                }
            }
            match round {
                Round::Recovered(recovery) => {
                    return Ok(match recovery {
                        Recovery::Sat => ScriptAnswer::Sat,
                        Recovery::Stopped(reason) => ScriptAnswer::Stopped(reason),
                    })
                }
                Round::Model { words, integers } => Some((words, integers)),
                Round::Conflict(cores) => {
                    last = "the lengths have no integer solution".into();
                    let mut cores = cores
                        .into_iter()
                        .map(|core| core.into_iter().map(|l| !l).collect());
                    if let Some(first) = cores.next() {
                        blocking = first;
                        integer_conflict = skeleton.extended;
                    }
                    for clause in cores {
                        if skeleton.extended {
                            solver.certificate.seed_pending(&clause);
                        } else {
                            solver.certificate.seed_unjustified(&clause);
                        }
                        solver.add_clause(&clause);
                        structure.push(clause);
                    }
                    None
                }
                Round::Exclusion {
                    literals,
                    conditions: excluded,
                } => {
                    last =
                        "the equations have no words under the chosen lengths' alignments".into();
                    integer_conflict = skeleton.extended;
                    blocking = literals.into_iter().map(|l| !l).collect();
                    for condition in excluded {
                        let var = match conditions.get(&condition) {
                            Some(&var) => var,
                            None => {
                                let var = solver.new_var();
                                skeleton.variables += 1;
                                skeleton.atoms.push(Atom {
                                    var,
                                    positive: condition.clone(),
                                    negative: match (condition.head(), condition.args()) {
                                        (Some(relation), Some([a, b])) => {
                                            Some(boolean_terms::negated_comparison(
                                                relation,
                                                a.clone(),
                                                b.clone(),
                                            ))
                                        }
                                        _ => Some(Form::List(vec![
                                            Form::Sym("not".into()),
                                            condition.clone(),
                                        ])),
                                    },
                                    integer: true,
                                });
                                mentions.push(Vec::new());
                                conditions.insert(condition, var);
                                var
                            }
                        };
                        blocking.push(var.neg());
                    }
                    None
                }
                Round::Declined(reason) => {
                    last = format!("the length step declined: {reason}");
                    None
                }
                Round::Stopped => {
                    return Ok(match control.poll() {
                        Err(reason) => ScriptAnswer::Stopped(reason),
                        Ok(()) => ScriptAnswer::Unknown(UnknownWhy::Boolean(
                            "the length step stopped".into(),
                        )),
                    })
                }
            }
        };
        if let Some((words, integers)) = found {
            match publish(lowered, words, &integers, &booleans, control) {
                OriginalVerdict::True => return Ok(ScriptAnswer::Sat),
                OriginalVerdict::Stopped(reason) => return Ok(ScriptAnswer::Stopped(reason)),
                OriginalVerdict::Vetoed(reason) => last = format!("a model was vetoed: {reason}"),
            }
        }
        if skeleton.extended && !integer_conflict {
            integer_conflict = integer::parikh_justified(lowered, skeleton, &blocking, control);
        }
        seed_blocking(&mut solver.certificate, &blocking, integer_conflict);
        solver.add_clause(&blocking);
        if skeleton.extended {
            structure.push(blocking);
        }
    }
    Ok(ScriptAnswer::Unknown(UnknownWhy::Boolean(format!(
        "the Boolean round bound ({bound})"
    ))))
}

fn seed_blocking(sink: &mut RefutationSink, blocking: &[Lit], integer_conflict: bool) {
    if integer_conflict {
        sink.seed_pending(blocking);
    } else {
        sink.seed_unjustified(blocking);
    }
}

/// The clause a closure justifies over the query literals `queried`: the
/// negation of each refuted membership's literal and of every equation
/// literal, since the kernel's preprocessing may move memberships along
/// equations onto the closure's variable.
fn closure_clause(
    sink: &RefutationSink,
    closure: &super::stab_cert::Checked,
    queried: &[Lit],
) -> Vec<Lit> {
    let mut clause: Vec<Lit> = closure
        .memberships()
        .iter()
        .filter_map(|m| usize::try_from(m.idx).ok().and_then(|i| queried.get(i)))
        .map(|&l| !l)
        .collect();
    clause.extend(
        queried
            .iter()
            .filter(|&&l| sink.shape(l).is_none() && !l.is_negated())
            .map(|&l| !l),
    );
    clause
}

/// An untrusted gate for checked pin and fold-clause preparation.
fn pin_candidate(query: &Lowered, folded: bool, control: &CheckControl) -> bool {
    if pin::candidate(query, super::driver::STAB_BUDGET, control) {
        return true;
    }
    let mut words = FxHashMap::default();
    query.assertions.iter().any(|form| {
        if folded {
            if let (Some("="), Some([left, right])) = (form.head(), form.args()) {
                for (variable, value) in [(left, right), (right, left)] {
                    if let (Form::Sym(name), Form::Str(word)) = (variable, value) {
                        if words.insert(name, word).is_some_and(|old| old != word) {
                            return true;
                        }
                    }
                }
            }
        }
        false
    })
}

/// The original check under the kernel's words and integers and the
/// assignment's Boolean values, one value per declaration in order.
pub(super) fn publish(
    lowered: &Lowered,
    #[allow(unused_mut, reason = "Only a planted-model build changes the words.")] mut words: Vec<
        Vec<CodePoint>,
    >,
    integers: &[ExactInteger],
    booleans: &FxHashMap<usize, bool>,
    control: &CheckControl,
) -> OriginalVerdict {
    #[cfg(any(test, feature = "test-panic-injection"))]
    super::driver::plant(&mut words);
    let mut words = words.into_iter();
    let mut integers = integers.iter();
    let mut values = Vec::with_capacity(lowered.declarations.len());
    for (position, declaration) in lowered.declarations.iter().enumerate() {
        values.push(match declaration.sort.sym_text() {
            Some("Bool") => ConstantValue::Bool(booleans.get(&position).copied().unwrap_or(false)),
            Some("Int") => ConstantValue::Int(
                integers
                    .next()
                    .cloned()
                    .unwrap_or_else(|| ExactInteger::from(0)),
            ),
            _ => ConstantValue::Word(words.next().unwrap_or_default()),
        });
    }
    check_values(lowered, &values, control, ORIGINAL_WORK)
}

#[cfg(test)]
#[path = "boolean_tests.rs"]
mod tests;

#[cfg(test)]
#[path = "boolean_extended_tests.rs"]
mod extended_tests;

#[cfg(test)]
#[path = "boolean_pin_tests.rs"]
mod pin_tests;

#[cfg(test)]
#[path = "boolean_proxy_tests.rs"]
mod proxy_tests;
