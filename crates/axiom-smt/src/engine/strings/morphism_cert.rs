use std::collections::{BTreeMap, BTreeSet};

use super::{binding, Form, Lowered};
use crate::certify::strings::{self, Word, WordBudget};
use crate::check_control::CheckControl;
use crate::engine::strings::RegExpr;
use crate::regular_language::CodePoint;

pub(super) struct Proof {
    pub(super) source: usize,
    pub(super) steps: Vec<(usize, bool)>,
    pub(super) conflict: usize,
}

pub(crate) struct Checked(());

#[derive(Clone)]
enum Meaning {
    Literal(Word),
    Morphism(Vec<Word>),
}

fn literal(form: &Form, known: &BTreeMap<&str, Meaning>) -> Option<Word> {
    match form {
        Form::Str(word) => Word::try_from_codepoints(word.iter().map(|c| c.as_u32())).ok(),
        Form::Sym(name) => match known.get(name.as_str())? {
            Meaning::Literal(word) => Some(word.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn evaluate(
    form: &Form,
    known: &BTreeMap<&str, Meaning>,
    control: &CheckControl,
    depth: usize,
) -> Option<Meaning> {
    control.poll().ok()?;
    if depth > super::DEPTH {
        return None;
    }
    if let Some(word) = literal(form, known) {
        return Some(Meaning::Literal(word));
    }
    if let Form::Sym(name) = form {
        return known.get(name.as_str()).cloned();
    }
    let (Some("str.replace_all"), Some([subject, from, to])) = (form.head(), form.args()) else {
        return None;
    };
    let from = literal(from, known)?;
    if from.len() != 1 {
        return None;
    }
    let to = literal(to, known)?;
    let replace = |word: &Word| {
        strings::replace_all(
            word,
            &from,
            &to,
            &WordBudget::new(super::WORD_LENGTH),
            control,
        )
        .ok()
    };
    match evaluate(subject, known, control, depth + 1)? {
        Meaning::Literal(word) => replace(&word).map(Meaning::Literal),
        Meaning::Morphism(images) => images
            .iter()
            .map(replace)
            .collect::<Option<_>>()
            .map(Meaning::Morphism),
    }
}

pub(super) fn check(lowered: &Lowered, proof: &Proof, control: &CheckControl) -> Option<Checked> {
    let mut declared = BTreeSet::new();
    for declaration in &lowered.declarations {
        control.poll().ok()?;
        if declaration.sort.sym_text() == Some("String") {
            declared.insert(declaration.name.as_str());
        }
    }
    let mut atoms = Vec::new();
    for assertion in &lowered.assertions {
        binding::conjuncts(assertion, &mut atoms, control).ok()?;
    }
    let source = atoms.get(proof.source)?;
    let (Some("str.in_re"), Some([Form::Sym(name), regex])) = (source.head(), source.args()) else {
        return None;
    };
    if !declared.contains(name.as_str()) {
        return None;
    }
    let RegExpr::Plus(base) = binding::regex(regex, control, 0).ok()? else {
        return None;
    };
    let mut alphabet = BTreeSet::<CodePoint>::new();
    let mut pending = vec![base.as_ref()];
    while let Some(regex) = pending.pop() {
        control.poll().ok()?;
        match regex {
            RegExpr::Union { e0, e1 } => {
                pending.push(e0);
                pending.push(e1);
            }
            RegExpr::ToRe { word } if word.len() == 1 => {
                alphabet.insert(word[0]);
            }
            _ => return None,
        }
    }
    if alphabet.is_empty() {
        return None;
    }
    let images = alphabet
        .iter()
        .map(|c| Word::try_from_codepoints([c.as_u32()]).ok())
        .collect::<Option<Vec<_>>>()?;
    let mut known = BTreeMap::from_iter([(name.as_str(), Meaning::Morphism(images))]);
    for &(index, reverse) in &proof.steps {
        control.poll().ok()?;
        let atom = atoms.get(index)?;
        let (Some("="), Some([left, right])) = (atom.head(), atom.args()) else {
            return None;
        };
        let (target, term) = if reverse {
            (right, left)
        } else {
            (left, right)
        };
        let name = target.sym_text()?;
        if !declared.contains(name) || known.contains_key(name) {
            return None;
        }
        let value = evaluate(term, &known, control, 0)?;
        known.insert(name, value);
    }
    let conflict = atoms.get(proof.conflict)?;
    let (Some("="), Some([a, b])) = (conflict.head(), conflict.args()) else {
        return None;
    };
    let (Meaning::Morphism(a), Meaning::Morphism(b)) = (
        evaluate(a, &known, control, 0)?,
        evaluate(b, &known, control, 0)?,
    ) else {
        return None;
    };
    if a.len() != alphabet.len() || b.len() != alphabet.len() {
        return None;
    }
    for (left, right) in a.iter().zip(&b) {
        control.poll().ok()?;
        if left.points().starts_with(right.points()) || right.points().starts_with(left.points()) {
            return None;
        }
    }
    control.poll().ok()?;
    Some(Checked(()))
}
