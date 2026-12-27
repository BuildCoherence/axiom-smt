use std::collections::{BTreeMap, BTreeSet};

use super::{binding, Form, Lowered};
use crate::certify::strings::{self, Word, WordBudget};
use crate::check_control::CheckControl;
use crate::engine::strings::RegExpr;
use crate::regular_language::CodePoint;

#[path = "morphism_flow.rs"]
mod flow;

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
    if a.iter().zip(&b).any(|(left, right)| {
        left.points().starts_with(right.points()) || right.points().starts_with(left.points())
    }) {
        exclude_equality(&a, &b, control).or_else(|| flow::refute(&a, &b, control))?;
    }
    control.poll().ok()?;
    Some(Checked(()))
}

/// After cancelling the common prefix, a matching continuation must
/// consume the residual on the longer side. Keep short residuals exactly.
/// A long residual denotes *every* nonempty prefix followed by this tail.
#[derive(Clone, Eq, PartialEq, Ord, PartialOrd)]
struct Residual {
    right: bool,
    long: bool,
    tail: Vec<u32>,
}

const TAIL: usize = 12;

fn exclude_equality(a: &[Word], b: &[Word], control: &CheckControl) -> Option<()> {
    if a.iter().chain(b).any(|w| w.len() > TAIL) {
        return None;
    }
    // Give one output letter weight +1 and all others -1. Cancelling a
    // common prefix preserves the weight difference. Thus every complete
    // residual has weight in the subgroup generated by the image differences.
    let letter = a.iter().chain(b).find_map(|w| w.points().first())?;
    let weight =
        |word: &[u32]| -> i32 { word.iter().map(|c| if c == letter { 1 } else { -1 }).sum() };
    let mut modulus = 0;
    for (left, right) in a.iter().zip(b) {
        control.poll().ok()?;
        let mut delta = (weight(left.points()) - weight(right.points())).abs();
        while delta != 0 {
            (modulus, delta) = (delta, modulus % delta);
        }
    }
    let mut reached = BTreeSet::new();
    let mut pending = vec![Residual {
        right: false,
        long: false,
        tail: Vec::new(),
    }];
    while let Some(state) = pending.pop() {
        let mut push = |right, long, word: &[u32]| -> Option<()> {
            if word.is_empty() {
                // Equality after at least one source letter is possible.
                return None;
            }
            let skip = word.len().saturating_sub(TAIL);
            let long = long || skip != 0;
            if !long {
                let value = weight(word);
                if value != 0 && (modulus == 0 || value % modulus != 0) {
                    return Some(());
                }
            }
            let next = Residual {
                right,
                long,
                tail: word[skip..].to_vec(),
            };
            if reached.insert(next.clone()) {
                if reached.len() > 4096 {
                    return None;
                }
                pending.push(next);
            }
            Some(())
        };
        for (left, right) in a.iter().zip(b) {
            control.poll().ok()?;
            let (append, consume) = if state.right {
                (right.points(), left.points())
            } else {
                (left.points(), right.points())
            };
            let extended = [state.tail.as_slice(), append].concat();
            if state.long {
                // The opposite image cannot consume a whole long residual.
                // If it stays long, the next tail is independent of the
                // unknown prefix. Otherwise the prefix has length j and
                // must equal the first j letters of the opposite image.
                push(state.right, true, &extended)?;
                for j in 1..=consume.len().saturating_sub(append.len()) {
                    if let Some(rest) = extended.strip_prefix(&consume[j..]) {
                        push(state.right, false, rest)?;
                    }
                }
            } else if let Some(rest) = extended.strip_prefix(consume) {
                push(state.right, false, rest)?;
            } else if let Some(rest) = consume.strip_prefix(extended.as_slice()) {
                push(!state.right, false, rest)?;
            }
            // Incompatible prefixes cannot be repaired by appending letters.
        }
    }
    Some(())
}
