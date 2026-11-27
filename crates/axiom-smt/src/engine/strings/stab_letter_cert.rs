//! The letter-chain inverse rewrite. A chain of one-code-point `replace_all`
//! atoms from a source variable, the pin of its last output to a word T, and
//! a `str.contains` atom on the source are re-read from the cited original
//! atoms alone. They imply two positive memberships of the source: the exact
//! preimage of T under the composed letter map, and the words containing the
//! needle. The finite-closure checker then decides that their intersection is
//! empty; no field the letter kernel or its reader computed is trusted.

use super::form::Form;
use super::script::Declaration;
use super::stab::{Membership, System};
use super::RegExpr;
use crate::engine::hash::FxHashMap;
use crate::regular_language::CodePoint;

/// The cited original atoms of one rewrite, by index into the expanded
/// assertions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct LetterRewrite {
    pub(crate) source: u32,
    /// The replacement atoms in chain order, from the source outward.
    pub(crate) chain: Vec<u32>,
    /// The atom pinning the last chain output to a word.
    pub(crate) pin: u32,
    /// The `str.contains` atom on the source.
    pub(crate) containment: u32,
    /// The atom pinning a variable needle to a word.
    pub(crate) needle_pin: Option<u32>,
}

/// Why a rewrite is refused.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum LetterFailure {
    /// A cited index outside the assertions.
    Atom,
    /// A name that is not a declared String variable.
    Variable,
    /// A chain atom that is not one variable equal to a `replace_all` of
    /// another with a pattern and a replacement of exactly one code point.
    Replacement,
    /// An empty chain, or one that does not run from the source through each
    /// previous output.
    Chain,
    /// A pin atom that does not equate the last chain output with a word.
    Pin,
    /// A containment atom that is not `(str.contains source needle)`.
    Containment,
    /// A variable needle without a pin of that variable, or a pin cited for a
    /// word needle.
    Needle,
}

/// The two memberships of `source` that a chain of letter replacements, its
/// pinned target and its needle imply. `R_T` is the concatenation of the
/// exact preimage class of each target letter; `R_N` is every word holding
/// the needle. Producer and checker build their claims with this one
/// function, so equal inputs give the same expressions.
pub(super) fn inverse_memberships(
    source: u32,
    steps: &[(CodePoint, CodePoint)],
    target: &[CodePoint],
    needle: &[CodePoint],
) -> Vec<Membership> {
    let image = |letter: CodePoint| {
        steps
            .iter()
            .fold(letter, |c, &(from, to)| if c == from { to } else { c })
    };
    let classes: Vec<RegExpr> = target
        .iter()
        .map(|&letter| {
            // A letter outside every pattern is fixed by the map, so it is its
            // own only candidate besides the patterns.
            let mut candidates: Vec<CodePoint> = std::iter::once(letter)
                .chain(steps.iter().map(|&(from, _)| from))
                .filter(|&c| image(c) == letter)
                .collect();
            candidates.sort_unstable();
            candidates.dedup();
            candidates
                .into_iter()
                .map(|c| RegExpr::ToRe { word: vec![c] })
                .reduce(|e0, e1| RegExpr::Union {
                    e0: Box::new(e0),
                    e1: Box::new(e1),
                })
                .unwrap_or(RegExpr::None)
        })
        .collect();
    let preimage = balanced(classes);
    let holding = RegExpr::Concat {
        e0: Box::new(RegExpr::All),
        e1: Box::new(RegExpr::Concat {
            e0: Box::new(RegExpr::ToRe {
                word: needle.to_vec(),
            }),
            e1: Box::new(RegExpr::All),
        }),
    };
    vec![
        Membership {
            idx: 0,
            var: source,
            expr: preimage,
            positive: true,
        },
        Membership {
            idx: 1,
            var: source,
            expr: holding,
            positive: true,
        },
    ]
}

/// The concatenation of `parts` as a balanced tree, so a long target nests
/// only logarithmically; the empty concatenation is the empty word.
fn balanced(mut parts: Vec<RegExpr>) -> RegExpr {
    if parts.is_empty() {
        return RegExpr::ToRe { word: Vec::new() };
    }
    while parts.len() > 1 {
        let mut next = Vec::with_capacity(parts.len().div_ceil(2));
        let mut pending = parts.into_iter();
        while let Some(e0) = pending.next() {
            next.push(match pending.next() {
                Some(e1) => RegExpr::Concat {
                    e0: Box::new(e0),
                    e1: Box::new(e1),
                },
                None => e0,
            });
        }
        parts = next;
    }
    parts.pop().unwrap_or(RegExpr::None)
}

/// Re-reads the cited atoms and builds the membership-only system over the
/// declared variables that the certificate must refute.
pub(super) fn derive(
    declarations: &[Declaration],
    assertions: &[Form],
    rewrite: &LetterRewrite,
) -> Result<System, LetterFailure> {
    let nvars = u32::try_from(declarations.len()).map_err(|_| LetterFailure::Variable)?;
    let strings: FxHashMap<&str, u32> = declarations
        .iter()
        .zip(0..nvars)
        .filter(|(d, _)| d.sort.sym_text() == Some("String"))
        .map(|(d, i)| (d.name.as_str(), i))
        .collect();
    let variable = |form: &Form| {
        form.sym_text()
            .and_then(|name| strings.get(name).copied())
            .ok_or(LetterFailure::Variable)
    };
    let atom = |index: u32| {
        usize::try_from(index)
            .ok()
            .and_then(|i| assertions.get(i))
            .ok_or(LetterFailure::Atom)
    };
    if !strings.values().any(|&v| v == rewrite.source) {
        return Err(LetterFailure::Variable);
    }
    if rewrite.chain.is_empty() {
        return Err(LetterFailure::Chain);
    }
    let mut steps = Vec::with_capacity(rewrite.chain.len());
    let mut current = rewrite.source;
    for &index in &rewrite.chain {
        let (output, replaced) = equation(atom(index)?).ok_or(LetterFailure::Replacement)?;
        let args = replaced.args().ok_or(LetterFailure::Replacement)?;
        let [input, from, to] = args else {
            return Err(LetterFailure::Replacement);
        };
        let (Some([from]), Some([to])) = (from.str_chars(), to.str_chars()) else {
            return Err(LetterFailure::Replacement);
        };
        let (input, output) = (variable(input)?, variable(output)?);
        if input != current {
            return Err(LetterFailure::Chain);
        }
        steps.push((*from, *to));
        current = output;
    }
    let target = pinned(atom(rewrite.pin)?, current, &variable).ok_or(LetterFailure::Pin)?;
    let containment = atom(rewrite.containment)?;
    let (Some("str.contains"), Some([haystack, needle])) = (containment.head(), containment.args())
    else {
        return Err(LetterFailure::Containment);
    };
    if variable(haystack)? != rewrite.source {
        return Err(LetterFailure::Containment);
    }
    let needle = match (needle.str_chars(), rewrite.needle_pin) {
        (Some(word), None) => word,
        (None, Some(index)) => {
            pinned(atom(index)?, variable(needle)?, &variable).ok_or(LetterFailure::Needle)?
        }
        _ => return Err(LetterFailure::Needle),
    };
    Ok(System {
        nvars,
        equations: Vec::new(),
        memberships: inverse_memberships(rewrite.source, &steps, target, needle),
    })
}

/// The sides of an equation atom, its variable side first, in either
/// orientation; each caller checks the other side's shape.
fn equation(atom: &Form) -> Option<(&Form, &Form)> {
    let (Some("="), Some([left, right])) = (atom.head(), atom.args()) else {
        return None;
    };
    if left.sym_text().is_some() {
        Some((left, right))
    } else if right.sym_text().is_some() {
        Some((right, left))
    } else {
        None
    }
}

/// The word an atom pins `expected` to, when it is `(= expected "w")` in either
/// orientation.
fn pinned<'a>(
    atom: &'a Form,
    expected: u32,
    variable: &impl Fn(&Form) -> Result<u32, LetterFailure>,
) -> Option<&'a [CodePoint]> {
    let (name, word) = equation(atom)?;
    (variable(name).ok()? == expected).then_some(())?;
    word.str_chars()
}

#[cfg(test)]
#[path = "stab_letter_cert_tests.rs"]
mod tests;
