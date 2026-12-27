//! A prefix containing the same variables with the same multiplicities
//! and the same number of literal letters on both sides has equal length
//! under every substitution. Its literal letter counts must therefore agree.

use super::{CheckControl, CodePoint, Lowered, Problem};
use crate::engine::strings::{binding, stab::Piece};
use std::collections::BTreeMap;

const WORK: usize = 262_144;

struct Proof {
    equation: usize,
    // Count each variable occurrence and each literal code point once.
    width: usize,
    letter: CodePoint,
}

enum Symbol {
    Variable(u32),
    Letter(CodePoint),
}

fn symbols(side: &[Piece]) -> impl Iterator<Item = Symbol> + '_ {
    side.iter().flat_map(|piece| {
        let (var, word): (Option<u32>, &[CodePoint]) = match piece {
            Piece::Var(id) => (Some(*id), &[]),
            Piece::Lit(word) => (None, word),
        };
        var.into_iter()
            .map(Symbol::Variable)
            .chain(word.iter().copied().map(Symbol::Letter))
    })
}

fn adjust<K: Ord + Copy>(counts: &mut BTreeMap<K, i64>, key: K, delta: i64) {
    let count = counts.entry(key).or_default();
    *count += delta;
    if *count == 0 {
        counts.remove(&key);
    }
}

fn discover(problem: &Problem, control: &CheckControl) -> Option<Proof> {
    let Problem::Equations(system) = problem else {
        return None;
    };
    for (equation, row) in system.equations.iter().enumerate() {
        control.poll().ok()?;
        let mut variables = BTreeMap::new();
        let mut letters = BTreeMap::new();
        for (index, (a, b)) in symbols(&row.lhs).zip(symbols(&row.rhs)).enumerate() {
            control.poll().ok()?;
            for (symbol, sign) in [(a, 1), (b, -1)] {
                match symbol {
                    Symbol::Variable(id) => adjust(&mut variables, id, sign),
                    Symbol::Letter(c) => adjust(&mut letters, c, sign),
                }
            }
            if variables.is_empty() {
                if let Some(&letter) = letters.keys().next() {
                    return Some(Proof {
                        equation,
                        width: index + 1,
                        letter,
                    });
                }
            }
        }
    }
    None
}

mod cert {
    use super::*;

    pub(crate) struct Checked(());

    #[derive(Default)]
    struct Prefix {
        variables: BTreeMap<u32, usize>,
        literals: usize,
        matches: usize,
    }

    // Replay each side separately on the bound pieces, including a cut
    // inside a literal. A certificate cannot run off the end of either side.
    fn prefix(side: &[Piece], proof: &Proof, control: &CheckControl) -> Option<Prefix> {
        let mut remaining = proof.width;
        let mut result = Prefix::default();
        for piece in side {
            control.poll().ok()?;
            if remaining == 0 {
                break;
            }
            match piece {
                Piece::Var(id) => {
                    *result.variables.entry(*id).or_default() += 1;
                    remaining -= 1;
                }
                Piece::Lit(word) => {
                    let n = remaining.min(word.len());
                    for &letter in &word[..n] {
                        control.poll().ok()?;
                        result.matches += usize::from(letter == proof.letter);
                    }
                    result.literals += n;
                    remaining -= n;
                }
            }
        }
        (remaining == 0).then_some(result)
    }

    pub(super) fn check(
        lowered: &Lowered,
        problem: &Problem,
        proof: &Proof,
        control: &CheckControl,
    ) -> Option<Checked> {
        binding::problem(lowered, problem, control).ok()?;
        let Problem::Equations(system) = problem else {
            return None;
        };
        let row = system.equations.get(proof.equation)?;
        let a = prefix(&row.lhs, proof, control)?;
        let b = prefix(&row.rhs, proof, control)?;
        control.poll().ok()?;
        (a.variables == b.variables && a.literals == b.literals && a.matches != b.matches)
            .then_some(Checked(()))
    }
}

pub(super) fn refute(
    lowered: &Lowered,
    problem: &Problem,
    control: &CheckControl,
) -> Option<cert::Checked> {
    let local = control.within_work(WORK);
    let result =
        discover(problem, &local).and_then(|proof| cert::check(lowered, problem, &proof, &local));
    control.propagate_stop(&local).ok()?;
    control.poll().ok()?;
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::strings::{script::lower_script, stab_reader::problem_of};
    use crate::query::CheckLimits;

    #[test]
    fn replay_rejects_a_wrong_letter_unbalanced_width_and_a_changed_source() {
        let control = CheckControl::new(&CheckLimits::default());
        let source = r#"(set-logic QF_S)(declare-const x String)(declare-const y String)
            (assert (= (str.++ x "bb" y) (str.++ "a" x y)))(check-sat)"#;
        let lowered = lower_script(source, &control).unwrap();
        let problem = problem_of(&lowered).unwrap();
        let mut proof = discover(&problem, &control).unwrap();
        assert!(cert::check(&lowered, &problem, &proof, &control).is_some());
        let other = lower_script(&source.replace("bb", "a"), &control).unwrap();
        assert!(cert::check(&other, &problem, &proof, &control).is_none());
        proof.letter = CodePoint::new('c' as u32).unwrap();
        assert!(cert::check(&lowered, &problem, &proof, &control).is_none());
        proof.letter = CodePoint::new('a' as u32).unwrap();
        for width in [1, usize::MAX] {
            proof.width = width;
            assert!(cert::check(&lowered, &problem, &proof, &control).is_none());
        }
    }
}
