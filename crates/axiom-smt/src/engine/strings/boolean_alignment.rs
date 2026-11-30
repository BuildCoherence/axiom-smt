use super::*;
use crate::regular_language::CodePoint;
use std::collections::VecDeque;

const WORK: usize = 262_144;
const PIECES: usize = 512;
const LETTERS: usize = 512;
const POSITIONS: usize = 256;
const ENTAILMENTS: usize = 2048;

#[derive(Clone)]
enum Piece {
    Variable(String),
    Word(Vec<CodePoint>),
}

#[derive(Clone)]
struct At {
    start: Linear,
    piece: Piece,
}

#[derive(Clone, PartialEq, Eq)]
struct Position {
    variable: String,
    index: Linear,
    letter: CodePoint,
}

fn pieces(
    form: &Form,
    names: &BTreeSet<&str>,
    out: &mut Vec<At>,
    control: &CheckControl,
) -> Option<()> {
    let mut pending = vec![form];
    let mut start = Linear::constant(zero());
    let mut visited = 0;
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        visited += 1;
        if visited > PIECES || out.len() >= PIECES {
            return None;
        }
        let (piece, length) = match form {
            Form::Sym(name) if names.contains(name.as_str()) => (
                Piece::Variable(name.clone()),
                Linear::unknown(Unknown::Len(name.clone())),
            ),
            Form::Str(word) if word.len() <= LETTERS => (
                Piece::Word(word.clone()),
                Linear::constant(ExactInteger::from(i64::try_from(word.len()).ok()?)),
            ),
            _ if form.head() == Some("str.++") => {
                pending.extend(form.args()?.iter().rev());
                continue;
            }
            _ => return None,
        };
        out.push(At {
            start: start.clone(),
            piece,
        });
        start.add_scaled(&length, &ExactInteger::from(1));
    }
    Some(())
}

struct Replay<'a> {
    equations: Vec<(Vec<At>, Vec<At>)>,
    facts: &'a [Fact],
    known: Vec<Position>,
    pending: VecDeque<Position>,
    entailed: Vec<(Linear, bool)>,
    control: &'a CheckControl,
}

impl Replay<'_> {
    fn at_most(&mut self, linear: &Linear) -> Option<bool> {
        self.control.poll().ok()?;
        if linear.terms.is_empty() {
            return Some(linear.constant.sign() <= 0);
        }
        if let Some((_, found)) = self.entailed.iter().find(|(known, _)| known == linear) {
            return Some(*found);
        }
        if self.entailed.len() >= ENTAILMENTS {
            return None;
        }
        let mut facts = self.facts.to_vec();
        facts.push(Fact::new(
            linear.scaled(&ExactInteger::from(-1)).shifted(1),
            Relation::AtMost,
        ));
        let found = eliminate(&facts, self.control).is_some_and(|steps| {
            check(
                &Proof::Leaf(steps),
                &facts,
                &BTreeMap::new(),
                0,
                self.control,
            )
        });
        self.entailed.push((linear.clone(), found));
        Some(found)
    }

    fn equal(&mut self, linear: &Linear) -> Option<bool> {
        Some(self.at_most(linear)? && self.at_most(&linear.scaled(&ExactInteger::from(-1)))?)
    }

    fn remember(&mut self, position: Position) -> Option<bool> {
        for other in self.known.clone() {
            self.control.poll().ok()?;
            if other.variable != position.variable {
                continue;
            }
            if other.letter != position.letter {
                if self.equal(&other.index.minus(&position.index))? {
                    return Some(true);
                }
            } else if other.index == position.index {
                return Some(false);
            }
        }
        if self.known.len() >= POSITIONS {
            return None;
        }
        self.known.push(position.clone());
        self.pending.push_back(position);
        Some(false)
    }

    fn cross(&mut self, index: &Linear, target: &[At], letter: CodePoint) -> Option<bool> {
        for at in target {
            self.control.poll().ok()?;
            let relative = index.minus(&at.start);
            match &at.piece {
                Piece::Word(word) => {
                    for (offset, &other) in word.iter().enumerate() {
                        self.control.poll().ok()?;
                        if other == letter {
                            continue;
                        }
                        let mut difference = relative.clone();
                        difference.constant = difference
                            .constant
                            .sub(&ExactInteger::from(i64::try_from(offset).ok()?));
                        if self.equal(&difference)? {
                            return Some(true);
                        }
                    }
                }
                Piece::Variable(variable) => {
                    if !self.at_most(&relative.scaled(&ExactInteger::from(-1)))? {
                        continue;
                    }
                    let end = relative
                        .minus(&Linear::unknown(Unknown::Len(variable.clone())))
                        .shifted(1);
                    if !self.at_most(&end)? {
                        continue;
                    }
                    if self.remember(Position {
                        variable: variable.clone(),
                        index: relative,
                        letter,
                    })? {
                        return Some(true);
                    }
                }
            }
        }
        Some(false)
    }

    fn run(&mut self) -> Option<bool> {
        let mut letters = 0;
        for (left, right) in self.equations.clone() {
            for (source, target) in [(&left, &right), (&right, &left)] {
                for at in source {
                    let Piece::Word(word) = &at.piece else {
                        continue;
                    };
                    for (offset, &letter) in word.iter().enumerate() {
                        self.control.poll().ok()?;
                        letters += 1;
                        if letters > LETTERS {
                            return None;
                        }
                        let mut index = at.start.clone();
                        index.constant = index
                            .constant
                            .add(&ExactInteger::from(i64::try_from(offset).ok()?));
                        if self.cross(&index, target, letter)? {
                            return Some(true);
                        }
                    }
                }
            }
        }
        while let Some(position) = self.pending.pop_front() {
            for (left, right) in self.equations.clone() {
                for (source, target) in [(&left, &right), (&right, &left)] {
                    for at in source {
                        self.control.poll().ok()?;
                        let Piece::Variable(variable) = &at.piece else {
                            continue;
                        };
                        if *variable != position.variable {
                            continue;
                        }
                        let mut index = at.start.clone();
                        index.add_scaled(&position.index, &ExactInteger::from(1));
                        if self.cross(&index, target, position.letter)? {
                            return Some(true);
                        }
                    }
                }
            }
        }
        Some(false)
    }
}

pub(super) fn refuted(
    lowered: &Lowered,
    skeleton: &Skeleton,
    atoms: &FxHashMap<Var, &Atom>,
    literals: &[Lit],
    support: &Support,
    control: &CheckControl,
) -> bool {
    let local = control.within_work(WORK);
    let result = replay(lowered, skeleton, atoms, literals, support, &local);
    control.propagate_stop(&local).is_ok()
        && !local.work_exhausted()
        && local.poll().is_ok()
        && result == Some(true)
}

fn replay(
    lowered: &Lowered,
    skeleton: &Skeleton,
    atoms: &FxHashMap<Var, &Atom>,
    literals: &[Lit],
    support: &Support,
    control: &CheckControl,
) -> Option<bool> {
    let mut names: BTreeSet<&str> = skeleton.fresh_strings.iter().map(String::as_str).collect();
    names.extend(
        lowered
            .declarations
            .iter()
            .filter(|d| d.sort.sym_text() == Some("String"))
            .map(|d| d.name.as_str()),
    );
    let mut equations = Vec::new();
    let mut count = 0;
    for literal in literals {
        control.poll().ok()?;
        if literal.is_negated() {
            continue;
        }
        let Some(atom) = atoms.get(&literal.var()) else {
            continue;
        };
        let (Some("="), Some([left, right])) = (atom.positive.head(), atom.positive.args()) else {
            continue;
        };
        let (mut a, mut b) = (Vec::new(), Vec::new());
        if pieces(left, &names, &mut a, control)
            .and_then(|()| pieces(right, &names, &mut b, control))
            .is_none()
        {
            continue;
        }
        count += a.len() + b.len();
        if count > PIECES {
            return None;
        }
        equations.push((a, b));
    }
    Replay {
        equations,
        facts: &support.facts,
        known: Vec::new(),
        pending: VecDeque::new(),
        entailed: Vec::new(),
        control,
    }
    .run()
}

#[cfg(test)]
#[path = "boolean_alignment_tests.rs"]
mod tests;
