use super::*;
use crate::regular_language::CodePoint;

const WORK: usize = 262_144;
const LETTERS: usize = 64;

fn count(
    form: &Form,
    point: CodePoint,
    names: &BTreeSet<&str>,
    control: &CheckControl,
) -> Option<Linear> {
    let mut result = Linear::constant(zero());
    let mut pending = vec![form];
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        match form {
            Form::Str(word) => {
                let mut matches = 0i64;
                for &letter in word {
                    control.poll().ok()?;
                    matches += i64::from(letter == point);
                }
                result.constant = result.constant.add(&ExactInteger::from(matches));
            }
            Form::Sym(name) if names.contains(name.as_str()) => {
                result.add_scaled(
                    &Linear::unknown(Unknown::Count(name.clone(), point)),
                    &ExactInteger::from(1),
                );
            }
            _ if form.head() == Some("str.++") => pending.extend(form.args()?),
            _ => return None,
        }
    }
    Some(result)
}

fn fixed_count(expr: &RegExpr, point: CodePoint, control: &CheckControl) -> Option<u64> {
    control.poll().ok()?;
    match expr {
        RegExpr::None => Some(0),
        RegExpr::ToRe { word } => {
            let mut result = 0;
            for &letter in word {
                control.poll().ok()?;
                result += u64::from(letter == point);
            }
            Some(result)
        }
        RegExpr::Range { lo, hi } if point < *lo || point > *hi || lo > hi => Some(0),
        RegExpr::Range { lo, hi } if lo == hi => Some(u64::from(point == *lo)),
        RegExpr::Concat { e0, e1 } => {
            fixed_count(e0, point, control)?.checked_add(fixed_count(e1, point, control)?)
        }
        RegExpr::Union { e0, e1 } => {
            let a = fixed_count(e0, point, control)?;
            (a == fixed_count(e1, point, control)?).then_some(a)
        }
        RegExpr::Inter { e0, e1 } => {
            fixed_count(e0, point, control).or_else(|| fixed_count(e1, point, control))
        }
        RegExpr::Diff { e0, .. } => fixed_count(e0, point, control),
        RegExpr::Star(base) | RegExpr::Plus(base) | RegExpr::Opt(base) => {
            (fixed_count(base, point, control)? == 0).then_some(0)
        }
        RegExpr::Pow { exponent, base } => {
            if *exponent == 0 {
                Some(0)
            } else {
                fixed_count(base, point, control)?.checked_mul(u64::from(*exponent))
            }
        }
        RegExpr::Loop { lower, upper, base } => {
            if *upper == 0 {
                return Some(0);
            }
            let count = fixed_count(base, point, control)?;
            if count == 0 {
                Some(0)
            } else if lower == upper {
                count.checked_mul(u64::from(*lower))
            } else {
                None
            }
        }
        _ => None,
    }
}

pub(super) fn refuted(
    lowered: &Lowered,
    skeleton: &Skeleton,
    atoms: &FxHashMap<Var, &Atom>,
    literals: &[Lit],
    control: &CheckControl,
) -> bool {
    let local = control.within_work(WORK);
    let result = replay(lowered, skeleton, atoms, literals, &local);
    control.propagate_stop(&local).is_ok() && !local.work_exhausted() && result == Some(true)
}

fn replay(
    lowered: &Lowered,
    skeleton: &Skeleton,
    atoms: &FxHashMap<Var, &Atom>,
    literals: &[Lit],
    control: &CheckControl,
) -> Option<bool> {
    let mut names: BTreeSet<_> = skeleton.fresh_strings.iter().map(String::as_str).collect();
    names.extend(
        lowered
            .declarations
            .iter()
            .filter(|d| d.sort.sym_text() == Some("String"))
            .map(|d| d.name.as_str()),
    );
    let forms: Vec<_> = literals
        .iter()
        .filter(|literal| !literal.is_negated())
        .filter_map(|literal| atoms.get(&literal.var()).map(|atom| &atom.positive))
        .collect();
    let mut letters = BTreeSet::new();
    let mut pending = forms.clone();
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        match form {
            Form::Str(word) => {
                for &point in word {
                    control.poll().ok()?;
                    letters.insert(point);
                    if letters.len() > LETTERS {
                        letters.pop_last();
                    }
                }
            }
            Form::List(parts) => pending.extend(parts.iter().skip(1)),
            _ => {}
        }
    }
    let mut memberships = Vec::new();
    for form in &forms {
        if let (Some("str.in_re"), Some([Form::Sym(variable), language])) =
            (form.head(), form.args())
        {
            if names.contains(variable.as_str()) {
                if let Ok(expr) = regex(language, control, 0) {
                    memberships.push((variable, expr));
                }
            }
        }
    }
    for point in letters {
        let mut facts = Vec::new();
        for form in &forms {
            if let (Some("="), Some([a, b])) = (form.head(), form.args()) {
                if let (Some(a), Some(b)) = (
                    count(a, point, &names, control),
                    count(b, point, &names, control),
                ) {
                    facts.push(Fact::new(a.minus(&b), Relation::Zero));
                }
            }
        }
        for (variable, expr) in &memberships {
            if let Some(value) =
                fixed_count(expr, point, control).and_then(|value| i64::try_from(value).ok())
            {
                let value = Linear::constant(ExactInteger::from(value));
                facts.push(Fact::new(
                    Linear::unknown(Unknown::Count((*variable).clone(), point)).minus(&value),
                    Relation::Zero,
                ));
            }
        }
        let variables: BTreeSet<_> = facts
            .iter()
            .flat_map(|fact| fact.linear.terms.keys().cloned())
            .collect();
        for variable in variables {
            facts.push(Fact::new(
                Linear::unknown(variable).scaled(&ExactInteger::from(-1)),
                Relation::AtMost,
            ));
        }
        if let Some(steps) = eliminate(&facts, control) {
            if check(&Proof::Leaf(steps), &facts, &BTreeMap::new(), 0, control) {
                return Some(true);
            }
        }
    }
    Some(false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::query::CheckLimits;

    #[test]
    fn fixed_character_counts_agree_with_independent_regex_membership() {
        let control = CheckControl::new(&CheckLimits::default());
        let a = CodePoint::new(97).unwrap();
        let b = CodePoint::new(98).unwrap();
        let bases = [
            RegExpr::None,
            RegExpr::All,
            RegExpr::AllChar,
            RegExpr::ToRe { word: vec![a] },
            RegExpr::ToRe { word: vec![] },
            RegExpr::Range { lo: a, hi: b },
            RegExpr::Range { lo: b, hi: a },
        ];
        let mut expressions = bases.to_vec();
        for base in &bases {
            expressions.extend([
                RegExpr::Star(Box::new(base.clone())),
                RegExpr::Plus(Box::new(base.clone())),
                RegExpr::Opt(Box::new(base.clone())),
                RegExpr::Comp(Box::new(base.clone())),
                RegExpr::Pow {
                    exponent: 0,
                    base: Box::new(base.clone()),
                },
                RegExpr::Pow {
                    exponent: 2,
                    base: Box::new(base.clone()),
                },
                RegExpr::Loop {
                    lower: 1,
                    upper: 2,
                    base: Box::new(base.clone()),
                },
            ]);
            for other in &bases {
                expressions.extend([
                    RegExpr::Union {
                        e0: Box::new(base.clone()),
                        e1: Box::new(other.clone()),
                    },
                    RegExpr::Inter {
                        e0: Box::new(base.clone()),
                        e1: Box::new(other.clone()),
                    },
                    RegExpr::Diff {
                        e0: Box::new(base.clone()),
                        e1: Box::new(other.clone()),
                    },
                    RegExpr::Concat {
                        e0: Box::new(base.clone()),
                        e1: Box::new(other.clone()),
                    },
                ]);
            }
        }
        for expr in expressions {
            for point in [a, b] {
                let Some(expected) = fixed_count(&expr, point, &control) else {
                    continue;
                };
                for length in 0..=3 {
                    for bits in 0..1 << length {
                        let word: Vec<_> = (0..length)
                            .map(|index| if bits & (1 << index) == 0 { a } else { b })
                            .collect();
                        if crate::engine::strings::stab_validate::membership_independent(
                            &expr,
                            &word,
                            crate::engine::strings::driver::STAB_BUDGET,
                            &control,
                        )
                        .unwrap()
                        {
                            assert_eq!(
                                word.iter().filter(|&&letter| letter == point).count() as u64,
                                expected,
                                "{expr:?}"
                            );
                        }
                    }
                }
            }
        }
    }
}
