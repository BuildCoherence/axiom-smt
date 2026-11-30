use std::collections::{BTreeMap, BTreeSet};

use super::{Form, Lowered};
use crate::check_control::CheckControl;
use crate::regular_language::CodePoint;

pub(super) struct Proof {
    pub(super) conflict: Vec<usize>,
    pub(super) memberships: Vec<Vec<usize>>,
}

pub(crate) struct Checked(());

fn conjunct<'a>(lowered: &'a Lowered, path: &[usize], control: &CheckControl) -> Option<&'a Form> {
    let (&root, rest) = path.split_first()?;
    let mut form = lowered.assertions.get(root)?;
    for &position in rest {
        control.poll().ok()?;
        if form.head() != Some("and") {
            return None;
        }
        form = form.args()?.get(position)?;
    }
    Some(form)
}

fn counts<'a>(
    term: &'a Form,
    period: &[CodePoint],
    variables: &BTreeSet<&str>,
    control: &CheckControl,
) -> Option<BTreeMap<Option<&'a str>, usize>> {
    let mut result = BTreeMap::<_, usize>::new();
    let mut pending = vec![term];
    while let Some(term) = pending.pop() {
        control.poll().ok()?;
        let (key, amount) = match term {
            Form::Sym(name) if variables.contains(name.as_str()) => (Some(name.as_str()), 1),
            Form::Str(word) if word.len() % period.len() == 0 => {
                for block in word.chunks(period.len()) {
                    control.poll().ok()?;
                    if block != period {
                        return None;
                    }
                }
                (None, word.len() / period.len())
            }
            _ if term.head() == Some("str.++") => {
                let args = term.args()?;
                if args.len() < 2 {
                    return None;
                }
                pending.extend(args);
                continue;
            }
            _ => return None,
        };
        if amount != 0 {
            let count = result.entry(key).or_default();
            *count = count.checked_add(amount)?;
        }
    }
    Some(result)
}

pub(super) fn check(lowered: &Lowered, proof: &Proof, control: &CheckControl) -> Option<Checked> {
    control.poll().ok()?;
    let mut declared = BTreeSet::new();
    for declaration in &lowered.declarations {
        control.poll().ok()?;
        if declaration.sort.sym_text() == Some("String") {
            declared.insert(declaration.name.as_str());
        }
    }
    let mut variables = BTreeSet::new();
    let mut period = None;
    for path in &proof.memberships {
        let member = conjunct(lowered, path, control)?;
        let (Some("str.in_re"), Some([Form::Sym(name), regex])) = (member.head(), member.args())
        else {
            return None;
        };
        if !declared.contains(name.as_str()) {
            return None;
        }
        let (Some("re.*"), Some([base])) = (regex.head(), regex.args()) else {
            return None;
        };
        let (Some("str.to_re"), Some([Form::Str(word)])) = (base.head(), base.args()) else {
            return None;
        };
        if word.is_empty() || period.is_some_and(|previous| previous != word.as_slice()) {
            return None;
        }
        period = Some(word.as_slice());
        variables.insert(name.as_str());
    }
    let period = period?;
    let conflict = conjunct(lowered, &proof.conflict, control)?;
    let (relation, args) = match (conflict.head(), conflict.args()) {
        (Some("not"), Some([inner])) => (inner.head()?, inner.args()?),
        (Some("distinct"), Some(args)) => ("=", args),
        _ => return None,
    };
    let [left, right] = args else {
        return None;
    };
    let a = counts(left, period, &variables, control)?;
    let b = counts(right, period, &variables, control)?;
    let implied = match relation {
        "=" => a == b,
        "str.contains" => b
            .iter()
            .all(|(key, count)| a.get(key).copied().unwrap_or(0) >= *count),
        "str.prefixof" | "str.suffixof" => a
            .iter()
            .all(|(key, count)| b.get(key).copied().unwrap_or(0) >= *count),
        _ => false,
    };
    control.poll().ok()?;
    implied.then_some(Checked(()))
}
