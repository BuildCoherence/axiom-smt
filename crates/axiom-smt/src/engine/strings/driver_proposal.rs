use super::*;
use crate::engine::strings::original::CandidateJudge;

#[path = "driver_proposal_numeric.rs"]
mod numeric;
#[path = "driver_proposal_views.rs"]
mod views;

const PROPOSAL_WORK: usize = 4_194_304;
const PROPOSAL_MODELS: usize = 4096;
const PROPOSAL_NODES: usize = 131_072;
const NUMERIC_LENGTH: usize = 12;

fn demands<'a>(forms: &'a [Form], control: &CheckControl) -> Option<Vec<(&'a Form, bool)>> {
    let mut pending: Vec<_> = forms.iter().map(|form| (form, true)).collect();
    let mut result = Vec::new();
    while let Some((form, positive)) = pending.pop() {
        control.poll().ok()?;
        match (form.head(), form.args()) {
            (Some("not"), Some([inner])) => pending.push((inner, !positive)),
            (Some("and"), Some(args)) if positive => {
                pending.extend(args.iter().map(|arg| (arg, true)));
            }
            (Some("or"), Some(args)) if !positive => {
                pending.extend(args.iter().map(|arg| (arg, false)));
            }
            (Some("="), Some([a, b])) => {
                let mut decoded = false;
                for (choice, expected) in [(a, b), (b, a)] {
                    if let (Some("ite"), Some([condition, yes, no])) =
                        (choice.head(), choice.args())
                    {
                        let constant = |f| value(f, &FxHashMap::default(), &[], control, 0);
                        if let (Some(yes), Some(no), Some(expected)) =
                            (constant(yes), constant(no), constant(expected))
                        {
                            if yes != no && (yes == expected || no == expected) {
                                pending.push((condition, positive == (yes == expected)));
                                decoded = true;
                                break;
                            }
                        }
                    }
                }
                if !decoded {
                    result.push((form, positive));
                }
            }
            _ => result.push((form, positive)),
        }
    }
    Some(result)
}

fn roots(
    form: &Form,
    names: &FxHashMap<&str, usize>,
    control: &CheckControl,
) -> Option<Vec<usize>> {
    let mut pending = vec![form];
    let mut found = BTreeSet::new();
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        match form {
            Form::Sym(name) => {
                if let Some(&index) = names.get(name.as_str()) {
                    found.insert(index);
                }
            }
            Form::List(items) => pending.extend(items.iter().skip(1)),
            _ => {}
        }
    }
    Some(found.into_iter().collect())
}

fn add_pattern(
    subject: &Form,
    pattern: &[CodePoint],
    names: &FxHashMap<&str, usize>,
    patterns: &mut [Vec<Vec<CodePoint>>],
    control: &CheckControl,
) -> Option<()> {
    if pattern.len() > SEED_LENGTH {
        return Some(());
    }
    for index in roots(subject, names, control)? {
        if !patterns[index].iter().any(|word| word == pattern) {
            patterns[index].push(pattern.to_vec());
        }
    }
    Some(())
}

fn indices(
    form: &Form,
    names: &FxHashMap<&str, usize>,
    patterns: &mut [Vec<Vec<CodePoint>>],
    control: &CheckControl,
) -> Option<()> {
    let mut pending = vec![(form, false)];
    while let Some((form, visited)) = pending.pop() {
        control.poll().ok()?;
        if !visited {
            pending.push((form, true));
            if let Form::List(items) = form {
                pending.extend(items.iter().skip(1).map(|arg| (arg, false)));
            }
        } else if let (Some("str.indexof"), Some([subject, Form::Str(pattern), _])) =
            (form.head(), form.args())
        {
            add_pattern(subject, pattern, names, patterns, control)?;
        }
    }
    Some(())
}

fn propose(
    lowered: &Lowered,
    control: &Rc<CheckControl>,
    numeric_only: bool,
    saw_numeric: &mut bool,
) -> Option<Recovery> {
    if lowered.declarations.len() > VARIABLES {
        return None;
    }
    let mut numeric = false;
    let mut supported = false;
    let mut pending: Vec<_> = lowered.assertions.iter().collect();
    let mut numerals = BTreeSet::new();
    let mut visited = 0;
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        visited += 1;
        if visited > PROPOSAL_NODES {
            break;
        }
        numeric |= form.head() == Some("str.to_int");
        supported |= matches!(form.head(), Some("str.indexof" | "str.to_int"));
        if let Form::Num(text) = form {
            if text.len() <= SEED_LENGTH {
                numerals.insert(text.clone());
            }
        }
        if let Form::List(items) = form {
            pending.extend(items.iter().skip(1));
        }
    }
    *saw_numeric = numeric;
    if !supported || (numeric_only && !numeric) {
        return None;
    }
    let names: FxHashMap<_, _> = lowered
        .declarations
        .iter()
        .enumerate()
        .map(|(index, declaration)| (declaration.name.as_str(), index))
        .collect();
    let demanded = demands(&lowered.assertions, control)?;
    let mut known = vec![None; names.len()];
    for _ in 0..=known.len() {
        let mut changed = false;
        for &(form, positive) in &demanded {
            if positive {
                changed |= assign(form, &names, &mut known, control, 0)?;
            }
        }
        if !changed {
            break;
        }
    }
    let string_names: FxHashMap<_, _> = lowered
        .declarations
        .iter()
        .enumerate()
        .filter(|(_, declaration)| declaration.sort.sym_text() == Some("String"))
        .map(|(index, declaration)| (declaration.name.as_str(), index))
        .collect();
    let mut patterns = vec![Vec::new(); names.len()];
    let mut prefixes = vec![Vec::new(); names.len()];
    let mut suffixes = vec![Vec::new(); names.len()];
    for &(form, positive) in &demanded {
        match (form.head(), form.args(), positive) {
            (
                Some(head @ ("str.prefixof" | "str.suffixof")),
                Some([Form::Str(pattern), subject]),
                true,
            ) => {
                let target = if head == "str.prefixof" {
                    &mut prefixes
                } else {
                    &mut suffixes
                };
                add_pattern(subject, pattern, &string_names, target, control)?;
            }
            (Some("str.contains"), Some([subject, Form::Str(pattern)]), true) => {
                indices(subject, &string_names, &mut patterns, control)?;
                add_pattern(subject, pattern, &string_names, &mut patterns, control)?;
            }
            (Some("="), Some([a, b]), false) => {
                for (index, absent) in [(a, b), (b, a)] {
                    if value(absent, &FxHashMap::default(), &[], control, 0)
                        == Some(ConstantValue::Int((-1).into()))
                    {
                        indices(index, &string_names, &mut patterns, control)?;
                    }
                }
            }
            _ => {}
        }
    }
    let mut free: Vec<_> = string_names
        .values()
        .copied()
        .filter(|&index| known[index].is_none())
        .collect();
    free.sort_unstable();
    let mut base = Vec::new();
    for (index, declaration) in lowered.declarations.iter().enumerate() {
        let default = defaults(&declaration.sort)?;
        base.push(known[index].clone().unwrap_or(default));
    }
    if numeric_only {
        #[allow(unused_mut, reason = "Only a planted-model build changes the values.")]
        let mut candidate = numeric::model(lowered, &free, &base, control)
            .or_else(|| numeric::punctuated(lowered, &free, &base, control))?;
        #[cfg(any(test, feature = "test-panic-injection"))]
        plant_values(&mut candidate);
        return (publish_sat(lowered, &candidate, control) == ScriptAnswer::Sat)
            .then_some(Recovery::Sat);
    }
    let filler = CodePoint::new(0)?;
    let mut model = base.clone();
    for &index in &free {
        let mut word: Vec<_> = prefixes[index].iter().flatten().copied().collect();
        word.push(filler);
        for pattern in &patterns[index] {
            word.extend_from_slice(pattern);
            word.push(filler);
        }
        word.extend(suffixes[index].iter().flatten().copied());
        if word.len() > WORD_LENGTH {
            return None;
        }
        model[index] = ConstantValue::Word(word);
    }
    let mut judge = CandidateJudge::new(lowered, control)?;
    let mut accept = |values: &mut Vec<ConstantValue>| {
        if !judge.accepts(values, control) {
            return false;
        }
        #[cfg(any(test, feature = "test-panic-injection"))]
        plant_values(values);
        publish_sat(lowered, values, control) == ScriptAnswer::Sat
    };
    if let Some(mut candidate) = views::model(&demanded, &string_names, &free, &model, control) {
        if accept(&mut candidate) {
            return Some(Recovery::Sat);
        }
    }
    if let Some(mut candidate) =
        views::aliased_model(&demanded, &string_names, &free, &model, control)
    {
        if accept(&mut candidate) {
            return Some(Recovery::Sat);
        }
    }
    if accept(&mut model) {
        return Some(Recovery::Sat);
    }
    if !numeric || free.is_empty() || free.len() > 2 {
        return None;
    }
    let mut seeds = BTreeSet::new();
    seeds.insert(Vec::new());
    for text in numerals {
        seeds.insert(
            text.bytes()
                .filter_map(|b| CodePoint::new(u32::from(b)))
                .collect::<Vec<_>>(),
        );
    }
    for length in 1..=NUMERIC_LENGTH {
        for digit in b'0'..=b'9' {
            let point = CodePoint::new(u32::from(digit))?;
            seeds.insert(vec![point; length]);
            for end in [b'0', b'1', b'9'] {
                let mut word = vec![point; length];
                word[length - 1] = CodePoint::new(u32::from(end))?;
                seeds.insert(word);
            }
        }
    }
    let mut seeds: Vec<_> = seeds.into_iter().collect();
    seeds.sort_by(|a, b| a.len().cmp(&b.len()).then(a.cmp(b)));
    let mut models = 0;
    for seed in &seeds {
        control.poll().ok()?;
        if models == PROPOSAL_MODELS {
            return None;
        }
        model = base.clone();
        for &index in &free {
            model[index] = ConstantValue::Word(seed.clone());
        }
        models += 1;
        if accept(&mut model) {
            return Some(Recovery::Sat);
        }
    }
    if free.len() == 2 {
        for sum in 0..seeds.len().saturating_mul(2) {
            for a in 0..=sum.min(seeds.len() - 1) {
                control.poll().ok()?;
                let b = sum - a;
                if b >= seeds.len() || a == b {
                    continue;
                }
                models += 1;
                if models > PROPOSAL_MODELS {
                    return None;
                }
                model = base.clone();
                model[free[0]] = ConstantValue::Word(seeds[a].clone());
                model[free[1]] = ConstantValue::Word(seeds[b].clone());
                if accept(&mut model) {
                    return Some(Recovery::Sat);
                }
            }
        }
    }
    None
}

pub(super) fn recover(lowered: &Lowered, control: &Rc<CheckControl>) -> Option<Recovery> {
    let mut saw_numeric = false;
    for numeric_only in [false, true] {
        if numeric_only && !saw_numeric {
            break;
        }
        let local = Rc::new(control.within_work(PROPOSAL_WORK));
        let result = propose(lowered, &local, numeric_only, &mut saw_numeric);
        if let Err(reason) = control.propagate_stop(&local) {
            return Some(Recovery::Stopped(reason));
        }
        if !local.work_exhausted() && result.is_some() {
            return result;
        }
    }
    None
}

#[cfg(test)]
#[path = "driver_proposal_tests.rs"]
mod tests;
