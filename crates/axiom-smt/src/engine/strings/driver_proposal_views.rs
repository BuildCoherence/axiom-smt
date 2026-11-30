use super::*;

const NEEDS: usize = 256;

#[derive(Clone)]
struct View {
    variable: usize,
    offset: usize,
    after: Option<usize>,
    boundaries: Vec<usize>,
    trim: usize,
}

fn integer(form: &Form, control: &CheckControl) -> Option<usize> {
    fn read(form: &Form, control: &CheckControl, depth: usize) -> Option<usize> {
        control.poll().ok()?;
        if depth > DEPTH {
            return None;
        }
        if let Some(ConstantValue::Int(value)) = value(form, &FxHashMap::default(), &[], control, 0)
        {
            return usize::try_from(value.as_small()?).ok();
        }
        let [a, b] = form.args()? else {
            return None;
        };
        let (a, b) = (read(a, control, depth + 1)?, read(b, control, depth + 1)?);
        match form.head()? {
            "+" => a.checked_add(b),
            "-" => a.checked_sub(b),
            "*" => a.checked_mul(b),
            _ => None,
        }
    }
    read(form, control, 0)
}

fn key(form: &Form, control: &CheckControl, depth: usize) -> Option<Form> {
    control.poll().ok()?;
    if depth > DEPTH {
        return None;
    }
    let Form::List(items) = form else {
        return Some(form.clone());
    };
    let mut parts = items
        .iter()
        .map(|part| key(part, control, depth + 1))
        .collect::<Option<Vec<_>>>()?;
    if form.head() == Some("+") {
        let mut arguments = Vec::new();
        let mut constant = 0usize;
        for part in parts.drain(1..) {
            let pending = if part.head() == Some("+") {
                part.args()?.to_vec()
            } else {
                vec![part]
            };
            for part in pending {
                if let Some(value) = integer(&part, control) {
                    constant = constant.checked_add(value)?;
                } else {
                    arguments.push(part);
                }
            }
        }
        if constant != 0 || arguments.is_empty() {
            arguments.push(Form::Num(constant.to_string()));
        }
        arguments.sort_by_cached_key(|part| format!("{part:?}"));
        if arguments.len() == 1 {
            return arguments.pop();
        }
        parts.extend(arguments);
    }
    Some(Form::List(parts))
}

fn same(a: &Form, b: &Form, control: &CheckControl) -> bool {
    a == b
        || key(a, control, 0)
            .zip(key(b, control, 0))
            .is_some_and(|(a, b)| a == b)
}

fn boundary<'a>(
    count: &'a Form,
    subject: &Form,
    control: &CheckControl,
) -> Option<&'a [CodePoint]> {
    let count = match (count.head(), count.args()) {
        (Some("-"), Some([index, zero])) if integer(zero, control) == Some(0) => index,
        _ => count,
    };
    match (count.head(), count.args()) {
        (Some("str.indexof"), Some([base, Form::Str(pattern), start]))
            if same(base, subject, control)
                && integer(start, control) == Some(0)
                && !pattern.is_empty() =>
        {
            Some(pattern)
        }
        _ => None,
    }
}

fn view(
    form: &Form,
    names: &FxHashMap<&str, usize>,
    aliases: &FxHashMap<&str, View>,
    needs: &mut Vec<Need>,
    control: &CheckControl,
    depth: usize,
) -> Option<View> {
    control.poll().ok()?;
    if depth > DEPTH {
        return None;
    }
    if let Form::Sym(name) = form {
        if let Some(found) = aliases.get(name.as_str()) {
            return Some(found.clone());
        }
        return Some(View {
            variable: *names.get(name.as_str())?,
            offset: 0,
            after: None,
            boundaries: Vec::new(),
            trim: 0,
        });
    }
    match (form.head(), form.args()) {
        (Some("str.replace"), Some([subject, _, _])) => {
            return view(subject, names, aliases, needs, control, depth + 1)
        }
        (Some("str.++"), Some(parts)) => {
            let mut best: Option<(View, Vec<Need>)> = None;
            for part in parts {
                let mut trial = trial_needs(needs, control)?;
                if let Some(found) = view(part, names, aliases, &mut trial, control, depth + 1) {
                    if best
                        .as_ref()
                        .is_none_or(|(old, _)| found.offset < old.offset)
                    {
                        best = Some((found, trial));
                    }
                }
            }
            let (found, chosen) = best?;
            *needs = chosen;
            return Some(found);
        }
        _ => {}
    }
    let (Some("str.substr"), Some([subject, from, count])) = (form.head(), form.args()) else {
        return None;
    };
    let mut found = view(subject, names, aliases, needs, control, depth + 1)?;
    if let Some(pattern) = boundary(count, subject, control) {
        let delimiter = need(needs, &found, pattern, false)?;
        found.boundaries.push(delimiter);
        found.trim = 0;
    }
    if let Some((_, pattern)) = tail(form, control) {
        let delimiter = need(needs, &found, pattern, false)?;
        order(needs, delimiter, &found.boundaries);
        found.after = Some(delimiter);
        found.offset = 0;
    } else {
        let start = integer(from, control)?;
        if let Some(delta) = length_delta(count, subject, control, 0) {
            let remaining = delta.checked_add(i64::try_from(start).ok()?)?;
            if remaining < 0 {
                found.trim = found
                    .trim
                    .checked_add(usize::try_from(remaining.checked_neg()?).ok()?)?;
            }
        }
        found.offset = found.offset.checked_add(start)?;
    }
    (found.offset < WORD_LENGTH).then_some(found)
}

#[derive(Clone)]
struct Need {
    variable: usize,
    offset: usize,
    pattern: Vec<CodePoint>,
    before: Vec<usize>,
    after: Option<usize>,
    pinned: bool,
    trim: usize,
    adjacent: Option<(usize, usize)>,
}

fn trial_needs(needs: &[Need], control: &CheckControl) -> Option<Vec<Need>> {
    control.account_work(needs.iter().fold(0usize, |work, need| {
        work.saturating_add(1 + need.before.len() + need.pattern.len())
    }));
    control.poll().ok()?;
    Some(needs.to_vec())
}

fn length_delta(form: &Form, subject: &Form, control: &CheckControl, depth: usize) -> Option<i64> {
    control.poll().ok()?;
    if depth > DEPTH {
        return None;
    }
    match (form.head(), form.args()) {
        (Some("str.len"), Some([base])) if same(base, subject, control) => Some(0),
        (Some("-"), Some([a, b])) => length_delta(a, subject, control, depth + 1)?
            .checked_sub(i64::try_from(integer(b, control)?).ok()?),
        (Some("+"), Some([a, b])) => {
            for (length, constant) in [(a, b), (b, a)] {
                if let (Some(delta), Some(constant)) = (
                    length_delta(length, subject, control, depth + 1),
                    integer(constant, control),
                ) {
                    return delta.checked_add(i64::try_from(constant).ok()?);
                }
            }
            None
        }
        _ => None,
    }
}

struct Forbidden {
    variable: usize,
    from: usize,
    to: usize,
    pattern: Vec<CodePoint>,
}

fn tail<'a>(form: &'a Form, control: &CheckControl) -> Option<(&'a Form, &'a [CodePoint])> {
    let (Some("str.substr"), Some([subject, from, _])) = (form.head(), form.args()) else {
        return None;
    };
    let (Some("+"), Some([a, b])) = (from.head(), from.args()) else {
        return None;
    };
    for (index, step) in [(a, b), (b, a)] {
        if let (Some("str.indexof"), Some([base, Form::Str(pattern), start])) =
            (index.head(), index.args())
        {
            if same(base, subject, control)
                && integer(start, control) == Some(0)
                && integer(step, control) == Some(pattern.len())
            {
                return Some((subject, pattern));
            }
        }
    }
    None
}

fn need(needs: &mut Vec<Need>, view: &View, pattern: &[CodePoint], pinned: bool) -> Option<usize> {
    if pattern.len() > SEED_LENGTH {
        return None;
    }
    if let Some(index) = needs.iter().position(|need| {
        need.variable == view.variable
            && need.offset == view.offset
            && need.after == view.after
            && need.pattern == pattern
    }) {
        needs[index].pinned |= pinned;
        needs[index].trim = needs[index].trim.max(view.trim);
        return Some(index);
    }
    if needs.len() >= NEEDS {
        return None;
    }
    needs.push(Need {
        variable: view.variable,
        offset: view.offset,
        pattern: pattern.to_vec(),
        before: view.after.into_iter().collect(),
        after: view.after,
        pinned,
        trim: view.trim,
        adjacent: None,
    });
    Some(needs.len() - 1)
}

fn order(needs: &mut [Need], item: usize, boundaries: &[usize]) {
    for &boundary in boundaries {
        if boundary != item && !needs[boundary].before.contains(&item) {
            needs[boundary].before.push(item);
        }
    }
}

fn place(slots: &mut Vec<Option<CodePoint>>, at: usize, pattern: &[CodePoint]) -> Option<()> {
    let end = at.checked_add(pattern.len())?;
    if end > WORD_LENGTH {
        return None;
    }
    slots.resize(slots.len().max(end), None);
    if slots[at..end]
        .iter()
        .zip(pattern)
        .any(|(slot, point)| slot.is_some_and(|other| other != *point))
    {
        return None;
    }
    for (slot, point) in slots[at..end].iter_mut().zip(pattern) {
        *slot = Some(*point);
    }
    Some(())
}

pub(super) fn start(
    form: &Form,
    names: &FxHashMap<&str, usize>,
    control: &CheckControl,
) -> Option<(usize, usize)> {
    let found = view(
        form,
        names,
        &FxHashMap::default(),
        &mut Vec::new(),
        control,
        0,
    )?;
    found
        .after
        .is_none()
        .then_some((found.variable, found.offset))
}

pub(super) fn model(
    demanded: &[(&Form, bool)],
    names: &FxHashMap<&str, usize>,
    free: &[usize],
    base: &[ConstantValue],
    control: &CheckControl,
) -> Option<Vec<ConstantValue>> {
    model_with_views(
        demanded,
        names,
        free,
        base,
        control,
        &FxHashMap::default(),
        Vec::new(),
    )
}

fn model_with_views(
    demanded: &[(&Form, bool)],
    names: &FxHashMap<&str, usize>,
    free: &[usize],
    base: &[ConstantValue],
    control: &CheckControl,
    aliases: &FxHashMap<&str, View>,
    mut needs: Vec<Need>,
) -> Option<Vec<ConstantValue>> {
    let mut slots = vec![Vec::new(); base.len()];
    let mut forbidden = Vec::new();
    let mut end_pins = Vec::new();
    let mut changed = false;
    for &(form, positive) in demanded {
        control.poll().ok()?;
        if let (Some(relation), Some([a, b])) = (form.head(), form.args()) {
            for (length, bound, reversed) in [(a, b, false), (b, a, true)] {
                let (Some("str.len"), Some([Form::Sym(name)])) = (length.head(), length.args())
                else {
                    continue;
                };
                let Some(mut selected) = aliases.get(name.as_str()).cloned() else {
                    continue;
                };
                let Some(bound) = integer(bound, control) else {
                    continue;
                };
                let relation = match (relation, reversed) {
                    ("<", true) => ">",
                    (">", true) => "<",
                    ("<=", true) => ">=",
                    (">=", true) => "<=",
                    (relation, _) => relation,
                };
                let minimum = match (relation, positive) {
                    (">", true) | ("<=", false) => bound.checked_add(1)?,
                    (">=", true) | ("<", false) | ("=", true) => bound,
                    ("=", false) if bound == 0 => 1,
                    _ => continue,
                };
                selected.offset = selected.offset.checked_add(minimum)?;
                if selected.offset > WORD_LENGTH {
                    return None;
                }
                let marker = need(&mut needs, &selected, &[], true)?;
                order(&mut needs, marker, &selected.boundaries);
                changed = true;
            }
        }
        if !positive {
            if let (Some("str.contains"), Some([subject, Form::Str(pattern)])) =
                (form.head(), form.args())
            {
                let mut trial = trial_needs(&needs, control)?;
                if let (Some(view), Some([_, _, count])) = (
                    view(subject, names, aliases, &mut trial, control, 0),
                    subject.args(),
                ) {
                    if let Some(count) = integer(count, control).filter(|_| view.after.is_none()) {
                        needs = trial;
                        if forbidden.len() >= NEEDS {
                            return None;
                        }
                        forbidden.push(Forbidden {
                            variable: view.variable,
                            from: view.offset,
                            to: view.offset.checked_add(count)?,
                            pattern: pattern.clone(),
                        });
                    }
                }
            }
            if let (Some("="), Some([a, b])) = (form.head(), form.args()) {
                for (length, zero) in [(a, b), (b, a)] {
                    if integer(zero, control) != Some(0) || length.head() != Some("str.len") {
                        continue;
                    }
                    let [subject] = length.args()? else {
                        continue;
                    };
                    if tail(subject, control).is_none() {
                        continue;
                    }
                    let Some(view) = view(subject, names, aliases, &mut needs, control, 0) else {
                        continue;
                    };
                    if !free.contains(&view.variable) {
                        continue;
                    }
                    changed = true;
                    let item = need(&mut needs, &view, &[CodePoint::new(0)?], false)?;
                    order(&mut needs, item, &view.boundaries);
                }
            }
            continue;
        }
        let (subject, pattern, pinned) = match (form.head(), form.args()) {
            (Some("str.prefixof"), Some([Form::Str(pattern), subject])) => (subject, pattern, true),
            (Some("str.contains"), Some([subject, Form::Str(pattern)])) => {
                (subject, pattern, false)
            }
            (Some("="), Some([subject, Form::Str(pattern)]))
            | (Some("="), Some([Form::Str(pattern), subject])) => (subject, pattern, true),
            _ => continue,
        };
        let (subject, endpoint) = match (subject.head(), subject.args()) {
            (Some("str.at"), Some([base, index])) if pinned && pattern.len() == 1 => {
                (base, Some(index))
            }
            _ => (subject, None),
        };
        let Some(mut view) = view(subject, names, aliases, &mut needs, control, 0) else {
            continue;
        };
        if !free.contains(&view.variable) {
            continue;
        }
        changed = true;
        if let Some(index) = endpoint {
            if length_delta(index, subject, control, 0) == Some(-1) {
                if end_pins.len() >= NEEDS {
                    return None;
                }
                end_pins.push((view, pattern[0]));
                continue;
            }
            let Some(index) = integer(index, control) else {
                continue;
            };
            view.offset = view.offset.checked_add(index)?;
        }
        if pinned {
            if view.after.is_none() {
                place(&mut slots[view.variable], view.offset, pattern)?;
            }
        }
        let item = need(&mut needs, &view, pattern, pinned)?;
        order(&mut needs, item, &view.boundaries);
    }
    if !changed {
        return None;
    }
    let mut root_pins = Vec::new();
    for (mut view, point) in end_pins {
        let Some(&boundary) = view.boundaries.last() else {
            root_pins.push((view, point));
            continue;
        };
        let margin = view.trim;
        view.offset = view.offset.checked_add(1)?;
        view.trim = 0;
        let pin = need(&mut needs, &view, &[point], false)?;
        for predecessor in needs[boundary].before.clone() {
            if predecessor != pin && !needs[pin].before.contains(&predecessor) {
                needs[pin].before.push(predecessor);
            }
        }
        order(&mut needs, pin, &view.boundaries);
        if needs[boundary]
            .adjacent
            .is_some_and(|old| old != (pin, margin))
        {
            return None;
        }
        needs[boundary].adjacent = Some((pin, margin));
    }
    let mut ends: Vec<Option<usize>> = vec![None; needs.len()];
    for _ in 0..needs.len() {
        control.poll().ok()?;
        let item = (0..needs.len())
            .filter(|&i| ends[i].is_none())
            .filter(|&i| needs[i].before.iter().all(|&p| ends[p].is_some()))
            .min_by_key(|&i| (needs[i].offset, i))?;
        let required = &needs[item];
        let anchored = required
            .after
            .map(|after| ends[after])
            .unwrap_or(Some(0))?
            .checked_add(required.offset)?;
        let from = required
            .before
            .iter()
            .filter_map(|&p| ends[p])
            .max()
            .unwrap_or(0)
            .max(anchored);
        let exact = if let Some((prior, gap)) = required.adjacent {
            let at = ends[prior]?.checked_add(gap)?;
            if at < from {
                return None;
            }
            Some(at)
        } else {
            required.pinned.then_some(anchored)
        };
        let buffer = &mut slots[required.variable];
        let last = WORD_LENGTH.checked_sub(required.pattern.len())?;
        let mut placed = None;
        for at in exact.unwrap_or(from)..=exact.unwrap_or(last) {
            control.poll().ok()?;
            if at < from || at > last {
                return None;
            }
            if forbidden
                .iter()
                .filter(|ban| ban.variable == required.variable && !ban.pattern.is_empty())
                .any(|ban| {
                    required
                        .pattern
                        .windows(ban.pattern.len())
                        .enumerate()
                        .any(|(offset, part)| {
                            part == ban.pattern.as_slice()
                                && at + offset >= ban.from
                                && at + offset + part.len() <= ban.to
                        })
                })
            {
                continue;
            }
            if buffer
                .iter()
                .skip(at)
                .take(required.pattern.len())
                .zip(&required.pattern)
                .all(|(slot, point)| slot.is_none_or(|other| other == *point))
            {
                place(buffer, at, &required.pattern)?;
                placed = Some(at + required.pattern.len());
                break;
            }
        }
        ends[item] = Some(placed?);
    }
    for (need, end) in needs.iter().zip(&ends) {
        let length = (*end)?.checked_add(need.trim)?;
        if length > WORD_LENGTH {
            return None;
        }
        let extended = slots[need.variable].len().max(length);
        slots[need.variable].resize(extended, None);
    }
    let mut root_lengths = vec![0usize; base.len()];
    for (view, _) in &root_pins {
        let start = view
            .after
            .map(|after| ends[after])
            .unwrap_or(Some(0))?
            .checked_add(view.offset)?;
        root_lengths[view.variable] = root_lengths[view.variable]
            .max(
                slots[view.variable]
                    .len()
                    .checked_add(view.trim)?
                    .checked_add(1)?,
            )
            .max(
                start
                    .checked_add(view.trim)?
                    .checked_add(if view.after.is_some() { 2 } else { 1 })?,
            );
    }
    for (view, point) in root_pins {
        let length = root_lengths[view.variable];
        if length > WORD_LENGTH {
            return None;
        }
        let at = length.checked_sub(view.trim)?.checked_sub(1)?;
        place(&mut slots[view.variable], at, &[point])?;
    }
    let mut result = base.to_vec();
    for &variable in free {
        if slots[variable].is_empty() {
            continue;
        }
        let word = slots[variable]
            .iter()
            .map(|slot| slot.unwrap_or(CodePoint::new(0).unwrap()))
            .collect();
        result[variable] = ConstantValue::Word(word);
    }
    Some(result)
}

pub(super) fn aliased_model(
    demanded: &[(&Form, bool)],
    names: &FxHashMap<&str, usize>,
    free: &[usize],
    base: &[ConstantValue],
    control: &CheckControl,
) -> Option<Vec<ConstantValue>> {
    let mut aliases = FxHashMap::default();
    for &(form, positive) in demanded {
        if !positive {
            continue;
        }
        if let (Some("="), Some([a, b])) = (form.head(), form.args()) {
            for (name, term) in [(a, b), (b, a)] {
                if let Form::Sym(name) = name {
                    if names.contains_key(name.as_str())
                        && matches!(term.head(), Some("str.substr" | "str.at"))
                    {
                        aliases.entry(name.as_str()).or_insert(term);
                    }
                }
            }
        }
    }
    if aliases.is_empty() {
        return None;
    }
    let mut views = FxHashMap::default();
    let mut needs = Vec::new();
    for _ in 0..aliases.len() {
        let mut changed = false;
        for (&name, &term) in &aliases {
            if views.contains_key(name) {
                continue;
            }
            let mut trial = trial_needs(&needs, control)?;
            let found = view(term, names, &views, &mut trial, control, 0)?;
            if aliases
                .keys()
                .any(|root| names.get(root).copied() == Some(found.variable))
            {
                continue;
            }
            views.insert(name, found);
            needs = trial;
            changed = true;
        }
        if views.len() == aliases.len() {
            break;
        }
        if !changed {
            return None;
        }
    }
    let mut result = model_with_views(demanded, names, free, base, control, &views, needs)?;
    for &index in free {
        if let ConstantValue::Word(word) = &mut result[index] {
            for point in word {
                if point.as_u32() == 0 {
                    *point = CodePoint::new(u32::from(b'0'))?;
                }
            }
        }
    }
    let mut known: Vec<_> = result.iter().cloned().map(Some).collect();
    for name in aliases.keys() {
        known[*names.get(name)?] = None;
    }
    for _ in 0..aliases.len() {
        let mut changed = false;
        for (&name, &term) in &aliases {
            let index = *names.get(name)?;
            if known[index].is_none() {
                if let Some(value) = value(term, names, &known, control, 0) {
                    known[index] = Some(value);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    for (index, value) in known.into_iter().enumerate() {
        if let Some(value) = value {
            result[index] = value;
        }
    }
    Some(result)
}

#[cfg(test)]
#[path = "driver_proposal_views_tests.rs"]
mod tests;
