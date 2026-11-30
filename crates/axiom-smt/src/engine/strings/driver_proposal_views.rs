use super::*;

const NEEDS: usize = 256;

type Boundary = (usize, Vec<CodePoint>);

struct View {
    variable: usize,
    offset: usize,
    boundaries: Vec<Boundary>,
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
            if base == subject && integer(start, control) == Some(0) && !pattern.is_empty() =>
        {
            Some(pattern)
        }
        _ => None,
    }
}

fn view(
    form: &Form,
    names: &FxHashMap<&str, usize>,
    control: &CheckControl,
    depth: usize,
) -> Option<View> {
    control.poll().ok()?;
    if depth > DEPTH {
        return None;
    }
    if let Form::Sym(name) = form {
        return Some(View {
            variable: *names.get(name.as_str())?,
            offset: 0,
            boundaries: Vec::new(),
        });
    }
    match (form.head(), form.args()) {
        (Some("str.replace"), Some([subject, _, _])) => {
            return view(subject, names, control, depth + 1)
        }
        (Some("str.++"), Some(parts)) => {
            return parts
                .iter()
                .filter_map(|part| view(part, names, control, depth + 1))
                .min_by_key(|view| view.offset);
        }
        _ => {}
    }
    let (Some("str.substr"), Some([subject, from, count])) = (form.head(), form.args()) else {
        return None;
    };
    let mut found = view(subject, names, control, depth + 1)?;
    if let Some(pattern) = boundary(count, subject, control) {
        found.boundaries.push((found.offset, pattern.to_vec()));
    }
    found.offset = found.offset.checked_add(integer(from, control)?)?;
    (found.offset < WORD_LENGTH).then_some(found)
}

struct Need {
    variable: usize,
    offset: usize,
    pattern: Vec<CodePoint>,
    before: Vec<usize>,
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
            if base == subject
                && integer(start, control) == Some(0)
                && integer(step, control) == Some(pattern.len())
            {
                return Some((subject, pattern));
            }
        }
    }
    None
}

fn need(
    needs: &mut Vec<Need>,
    variable: usize,
    offset: usize,
    pattern: &[CodePoint],
) -> Option<usize> {
    if pattern.len() > SEED_LENGTH || needs.len() >= NEEDS {
        return None;
    }
    if let Some(index) = needs.iter().position(|need| {
        need.variable == variable && need.offset == offset && need.pattern == pattern
    }) {
        return Some(index);
    }
    needs.push(Need {
        variable,
        offset,
        pattern: pattern.to_vec(),
        before: Vec::new(),
    });
    Some(needs.len() - 1)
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

pub(super) fn model(
    demanded: &[(&Form, bool)],
    names: &FxHashMap<&str, usize>,
    free: &[usize],
    base: &[ConstantValue],
    control: &CheckControl,
) -> Option<Vec<ConstantValue>> {
    let mut slots = vec![Vec::new(); base.len()];
    let mut needs = Vec::new();
    let mut forbidden = Vec::new();
    let mut changed = false;
    for &(form, positive) in demanded {
        control.poll().ok()?;
        if !positive {
            if let (Some("str.contains"), Some([subject, Form::Str(pattern)])) =
                (form.head(), form.args())
            {
                if let (Some(view), Some([_, _, count])) =
                    (view(subject, names, control, 0), subject.args())
                {
                    if let Some(count) = integer(count, control) {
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
                    let Some((base, pattern)) = tail(subject, control) else {
                        continue;
                    };
                    let Some(view) = view(base, names, control, 0) else {
                        continue;
                    };
                    if !free.contains(&view.variable) {
                        continue;
                    }
                    changed = true;
                    let delimiter = need(&mut needs, view.variable, view.offset, pattern)?;
                    let item = need(
                        &mut needs,
                        view.variable,
                        view.offset,
                        &[CodePoint::new(0)?],
                    )?;
                    if item != delimiter && !needs[item].before.contains(&delimiter) {
                        needs[item].before.push(delimiter);
                    }
                    for (offset, pattern) in view.boundaries {
                        let boundary = need(&mut needs, view.variable, offset, &pattern)?;
                        if boundary != item && !needs[boundary].before.contains(&item) {
                            needs[boundary].before.push(item);
                        }
                    }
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
        let Some(view) = view(subject, names, control, 0) else {
            continue;
        };
        if !free.contains(&view.variable) {
            continue;
        }
        changed = true;
        if pinned {
            place(&mut slots[view.variable], view.offset, pattern)?;
        }
        let item = need(&mut needs, view.variable, view.offset, pattern)?;
        for (offset, pattern) in view.boundaries {
            let delimiter = need(&mut needs, view.variable, offset, &pattern)?;
            if delimiter != item && !needs[delimiter].before.contains(&item) {
                needs[delimiter].before.push(item);
            }
        }
    }
    if !changed {
        return None;
    }
    let mut ends = vec![None; needs.len()];
    for _ in 0..needs.len() {
        control.poll().ok()?;
        let item = (0..needs.len())
            .filter(|&i| ends[i].is_none())
            .filter(|&i| needs[i].before.iter().all(|&p| ends[p].is_some()))
            .min_by_key(|&i| (needs[i].offset, i))?;
        let required = &needs[item];
        let from = required
            .before
            .iter()
            .filter_map(|&p| ends[p])
            .max()
            .unwrap_or(0)
            .max(required.offset);
        let buffer = &mut slots[required.variable];
        let last = WORD_LENGTH.checked_sub(required.pattern.len())?;
        let mut placed = None;
        for at in from..=last {
            control.poll().ok()?;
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
