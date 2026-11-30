use super::*;

const WORK: usize = 1_048_576;
const NODES: usize = 16_384;

fn length_only(form: &Form, strings: &FxHashMap<&str, ()>, control: &CheckControl) -> Option<bool> {
    let mut pending = vec![(form, false)];
    let mut nodes = 0usize;
    while let Some((form, beneath_length)) = pending.pop() {
        control.poll().ok()?;
        nodes = nodes.checked_add(1)?;
        if nodes > NODES {
            return None;
        }
        if !beneath_length {
            match form {
                Form::Str(_) => return Some(false),
                Form::Sym(name) if strings.contains_key(name.as_str()) => return Some(false),
                _ if matches!(form.head(), Some("str.at" | "str.substr" | "str.++")) => {
                    return Some(false);
                }
                _ => {}
            }
        }
        if let Form::List(_) = form {
            if !matches!(
                form.head(),
                Some(
                    "and"
                        | "or"
                        | "not"
                        | "ite"
                        | "="
                        | "distinct"
                        | "<"
                        | "<="
                        | ">"
                        | ">="
                        | "+"
                        | "-"
                        | "*"
                        | "str.len"
                        | "str.substr"
                        | "str.at"
                        | "str.++"
                )
            ) {
                return Some(false);
            }
            let beneath_length = beneath_length || form.head() == Some("str.len");
            pending.extend(form.args()?.iter().map(|arg| (arg, beneath_length)));
        }
    }
    Some(true)
}

fn select(lowered: &Lowered, control: &CheckControl) -> Option<Lowered> {
    let mut pending: Vec<_> = lowered.assertions.iter().collect();
    let mut visited = 0usize;
    let mut conversion = false;
    while let Some(form) = pending.pop() {
        control.poll().ok()?;
        visited = visited.checked_add(1)?;
        if visited > NODES {
            return None;
        }
        if form.head() == Some("str.to_int") {
            conversion = true;
            break;
        }
        if let Form::List(_) = form {
            pending.extend(form.args()?);
        }
    }
    if !conversion {
        return None;
    }
    let mut atoms = Vec::new();
    for assertion in &lowered.assertions {
        super::super::binding::conjuncts(assertion, &mut atoms, control).ok()?;
    }
    let mut commands: Vec<_> = lowered
        .declarations
        .iter()
        .map(|declaration| {
            Form::List(vec![
                Form::Reserved("declare-const".into()),
                Form::Sym(declaration.name.clone()),
                declaration.sort.clone(),
            ])
        })
        .collect();
    let mut selected = 0usize;
    let strings = lowered
        .declarations
        .iter()
        .filter(|declaration| declaration.sort.sym_text() == Some("String"))
        .map(|declaration| (declaration.name.as_str(), ()))
        .collect();
    for atom in &atoms {
        if length_only(atom, &strings, control)? {
            selected += 1;
            commands.push(Form::List(vec![
                Form::Reserved("assert".into()),
                (*atom).clone(),
            ]));
        }
    }
    if selected == 0 || selected == atoms.len() {
        return None;
    }
    lower_commands(&commands, control).ok()
}

fn bound(original: &Lowered, projected: &Lowered, control: &CheckControl) -> Option<()> {
    super::super::reglan::verify(original, control).ok()?;
    original
        .originals
        .as_ref()?
        .matches(original, control)
        .ok()?;
    if original.declarations != projected.declarations || projected.reglan.is_some() {
        return None;
    }
    let mut conjuncts = Vec::new();
    for assertion in &original.assertions {
        super::super::binding::conjuncts(assertion, &mut conjuncts, control).ok()?;
    }
    for assertion in &projected.assertions {
        control.poll().ok()?;
        if !conjuncts.contains(&assertion) {
            return None;
        }
    }
    projected
        .originals
        .as_ref()?
        .matches(projected, control)
        .ok()
}

fn attempt(lowered: &Lowered, control: &Rc<CheckControl>) -> Option<()> {
    let projected = select(lowered, control)?;
    bound(lowered, &projected, control)?;
    let search = LengthSearch::new(&projected, control);
    let answer = super::super::boolean::decide(
        &projected,
        "a projected length conjunction".into(),
        control,
        &search,
    )
    .ok()?;
    (answer == ScriptAnswer::Unsat).then_some(())
}

pub(super) fn refute(lowered: &Lowered, control: &Rc<CheckControl>) -> bool {
    let local = Rc::new(control.within_work(WORK));
    let result = attempt(lowered, &local);
    control.propagate_stop(&local).is_ok() && !local.work_exhausted() && result.is_some()
}

#[cfg(test)]
#[path = "driver_subset_tests.rs"]
mod tests;
