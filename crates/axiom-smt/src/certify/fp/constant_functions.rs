//! A total constant function needs no table of observed applications.
//! Re-read the printed parameters and closed literal before the ordinary
//! model judge evaluates every application at its original arguments.

use super::*;

pub(super) fn read(
    params: &[SExpr],
    result: Sort,
    body: &SExpr,
    control: &CheckControl,
) -> Result<Function, String> {
    let empty = Environment::default();
    let [op, value, width] = items(body)? else {
        return Err("expected a constant word function".into());
    };
    if !reserved(op, "_") || atom(value) != Some("bv0") || result != Sort::Bits(numeral(width)?) {
        return Err("invalid FP model function body".into());
    }
    let mut parameters = Vec::new();
    let mut names = std::collections::HashSet::new();
    for arg in params {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let [name, ty] = items(arg)? else {
            return Err("invalid FP function parameter".into());
        };
        let name = symbol(name)?;
        let sort = empty.read_sort(ty)?;
        if !matches!(sort, Sort::Bits(_)) || !names.insert(name) {
            return Err("invalid FP model parameters".into());
        }
        parameters.push((name.to_owned(), sort));
    }
    Ok(Function {
        parameters,
        result,
        body: body.clone(),
    })
}

pub(crate) fn propose(commands: &[&SExpr], parent: &CheckControl) -> Option<(String, Environment)> {
    if !commands.iter().any(|cmd| {
        matches!(items(cmd), Ok([op, _, args, _])
        if atom(op) == Some("declare-fun") && items(args).is_ok_and(|v| !v.is_empty()))
    }) {
        return None;
    }
    let control = parent.within_work(1 << 16);
    let empty = Environment::default();
    let mut printed = String::from("(");
    for cmd in commands {
        control.poll().ok()?;
        let (head, args) = items(cmd).ok()?.split_first()?;
        let (name, params, ty) = match (atom(head)?, args) {
            ("declare-fun", [name, params, ty]) => (name, items(params).ok()?, ty),
            ("declare-const", [name, ty]) => (name, &[][..], ty),
            ("assert", [_]) => continue,
            _ => return None,
        };
        let name = symbol(name).ok()?;
        let sort = empty.read_sort(ty).ok()?;
        if !params.is_empty() && !matches!(sort, Sort::Bits(_)) {
            return None;
        }
        printed.push_str(&format!("\n (define-fun |{name}| ("));
        for (i, ty) in params.iter().enumerate() {
            control.poll().ok()?;
            let Sort::Bits(w) = empty.read_sort(ty).ok()? else {
                return None;
            };
            printed.push_str(&format!("(arg{i} (_ BitVec {w}))"));
        }
        printed.push_str(&format!(
            ") {} {})",
            sort.text(),
            finite::default_value(sort).text()
        ));
    }
    printed.push_str("\n)");
    let env = judge(commands, &printed, &control).ok()?;
    Some((printed, env))
}
