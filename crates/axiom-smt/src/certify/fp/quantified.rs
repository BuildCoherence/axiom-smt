use super::{atom, items, reserved, symbol, Environment, Value};
use crate::check_control::CheckControl;
use crate::reader::SExpr;

pub(crate) fn ground_body(
    env: &Environment,
    expr: &SExpr,
    control: &CheckControl,
) -> Result<SExpr, String> {
    if refutation::has_quantifier(expr, control)? {
        return Err("finite FP proposals require a ground body".into());
    }
    let (declarations, body) =
        refutation::substitute(env, expr, &std::collections::HashMap::new(), &[], control)?;
    if !declarations.is_empty() {
        return Err("finite FP proposal introduced declarations".into());
    }
    Ok(body)
}

mod refutation;
pub(crate) use refutation::refute;
pub(crate) use refutation::refute_reflected;
#[cfg(feature = "certify")]
pub(crate) use refutation::{refute_applications, refute_witnesses};
mod model;
pub(crate) use model::{check_model, evaluate, repair_candidate};

pub(super) fn assign<'a>(
    env: &mut Environment,
    expr: &SExpr,
    polarity: Option<bool>,
    witnesses: &mut impl Iterator<Item = &'a Value>,
    control: &CheckControl,
) -> Result<(), String> {
    let mut pending = vec![(expr, polarity)];
    while let Some((expr, polarity)) = pending.pop() {
        control.poll().map_err(|e| format!("stopped: {e:?}"))?;
        let Ok(xs) = items(expr) else { continue };
        let Some(head) = xs.first() else { continue };
        if reserved(head, "exists") || reserved(head, "forall") {
            if xs.len() != 3 || polarity != Some(reserved(head, "exists")) {
                return Err("original quantifier is not a positive existential".into());
            }
            let mut bindings = Vec::new();
            for binder in items(&xs[1])? {
                let pair = items(binder)?;
                if pair.len() != 2 {
                    return Err("invalid original quantified binder".into());
                }
                let name = symbol(&pair[0])?;
                let value = witnesses.next().ok_or("missing original witness")?;
                if value.sort() != env.read_sort(&pair[1])?
                    || bindings.iter().any(|(n, _)| n == name)
                {
                    return Err("original witness sort or binder mismatch".into());
                }
                bindings.push((name.to_owned(), value.clone()));
            }
            if bindings.is_empty() || env.quantifiers.iter().any(|(span, _)| span == &expr.span) {
                return Err("empty or repeated original quantified block".into());
            }
            env.quantifiers.push((expr.span.clone(), bindings));
            pending.push((&xs[2], polarity));
            continue;
        }
        if reserved(head, "!") && xs.len() >= 2 {
            pending.push((&xs[1], polarity));
            continue;
        }
        if reserved(head, "let") && xs.len() == 3 {
            pending.push((&xs[2], polarity));
            for binding in items(&xs[1])?.iter().rev() {
                let pair = items(binding)?;
                if pair.len() != 2 {
                    return Err("invalid original let binding".into());
                }
                pending.push((&pair[1], None));
            }
            continue;
        }
        let op = atom(head).filter(|name| !env.functions.contains_key(*name));
        for (index, child) in xs.iter().enumerate().skip(1).rev() {
            let child_polarity = match op {
                Some("and" | "or") => polarity,
                Some("not") if xs.len() == 2 => polarity.map(|p| !p),
                Some("=>") if xs.len() >= 3 => {
                    if index == xs.len() - 1 {
                        polarity
                    } else {
                        polarity.map(|p| !p)
                    }
                }
                Some("ite") if xs.len() == 4 && index > 1 => polarity,
                _ => None,
            };
            pending.push((child, child_polarity));
        }
    }
    Ok(())
}
