use std::rc::Rc;

use super::{existential, source, spelling, tick, Expression, ScriptModel, Ty, NODE_BUDGET};
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::lowering::pipe;
use crate::elaboration::real_syntax::quantified::{search, sort_name};
use crate::elaboration::real_syntax::RealSyntaxLogic;

#[cfg(test)]
#[path = "sat_tests.rs"]
mod tests;

pub(crate) struct Accepted {
    source: String,
    model: ScriptModel,
    published: ScriptModel,
    integer: bool,
    refutation: search::Accepted,
    control: Rc<CheckControl>,
}

struct Counterquery {
    source: String,
    model: ScriptModel,
    published: ScriptModel,
}

impl Accepted {
    pub(crate) fn matches(&self, source: &str) -> bool {
        self.source == source
            && counterquery(source, self.integer, &self.model, &self.control)
                .is_some_and(|query| self.refutation.matches(&query.source))
    }

    pub(crate) fn into_model(self) -> ScriptModel {
        self.published
    }
}

pub(crate) fn check(
    source: &str,
    integer: bool,
    model: ScriptModel,
    control: Rc<CheckControl>,
) -> Option<Accepted> {
    let query = counterquery(source, integer, &model, &control)?;
    let refutation = search::check(&query.source, integer, Rc::clone(&control)).ok()??;
    if !refutation.matches(&query.source) {
        return None;
    }
    Some(Accepted {
        source: source.to_owned(),
        model: query.model,
        published: query.published,
        integer,
        refutation,
        control,
    })
}

fn counterquery(
    original: &str,
    integer: bool,
    model: &ScriptModel,
    control: &CheckControl,
) -> Option<Counterquery> {
    let logic = if integer {
        RealSyntaxLogic::QfNia
    } else {
        RealSyntaxLogic::QfLra
    };
    let parsed = pipe::read_integer(&mut original.as_bytes(), control, logic).ok()?;
    let env = parsed.environment();
    let supported = if integer {
        matches!(env.logic, RealSyntaxLogic::QfLia | RealSyntaxLogic::QfNia)
    } else {
        env.logic == RealSyntaxLogic::QfLra
    };
    if !supported || !model.exceptional().is_empty() {
        return None;
    }
    let constants = model.constants().collect::<Vec<_>>();
    if constants.len() != env.symbols.len() {
        return None;
    }
    let mut names = Vec::new();
    let mut values = Vec::new();
    let mut query = format!(
        "(set-logic {})\n",
        if env.logic == RealSyntaxLogic::QfNia {
            "QF_NIA"
        } else if integer {
            "QF_LIA"
        } else {
            "QF_LRA"
        }
    );
    for (id, symbol) in env.symbols.iter().enumerate() {
        tick(control, 0).ok()?;
        if !symbol.arg_sorts.is_empty() {
            return None;
        }
        let name = format!("v{id}");
        let mut entries = constants.iter().filter(|(key, _, _)| *key == name);
        let (_, sort, _) = entries.next()?;
        if entries.next().is_some() || *sort != sort_name(symbol.result_sort).ok()? {
            return None;
        }
        let value = existential::literal_value(model, &name, symbol.result_sort, control)?;
        let value = value.print().ok()?;
        query.push_str(&format!(
            "(declare-const s{id} {sort})\n(assert (= s{id} {}))\n",
            value
        ));
        values.push((name, *sort, value));
        names.push(symbol.name.to_string());
    }
    let assertions = parsed
        .forms()
        .iter()
        .map(|form| {
            let expression = source::read(form, env, &|id| Ok(format!("s{id}")), control).ok()?;
            if expression.sort() != Ty::Boolean {
                return None;
            }
            render(
                &expression,
                &mut Vec::new(),
                &mut NODE_BUDGET.clone(),
                control,
                0,
            )
        })
        .collect::<Option<Vec<_>>>()?;
    let body = match assertions.as_slice() {
        [] => "true".to_owned(),
        [assertion] => assertion.clone(),
        _ => format!("(and {})", assertions.join(" ")),
    };
    query.push_str(&format!("(assert (not {body}))\n(check-sat)\n"));
    let model = ScriptModel::from_constants(values);
    let published = model.renamed_constants(&names)?;
    Some(Counterquery {
        source: query,
        model,
        published,
    })
}

fn render(
    expression: &Expression,
    bound: &mut Vec<String>,
    remaining: &mut usize,
    control: &CheckControl,
    depth: usize,
) -> Option<String> {
    tick(control, depth).ok()?;
    *remaining = remaining.checked_sub(1)?;
    Some(match expression {
        Expression::Number(..) | Expression::Variable(..) => expression.print().ok()?,
        Expression::Bound(index, _) => bound.get(bound.len().checked_sub(*index + 1)?)?.clone(),
        Expression::Function(..) => return None,
        Expression::Quantifier(universal, sort, body) => {
            let name = format!("b{}", bound.len());
            bound.push(name.clone());
            let body = render(body, bound, remaining, control, depth + 1)?;
            bound.pop();
            format!(
                "({} (({name} {})) {body})",
                if *universal { "forall" } else { "exists" },
                sort_name(*sort).ok()?
            )
        }
        Expression::Application(operator, _, arguments) => {
            let head = spelling(*operator).ok()?;
            if arguments.is_empty() {
                head.into()
            } else {
                let arguments = arguments
                    .iter()
                    .map(|argument| render(argument, bound, remaining, control, depth + 1))
                    .collect::<Option<Vec<_>>>()?;
                format!("({head} {})", arguments.join(" "))
            }
        }
    })
}
