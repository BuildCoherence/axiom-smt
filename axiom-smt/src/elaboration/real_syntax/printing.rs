use super::model::*;
use std::collections::HashSet;

pub(super) fn operator(
    op: RealSyntaxOperator,
    env: &RealSyntaxEnvironment,
    definition_names: &[String],
) -> String {
    use RealSyntaxOperator::*;
    match op {
        True => "true",
        False => "false",
        Not => "not",
        And => "and",
        Or => "or",
        Xor => "xor",
        Implies => "=>",
        Equal => "=",
        Distinct => "distinct",
        Ite => "ite",
        Add => "+",
        Sub => "-",
        Mul => "*",
        Div => "/",
        IntegerDiv => "div",
        Mod => "mod",
        Abs => "abs",
        Divisible => "divisible",
        Lt => "<",
        Leq => "<=",
        Gt => ">",
        Geq => ">=",
        Symbol(id) => return quote(&env.symbols[id].name),
        DefinedFunction(id) => return definition_names[id].clone(),
    }
    .into()
}
pub(super) fn quote(name: &str) -> String {
    format!("|{name}|")
}
pub(super) fn fresh_prefix(env: &RealSyntaxEnvironment) -> String {
    let mut prefix = "prepared_value_".to_string();
    while env.symbols.iter().any(|s| s.name.starts_with(&prefix))
        || env.definitions.iter().any(|d| {
            d.name.starts_with(&prefix) || d.params.iter().any(|(p, _)| p.starts_with(&prefix))
        })
    {
        prefix.push('_');
    }
    prefix
}
/// Print the actual prepared DAG with let sharing; never traverse term depth recursively.
pub(super) fn term(
    graph: &PreparedRealSyntaxGraph,
    root: usize,
    env: &RealSyntaxEnvironment,
    definitions: &[String],
    arguments: &[String],
    translated_divisibility: bool,
) -> String {
    let mut used = HashSet::new();
    let mut pending = vec![root];
    while let Some(id) = pending.pop() {
        if used.insert(id) {
            pending.extend_from_slice(graph.nodes[id].children());
        }
    }
    let mut ids: Vec<_> = used.into_iter().collect();
    ids.sort_unstable();
    let prefix = fresh_prefix(env);
    let name = |id: usize| match &graph.nodes[id] {
        PreparedRealSyntaxNode::Argument { index, .. } => arguments[*index].clone(),
        _ => quote(&format!("{prefix}{id}")),
    };
    let mut result = String::new();
    let mut bindings = 0;
    for id in ids {
        let node = &graph.nodes[id];
        if matches!(node, PreparedRealSyntaxNode::Argument { .. }) {
            continue;
        }
        let value = match node {
            PreparedRealSyntaxNode::IntegerLiteral { value, .. } => {
                if value.sign() < 0 {
                    format!("(- {})", value.abs())
                } else {
                    value.to_string()
                }
            }
            PreparedRealSyntaxNode::Literal { value, .. } => value.to_string(),
            PreparedRealSyntaxNode::Application {
                operator: op,
                children,
                ..
            } => {
                let op = operator(*op, env, definitions);
                if children.is_empty() {
                    op
                } else {
                    format!(
                        "({op} {})",
                        children
                            .iter()
                            .map(|&c| name(c))
                            .collect::<Vec<_>>()
                            .join(" ")
                    )
                }
            }
            PreparedRealSyntaxNode::IndexedApplication {
                index, children, ..
            } => {
                if translated_divisibility {
                    format!("(= (mod {} {index}) 0)", name(children[0]))
                } else {
                    format!("((_ divisible {index}) {})", name(children[0]))
                }
            }
            PreparedRealSyntaxNode::Annotated { children, .. } => name(children[0]),
            PreparedRealSyntaxNode::Bound { .. } | PreparedRealSyntaxNode::Quantifier { .. } => {
                panic!("quantified graph in quantifier-free printer")
            }
            PreparedRealSyntaxNode::Argument { .. } => unreachable!(),
        };
        result.push_str(&format!("(let (({} {value})) ", name(id)));
        bindings += 1;
    }
    result.push_str(&name(root));
    result.extend(std::iter::repeat_n(')', bindings));
    result
}
pub(super) fn sort(sort: RealSyntaxSort, env: &RealSyntaxEnvironment) -> String {
    match sort {
        RealSyntaxSort::Boolean => "Bool".into(),
        RealSyntaxSort::Real => "Real".into(),
        RealSyntaxSort::Integer => "Int".into(),
        RealSyntaxSort::Uninterpreted(id) => quote(&env.sorts[id]),
    }
}
pub(super) fn definitions(
    graph: &PreparedRealSyntaxGraph,
    env: &RealSyntaxEnvironment,
    translated: bool,
) -> (String, Vec<String>) {
    let prefix = fresh_prefix(env);
    let names: Vec<_> = (0..graph.definitions.len())
        .map(|id| quote(&format!("{prefix}definition_{id}")))
        .collect();
    let mut out = String::new();
    for (id, definition) in graph.definitions.iter().enumerate() {
        let arguments: Vec<_> = (0..definition.params.len())
            .map(|i| quote(&format!("{prefix}argument_{i}")))
            .collect();
        let parameters = definition
            .params
            .iter()
            .zip(&arguments)
            .map(|((_, s), n)| format!("({n} {})", sort(*s, env)))
            .collect::<Vec<_>>()
            .join(" ");
        let body = term(graph, definition.body, env, &names, &arguments, translated);
        out.push_str(&format!(
            "(define-fun {} ({parameters}) {} {body})\n",
            names[id],
            sort(definition.result_sort, env)
        ));
    }
    (out, names)
}
