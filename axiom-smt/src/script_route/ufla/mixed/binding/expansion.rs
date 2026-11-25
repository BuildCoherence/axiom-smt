use std::collections::HashMap;
use std::rc::Rc;

use super::{CheckControl, SExpr};
use crate::reader::{SExprKind, TokenKind};

enum Expr {
    Atom(TokenKind, String),
    List(Vec<usize>),
}

#[derive(Clone)]
enum Binding {
    Value(Option<bool>),
    Function(Rc<Definition>),
}

type Environment = HashMap<String, Binding>;

struct Definition {
    parameters: Vec<String>,
    body: usize,
    environment: Rc<Environment>,
}

enum Task {
    Visit(usize, Rc<Environment>),
    Bind(Vec<String>, usize, Rc<Environment>),
    Invoke(Rc<Definition>),
    Label(Vec<String>),
    Unknown(usize),
}

struct Expansion<'a> {
    expressions: Vec<Expr>,
    labels: Environment,
    control: &'a CheckControl,
}

impl Expansion<'_> {
    fn atom(&self, id: usize) -> Option<&str> {
        match &self.expressions[id] {
            Expr::Atom(TokenKind::SimpleSymbol | TokenKind::QuotedSymbol, name) => Some(name),
            _ => None,
        }
    }

    fn token(&self, id: usize, kind: TokenKind) -> Option<&str> {
        match &self.expressions[id] {
            Expr::Atom(found, name) if *found == kind => Some(name),
            _ => None,
        }
    }

    fn list(&self, id: usize) -> Option<&[usize]> {
        match &self.expressions[id] {
            Expr::List(items) => Some(items),
            _ => None,
        }
    }

    fn poll(&self) -> Result<(), String> {
        self.control.poll().map_err(|e| format!("{e:?}"))
    }

    fn evaluate(
        &mut self,
        root: usize,
        environment: Rc<Environment>,
    ) -> Result<Option<bool>, String> {
        let mut tasks = vec![Task::Visit(root, environment)];
        let mut values = Vec::new();
        while let Some(task) = tasks.pop() {
            self.poll()?;
            match task {
                Task::Visit(id, environment) => match &self.expressions[id] {
                    Expr::Atom(TokenKind::SimpleSymbol | TokenKind::QuotedSymbol, name) => {
                        let value = match environment.get(name).or_else(|| self.labels.get(name)) {
                            Some(Binding::Value(value)) => *value,
                            Some(Binding::Function(_)) => None,
                            None => match name.as_str() {
                                "true" => Some(true),
                                "false" => Some(false),
                                _ => None,
                            },
                        };
                        values.push(value);
                    }
                    Expr::Atom(..) => values.push(None),
                    Expr::List(items) => {
                        let Some((&head, args)) = items.split_first() else {
                            return Err("empty expansion".into());
                        };
                        match self.token(head, TokenKind::Reserved) {
                            Some("let") => {
                                let [bindings, body] = args else {
                                    return Err("let shape".into());
                                };
                                let bindings = self.list(*bindings).ok_or("let bindings")?;
                                let mut names = Vec::new();
                                let mut roots = Vec::new();
                                for &binding in bindings {
                                    let Some([name, value]) = self.list(binding) else {
                                        return Err("let binding shape".into());
                                    };
                                    names.push(self.atom(*name).ok_or("let name")?.to_owned());
                                    roots.push(*value);
                                }
                                tasks.push(Task::Bind(names, *body, environment.clone()));
                                tasks.extend(
                                    roots
                                        .into_iter()
                                        .rev()
                                        .map(|id| Task::Visit(id, environment.clone())),
                                );
                            }
                            Some("!") => {
                                let Some((&inner, attributes)) = args.split_first() else {
                                    return Err("annotation shape".into());
                                };
                                let mut labels = Vec::new();
                                for pair in attributes.windows(2) {
                                    if self.token(pair[0], TokenKind::Keyword) == Some(":named") {
                                        labels.push(
                                            self.atom(pair[1]).ok_or("label name")?.to_owned(),
                                        );
                                    }
                                }
                                tasks.push(Task::Label(labels));
                                tasks.push(Task::Visit(inner, environment));
                            }
                            _ => {
                                let definition = self.atom(head).and_then(|name| {
                                    environment.get(name).or_else(|| self.labels.get(name))
                                });
                                if let Some(Binding::Function(definition)) = definition {
                                    if definition.parameters.len() != args.len() {
                                        return Err("macro arity".into());
                                    }
                                    tasks.push(Task::Invoke(definition.clone()));
                                } else {
                                    tasks.push(Task::Unknown(args.len()));
                                }
                                tasks.extend(
                                    args.iter()
                                        .rev()
                                        .map(|&id| Task::Visit(id, environment.clone())),
                                );
                            }
                        }
                    }
                },
                Task::Bind(names, body, environment) => {
                    let start = values.len().checked_sub(names.len()).ok_or("let values")?;
                    let mut bound = (*environment).clone();
                    for (name, value) in names.into_iter().zip(values.drain(start..)) {
                        bound.insert(name, Binding::Value(value));
                    }
                    tasks.push(Task::Visit(body, Rc::new(bound)));
                }
                Task::Invoke(definition) => {
                    let start = values
                        .len()
                        .checked_sub(definition.parameters.len())
                        .ok_or("macro values")?;
                    let mut bound = (*definition.environment).clone();
                    for (name, value) in definition
                        .parameters
                        .iter()
                        .cloned()
                        .zip(values.drain(start..))
                    {
                        bound.insert(name, Binding::Value(value));
                    }
                    tasks.push(Task::Visit(definition.body, Rc::new(bound)));
                }
                Task::Label(names) => {
                    let value = *values.last().ok_or("label value")?;
                    for name in names {
                        self.labels.insert(name, Binding::Value(value));
                    }
                }
                Task::Unknown(count) => {
                    values.truncate(
                        values
                            .len()
                            .checked_sub(count)
                            .ok_or("application values")?,
                    );
                    values.push(None);
                }
            }
        }
        if values.len() != 1 {
            return Err("expansion result count".into());
        }
        Ok(values[0])
    }
}

pub(super) fn false_root(
    levels: &[Vec<SExpr>],
    control: &CheckControl,
) -> Result<Option<usize>, String> {
    find_false_root(levels, control, false)
}

pub(in crate::script_route) fn literal_false_root(
    levels: &[Vec<SExpr>],
    control: &CheckControl,
) -> Result<Option<usize>, String> {
    find_false_root(levels, control, true)
}

fn find_false_root(
    levels: &[Vec<SExpr>],
    control: &CheckControl,
    literal_only: bool,
) -> Result<Option<usize>, String> {
    let mut expansion = Expansion {
        expressions: Vec::new(),
        labels: HashMap::new(),
        control,
    };
    let mut commands = Vec::new();
    for command in levels.iter().flatten() {
        let mut tasks = vec![(command, false)];
        let mut completed = Vec::new();
        while let Some((form, ready)) = tasks.pop() {
            expansion.poll()?;
            if !ready {
                tasks.push((form, true));
                if let SExprKind::List(items) = &form.kind {
                    tasks.extend(items.iter().rev().map(|form| (form, false)));
                }
                continue;
            }
            let expression = match &form.kind {
                SExprKind::Atom(token) => Expr::Atom(token.kind, token.text.clone()),
                SExprKind::List(items) => {
                    Expr::List(completed.split_off(completed.len() - items.len()))
                }
            };
            let id = expansion.expressions.len();
            expansion.expressions.push(expression);
            completed.push(id);
        }
        commands.push(completed[0]);
    }
    let mut environment = Environment::new();
    let mut asserted = 0;
    for command in commands {
        expansion.poll()?;
        let items = expansion.list(command).ok_or("command shape")?.to_vec();
        let head = expansion
            .token(*items.first().ok_or("empty command")?, TokenKind::Reserved)
            .ok_or("command head")?;
        match head {
            "declare-const" | "declare-fun" => {
                let name = match (head, items.as_slice()) {
                    ("declare-const", [_, name, _]) => *name,
                    ("declare-fun", [_, name, parameters, _])
                        if expansion.list(*parameters).is_some() =>
                    {
                        *name
                    }
                    _ => return Err("declaration shape".into()),
                };
                environment.insert(
                    expansion.atom(name).ok_or("declaration name")?.into(),
                    Binding::Value(None),
                );
            }
            "define-fun" => {
                let [_, name, parameters, _, body] = items.as_slice() else {
                    return Err("definition shape".into());
                };
                let name = expansion.atom(*name).ok_or("definition name")?.to_owned();
                let parameters = expansion
                    .list(*parameters)
                    .ok_or("parameters")?
                    .iter()
                    .map(|&parameter| {
                        let Some([name, _]) = expansion.list(parameter) else {
                            return Err("parameter shape");
                        };
                        Ok(expansion.atom(*name).ok_or("parameter name")?.to_owned())
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let captured = Rc::new(environment.clone());
                let mut formal = environment.clone();
                for name in &parameters {
                    formal.insert(name.clone(), Binding::Value(None));
                }
                let value = expansion.evaluate(*body, Rc::new(formal))?;
                let binding = if parameters.is_empty() {
                    Binding::Value(value)
                } else {
                    Binding::Function(Rc::new(Definition {
                        parameters,
                        body: *body,
                        environment: captured,
                    }))
                };
                environment.insert(name, binding);
            }
            "assert" => {
                let [_, root] = items.as_slice() else {
                    return Err("assertion shape".into());
                };
                let value = expansion.evaluate(*root, Rc::new(environment.clone()))?;
                let literal = matches!(
                    &expansion.expressions[*root],
                    Expr::Atom(TokenKind::SimpleSymbol, name)
                        if name == "false"
                            && !environment.contains_key(name)
                            && !expansion.labels.contains_key(name)
                );
                if value == Some(false) && (!literal_only || literal) {
                    return Ok(Some(asserted));
                }
                asserted += 1;
            }
            "declare-sort" if items.len() == 3 => {}
            "define-sort" if items.len() == 4 && expansion.list(items[2]).is_some() => {}
            "define-sort" | "declare-sort" => return Err("sort declaration shape".into()),
            _ => return Err("unread live command".into()),
        }
        environment.extend(
            expansion
                .labels
                .iter()
                .map(|(name, binding)| (name.clone(), binding.clone())),
        );
    }
    Ok(None)
}
