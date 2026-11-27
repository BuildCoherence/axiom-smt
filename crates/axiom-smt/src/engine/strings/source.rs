use super::form::Form;
use super::script::{Declaration, Declined, Lowered, MAX_EXPANDED_NODES, MAX_NESTING};
use crate::check_control::CheckControl;
use crate::engine::hash::{FxHashMap, FxHashSet};
use std::rc::Rc;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Definition {
    pub(super) name: String,
    pub(super) parameters: Vec<Declaration>,
    pub(super) sort: Form,
    pub(super) body: Form,
    pub(super) globals: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct Originals {
    pub(crate) declarations: Vec<Declaration>,
    pub(crate) assertions: Vec<Form>,
    pub(super) definitions: Vec<Definition>,
    pub(super) assertion_definitions: Vec<usize>,
}

impl Originals {
    pub(super) fn capture(commands: &[Form], control: &CheckControl) -> Result<Self, Declined> {
        let mut source = Self {
            declarations: Vec::new(),
            assertions: Vec::new(),
            definitions: Vec::new(),
            assertion_definitions: Vec::new(),
        };
        let mut names = FxHashSet::default();
        for command in commands {
            control.poll().map_err(Declined::Stopped)?;
            let Form::List(items) = command else {
                return Err("a parsed command is not a list".into());
            };
            match items.as_slice() {
                [Form::Reserved(head), ..] if matches!(head.as_str(), "check-sat" | "exit") => {
                    break
                }
                [Form::Reserved(head), Form::Sym(name), sort] if head == "declare-const" => {
                    if !names.insert(name.clone()) {
                        return Err("a repeated parsed declaration".into());
                    }
                    source.declarations.push(Declaration {
                        name: name.clone(),
                        sort: sort.clone(),
                    });
                }
                [Form::Reserved(head), Form::Sym(name), Form::List(domain), sort]
                    if head == "declare-fun" && domain.is_empty() =>
                {
                    if !names.insert(name.clone()) {
                        return Err("a repeated parsed declaration".into());
                    }
                    source.declarations.push(Declaration {
                        name: name.clone(),
                        sort: sort.clone(),
                    });
                }
                [Form::Reserved(head), body] if head == "assert" => {
                    source.assertions.push(body.clone());
                    source.assertion_definitions.push(source.definitions.len());
                }
                [Form::Reserved(head), Form::Sym(name), Form::List(parameters), sort, body]
                    if head == "define-fun" =>
                {
                    if matches!(name.as_str(), "true" | "false") || !names.insert(name.clone()) {
                        return Err("a repeated or reserved parsed definition name".into());
                    }
                    let mut seen = FxHashSet::default();
                    let mut signature = Vec::new();
                    for parameter in parameters {
                        let Form::List(pair) = parameter else {
                            return Err("a parsed parameter is not a pair".into());
                        };
                        let [Form::Sym(name), sort] = pair.as_slice() else {
                            return Err("a parsed parameter has no name and sort".into());
                        };
                        if !seen.insert(name.clone()) {
                            return Err("a repeated parsed parameter".into());
                        }
                        signature.push(Declaration {
                            name: name.clone(),
                            sort: sort.clone(),
                        });
                    }
                    source.definitions.push(Definition {
                        name: name.clone(),
                        parameters: signature,
                        sort: sort.clone(),
                        body: body.clone(),
                        globals: source.declarations.len(),
                    });
                }
                [Form::Reserved(head), ..]
                    if matches!(
                        head.as_str(),
                        "set-logic"
                            | "set-info"
                            | "set-option"
                            | "get-info"
                            | "get-option"
                            | "echo"
                    ) => {}
                _ => return Err("a parsed command outside the strings binding".into()),
            }
        }
        if !source.definitions.is_empty() {
            super::original::check_definitions(&source, control)?;
        }
        Ok(source)
    }

    pub(super) fn expanded(&self, control: &CheckControl) -> Result<Lowered, Declined> {
        if self.assertion_definitions.len() != self.assertions.len() {
            return Err("parsed strings definition scope count mismatch".into());
        }
        if !self.definitions.is_empty() {
            super::original::check_definitions(self, control)?;
        }
        let mut binding = Binding {
            definitions: &self.definitions,
            fuel: MAX_EXPANDED_NODES,
            control,
        };
        let assertions = self
            .assertions
            .iter()
            .enumerate()
            .map(|(position, parsed)| {
                binding.resolve(
                    parsed,
                    &FxHashMap::default(),
                    self.assertion_definitions[position],
                    0,
                )
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Lowered {
            declarations: self.declarations.clone(),
            assertions,
            originals: Some(self.clone()),
            reglan: None,
        })
    }

    pub(super) fn matches(
        &self,
        lowered: &Lowered,
        control: &CheckControl,
    ) -> Result<(), Declined> {
        if self.declarations != lowered.declarations
            || self.assertions.len() != lowered.assertions.len()
            || self.assertion_definitions.len() != self.assertions.len()
        {
            return Err("parsed strings declarations or assertion count mismatch".into());
        }
        if !self.definitions.is_empty() {
            super::original::check_definitions(self, control)?;
        }
        let mut binding = Binding {
            definitions: &self.definitions,
            fuel: MAX_EXPANDED_NODES,
            control,
        };
        for (position, (parsed, expanded)) in
            self.assertions.iter().zip(&lowered.assertions).enumerate()
        {
            if binding.resolve(
                parsed,
                &FxHashMap::default(),
                self.assertion_definitions[position],
                0,
            )? != *expanded
            {
                return Err("parsed strings assertion binding mismatch".into());
            }
        }
        Ok(())
    }
}

struct Binding<'a> {
    definitions: &'a [Definition],
    fuel: usize,
    control: &'a CheckControl,
}

impl<'a> Binding<'a> {
    fn resolve(
        &mut self,
        term: &'a Form,
        scope: &FxHashMap<&'a str, Rc<Form>>,
        available: usize,
        depth: usize,
    ) -> Result<Form, Declined> {
        self.control.poll().map_err(Declined::Stopped)?;
        self.fuel = self
            .fuel
            .checked_sub(1)
            .ok_or("parsed strings binding work bound")?;
        if depth > MAX_NESTING {
            return Err("parsed strings binding depth bound".into());
        }
        match term {
            Form::Sym(name) => match scope.get(name.as_str()) {
                Some(value) => {
                    let mut pending = vec![(value.as_ref(), depth)];
                    while let Some((node, nesting)) = pending.pop() {
                        self.control.poll().map_err(Declined::Stopped)?;
                        self.fuel = self
                            .fuel
                            .checked_sub(1)
                            .ok_or("parsed strings binding work bound")?;
                        if nesting > MAX_NESTING {
                            return Err("parsed strings binding depth bound".into());
                        }
                        if let Form::List(items) = node {
                            pending.extend(items.iter().map(|item| (item, nesting + 1)));
                        }
                    }
                    Ok(value.as_ref().clone())
                }
                None => match self.definition(name, available) {
                    Some(index) => self.apply(index, &[], scope, available, depth),
                    None => Ok(term.clone()),
                },
            },
            Form::Str(_)
            | Form::Num(_)
            | Form::Reserved(_)
            | Form::Keyword(_)
            | Form::OtherLiteral(_) => Ok(term.clone()),
            Form::List(items) => {
                if let Some(Form::Sym(name)) = items.first() {
                    if let Some(index) = self.definition(name, available) {
                        if scope.contains_key(name.as_str()) {
                            return Err("a parsed local value applied as a definition".into());
                        }
                        return self.apply(index, &items[1..], scope, available, depth);
                    }
                }
                if items.first().is_some_and(|head| head.reserved("let")) {
                    let [_, Form::List(bindings), body] = items.as_slice() else {
                        return Err("malformed parsed let".into());
                    };
                    let mut inner = scope.clone();
                    let mut names = FxHashSet::default();
                    for binding in bindings {
                        let Form::List(pair) = binding else {
                            return Err("malformed parsed let binding".into());
                        };
                        let [Form::Sym(name), value] = pair.as_slice() else {
                            return Err("malformed parsed let pair".into());
                        };
                        if !names.insert(name) {
                            return Err("repeated parsed let name".into());
                        }
                        inner.insert(
                            name.as_str(),
                            Rc::new(self.resolve(value, scope, available, depth + 1)?),
                        );
                    }
                    self.resolve(body, &inner, available, depth + 1)
                } else {
                    items
                        .iter()
                        .map(|item| self.resolve(item, scope, available, depth + 1))
                        .collect::<Result<Vec<_>, _>>()
                        .map(Form::List)
                }
            }
        }
    }

    fn definition(&self, name: &str, available: usize) -> Option<usize> {
        self.definitions
            .iter()
            .take(available)
            .position(|definition| definition.name == name)
    }

    fn apply(
        &mut self,
        index: usize,
        arguments: &'a [Form],
        scope: &FxHashMap<&'a str, Rc<Form>>,
        available: usize,
        depth: usize,
    ) -> Result<Form, Declined> {
        let definitions = self.definitions;
        let definition = &definitions[index];
        if arguments.len() != definition.parameters.len() {
            return Err("a parsed definition application has the wrong arity".into());
        }
        let mut local = FxHashMap::default();
        for (parameter, argument) in definition.parameters.iter().zip(arguments) {
            local.insert(
                parameter.name.as_str(),
                Rc::new(self.resolve(argument, scope, available, depth + 1)?),
            );
        }
        self.resolve(&definition.body, &local, index, depth + 1)
    }
}
