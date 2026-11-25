use std::collections::{HashMap, HashSet, VecDeque};

use crate::check_control::CheckControl;
use crate::term::{Context, Declaration, Operator, Term};

use super::signature::Signature;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ConstructorApplication {
    pub(crate) term: Term,
    pub(crate) sort_index: usize,
    pub(crate) constructor_index: usize,
    pub(crate) arguments: Vec<Term>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct TesterApplication {
    pub(crate) term: Term,
    pub(crate) argument: Term,
    pub(crate) sort_index: usize,
    pub(crate) constructor_index: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct SelectorApplication {
    pub(crate) term: Term,
    pub(crate) argument: Term,
    pub(crate) sort_index: usize,
    pub(crate) constructor_index: usize,
    pub(crate) field_index: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Choice {
    pub(crate) constructor_index: usize,
    pub(crate) tester: Term,
    pub(crate) reconstruction: Term,
    pub(crate) equality: Term,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Base {
    pub(crate) term: Term,
    pub(crate) sort_index: usize,
    pub(crate) choices: Vec<Choice>,
    pub(crate) original_demand: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Projection {
    pub(crate) constructor: Term,
    pub(crate) sort_index: usize,
    pub(crate) constructor_index: usize,
    pub(crate) field_index: usize,
    pub(crate) selector: Term,
    pub(crate) argument: Term,
    pub(crate) equality: Term,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Prepared {
    pub(crate) signature: Signature,
    pub(crate) original_assertions: Vec<Term>,
    pub(crate) constructors: Vec<ConstructorApplication>,
    pub(crate) testers: Vec<TesterApplication>,
    pub(crate) selectors: Vec<SelectorApplication>,
    pub(crate) bases: Vec<Base>,
    pub(crate) projections: Vec<Projection>,
}

/// What a datatype declaration of the signature is: a constructor, tester or selector, by sort,
/// constructor and field index.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Role {
    Constructor(usize, usize),
    Tester(usize, usize),
    Selector(usize, usize, usize),
}

/// The role of every constructor, tester and selector declaration of `signature`.
pub(crate) fn roles(signature: &Signature) -> HashMap<Declaration, Role> {
    let mut roles = HashMap::new();
    for (sort, instance) in signature.sorts.iter().enumerate() {
        for (constructor, metadata) in instance.constructors.iter().enumerate() {
            roles.insert(metadata.declaration, Role::Constructor(sort, constructor));
            roles.insert(metadata.tester, Role::Tester(sort, constructor));
            for (field, &selector) in metadata.selectors.iter().enumerate() {
                roles.insert(selector, Role::Selector(sort, constructor, field));
            }
        }
    }
    roles
}

struct Builder<'a> {
    context: &'a mut Context,
    signature: &'a Signature,
    output: Prepared,
    roles: HashMap<Declaration, Role>,
    constructors: HashSet<Term>,
    testers: HashSet<Term>,
    selectors: HashSet<Term>,
    bases: HashMap<Term, usize>,
    queue: VecDeque<usize>,
    control: &'a CheckControl,
    bound: usize,
}

pub(crate) fn prepare(
    context: &mut Context,
    signature: &Signature,
    assertions: &[Term],
    control: &CheckControl,
    bound: usize,
) -> Result<Prepared, String> {
    let roles = roles(signature);
    let mut builder = Builder {
        context,
        signature,
        output: Prepared {
            signature: signature.clone(),
            original_assertions: assertions.to_vec(),
            constructors: Vec::new(),
            testers: Vec::new(),
            selectors: Vec::new(),
            bases: Vec::new(),
            projections: Vec::new(),
        },
        roles,
        constructors: HashSet::new(),
        testers: HashSet::new(),
        selectors: HashSet::new(),
        bases: HashMap::new(),
        queue: VecDeque::new(),
        control,
        bound,
    };
    builder.originals(assertions)?;
    builder.expand()?;
    builder.project()?;
    builder.poll()?;
    Ok(builder.output)
}

impl Builder<'_> {
    fn poll(&self) -> Result<(), String> {
        self.control.poll().map_err(|e| format!("{e:?}"))?;
        if self.context.storage_stats().live_terms > self.bound {
            return Err(format!("Datatype preparation bound {}", self.bound));
        }
        Ok(())
    }

    fn base(&mut self, term: Term, sort_index: usize, original_demand: bool) {
        if let Some(&index) = self.bases.get(&term) {
            self.output.bases[index].original_demand |= original_demand;
            return;
        }
        let index = self.output.bases.len();
        self.bases.insert(term, index);
        self.output.bases.push(Base {
            term,
            sort_index,
            choices: Vec::new(),
            original_demand,
        });
        self.queue.push_back(index);
    }

    fn constructor(&mut self, application: ConstructorApplication) {
        if self.constructors.insert(application.term) {
            self.output.constructors.push(application);
        }
    }

    fn tester(&mut self, application: TesterApplication) {
        if self.testers.insert(application.term) {
            self.output.testers.push(application);
        }
    }

    fn selector(&mut self, application: SelectorApplication) {
        if self.selectors.insert(application.term) {
            self.output.selectors.push(application);
        }
    }

    fn is_constructor(&self, term: Term) -> Result<bool, String> {
        let operator = self
            .context
            .term(term)
            .map_err(|e| format!("{e:?}"))?
            .operator;
        Ok(
            matches!(operator, Operator::Apply(declaration) if matches!(self.roles.get(&declaration), Some(Role::Constructor(..)))),
        )
    }

    fn originals(&mut self, assertions: &[Term]) -> Result<(), String> {
        let mut seen = HashSet::new();
        let mut pending = assertions.to_vec();
        while let Some(term) = pending.pop() {
            self.poll()?;
            if !seen.insert(term) {
                continue;
            }
            let view = self.context.term(term).map_err(|e| format!("{e:?}"))?;
            let arguments: Vec<_> = view.arguments().collect();
            pending.extend(arguments.iter().copied());
            let datatype = self.signature.sort_index(view.sort);
            let role = match view.operator {
                Operator::Apply(declaration) => self.roles.get(&declaration).copied(),
                _ => None,
            };
            match role {
                Some(Role::Constructor(sort_index, constructor_index)) => {
                    self.constructor(ConstructorApplication {
                        term,
                        sort_index,
                        constructor_index,
                        arguments,
                    });
                }
                Some(Role::Tester(sort_index, constructor_index)) => {
                    let argument = arguments[0];
                    self.tester(TesterApplication {
                        term,
                        argument,
                        sort_index,
                        constructor_index,
                    });
                    if !self.is_constructor(argument)? {
                        self.base(argument, sort_index, true);
                    }
                }
                Some(Role::Selector(sort_index, constructor_index, field_index)) => {
                    let argument = arguments[0];
                    self.selector(SelectorApplication {
                        term,
                        argument,
                        sort_index,
                        constructor_index,
                        field_index,
                    });
                    if !self.is_constructor(argument)? {
                        self.base(argument, sort_index, true);
                    }
                    if let Some(sort_index) = datatype {
                        if self.signature.sorts[sort_index].finite {
                            self.base(term, sort_index, false);
                        }
                    }
                }
                _ => {
                    if let Some(sort_index) = datatype {
                        if self.signature.sorts[sort_index].finite {
                            self.base(term, sort_index, false);
                        }
                    }
                }
            }
        }
        Ok(())
    }

    fn expand(&mut self) -> Result<(), String> {
        while let Some(index) = self.queue.pop_front() {
            self.poll()?;
            let term = self.output.bases[index].term;
            let sort_index = self.output.bases[index].sort_index;
            let mut choices = Vec::new();
            for constructor_index in 0..self.signature.sorts[sort_index].constructors.len() {
                self.poll()?;
                let constructor =
                    self.signature.sorts[sort_index].constructors[constructor_index].clone();
                let tester = self
                    .context
                    .apply(constructor.tester, &[term])
                    .map_err(|e| format!("{e:?}"))?;
                self.tester(TesterApplication {
                    term: tester,
                    argument: term,
                    sort_index,
                    constructor_index,
                });
                let mut arguments = Vec::new();
                for (field_index, (&selector, &field_sort)) in constructor
                    .selectors
                    .iter()
                    .zip(&constructor.fields)
                    .enumerate()
                {
                    self.poll()?;
                    let field = self
                        .context
                        .apply(selector, &[term])
                        .map_err(|e| format!("{e:?}"))?;
                    self.selector(SelectorApplication {
                        term: field,
                        argument: term,
                        sort_index,
                        constructor_index,
                        field_index,
                    });
                    arguments.push(field);
                    if let Some(field_sort) = self.signature.sort_index(field_sort) {
                        if self.signature.sorts[field_sort].finite && !self.is_constructor(field)? {
                            self.base(field, field_sort, false);
                        }
                    }
                }
                let reconstruction = self
                    .context
                    .apply(constructor.declaration, &arguments)
                    .map_err(|e| format!("{e:?}"))?;
                let equality = self
                    .context
                    .equal(term, reconstruction)
                    .map_err(|e| format!("{e:?}"))?;
                self.constructor(ConstructorApplication {
                    term: reconstruction,
                    sort_index,
                    constructor_index,
                    arguments,
                });
                choices.push(Choice {
                    constructor_index,
                    tester,
                    reconstruction,
                    equality,
                });
            }
            self.output.bases[index].choices = choices;
        }
        Ok(())
    }

    fn project(&mut self) -> Result<(), String> {
        for index in 0..self.output.constructors.len() {
            self.poll()?;
            let application = self.output.constructors[index].clone();
            let metadata = self.signature.sorts[application.sort_index].constructors
                [application.constructor_index]
                .clone();
            for (field_index, (&declaration, &argument)) in metadata
                .selectors
                .iter()
                .zip(&application.arguments)
                .enumerate()
            {
                self.poll()?;
                let selector = self
                    .context
                    .apply(declaration, &[application.term])
                    .map_err(|e| format!("{e:?}"))?;
                let equality = self
                    .context
                    .equal(selector, argument)
                    .map_err(|e| format!("{e:?}"))?;
                self.selector(SelectorApplication {
                    term: selector,
                    argument: application.term,
                    sort_index: application.sort_index,
                    constructor_index: application.constructor_index,
                    field_index,
                });
                self.output.projections.push(Projection {
                    constructor: application.term,
                    sort_index: application.sort_index,
                    constructor_index: application.constructor_index,
                    field_index,
                    selector,
                    argument,
                    equality,
                });
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::datatype::bridge;
    use crate::query::CheckLimits;

    fn prepared(source: &str) -> Prepared {
        let mut input = bridge::source(source).unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        prepare(
            &mut input.context,
            &input.signature,
            &input.assertions,
            &control,
            usize::MAX,
        )
        .unwrap()
    }

    #[test]
    fn sparse_recursive_supply_uses_only_original_demand() {
        let output = prepared("(declare-datatype Nat ((zero) (succ (pred Nat)))) (declare-const x Nat) (declare-const y Nat) (assert (= (pred x) y))");
        assert_eq!(output.bases.len(), 1);
        assert_eq!(output.bases[0].choices.len(), 2);
        assert!(output.bases[0].original_demand);
        assert_eq!(output.projections.len(), 1);
    }

    #[test]
    fn finite_holes_expand_along_the_finite_dependency_dag() {
        let output = prepared("(declare-datatype E ((a) (b))) (declare-datatype R ((mk (value E)))) (declare-const x R) (declare-const y R) (assert (distinct x y))");
        assert_eq!(output.bases.len(), 4);
        assert!(output.bases.iter().all(|base| !base.original_demand));
        assert_eq!(output.projections.len(), 2);
        assert_eq!(output.testers.len(), 6);
    }

    #[test]
    fn wrong_selectors_do_not_receive_projection_units() {
        let output = prepared("(declare-datatype Nat ((zero) (succ (pred Nat)))) (assert (= (pred zero) (succ zero)))");
        assert_eq!(output.bases.len(), 0);
        assert_eq!(output.projections.len(), 1);
        assert_eq!(output.projections[0].constructor_index, 1);
        assert!(output
            .selectors
            .iter()
            .any(|selector| selector.argument != output.projections[0].constructor));
    }

    #[test]
    fn preparation_bound_refuses_the_whole_result() {
        let mut input =
            bridge::source("(declare-datatype E ((a) (b))) (declare-const x E) (assert (= x a))")
                .unwrap();
        let bound = input.context.storage_stats().live_terms;
        let control = CheckControl::new(&CheckLimits::default());
        assert!(prepare(
            &mut input.context,
            &input.signature,
            &input.assertions,
            &control,
            bound
        )
        .is_err());
    }
}
