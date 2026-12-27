use super::super::affine_model;
use super::*;
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::sat::SolveResult;
use crate::engine::theory::lra::combination::{
    run, run_reusing, run_with_predicates, Domain, Interface, Predicate,
};
use crate::engine::theory::lra::problem::{InputAtom, Node as B, Problem};
use crate::exact::ExactRational as Q;
use std::collections::{BTreeMap, BTreeSet};

#[path = "combination/division.rs"]
mod division;

pub(in crate::script_route::ufla) use crate::engine::theory::lra::combination::Preparation;

pub(in crate::script_route::ufla) enum Candidate {
    Sat(Model),
    Refutation(Vec<kernel::LemmaRecord>),
}

pub(in crate::script_route::ufla) fn eligible(script: &Script) -> bool {
    scalar_signatures(script, false)
}

fn scalar_signatures(script: &Script, predicates: bool) -> bool {
    script
        .constants
        .iter()
        .all(|(_, sort)| matches!(sort, Sort::Bool | Sort::Int | Sort::Real))
        && script.functions.values().all(|signature| {
            (matches!(signature.result, Sort::Int | Sort::Real)
                || (predicates && signature.result == Sort::Bool))
                && signature
                    .arguments
                    .iter()
                    .all(|sort| matches!(sort, Sort::Int | Sort::Real))
        })
}

struct Build<'a> {
    script: &'a Script,
    problem: Problem,
    integers: BTreeSet<u32>,
    numbers: HashMap<Id, Expression>,
    booleans: HashMap<Id, usize>,
    predicate_truths: HashMap<Id, usize>,
    divisions: BTreeMap<(Id, Q), division::Pair>,
    predicates: bool,
    control: &'a CheckControl,
}
fn q(n: i32) -> Q {
    Q::from_rug(Rational::from(n))
}
fn constant(value: Q) -> Expression {
    Expression {
        terms: Vec::new(),
        constant: value,
    }
}
fn arithmetic_fits(left: &Q, right: &Q, bounded: bool) -> Result<(), String> {
    if bounded {
        affine_model::arithmetic_fits(left, right).ok_or("predicate arithmetic bit limit")?;
    }
    Ok(())
}
fn scale(value: &Expression, factor: &Q, bounded: bool) -> Result<Expression, String> {
    arithmetic_fits(&value.constant, factor, bounded)?;
    Ok(Expression {
        terms: value
            .terms
            .iter()
            .map(|(i, c)| {
                arithmetic_fits(c, factor, bounded)?;
                Ok((*i, c.mul(factor)))
            })
            .collect::<Result<Vec<_>, String>>()?,
        constant: value.constant.mul(factor),
    })
}
fn sum(values: &[Expression], bounded: bool) -> Result<Expression, String> {
    let mut terms = BTreeMap::new();
    let mut c = q(0);
    for value in values {
        arithmetic_fits(&c, &value.constant, bounded)?;
        c = c.add(&value.constant);
        for (i, n) in &value.terms {
            let old = terms.entry(*i).or_insert_with(|| q(0));
            arithmetic_fits(old, n, bounded)?;
            *old = old.add(n);
        }
    }
    Ok(Expression {
        terms: terms.into_iter().filter(|(_, n)| *n != q(0)).collect(),
        constant: c,
    })
}
impl Build<'_> {
    fn boolean_variable(&mut self, id: Id) -> (usize, usize) {
        let e = self.variable(self.script.arena.sort(id));
        self.numbers.insert(id, e.clone());
        let atom = self.problem.atoms.len();
        (self.atom(e, Relation::GreaterEqual, constant(q(1))), atom)
    }
    fn variable(&mut self, sort: &Sort) -> Expression {
        let i = self.problem.variables;
        self.problem.variables += 1;
        if *sort == Sort::Int {
            self.integers.insert(i);
        }
        Expression {
            terms: vec![(i, q(1))],
            constant: q(0),
        }
    }
    fn gate(&mut self, n: B) -> usize {
        let id = self.problem.nodes.len();
        self.problem.nodes.push(n);
        id
    }
    fn atom(&mut self, l: Expression, r: Relation, v: Expression) -> usize {
        let id = self.problem.atoms.len();
        self.problem.atoms.push(InputAtom {
            left: l,
            relation: r,
            right: v,
        });
        self.gate(B::Atom(id))
    }
    fn truth(&mut self, v: bool) -> usize {
        self.atom(
            constant(q(0)),
            Relation::Equal,
            constant(q(if v { 0 } else { 1 })),
        )
    }
    // A sequence of shallow definitions can encode a very deep DAG.
    // Schedule both sorts together since a numeric ite reads a Boolean
    // condition and a comparison reads numbers. UF arguments are handled
    // by the interface pass, separately from the application result.
    fn lower(&mut self, root: Id) -> Result<(), String> {
        let mut stack = vec![(root, false)];
        while let Some((id, ready)) = stack.pop() {
            self.control.poll().map_err(|e| format!("{e:?}"))?;
            let boolean = self.script.arena.sort(id) == &Sort::Bool;
            let lowered = if boolean {
                self.booleans.contains_key(&id)
            } else {
                self.numbers.contains_key(&id)
            };
            if lowered {
                continue;
            }
            if !ready {
                if let Node::App(head, args) = self.script.arena.node(id) {
                    if !self.script.functions.contains_key(head.as_str()) {
                        stack.push((id, true));
                        stack.extend(args.iter().rev().map(|&arg| (arg, false)));
                        continue;
                    }
                }
            }
            if boolean {
                self.emit_boolean(id)?;
            } else {
                self.emit_number(id)?;
            }
        }
        Ok(())
    }

    fn number(&self, id: Id) -> Result<Expression, String> {
        self.numbers
            .get(&id)
            .cloned()
            .ok_or_else(|| "missing numeric operand".into())
    }

    fn boolean(&self, id: Id) -> Result<usize, String> {
        self.booleans
            .get(&id)
            .copied()
            .ok_or_else(|| "missing Boolean operand".into())
    }

    fn emit_number(&mut self, id: Id) -> Result<(), String> {
        let node = self.script.arena.node(id).clone();
        let e = match node {
            Node::Number(n) => {
                let n = Q::from_rug(n);
                arithmetic_fits(&n, &q(0), self.predicates)?;
                constant(n)
            }
            Node::Var(_) => self.variable(self.script.arena.sort(id)),
            Node::App(ref head, _) if self.script.functions.contains_key(head.as_str()) => {
                self.variable(self.script.arena.sort(id))
            }
            Node::App(head, args) => match head.as_str() {
                "+" => {
                    let v = args
                        .iter()
                        .map(|&a| self.number(a))
                        .collect::<Result<Vec<_>, _>>()?;
                    sum(&v, self.predicates)?
                }
                "-" => {
                    let mut v = args
                        .iter()
                        .map(|&a| self.number(a))
                        .collect::<Result<Vec<_>, _>>()?;
                    let start = if v.len() == 1 { 0 } else { 1 };
                    for e in &mut v[start..] {
                        *e = scale(e, &q(-1), self.predicates)?;
                    }
                    sum(&v, self.predicates)?
                }
                "*" => {
                    let mut factor = q(1);
                    let mut nonconstant = None;
                    for a in args {
                        let e = self.number(a)?;
                        if e.terms.is_empty() {
                            arithmetic_fits(&factor, &e.constant, self.predicates)?;
                            factor = factor.mul(&e.constant)
                        } else if nonconstant.replace(e).is_some() {
                            return Err("nonlinear product".into());
                        }
                    }
                    scale(
                        &nonconstant.unwrap_or_else(|| constant(q(1))),
                        &factor,
                        self.predicates,
                    )?
                }
                "div" | "mod" if self.predicates && args.len() == 2 => {
                    self.integer_division([args[0], args[1]], head == "div")?
                }
                "/" if args.len() == 2 => {
                    let a = self.number(args[0])?;
                    let b = self.number(args[1])?;
                    if !b.terms.is_empty() || b.constant == q(0) {
                        return Err("nonconstant or zero divisor".into());
                    }
                    arithmetic_fits(&q(1), &b.constant, self.predicates)?;
                    scale(
                        &a,
                        &q(1).div(&b.constant).map_err(|e| format!("{e:?}"))?,
                        self.predicates,
                    )?
                }
                "ite" => {
                    let c = self.boolean(args[0])?;
                    let a = self.number(args[1])?;
                    let b = self.number(args[2])?;
                    let e = self.variable(self.script.arena.sort(id));
                    let a = self.atom(e.clone(), Relation::Equal, a);
                    let b = self.atom(e.clone(), Relation::Equal, b);
                    let x = self.gate(B::Implies(c, a));
                    let nc = self.gate(B::Not(c));
                    let y = self.gate(B::Implies(nc, b));
                    self.problem.assertions.extend([x, y]);
                    e
                }
                _ => return Err(format!("numeric operator {head}")),
            },
            _ => return Err("non-numeric term".into()),
        };
        self.numbers.insert(id, e);
        Ok(())
    }
    fn emit_boolean(&mut self, id: Id) -> Result<(), String> {
        let node = self.script.arena.node(id).clone();
        let n = match node {
            Node::Bool(v) => self.truth(v),
            Node::Var(_) => self.boolean_variable(id).0,
            Node::App(head, _)
                if self.predicates && self.script.functions.contains_key(head.as_str()) =>
            {
                let (gate, atom) = self.boolean_variable(id);
                self.predicate_truths.insert(id, atom);
                gate
            }
            Node::App(head, args) => match head.as_str() {
                "not" => {
                    let a = self.boolean(args[0])?;
                    self.gate(B::Not(a))
                }
                "and" | "or" | "xor" | "=>" => {
                    let mut v = args
                        .iter()
                        .map(|&a| self.boolean(a))
                        .collect::<Result<Vec<_>, _>>()?;
                    if head == "=>" {
                        let mut b = v.pop().ok_or("empty implication")?;
                        while let Some(a) = v.pop() {
                            b = self.gate(B::Implies(a, b));
                        }
                        b
                    } else {
                        let mut v = v.into_iter();
                        let mut b = v.next().unwrap_or_else(|| self.truth(head == "and"));
                        for a in v {
                            b = self.gate(match head.as_str() {
                                "and" => B::And(b, a),
                                "or" => B::Or(b, a),
                                _ => B::Xor(b, a),
                            });
                        }
                        b
                    }
                }
                "ite" => {
                    let c = self.boolean(args[0])?;
                    let a = self.boolean(args[1])?;
                    let b = self.boolean(args[2])?;
                    let x = self.gate(B::Implies(c, a));
                    let nc = self.gate(B::Not(c));
                    let y = self.gate(B::Implies(nc, b));
                    self.gate(B::And(x, y))
                }
                "=" | "distinct" if self.script.arena.sort(args[0]) == &Sort::Bool => {
                    let mut b = self.truth(true);
                    let pairs = if head == "distinct" {
                        (0..args.len())
                            .flat_map(|i| (i + 1..args.len()).map(move |j| (i, j)))
                            .collect::<Vec<_>>()
                    } else {
                        (1..args.len()).map(|i| (i - 1, i)).collect()
                    };
                    for (i, j) in pairs {
                        let a = self.boolean(args[i])?;
                        let c = self.boolean(args[j])?;
                        let mut t = self.gate(B::Xor(a, c));
                        if head == "=" {
                            t = self.gate(B::Not(t));
                        }
                        b = self.gate(B::And(b, t));
                    }
                    b
                }
                "=" | "distinct" | "<" | "<=" | ">" | ">=" => {
                    let mut b = self.truth(true);
                    let pairs = if head == "distinct" {
                        (0..args.len())
                            .flat_map(|i| (i + 1..args.len()).map(move |j| (i, j)))
                            .collect::<Vec<_>>()
                    } else {
                        (1..args.len()).map(|i| (i - 1, i)).collect()
                    };
                    let r = match head.as_str() {
                        "=" => Relation::Equal,
                        "distinct" => Relation::Distinct,
                        "<" => Relation::Less,
                        "<=" => Relation::LessEqual,
                        ">" => Relation::Greater,
                        _ => Relation::GreaterEqual,
                    };
                    for (i, j) in pairs {
                        let a = self.number(args[i])?;
                        let c = self.number(args[j])?;
                        let t = self.atom(a, r, c);
                        b = self.gate(B::And(b, t));
                    }
                    b
                }
                _ => return Err(format!("Boolean operator {head}")),
            },
            _ => return Err("Boolean form".into()),
        };
        self.booleans.insert(id, n);
        Ok(())
    }
}

struct Lowered {
    problem: Problem,
    interfaces: Vec<Interface>,
    predicates: Vec<Predicate>,
    numbers: HashMap<Id, Expression>,
    integers: BTreeSet<u32>,
    ids: Vec<Id>,
}

pub(in crate::script_route::ufla) fn solve(
    script: &mut Script,
    control: &Rc<CheckControl>,
) -> Result<Candidate, String> {
    solve_with_predicates(script, control, false)
}

pub(in crate::script_route::ufla) fn solve_reusing(
    script: &mut Script,
    control: &Rc<CheckControl>,
    preparation: &mut Preparation,
) -> Result<Candidate, String> {
    solve_with_preparation(script, control, false, Some(preparation))
}

pub(in crate::script_route::ufla) fn predicate_candidate(
    commands: &[&crate::reader::SExpr],
    script: &Script,
    control: &Rc<CheckControl>,
) -> Option<Model> {
    if !scalar_signatures(script, true)
        || !script
            .functions
            .values()
            .any(|signature| signature.result == Sort::Bool)
    {
        return None;
    }
    let (size, _) = affine_model::source_size(script, control)?;
    let bounded = Rc::new(super::super::combination_control(
        control,
        size.saturating_pow(3).saturating_mul(2),
    ));
    let mut trial = script.clone();
    let Candidate::Sat(model) = solve_with_predicates(&mut trial, &bounded, true).ok()? else {
        return None;
    };
    let printed = super::super::model::print(script, &model).ok()?;
    super::super::judge::judge(commands, &printed).ok()?;
    Some(model)
}

fn solve_with_predicates(
    script: &mut Script,
    control: &Rc<CheckControl>,
    predicates: bool,
) -> Result<Candidate, String> {
    solve_with_preparation(script, control, predicates, None)
}

fn solve_with_preparation(
    script: &mut Script,
    control: &Rc<CheckControl>,
    predicates: bool,
    preparation: Option<&mut Preparation>,
) -> Result<Candidate, String> {
    let mut build = Build {
        script,
        problem: Problem {
            identity: "hub".into(),
            group: "hub".into(),
            variables: 0,
            atoms: Vec::new(),
            nodes: Vec::new(),
            assertions: Vec::new(),
            expected: SolveResult::Unknown,
        },
        numbers: HashMap::new(),
        booleans: HashMap::new(),
        predicate_truths: HashMap::new(),
        divisions: BTreeMap::new(),
        predicates,
        integers: BTreeSet::new(),
        control,
    };
    let result = (|| -> Result<Lowered, String> {
        if !scalar_signatures(script, predicates) {
            return Err("a non-numeric function signature or constant".into());
        }
        let abstraction = Abstraction::new(script, &script.roots);
        let mut needed = HashSet::new();
        let mut predicate_ids = Vec::new();
        for id in 0..script.arena.len() as Id {
            if !abstraction.reachable[id as usize] {
                continue;
            }
            if let Node::App(head, args) = script.arena.node(id) {
                if script.functions.contains_key(head.as_str()) {
                    if args.iter().any(|&a| script.arena.sort(a) == &Sort::Bool) {
                        return Err("Boolean UF interface".into());
                    }
                    if script.arena.sort(id) == &Sort::Bool {
                        predicate_ids.push(id);
                    } else {
                        needed.insert(id);
                    }
                    needed.extend(args.iter().copied());
                }
            }
        }
        let mut ids: Vec<_> = needed.into_iter().collect();
        ids.sort_unstable();
        let mut locations = HashMap::new();
        let mut interfaces = Vec::new();
        let mut functions = HashMap::new();
        let mut fresh = 0;
        for &id in &ids {
            build.lower(id)?;
            let e = build.number(id)?;
            let primitive = matches!(script.arena.node(id), Node::Var(_))
                || matches!(script.arena.node(id),Node::App(head,_) if script.functions.contains_key(head.as_str()));
            let column =
                if primitive && e.constant == q(0) && e.terms.len() == 1 && e.terms[0].1 == q(1) {
                    e.terms[0].0
                } else {
                    let v = build.variable(script.arena.sort(id));
                    let eq = build.atom(v.clone(), Relation::Equal, e);
                    build.problem.assertions.push(eq);
                    v.terms[0].0
                };
            let (function, arguments) = match script.arena.node(id) {
                Node::App(head, args) if script.functions.contains_key(head.as_str()) => {
                    let function = *functions.entry(head.clone()).or_insert_with(|| {
                        fresh += 1;
                        fresh
                    });
                    let arguments = args
                        .iter()
                        .map(|a| locations.get(a).copied().ok_or("interface order"))
                        .collect::<Result<Vec<_>, _>>()?;
                    (function, arguments)
                }
                _ => {
                    fresh += 1;
                    (fresh, Vec::new())
                }
            };
            locations.insert(id, interfaces.len());
            interfaces.push(Interface {
                column,
                function,
                arguments,
                sort: if script.arena.sort(id) == &Sort::Int {
                    Domain::Integer
                } else {
                    Domain::Real
                },
            });
        }
        for &root in &script.roots {
            build.lower(root)?;
            let b = build.boolean(root)?;
            build.problem.assertions.push(b);
        }
        let mut predicates = Vec::with_capacity(predicate_ids.len());
        for id in predicate_ids {
            control.poll().map_err(|e| format!("{e:?}"))?;
            build.lower(id)?;
            let Node::App(head, args) = script.arena.node(id) else {
                return Err("predicate application".into());
            };
            let function = *functions.entry(head.clone()).or_insert_with(|| {
                fresh += 1;
                fresh
            });
            let arguments = args
                .iter()
                .map(|a| {
                    locations
                        .get(a)
                        .copied()
                        .ok_or("predicate argument interface")
                })
                .collect::<Result<Vec<_>, _>>()?;
            predicates.push(Predicate {
                function,
                arguments,
                truth_atom: build.predicate_truths[&id],
            });
        }
        Ok(Lowered {
            problem: build.problem,
            interfaces,
            predicates,
            numbers: build.numbers,
            integers: build.integers,
            ids,
        })
    })();
    let Lowered {
        problem,
        interfaces,
        predicates: predicate_interfaces,
        numbers,
        integers,
        ids,
    } = result?;
    let result = if predicates {
        run_with_predicates(
            problem,
            &interfaces,
            &predicate_interfaces,
            &integers,
            control.clone(),
        )?
    } else if let Some(preparation) = preparation {
        run_reusing(
            problem,
            &interfaces,
            &integers,
            control.clone(),
            preparation,
        )?
    } else {
        run(problem, &interfaces, &integers, control.clone())?
    };
    let raw = result.answer;
    let values = result.values;
    if predicates && raw != SolveResult::Sat {
        return Err(result.detail);
    }
    match raw {
        SolveResult::Unsat => Ok(Candidate::Refutation(
            result
                .congruences
                .into_iter()
                .map(|(first, second)| kernel::LemmaRecord::Congruence {
                    first: ids[first],
                    second: ids[second],
                })
                .collect(),
        )),
        SolveResult::Unknown => Err(result.detail),
        SolveResult::Sat => {
            let mut nodes = vec![None; script.arena.len()];
            let mut constants = HashMap::new();
            let eval = |e: &Expression| {
                e.terms
                    .iter()
                    .fold(e.constant.clone(), |n, (i, c)| {
                        n.add(&values[*i as usize].mul(c))
                    })
                    .to_rug()
            };
            for id in 0..script.arena.len() as Id {
                if let Some(e) = numbers.get(&id) {
                    nodes[id as usize] = Some(if script.arena.sort(id) == &Sort::Bool {
                        Value::Bool(eval(e) >= 1)
                    } else {
                        Value::Number(eval(e))
                    });
                } else {
                    nodes[id as usize] = match script.arena.node(id) {
                        Node::Number(n) => Some(Value::Number(n.clone())),
                        Node::Bool(b) => Some(Value::Bool(*b)),
                        Node::App(head, args) => args
                            .iter()
                            .map(|&a| nodes[a as usize].as_ref())
                            .collect::<Option<Vec<_>>>()
                            .and_then(|v| builtin(head, &v).ok()),
                        _ => None,
                    };
                }
            }
            for (name, sort) in &script.constants {
                let v = script
                    .arena
                    .lookup(&Node::Var(name.clone()))
                    .and_then(|id| nodes[id as usize].clone())
                    .unwrap_or_else(|| zero(sort));
                constants.insert(name.clone(), v);
            }
            let abstraction = Abstraction::new(script, &script.roots);
            let mut witnesses = kernel::Witnesses::default();
            let mut finder = Finder {
                script,
                abstraction: &abstraction,
                vals: &nodes,
                lemmas: Vec::new(),
                records: Vec::new(),
                requested: HashSet::new(),
                witnesses: &mut witnesses,
                arrays: Arrays::default(),
            };
            match finder.run(&constants) {
                Ok(Some(m)) => Ok(Candidate::Sat(m)),
                Ok(None) => Err("hub model failed congruence".into()),
                Err(r) => Err(r),
            }
        }
    }
}

#[cfg(test)]
#[path = "combination_tests.rs"]
mod tests;
