//! The integer lane's binding of the backend problem to the assertions as read.
//!
//! The backend problem has integer variables, each with the lowering's claim of what it stands for (a declared
//! constant, a `div` or `mod`, an `ite`), and Boolean proxies, each a declared Boolean constant as 0 or 1. The binding
//! gives every variable the canonical value of its claim, built from other variables without a cycle, and regenerates
//! the rows that define the claimed values. Every backend row besides the roots must be one of those rows, every
//! regenerated row must be there, and each root must state its assertion as read. Any integer model of the assertions
//! then extends to a model of the backend problem, each variable taking its claim's value, so a refutation of the
//! backend problem refutes the assertions as read. Each n-ary conjunction or disjunction the lowering folded is
//! claimed as a chain; a claimed chain is rebuilt from its members before its head is read as one junction of them.

use super::super::pipe::Parsed;
use super::{apply, one, zero, Bound, Form, Id, Leaf, ReadSide, Store, Unbound, Value};
use crate::certify::real_eval::RealSymbol;
use crate::check_control::CheckControl;
use crate::elaboration::real_syntax::int_lowering::original::Originals;
use crate::elaboration::real_syntax::int_lowering::{backend, Chain, Claim, Lowered, RowSource};
use crate::elaboration::real_syntax::RealSyntaxSort;
use crate::engine::hash::{FxHashMap, FxHashSet};
use crate::engine::ir::RealComparison;
use crate::engine::lra::atoms::{Expression, Relation};
use crate::engine::theory::lra::problem::{Node, Problem};
use crate::exact::ExactRational;
use crate::reader::SExpr;

/// A backend part whose canonical value the binding needs.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
enum Item {
    Variable(u32),
    Atom(usize),
    Node(usize),
}

/// The backend side: canonical values of the problem's variables, atoms and nodes.
struct BackendSide<'a> {
    parsed: &'a Parsed,
    lowered: &'a Lowered,
    names: &'a [RealSymbol],
    problem: &'a Problem,
    /// Each Boolean proxy's symbol in the reader's environment, by proxy.
    proxies: Vec<usize>,
    /// Each claimed chain's head, to the chain: read as one junction of its members.
    chains: FxHashMap<usize, &'a Chain>,
    variables: Vec<Option<Id>>,
    atoms: Vec<Option<Id>>,
    nodes: Vec<Option<Id>>,
    /// The walk's items still open, its stack and one item's dependencies, kept between walks.
    open: FxHashSet<Item>,
    stack: Vec<(Item, bool)>,
    found: Vec<Item>,
}

fn outside(what: impl std::fmt::Debug) -> Unbound {
    Unbound::Lowered(format!("{what:?}"))
}

/// The claimed chains by head, each rebuilt from its members: the head must be the left fold of its members by the
/// claimed kind, link by link, or the claim is refused.
fn rebuilt_chains<'a>(
    lowered: &'a Lowered,
    problem: &Problem,
) -> Result<FxHashMap<usize, &'a Chain>, Unbound> {
    let mut chains = FxHashMap::default();
    for chain in &lowered.chains {
        let refused = || outside(("a chain that does not rebuild its node", chain.head));
        let [first, rest @ ..] = chain.members.as_slice() else {
            return Err(refused());
        };
        if rest.is_empty() {
            return Err(refused());
        }
        let mut link = chain.head;
        for &member in rest.iter().rev() {
            link = match (problem.nodes.get(link), chain.conjunction) {
                (Some(&Node::And(prefix, last)), true) | (Some(&Node::Or(prefix, last)), false)
                    if last == member =>
                {
                    prefix
                }
                _ => return Err(refused()),
            };
        }
        if link != *first
            || chain
                .members
                .iter()
                .any(|&member| member >= problem.nodes.len())
        {
            return Err(refused());
        }
        if chains.insert(chain.head, chain).is_some() {
            return Err(refused());
        }
    }
    Ok(chains)
}

impl BackendSide<'_> {
    fn integer_variables(&self) -> u32 {
        self.lowered.input.integer_variables
    }

    fn done(&self, item: Item) -> bool {
        match item {
            Item::Variable(variable) => self.variables[variable as usize].is_some(),
            Item::Atom(atom) => self.atoms[atom].is_some(),
            Item::Node(node) => self.nodes[node].is_some(),
        }
    }

    /// The operands a conjunction or disjunction node is read over: a claimed chain's members, else its two operands.
    fn operands(&self, node: usize) -> impl Iterator<Item = usize> + '_ {
        let (members, pair): (&[usize], _) =
            match (self.chains.get(&node), &self.problem.nodes[node]) {
                (Some(chain), _) => (&chain.members, None),
                (None, Node::And(left, right) | Node::Or(left, right)) => {
                    (&[], Some([*left, *right]))
                }
                (None, _) => unreachable!("only junctions have operands"),
            };
        members.iter().copied().chain(pair.into_iter().flatten())
    }

    fn expression_variables(
        &self,
        expression: &Expression,
        into: &mut Vec<Item>,
    ) -> Result<(), Unbound> {
        for &(variable, _) in &expression.terms {
            if variable >= self.problem.variables {
                return Err(outside(("variable", variable)));
            }
            into.push(Item::Variable(variable));
        }
        Ok(())
    }

    /// The items `item` is built from, into `found`.
    fn dependencies(&self, item: Item, found: &mut Vec<Item>) -> Result<(), Unbound> {
        match item {
            Item::Variable(variable) if variable >= self.integer_variables() => {}
            Item::Variable(variable) => match &self.lowered.claims[variable as usize] {
                Claim::Symbol(_) => {}
                Claim::Quotient(numerator, _) | Claim::Remainder(numerator, _) => {
                    self.expression_variables(numerator, found)?;
                }
                Claim::Ite(condition, then, otherwise) => {
                    if *condition >= self.problem.nodes.len() {
                        return Err(outside(("condition", condition)));
                    }
                    found.push(Item::Node(*condition));
                    self.expression_variables(then, found)?;
                    self.expression_variables(otherwise, found)?;
                }
            },
            Item::Atom(atom) => {
                let atom = &self.problem.atoms[atom];
                self.expression_variables(&atom.left, found)?;
                self.expression_variables(&atom.right, found)?;
            }
            Item::Node(node) => match self.problem.nodes[node] {
                Node::Atom(atom) if atom < self.problem.atoms.len() => found.push(Item::Atom(atom)),
                Node::Not(child) if child < self.problem.nodes.len() => {
                    found.push(Item::Node(child))
                }
                Node::And(..) | Node::Or(..) => {
                    for operand in self.operands(node) {
                        if operand >= self.problem.nodes.len() {
                            return Err(outside(("node", node)));
                        }
                        found.push(Item::Node(operand));
                    }
                }
                Node::Implies(left, right) | Node::Xor(left, right)
                    if left < self.problem.nodes.len() && right < self.problem.nodes.len() =>
                {
                    found.push(Item::Node(left));
                    found.push(Item::Node(right));
                }
                _ => return Err(outside(("node", node))),
            },
        }
        Ok(())
    }

    /// The canonical sum of `expression`, its variables resolved.
    fn expression(&self, store: &mut Store, expression: &Expression) -> Result<Id, Unbound> {
        let terms: Vec<(Id, ExactRational)> = expression
            .terms
            .iter()
            .map(|(variable, coefficient)| {
                (
                    self.variables[*variable as usize].expect("resolved before its users"),
                    coefficient.clone(),
                )
            })
            .collect();
        store.linear(&terms, expression.constant.clone())
    }

    fn integer_expression(
        &self,
        store: &mut Store,
        expression: &Expression,
    ) -> Result<Id, Unbound> {
        let id = self.expression(store, expression)?;
        let sum = &store.sums[id as usize];
        let integral = sum.constant.denominator() == crate::exact::ExactInteger::from(1)
            && sum.terms.iter().all(|(_, coefficient)| {
                coefficient.denominator() == crate::exact::ExactInteger::from(1)
            });
        let work = 1 + sum.terms.len();
        store.charge(work)?;
        if !integral {
            return Err(outside("a fractional integer claim expression"));
        }
        Ok(id)
    }

    fn variable(&self, store: &mut Store, variable: u32) -> Result<Id, Unbound> {
        let integers = self.integer_variables();
        if variable >= integers {
            let symbol = self.proxies[(variable - integers) as usize];
            return store.leaf(Leaf::Proxy(symbol));
        }
        match &self.lowered.claims[variable as usize] {
            Claim::Symbol(original) => {
                let name = &self
                    .names
                    .get(*original as usize)
                    .ok_or_else(|| outside(("symbol", original)))?
                    .name;
                let environment = &self.parsed.environment;
                let symbol = *environment
                    .symbol_by_name
                    .get(name.as_str())
                    .ok_or_else(|| Unbound::Lowered(format!("an undeclared constant {name}")))?;
                let declaration = &environment.symbols[symbol];
                if !declaration.arg_sorts.is_empty()
                    || declaration.result_sort != RealSyntaxSort::Integer
                {
                    return Err(Unbound::Lowered(format!("{name} at another sort")));
                }
                store.leaf(Leaf::Var(symbol))
            }
            claim
            @ (Claim::Quotient(numerator, divisor) | Claim::Remainder(numerator, divisor)) => {
                let numerator = self.integer_expression(store, numerator)?;
                let divisor = store.constant(divisor.clone())?;
                store
                    .division(numerator, divisor, matches!(claim, Claim::Remainder(..)))?
                    .ok_or_else(|| outside(claim))
            }
            Claim::Ite(condition, then, otherwise) => {
                let condition = self.nodes[*condition].expect("resolved before its users");
                let then = self.integer_expression(store, then)?;
                let otherwise = self.integer_expression(store, otherwise)?;
                store.ite_sum(condition, then, otherwise)
            }
        }
    }

    fn atom(&self, store: &mut Store, atom: usize) -> Result<Id, Unbound> {
        let atom = &self.problem.atoms[atom];
        // A proxy equal to 1 is its Boolean constant.
        if let ([(variable, coefficient)], Relation::Equal, []) = (
            atom.left.terms.as_slice(),
            atom.relation,
            atom.right.terms.as_slice(),
        ) {
            if *variable >= self.integer_variables()
                && *coefficient == one()
                && atom.left.constant == zero()
                && atom.right.constant == one()
            {
                let symbol = self.proxies[(*variable - self.integer_variables()) as usize];
                return store.form(Form::Var(symbol));
            }
        }
        let left = self.expression(store, &atom.left)?;
        let right = self.expression(store, &atom.right)?;
        let comparison = match atom.relation {
            Relation::Equal | Relation::Distinct => {
                let equal = store
                    .equal(Value::Sum(left), Value::Sum(right))?
                    .expect("two sums");
                return if atom.relation == Relation::Equal {
                    Ok(equal)
                } else {
                    store.not(equal)
                };
            }
            Relation::Less => RealComparison::Lt,
            Relation::LessEqual => RealComparison::Le,
            Relation::Greater => RealComparison::Gt,
            Relation::GreaterEqual => RealComparison::Ge,
        };
        store.compare(comparison, left, right)
    }

    fn node(&self, store: &mut Store, node: usize) -> Result<Id, Unbound> {
        let form = |node: usize| Value::Form(self.nodes[node].expect("resolved before its users"));
        let junction: Vec<Value>;
        let single: [Value; 1];
        let pair: [Value; 2];
        let (spelling, operands): (&str, &[Value]) = match self.problem.nodes[node] {
            Node::Atom(atom) => return Ok(self.atoms[atom].expect("resolved before its users")),
            Node::Not(child) => {
                single = [form(child)];
                ("not", &single)
            }
            Node::And(..) | Node::Or(..) => {
                junction = self.operands(node).map(form).collect();
                let spelling = if matches!(self.problem.nodes[node], Node::And(..)) {
                    "and"
                } else {
                    "or"
                };
                (spelling, &junction)
            }
            Node::Implies(left, right) => {
                pair = [form(left), form(right)];
                ("=>", &pair)
            }
            Node::Xor(left, right) => {
                pair = [form(left), form(right)];
                ("xor", &pair)
            }
        };
        match apply(store, spelling, operands)? {
            Some(Value::Form(id)) => Ok(id),
            _ => Err(outside(("node", node))),
        }
    }

    /// Resolves `root` and everything it depends on, depth first; a dependency met again while open is a cycle.
    fn resolve(
        &mut self,
        store: &mut Store,
        control: &CheckControl,
        root: Item,
    ) -> Result<(), Unbound> {
        let mut open = std::mem::take(&mut self.open);
        let mut stack = std::mem::take(&mut self.stack);
        let mut found = std::mem::take(&mut self.found);
        open.clear();
        stack.clear();
        stack.push((root, false));
        let mut polled = 0usize;
        while let Some((item, expanded)) = stack.pop() {
            if self.done(item) {
                continue;
            }
            store.charge(1)?;
            polled += 1;
            if polled.is_multiple_of(4096) {
                control.poll().map_err(|_| Unbound::Stopped)?;
            }
            if !expanded {
                if !open.insert(item) {
                    return Err(outside(("a cycle through", item)));
                }
                stack.push((item, true));
                found.clear();
                self.dependencies(item, &mut found)?;
                for &dependency in &found {
                    if !self.done(dependency) {
                        stack.push((dependency, false));
                    }
                }
                continue;
            }
            match item {
                Item::Variable(variable) => {
                    self.variables[variable as usize] = Some(self.variable(store, variable)?);
                }
                Item::Atom(atom) => self.atoms[atom] = Some(self.atom(store, atom)?),
                Item::Node(node) => self.nodes[node] = Some(self.node(store, node)?),
            }
            open.remove(&item);
        }
        self.open = open;
        self.stack = stack;
        self.found = found;
        Ok(())
    }

    /// The rows that define the claimed values: for each quotient and its remainder `n = d * q + r`, `r >= 0` and
    /// `r <= |d| - 1`; for each `ite` value `v` of `c`, `t` and `e`, `c => v = t` and `(not c) => v = e`; for each
    /// proxy `p`, `p >= 0` and `p <= 1`.
    fn definitions(&self, store: &mut Store) -> Result<Vec<Id>, Unbound> {
        let value = |variable: usize| self.variables[variable].expect("every variable resolved");
        let claims = &self.lowered.claims;
        let mut rows = Vec::new();
        let mut variable = 0;
        while variable < claims.len() {
            match &claims[variable] {
                Claim::Symbol(_) => {}
                Claim::Quotient(numerator, divisor) => {
                    match claims.get(variable + 1) {
                        Some(Claim::Remainder(other, by))
                            if other == numerator && by == divisor => {}
                        _ => return Err(outside(("a quotient without its remainder", variable))),
                    }
                    let numerator = self.expression(store, numerator)?;
                    let (quotient, remainder) = (value(variable), value(variable + 1));
                    let combined =
                        store.linear(&[(quotient, divisor.clone()), (remainder, one())], zero())?;
                    rows.push(
                        store
                            .equal(Value::Sum(numerator), Value::Sum(combined))?
                            .expect("two sums"),
                    );
                    let origin = store.constant(zero())?;
                    rows.push(store.compare(RealComparison::Ge, remainder, origin)?);
                    let bound = store.constant(divisor.abs().sub(&one()))?;
                    rows.push(store.compare(RealComparison::Le, remainder, bound)?);
                    variable += 2;
                    continue;
                }
                Claim::Remainder(..) => {
                    return Err(outside(("a remainder without its quotient", variable)))
                }
                Claim::Ite(condition, then, otherwise) => {
                    let condition = self.nodes[*condition].expect("resolved before its users");
                    let then = self.expression(store, then)?;
                    let otherwise = self.expression(store, otherwise)?;
                    let negated = store.not(condition)?;
                    for (guard, branch) in [(condition, then), (negated, otherwise)] {
                        let equal = store
                            .equal(Value::Sum(value(variable)), Value::Sum(branch))?
                            .expect("two sums");
                        match apply(store, "=>", &[Value::Form(guard), Value::Form(equal)])? {
                            Some(Value::Form(row)) => rows.push(row),
                            _ => unreachable!("an implication of two forms"),
                        }
                    }
                }
            }
            variable += 1;
        }
        let first = claims.len();
        for proxy in 0..self.proxies.len() {
            let proxy = value(first + proxy);
            let origin = store.constant(zero())?;
            rows.push(store.compare(RealComparison::Ge, proxy, origin)?);
            let bound = store.constant(one())?;
            rows.push(store.compare(RealComparison::Le, proxy, bound)?);
        }
        Ok(rows)
    }
}

/// Binds the backend `problem` of `lowered` to the reader's assertions: the variables' claims checked, the rows
/// besides the roots exactly the regenerated definitions, the roots the assertions as read, position by position.
/// `names` are the lowering's original symbols, by original symbol.
pub(in crate::elaboration::real_syntax) fn bind(
    parsed: &Parsed,
    lowered: &Lowered,
    names: &[RealSymbol],
    problem: &Problem,
    control: &CheckControl,
) -> Result<Bound, Unbound> {
    bind_refinement(
        parsed,
        &[],
        lowered,
        names,
        problem,
        &backend::sources(lowered),
        control,
    )
}

#[allow(clippy::too_many_arguments)]
pub(in crate::elaboration::real_syntax) fn bind_refinement(
    parsed: &Parsed,
    lemmas: &[Vec<SExpr>],
    lowered: &Lowered,
    names: &[RealSymbol],
    problem: &Problem,
    sources: &[RowSource],
    control: &CheckControl,
) -> Result<Bound, Unbound> {
    let roots = lowered.original_roots.len();
    if parsed.forms.len() != roots {
        return Err(Unbound::Count {
            read: parsed.forms.len(),
            lowered: roots,
        });
    }
    let mut store = Store::default();
    let BackendForms {
        roots: root_forms,
        lemmas: lemma_forms,
    } = backend_forms(
        parsed, lemmas, lowered, names, problem, sources, &mut store, control,
    )?;
    let mut read_side = ReadSide::new(parsed);
    let mut bound = Vec::with_capacity(roots);
    for (position, (form, lowered)) in parsed.forms.iter().zip(root_forms).enumerate() {
        let Value::Form(read) = read_side.read(&mut store, control, form)? else {
            return Err(Unbound::Read(format!(
                "assertion {position} is not Boolean"
            )));
        };
        if Some(read) != lowered {
            return Err(Unbound::Assertion(position));
        }
        bound.push(read);
    }
    for (clauses, lowered) in lemmas.iter().zip(lemma_forms) {
        for (form, actual) in clauses.iter().zip(lowered) {
            let Value::Form(expected) = read_side.read(&mut store, control, form)? else {
                return Err(Unbound::Read("a non-Boolean lemma".into()));
            };
            if Some(expected) != actual {
                return Err(outside("lemma row differs from its derived clause"));
            }
        }
    }
    Ok(Bound {
        store,
        roots: bound,
    })
}

struct BackendForms {
    roots: Vec<Option<Id>>,
    lemmas: Vec<Vec<Option<Id>>>,
}

#[allow(clippy::too_many_arguments)]
fn backend_forms(
    parsed: &Parsed,
    lemmas: &[Vec<SExpr>],
    lowered: &Lowered,
    names: &[RealSymbol],
    problem: &Problem,
    sources: &[RowSource],
    store: &mut Store,
    control: &CheckControl,
) -> Result<BackendForms, Unbound> {
    let roots = lowered.original_roots.len();
    let integers = lowered.input.integer_variables;
    if lowered.claims.len() != integers as usize
        || integers.checked_add(lowered.input.boolean_variables) != Some(problem.variables)
    {
        return Err(outside(("variables", problem.variables)));
    }
    let mut proxies = vec![None; lowered.input.boolean_variables as usize];
    for (&original, &proxy) in &lowered.boolean_symbols {
        let name = &names
            .get(original as usize)
            .ok_or_else(|| outside(("symbol", original)))?
            .name;
        let environment = &parsed.environment;
        let symbol = *environment
            .symbol_by_name
            .get(name.as_str())
            .ok_or_else(|| Unbound::Lowered(format!("an undeclared constant {name}")))?;
        let declaration = &environment.symbols[symbol];
        if !declaration.arg_sorts.is_empty() || declaration.result_sort != RealSyntaxSort::Boolean {
            return Err(Unbound::Lowered(format!("{name} at another sort")));
        }
        match proxies.get_mut(proxy as usize) {
            Some(slot @ None) => *slot = Some(symbol),
            _ => return Err(outside(("proxy", proxy))),
        }
    }
    let proxies = proxies
        .into_iter()
        .collect::<Option<Vec<usize>>>()
        .ok_or_else(|| outside("a proxy without its constant"))?;
    let mut backend = BackendSide {
        parsed,
        lowered,
        names,
        problem,
        proxies,
        chains: rebuilt_chains(lowered, problem)?,
        variables: vec![None; problem.variables as usize],
        atoms: vec![None; problem.atoms.len()],
        nodes: vec![None; problem.nodes.len()],
        open: FxHashSet::default(),
        stack: Vec::new(),
        found: Vec::new(),
    };
    for variable in 0..problem.variables {
        backend.resolve(store, control, Item::Variable(variable))?;
    }
    if sources.len() != problem.assertions.len() {
        return Err(Unbound::Definitions);
    }
    let mut rows = Vec::new();
    let mut root_forms = vec![None; roots];
    let mut lemma_forms: Vec<Vec<Option<Id>>> = lemmas
        .iter()
        .map(|clauses| vec![None; clauses.len()])
        .collect();
    for (&source, &node) in sources.iter().zip(&problem.assertions) {
        if node >= problem.nodes.len() {
            return Err(outside(("assertion", node)));
        }
        backend.resolve(store, control, Item::Node(node))?;
        let form = backend.nodes[node].expect("resolved");
        let slot = match source {
            RowSource::Definition => {
                rows.push(form);
                continue;
            }
            RowSource::Root(position) => root_forms.get_mut(position),
            RowSource::Lemma { record, clause } => lemma_forms
                .get_mut(record)
                .and_then(|clauses| clauses.get_mut(clause)),
        }
        .ok_or_else(|| outside(("assertion source", source)))?;
        if slot.replace(form).is_some() {
            return Err(outside(("duplicate assertion source", source)));
        }
    }
    let mut definitions = backend.definitions(store)?;
    rows.sort_unstable();
    definitions.sort_unstable();
    if rows != definitions {
        return Err(Unbound::Definitions);
    }
    Ok(BackendForms {
        roots: root_forms,
        lemmas: lemma_forms,
    })
}

/// Binds the current source premises and rewritten roots to their searched backend; rewrite equivalence is separate.
pub(in crate::elaboration::real_syntax) fn bind_search_view(
    parsed: &Parsed,
    original: &Originals,
    rewritten: &Originals,
    lowered: &Lowered,
    problem: &Problem,
    control: &CheckControl,
) -> Result<(), Unbound> {
    control.poll().map_err(|_| Unbound::Stopped)?;
    let count = parsed.forms.len();
    for roots in [
        original.roots.len(),
        rewritten.roots.len(),
        lowered.original_roots.len(),
    ] {
        if roots != count {
            return Err(Unbound::Count {
                read: count,
                lowered: roots,
            });
        }
    }
    let mut store = Store::default();
    let original_roots = super::typed::roots(parsed, original, &mut store, control)?;
    let mut read_side = ReadSide::new(parsed);
    for (position, (form, original)) in parsed.forms.iter().zip(original_roots).enumerate() {
        if read_side.read(&mut store, control, form)? != Value::Form(original) {
            return Err(Unbound::Assertion(position));
        }
    }
    let rewritten_roots = super::typed::roots(parsed, rewritten, &mut store, control)?;
    let forms = backend_forms(
        parsed,
        &[],
        lowered,
        &rewritten.symbols,
        problem,
        &backend::sources(lowered),
        &mut store,
        control,
    )?;
    for (position, (expected, actual)) in rewritten_roots.into_iter().zip(forms.roots).enumerate() {
        if Some(expected) != actual {
            return Err(Unbound::Assertion(position));
        }
    }
    Ok(())
}
