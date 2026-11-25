use super::*;
use crate::certify::ufla::{self as kernel, LemmaRecord, LemmaTerms};

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Kind {
    Number(Rational),
    Variable(String),
    Operation(Op),
    Function(String),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
struct Node {
    kind: Kind,
    sort: Ty,
    arguments: Vec<u32>,
}

#[derive(Default)]
struct Dag {
    nodes: Vec<Node>,
    ids: HashMap<Node, u32>,
    expressions: HashMap<Expression, u32>,
}

impl Dag {
    fn intern(&mut self, node: Node) -> u32 {
        if let Some(&id) = self.ids.get(&node) {
            return id;
        }
        let id = self.nodes.len() as u32;
        self.ids.insert(node.clone(), id);
        self.nodes.push(node);
        id
    }

    fn capture(
        &mut self,
        expression: &Expression,
        control: &CheckControl,
        depth: usize,
    ) -> Result<u32, String> {
        tick(control, depth)?;
        if self.nodes.len() >= NODE_BUDGET {
            return Err("purification node budget".into());
        }
        let (kind, sort, children) = match expression {
            Expression::Number(value, sort) => {
                number(value.clone(), *sort)?;
                (Kind::Number(value.clone()), *sort, &[][..])
            }
            Expression::Variable(name, sort) => (Kind::Variable(name.clone()), *sort, &[][..]),
            Expression::Application(op, sort, arguments) => {
                application(*op, *sort, arguments.clone())?;
                (Kind::Operation(*op), *sort, arguments.as_slice())
            }
            Expression::Function(id, sort, arguments) => {
                if arguments.iter().any(|arg| arg.sort() == Ty::Boolean) {
                    return Err("Boolean UF argument".into());
                }
                (
                    Kind::Function(format!("f{id}")),
                    *sort,
                    arguments.as_slice(),
                )
            }
            Expression::Bound(..) | Expression::Quantifier(..) => {
                return Err("open purification term".into());
            }
        };
        let arguments = children
            .iter()
            .map(|child| self.capture(child, control, depth + 1))
            .collect::<Result<Vec<_>, _>>()?;
        let id = self.intern(Node {
            kind,
            sort,
            arguments,
        });
        self.expressions.insert(expression.clone(), id);
        Ok(id)
    }

    fn operation(&mut self, op: Op, sort: Ty, arguments: Vec<u32>) -> u32 {
        self.intern(Node {
            kind: Kind::Operation(op),
            sort,
            arguments,
        })
    }

    fn congruence(&mut self, control: &CheckControl) -> Result<Vec<Vec<u32>>, String> {
        let mut groups: HashMap<String, Vec<u32>> = HashMap::new();
        let mut records = Vec::new();
        let mut clauses = Vec::new();
        let mut result = Vec::new();
        let mut witnesses = kernel::Witnesses::default();
        let applications = self.nodes.len();
        for id in 0..applications as u32 {
            tick(control, 0)?;
            let Kind::Function(name) = &self.nodes[id as usize].kind else {
                continue;
            };
            let previous = groups.entry(name.clone()).or_default();
            for &other in previous.iter() {
                tick(control, 0)?;
                if records.len() >= super::super::INSTANCE_LIMIT || self.nodes.len() >= NODE_BUDGET
                {
                    return Err("congruence work budget".into());
                }
                let record = LemmaRecord::Congruence {
                    first: other,
                    second: id,
                };
                let derived = kernel::derive(self, &mut witnesses, record)
                    .map_err(|e| format!("congruence derivation: {e:?}"))?;
                clauses.extend_from_slice(&derived);
                result.push(derived);
                records.push(record);
            }
            previous.push(id);
        }
        kernel::admit(self, &records, &clauses)
            .map_err(|e| format!("congruence admission: {e:?}"))?;
        Ok(result)
    }

    fn target(
        &self,
        id: u32,
        integer: bool,
        control: &CheckControl,
        depth: usize,
    ) -> Result<Expression, String> {
        tick(control, depth)?;
        let node = self
            .nodes
            .get(id as usize)
            .ok_or("unknown purification node")?;
        let sort = target_sort(node.sort, integer);
        match &node.kind {
            Kind::Number(value) => number(value.clone(), node.sort),
            Kind::Variable(_) | Kind::Function(_) => {
                Ok(Expression::Variable(format!("a{id}"), sort))
            }
            Kind::Operation(op) => {
                let arguments = node
                    .arguments
                    .iter()
                    .map(|&arg| self.target(arg, integer, control, depth + 1))
                    .collect::<Result<Vec<_>, _>>()?;
                application(*op, sort, arguments)
            }
        }
    }
}

fn target_sort(sort: Ty, integer: bool) -> Ty {
    match sort {
        Ty::Uninterpreted(_) if integer => Ty::Integer,
        Ty::Uninterpreted(_) => Ty::Real,
        sort => sort,
    }
}

fn code_sort(
    expression: &Expression,
    codes: &HashMap<String, Ty>,
    control: &CheckControl,
    depth: usize,
) -> Result<Ty, String> {
    tick(control, depth)?;
    match expression {
        Expression::Number(value, sort) => number(value.clone(), *sort).map(|_| *sort),
        Expression::Variable(name, sort) => Ok(codes.get(name).copied().unwrap_or(*sort)),
        Expression::Application(op, sort, arguments) => {
            let arguments = arguments
                .iter()
                .map(|arg| {
                    code_sort(arg, codes, control, depth + 1)
                        .map(|sort| Expression::Variable(String::new(), sort))
                })
                .collect::<Result<Vec<_>, _>>()?;
            let result = if *op == Op::Ite {
                arguments.get(1).ok_or("coded ite arity")?.sort()
            } else {
                *sort
            };
            application(*op, result, arguments).map(|expression| expression.sort())
        }
        Expression::Function(..) | Expression::Bound(..) | Expression::Quantifier(..) => {
            Err("unbound coded term".into())
        }
    }
}

fn check_codes(
    source: &str,
    codes: &HashMap<String, Ty>,
    integer: bool,
    control: &CheckControl,
) -> Result<(), String> {
    let parsed = pipe::read_integer(
        &mut source.as_bytes(),
        control,
        if integer {
            RealSyntaxLogic::QfLia
        } else {
            RealSyntaxLogic::QfLra
        },
    )
    .map_err(|e| format!("coded text reader: {e:?}"))?;
    for form in parsed.forms() {
        let syntax = Syntax::from_tree(form);
        let RealSyntaxOutcome::Prepared(graph) =
            prepare_quantified(syntax.root(), parsed.environment(), control, NODE_BUDGET)
        else {
            return Err("coded text preparation".into());
        };
        let expression = prepared(
            &graph,
            graph.root,
            &[],
            0,
            &|index| {
                parsed
                    .environment()
                    .symbols
                    .get(index)
                    .map(|symbol| symbol.name.to_string())
                    .ok_or_else(|| "coded text symbol".into())
            },
            control,
            0,
        )?;
        if code_sort(&expression, codes, control, 0)? != Ty::Boolean {
            return Err("coded text root sort".into());
        }
    }
    Ok(())
}

impl LemmaTerms for Dag {
    fn application(&self, term: u32) -> Option<(&str, &[u32])> {
        let node = self.nodes.get(term as usize)?;
        match &node.kind {
            Kind::Function(name) => Some((name, &node.arguments)),
            _ => None,
        }
    }

    fn is_boolean(&self, term: u32) -> bool {
        self.nodes[term as usize].sort == Ty::Boolean
    }

    fn equality(&mut self, left: u32, right: u32) -> u32 {
        let arguments = if left <= right {
            vec![left, right]
        } else {
            vec![right, left]
        };
        self.operation(Op::Equal, Ty::Boolean, arguments)
    }

    fn implication(&mut self, premises: Vec<u32>, conclusion: u32) -> u32 {
        if premises.is_empty() {
            return conclusion;
        }
        let premise = if premises.len() == 1 {
            premises[0]
        } else {
            self.operation(Op::And, Ty::Boolean, premises)
        };
        self.operation(Op::Implies, Ty::Boolean, vec![premise, conclusion])
    }

    fn negation(&mut self, term: u32) -> u32 {
        self.operation(Op::Not, Ty::Boolean, vec![term])
    }
    fn store(&self, _: u32) -> Option<(u32, u32, u32)> {
        None
    }
    fn select(&self, _: u32) -> Option<(u32, u32)> {
        None
    }
    fn is_array(&self, _: u32) -> bool {
        false
    }
    fn read(&mut self, _: u32, _: u32) -> u32 {
        unreachable!("scalar congruence has no array read")
    }
    fn witness(&mut self, _: u32) -> u32 {
        unreachable!("scalar congruence has no array witness")
    }
    fn witnesses_in(&self, _: u32) -> Vec<u32> {
        Vec::new()
    }
}

pub(super) fn prepare(
    roots: &[Expression],
    integer: bool,
    control: &CheckControl,
) -> Result<String, String> {
    Ok(prepare_query(roots, &[], integer, control)?.source)
}

pub(super) struct Prepared {
    pub(super) source: String,
    pub(super) values: HashMap<Expression, String>,
    expected: Vec<Expression>,
    declarations: HashMap<String, Ty>,
    codes: HashMap<String, Ty>,
    integer: bool,
}

impl Prepared {
    pub(super) fn bind(&self, control: &CheckControl) -> Result<(), String> {
        bind_ground(&self.source, self.integer, &self.expected, control)?;
        check_codes(&self.source, &self.codes, self.integer, control)?;
        let parsed = pipe::read_integer(
            &mut self.source.as_bytes(),
            control,
            if self.integer {
                RealSyntaxLogic::QfLia
            } else {
                RealSyntaxLogic::QfLra
            },
        )
        .map_err(|e| format!("purification declarations: {e:?}"))?;
        if parsed.environment().symbols.len() != self.declarations.len()
            || parsed.environment().symbols.iter().any(|symbol| {
                !symbol.arg_sorts.is_empty()
                    || self.declarations.get(symbol.name.as_ref()) != Some(&symbol.result_sort)
            })
        {
            return Err("purification declaration mismatch".into());
        }
        Ok(())
    }
}

fn capture_query(
    roots: &[Expression],
    probes: &[Expression],
    control: &CheckControl,
) -> Result<(Dag, Vec<u32>), String> {
    let mut dag = Dag::default();
    let roots = roots
        .iter()
        .map(|root| {
            if root.sort() != Ty::Boolean {
                return Err("non-Boolean purification root".into());
            }
            dag.capture(root, control, 0)
        })
        .collect::<Result<Vec<_>, String>>()?;
    for probe in probes {
        dag.capture(probe, control, 0)?;
    }
    Ok((dag, roots))
}

pub(super) fn prepare_query(
    roots: &[Expression],
    probes: &[Expression],
    integer: bool,
    control: &CheckControl,
) -> Result<Prepared, String> {
    let (mut dag, roots) = capture_query(roots, probes, control)?;
    let lemmas = dag.congruence(control)?;
    prepare_dag(&dag, &roots, &lemmas, integer, control)
}

fn prepare_dag(
    dag: &Dag,
    roots: &[u32],
    lemmas: &[Vec<u32>],
    integer: bool,
    control: &CheckControl,
) -> Result<Prepared, String> {
    let mut codes = HashMap::new();
    let mut declarations = HashMap::new();
    let mut source = format!(
        "(set-logic {})\n",
        if integer { "QF_LIA" } else { "QF_LRA" }
    );
    for (id, node) in dag.nodes.iter().enumerate() {
        let sort = target_sort(node.sort, integer);
        if sort == if integer { Ty::Real } else { Ty::Integer } {
            return Err("mixed arithmetic purification".into());
        }
        if matches!(node.kind, Kind::Variable(_) | Kind::Function(_)) {
            declarations.insert(format!("a{id}"), sort);
            if matches!(node.sort, Ty::Uninterpreted(_)) {
                codes.insert(format!("a{id}"), node.sort);
            }
            source.push_str(&format!("(declare-const a{id} {})\n", sort_name(sort)?));
        }
    }
    let expected = roots
        .iter()
        .chain(lemmas.iter().flatten())
        .map(|&id| dag.target(id, integer, control, 0))
        .collect::<Result<Vec<_>, _>>()?;
    for root in &expected {
        source.push_str(&format!("(assert {})\n", root.print()?));
    }
    source.push_str("(check-sat)\n");
    let values = dag
        .expressions
        .iter()
        .filter(|(_, id)| {
            matches!(
                dag.nodes[**id as usize].kind,
                Kind::Variable(_) | Kind::Function(_)
            )
        })
        .map(|(expression, &id)| (expression.clone(), format!("a{id}")))
        .collect();
    let prepared = Prepared {
        source,
        values,
        expected,
        declarations,
        codes,
        integer,
    };
    prepared.bind(control)?;
    Ok(prepared)
}

fn observation_forms(
    text: &str,
    control: &CheckControl,
) -> Result<Vec<crate::reader::SExpr>, String> {
    let mut reader = SExprReader::new("congruence observations");
    reader.feed(text.as_bytes()).map_err(|e| format!("{e:?}"))?;
    reader.finish();
    let mut forms = Vec::new();
    loop {
        tick(control, 0)?;
        match reader.next_form().map_err(|e| format!("{e:?}"))? {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => return Ok(forms),
            ReadOutcome::NeedMore => return Err("unfinished congruence observation".into()),
        }
    }
}

type Signature = (String, Ty, Vec<(Ty, u32)>);

struct Classes {
    parent: Vec<u32>,
    size: Vec<usize>,
}

impl Classes {
    fn new(count: usize) -> Self {
        Self {
            parent: (0..count as u32).collect(),
            size: vec![1; count],
        }
    }

    fn find(&mut self, mut id: u32) -> u32 {
        while self.parent[id as usize] != id {
            let parent = self.parent[id as usize];
            self.parent[id as usize] = self.parent[parent as usize];
            id = self.parent[id as usize];
        }
        id
    }

    fn join(&mut self, first: u32, second: u32) -> Option<(u32, u32)> {
        let mut first = self.find(first);
        let mut second = self.find(second);
        if first == second {
            return None;
        }
        if self.size[first as usize] < self.size[second as usize] {
            std::mem::swap(&mut first, &mut second);
        }
        self.parent[second as usize] = first;
        self.size[first as usize] += self.size[second as usize];
        Some((first, second))
    }
}

pub(super) struct Refinement {
    dag: Dag,
    roots: Vec<u32>,
    integer: bool,
    applications: Vec<u32>,
    observations: Vec<u32>,
    terms: crate::reader::SExpr,
    declarations: Vec<crate::reader::SExpr>,
    records: Vec<LemmaRecord>,
    lemmas: Vec<Vec<u32>>,
    seen: std::collections::HashSet<(u32, u32)>,
}

impl Refinement {
    fn new(
        dag: Dag,
        roots: Vec<u32>,
        integer: bool,
        prepared: &Prepared,
        control: &CheckControl,
    ) -> Result<Self, String> {
        let applications = dag
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(id, node)| matches!(node.kind, Kind::Function(_)).then_some(id as u32))
            .collect::<Vec<_>>();
        let mut observations = Vec::new();
        for &id in &applications {
            tick(control, 0)?;
            observations.push(id);
            observations.extend_from_slice(&dag.nodes[id as usize].arguments);
        }
        observations.sort_unstable();
        observations.dedup();
        let mut text = String::from("(");
        for &id in &observations {
            tick(control, 0)?;
            text.push_str(&dag.target(id, integer, control, 0)?.print()?);
            text.push(' ');
        }
        text.push(')');
        let mut forms = observation_forms(&text, control)?;
        let terms = forms.pop().ok_or("missing congruence observations")?;
        if !forms.is_empty() {
            return Err("extra congruence observations".into());
        }
        let mut source = String::new();
        let mut declarations = prepared.declarations.iter().collect::<Vec<_>>();
        declarations.sort_unstable_by(|left, right| left.0.cmp(right.0));
        for (name, &sort) in declarations {
            tick(control, 0)?;
            source.push_str(&format!("(declare-const {name} {})\n", sort_name(sort)?));
        }
        Ok(Self {
            dag,
            roots,
            integer,
            applications,
            observations,
            terms,
            declarations: observation_forms(&source, control)?,
            records: Vec::new(),
            lemmas: Vec::new(),
            seen: std::collections::HashSet::new(),
        })
    }

    fn signature(
        &self,
        id: u32,
        classes: &mut Classes,
        control: &CheckControl,
    ) -> Result<Signature, String> {
        let node = &self.dag.nodes[id as usize];
        let Kind::Function(name) = &node.kind else {
            return Err("congruence application identity".into());
        };
        let mut arguments = Vec::new();
        for &argument in &node.arguments {
            tick(control, 0)?;
            arguments.push((
                self.dag.nodes[argument as usize].sort,
                classes.find(argument),
            ));
        }
        Ok((name.clone(), node.sort, arguments))
    }

    fn seed(&mut self, control: &CheckControl) -> Result<(), String> {
        let count = self.dag.nodes.len();
        let mut classes = Classes::new(count);
        let mut pending = self.roots.clone();
        let mut visited = std::collections::HashSet::new();
        while let Some(id) = pending.pop() {
            tick(control, 0)?;
            if !visited.insert(id) {
                continue;
            }
            let node = &self.dag.nodes[id as usize];
            match node.kind {
                Kind::Operation(Op::And) => pending.extend_from_slice(&node.arguments),
                Kind::Operation(Op::Equal) => {
                    if let Some((&first, rest)) = node.arguments.split_first() {
                        for &second in rest {
                            tick(control, 0)?;
                            if self.dag.nodes[first as usize].sort
                                == self.dag.nodes[second as usize].sort
                            {
                                classes.join(first, second);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        let mut uses = vec![Vec::new(); count];
        for &id in &self.applications {
            for &argument in &self.dag.nodes[id as usize].arguments {
                tick(control, 0)?;
                uses[classes.find(argument) as usize].push(id);
            }
        }
        let mut pending = std::collections::VecDeque::from(self.applications.clone());
        let mut queued = vec![false; count];
        for &id in &self.applications {
            queued[id as usize] = true;
        }
        let mut signatures = HashMap::<Signature, u32>::new();
        while let Some(id) = pending.pop_front() {
            tick(control, 0)?;
            queued[id as usize] = false;
            let key = self.signature(id, &mut classes, control)?;
            let first = signatures.get(&key).copied();
            let Some(first) = first else {
                signatures.insert(key, id);
                continue;
            };
            if self.signature(first, &mut classes, control)? != key {
                signatures.insert(key, id);
                continue;
            }
            if classes.find(first) == classes.find(id) {
                continue;
            }
            let pair = (first.min(id), first.max(id));
            if !self.seen.contains(&pair) {
                if self.records.len() == super::super::INSTANCE_LIMIT {
                    break;
                }
                self.add_pairs(vec![pair], control)?;
            }
            if let Some((winner, loser)) = classes.join(first, id) {
                let moved = std::mem::take(&mut uses[loser as usize]);
                for &parent in &moved {
                    tick(control, 0)?;
                    if !queued[parent as usize] {
                        queued[parent as usize] = true;
                        pending.push_back(parent);
                    }
                }
                uses[winner as usize].extend(moved);
            }
        }
        Ok(())
    }

    pub(super) fn prepare(&mut self, control: &CheckControl) -> Result<Prepared, String> {
        tick(control, 0)?;
        let clauses = self.lemmas.iter().flatten().copied().collect::<Vec<_>>();
        kernel::admit(&mut self.dag, &self.records, &clauses)
            .map_err(|e| format!("congruence admission: {e:?}"))?;
        prepare_dag(&self.dag, &self.roots, &self.lemmas, self.integer, control)
    }

    pub(super) fn extend(
        &mut self,
        model: &ScriptModel,
        control: &CheckControl,
    ) -> Result<bool, String> {
        tick(control, 0)?;
        let values = {
            let syntax = Syntax::from_tree(&self.terms);
            let NodeKind::List(terms) = syntax.root().kind() else {
                return Err("malformed congruence observations".into());
            };
            let terms = terms.iter().collect::<Vec<_>>();
            let commands = self.declarations.iter().collect::<Vec<_>>();
            crate::script_route::scalar_model_values(
                &commands,
                &model.text(),
                &terms,
                !self.integer,
                control,
            )?
        };
        if values.len() != self.observations.len() {
            return Err("missing congruence model values".into());
        }
        let values = self
            .observations
            .iter()
            .copied()
            .zip(values.iter())
            .collect::<HashMap<_, _>>();
        type Key = (String, Vec<(Ty, String)>);
        type Row = (u32, Ty, String);
        let mut groups = HashMap::<Key, Row>::new();
        let mut pairs = Vec::new();
        for &id in &self.applications {
            tick(control, 0)?;
            let node = &self.dag.nodes[id as usize];
            let Kind::Function(name) = &node.kind else {
                return Err("congruence application identity".into());
            };
            let key = node
                .arguments
                .iter()
                .map(|&arg| {
                    values
                        .get(&arg)
                        .map(|value| (self.dag.nodes[arg as usize].sort, (*value).clone()))
                        .ok_or_else(|| "missing congruence argument value".to_owned())
                })
                .collect::<Result<Vec<_>, _>>()?;
            let value = values.get(&id).ok_or("missing congruence result value")?;
            match groups.entry((name.clone(), key)) {
                std::collections::hash_map::Entry::Vacant(entry) => {
                    entry.insert((id, node.sort, (*value).clone()));
                }
                std::collections::hash_map::Entry::Occupied(entry) => {
                    let (first, sort, result) = entry.get();
                    if *sort != node.sort || result != *value {
                        let pair = (*first, id);
                        if self.seen.contains(&pair) {
                            return Err("unresolved checked congruence".into());
                        }
                        pairs.push(pair);
                    }
                }
            }
        }
        if pairs.is_empty() {
            return Ok(false);
        }
        self.add_pairs(pairs, control)
    }

    fn add_pairs(
        &mut self,
        pairs: Vec<(u32, u32)>,
        control: &CheckControl,
    ) -> Result<bool, String> {
        let mut witnesses = kernel::Witnesses::default();
        let mut added = false;
        for (first, second) in pairs {
            tick(control, 0)?;
            let (first, second) = (first.min(second), first.max(second));
            if self.seen.contains(&(first, second)) {
                continue;
            }
            if self.records.len() >= super::super::INSTANCE_LIMIT {
                if added {
                    break;
                }
                return Err("congruence work budget".into());
            }
            if self.dag.nodes.len() >= NODE_BUDGET {
                return Err("congruence work budget".into());
            }
            let record = LemmaRecord::Congruence { first, second };
            let derived = kernel::derive(&mut self.dag, &mut witnesses, record)
                .map_err(|e| format!("congruence derivation: {e:?}"))?;
            if self.dag.nodes.len() > NODE_BUDGET {
                return Err("congruence work budget".into());
            }
            self.records.push(record);
            self.lemmas.push(derived);
            self.seen.insert((first, second));
            added = true;
        }
        Ok(added)
    }
}

pub(super) fn prepare_refining(
    roots: &[Expression],
    probes: &[Expression],
    integer: bool,
    control: &CheckControl,
) -> Result<(Prepared, Option<Refinement>), String> {
    let (mut dag, roots) = capture_query(roots, probes, control)?;
    let mut groups = HashMap::<String, usize>::new();
    let mut pairs = 0usize;
    for node in &dag.nodes {
        tick(control, 0)?;
        if let Kind::Function(name) = &node.kind {
            let count = groups.entry(name.clone()).or_default();
            pairs = pairs.saturating_add(*count);
            *count += 1;
        }
    }
    if pairs <= super::super::INSTANCE_LIMIT {
        let lemmas = dag.congruence(control)?;
        return prepare_dag(&dag, &roots, &lemmas, integer, control).map(|p| (p, None));
    }
    let prepared = prepare_dag(&dag, &roots, &[], integer, control)?;
    let mut refinement = Refinement::new(dag, roots, integer, &prepared, control)?;
    refinement.seed(control)?;
    let prepared = refinement.prepare(control)?;
    Ok((prepared, Some(refinement)))
}

#[cfg(test)]
#[path = "adapter_tests.rs"]
mod tests;
