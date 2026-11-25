use std::collections::BTreeMap;
#[cfg(test)]
use std::io::{Read, Write};

use super::signature::declare;
use super::term::prepare;
use super::*;
use crate::query::CheckLimits;
use crate::reader::{FormReader, ReadOutcome};

#[derive(Default, Debug)]
pub(super) struct Census {
    pub(super) assertions: usize,
    pub(super) nodes: usize,
    pub(super) uses: BTreeMap<&'static str, usize>,
    pub(super) status: String,
}

impl Census {
    fn graph(&mut self, graph: &Prepared) {
        self.nodes += graph.nodes.len();
        *self.uses.entry("let").or_default() += graph.binding_forms;
        for (&name, &count) in &graph.occurrences {
            *self.uses.entry(name).or_default() += count;
        }
    }
}

pub(super) fn command(
    form: Node<'_>,
    environment: &mut Environment,
    logic: &mut Logic,
    census: &mut Census,
    control: &CheckControl,
    budget: usize,
) -> Result<Option<Prepared>, Failure> {
    control.poll().map_err(Failure::Stopped)?;
    let items = list(form)?;
    arity(form, "command", 1, None, items.len())?;
    let name = atom(items[0]).ok_or_else(|| outside(items[0], spelling(items[0])))?;
    match name {
        "set-logic" => {
            arity(form, name, 2, Some(2), items.len())?;
            *logic = match identifier(items[1]) {
                Some("QF_DT") => Logic::Dt,
                Some("QF_UFDT") => Logic::UfDt,
                _ => return Err(outside(items[1], spelling(items[1])).into()),
            };
        }
        "set-info" => {
            if items.len() == 3 && atom(items[1]) == Some(":status") {
                census.status = spelling(items[2]).into();
            }
        }
        "set-option"
        | "check-sat"
        | "exit"
        | "get-model"
        | "get-value"
        | "get-info"
        | "get-option"
        | "get-assertions"
        | "get-proof"
        | "get-unsat-core"
        | "get-unsat-assumptions"
        | "echo" => {}
        "declare-sort" | "declare-datatype" | "declare-datatypes" | "declare-const"
        | "declare-fun" | "define-fun" => {
            let staged = declare(form, environment, *logic, control, budget)?;
            if staged.definitions.len() > environment.definitions.len() {
                census.graph(&staged.definitions.last().expect("new definition").body);
            }
            *environment = staged;
        }
        "assert" => {
            arity(form, name, 2, Some(2), items.len())?;
            let graph = prepare(items[1], environment, control, budget)?;
            same_sort(items[1], BOOL, graph.nodes[graph.root].sort)?;
            census.graph(&graph);
            census.assertions += 1;
            environment.sorts = graph.sorts.clone();
            return Ok(Some(graph));
        }
        _ => return Err(outside(items[0], name).into()),
    }
    Ok(None)
}

pub(super) fn source(text: &str) -> Result<(Environment, Vec<Prepared>, Census), Failure> {
    let mut reader = FormReader::new("datatype.smt2");
    reader.feed(text.as_bytes()).expect("source bytes");
    reader.finish();
    let control = CheckControl::new(&CheckLimits::default());
    let mut environment = Environment::default();
    let mut logic = Logic::UfDt;
    let mut census = Census::default();
    let mut graphs = Vec::new();
    while let ReadOutcome::Item(form) = reader.next_form().expect("read source") {
        if let Some(graph) = command(
            form,
            &mut environment,
            &mut logic,
            &mut census,
            &control,
            usize::MAX,
        )? {
            graphs.push(graph);
        }
    }
    Ok((environment, graphs, census))
}

#[cfg(test)]
fn signature_equal(
    left: &Environment,
    right: &Environment,
    control: &CheckControl,
    budget: usize,
) -> Result<bool, Failure> {
    if left.signature != right.signature
        || left.functions.len() != right.functions.len()
        || left.definitions.len() != right.definitions.len()
    {
        return Ok(false);
    }
    let render = |sort, environment: &Environment| {
        printer::sort(
            sort,
            &environment.sorts,
            &environment.signature,
            control,
            budget,
        )
    };
    for (left_fun, right_fun) in left.functions.iter().zip(&right.functions) {
        control.poll().map_err(Failure::Stopped)?;
        if left_fun.name != right_fun.name
            || left_fun.parameters.len() != right_fun.parameters.len()
            || render(left_fun.result, left)? != render(right_fun.result, right)?
        {
            return Ok(false);
        }
        for (&a, &b) in left_fun.parameters.iter().zip(&right_fun.parameters) {
            if render(a, left)? != render(b, right)? {
                return Ok(false);
            }
        }
    }
    for (left_def, right_def) in left.definitions.iter().zip(&right.definitions) {
        control.poll().map_err(Failure::Stopped)?;
        if left_def.name != right_def.name
            || left_def.parameters.len() != right_def.parameters.len()
            || render(left_def.body.nodes[left_def.body.root].sort, left)?
                != render(right_def.body.nodes[right_def.body.root].sort, right)?
        {
            return Ok(false);
        }
        for ((left_name, a), (right_name, b)) in
            left_def.parameters.iter().zip(&right_def.parameters)
        {
            if left_name != right_name || render(*a, left)? != render(*b, right)? {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

#[cfg(test)]
fn recursive(signature: &Signature) -> (usize, usize) {
    let mut count = 0;
    let mut mutual = 0;
    for group in &signature.groups {
        let first = group[0];
        let mut edges = vec![Vec::new(); group.len()];
        let mut reverse = edges.clone();
        for &head in group {
            for &constructor in &signature.heads[head].constructors {
                for field in &signature.constructors[constructor].fields {
                    for kind in &field.sort.nodes {
                        if let Type::Apply { head: target, .. } = kind {
                            if *target >= first && *target < first + group.len() {
                                edges[head - first].push(*target - first);
                                reverse[*target - first].push(head - first);
                            }
                        }
                    }
                }
            }
        }
        let mut seen = vec![false; group.len()];
        let mut order = Vec::new();
        for root in 0..group.len() {
            let mut pending = vec![(root, false)];
            while let Some((node, finish)) = pending.pop() {
                if finish {
                    order.push(node);
                    continue;
                }
                if std::mem::replace(&mut seen[node], true) {
                    continue;
                }
                pending.push((node, true));
                pending.extend(edges[node].iter().map(|&id| (id, false)));
            }
        }
        seen.fill(false);
        for root in order.into_iter().rev() {
            if seen[root] {
                continue;
            }
            let mut pending = vec![root];
            let mut members = Vec::new();
            while let Some(node) = pending.pop() {
                if std::mem::replace(&mut seen[node], true) {
                    continue;
                }
                members.push(node);
                pending.extend(&reverse[node]);
            }
            if members.len() > 1 {
                count += members.len();
                mutual += members.len();
            } else if edges[root].contains(&root) {
                count += 1;
            }
        }
    }
    (count, mutual)
}

#[test]
fn recursive_heads_and_mutual_components_are_distinct() {
    let plain = source("(declare-datatypes ((A 0)(B 0)) (((az)(a (s A))) ((bz)(b (t B)))))")
        .unwrap()
        .0;
    assert_eq!(recursive(&plain.signature), (2, 0));
    let mutual = source("(declare-datatypes ((A 0)(B 0)) (((az)(a (s B))) ((bz)(b (t A)))))")
        .unwrap()
        .0;
    assert_eq!(recursive(&mutual.signature), (2, 2));
}

#[cfg(test)]
fn file(
    path: &str,
    census: &mut Census,
    environment: &mut Environment,
    budget: usize,
    printed: Option<&str>,
) -> Result<(), String> {
    let mut input = std::fs::File::open(path).map_err(|e| e.to_string())?;
    let mut reader = FormReader::new(path);
    let control = CheckControl::new(&CheckLimits::default());
    let mut logic = Logic::UfDt;
    let mut buffer = vec![0; 64 * 1024];
    let mut assertions = Vec::new();
    loop {
        match reader.next_form().map_err(|e| format!("READER {e:?}"))? {
            ReadOutcome::Item(form) => {
                if let Some(graph) =
                    command(form, environment, &mut logic, census, &control, budget)
                        .map_err(|e| format!("{e:?}"))?
                {
                    if printed.is_some() {
                        assertions.push(
                            printer::print(&graph, environment, &control, budget)
                                .map_err(|e| format!("{e:?}"))?,
                        );
                    }
                }
            }
            ReadOutcome::Eof => break,
            ReadOutcome::NeedMore => {
                let n = input.read(&mut buffer).map_err(|e| e.to_string())?;
                if n == 0 {
                    reader.finish();
                } else {
                    reader
                        .feed(&buffer[..n])
                        .map_err(|e| format!("READER {e:?}"))?;
                }
            }
        }
    }
    if let Some(path) = printed {
        let signature =
            printer::signature(environment, &control, budget).map_err(|e| format!("{e:?}"))?;
        let (again, _, _) = source(&signature).map_err(|e| format!("{e:?}"))?;
        if !signature_equal(environment, &again, &control, budget).map_err(|e| format!("{e:?}"))? {
            return Err("signature round trip differs".into());
        }
        let mut output = std::fs::File::create(path).map_err(|e| e.to_string())?;
        writeln!(
            output,
            "(set-logic {})\n{signature}",
            if logic == Logic::Dt {
                "QF_DT"
            } else {
                "QF_UFDT"
            }
        )
        .map_err(|e| e.to_string())?;
        for assertion in assertions {
            writeln!(output, "(assert {assertion})").map_err(|e| e.to_string())?;
        }
        writeln!(output, "(check-sat)").map_err(|e| e.to_string())?;
    }
    Ok(())
}

#[test]
#[ignore]
fn whole_file_sample() {
    let paths = std::env::var("DT_TEXT_PATHS").expect("path list");
    let output = std::env::var("DT_TEXT_OUTPUT").expect("output path");
    let printed = std::env::var("DT_TEXT_PRINTED_FILE").ok();
    let budget = std::env::var("DT_TEXT_NODE_BUDGET")
        .ok()
        .map(|n| n.parse().unwrap())
        .unwrap_or(usize::MAX);
    let mut output = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(output)
        .unwrap();
    for path in std::fs::read_to_string(paths).unwrap().lines() {
        let mut census = Census::default();
        let mut environment = Environment::default();
        let result = file(
            path,
            &mut census,
            &mut environment,
            budget,
            printed.as_deref(),
        );
        let (status, detail) = match result {
            Ok(()) => ("READ", String::new()),
            Err(detail) => ("REFUSED", detail.replace(['\t', '\n'], " ")),
        };
        let signature = &environment.signature;
        let (rec, mutual) = recursive(signature);
        census
            .uses
            .insert("file mutual recursion", usize::from(mutual > 0));
        census.uses.insert(
            "file only enumerations and records",
            usize::from(
                !signature.heads.is_empty()
                    && rec == 0
                    && signature.heads.iter().all(|head| {
                        head.constructors.len() == 1
                            || head
                                .constructors
                                .iter()
                                .all(|&id| signature.constructors[id].fields.is_empty())
                    }),
            ),
        );
        let uses = census
            .uses
            .iter()
            .map(|(name, n)| format!("{name}:{n}"))
            .collect::<Vec<_>>()
            .join(";");
        writeln!(output,"{path}\t{status}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{rec}\t{}\t{}\t{}\t{}\t{}\t{}\t{uses}\t{detail}",
            signature.groups.len(),signature.heads.len(),signature.heads.iter().filter(|h|!h.parameters.is_empty()).count(),signature.groups.iter().map(Vec::len).max().unwrap_or(0),signature.constructors.len(),signature.constructors.iter().map(|c|c.fields.len()).sum::<usize>(),signature.heads.iter().filter(|h|h.constructors.iter().all(|&id|signature.constructors[id].fields.is_empty())).count(),signature.heads.iter().filter(|h|h.constructors.len()==1).count(),environment.functions.len(),signature.declared_sorts.len(),census.assertions,census.nodes,census.status).unwrap();
        output.flush().unwrap();
    }
}

#[test]
#[ignore]
fn print_sample() {
    let input = std::env::var("DT_TEXT_TERMS").expect("input path");
    let output = std::env::var("DT_TEXT_PRINTED").expect("output path");
    let control = CheckControl::new(&CheckLimits::default());
    let mut output = std::fs::File::create(output).unwrap();
    for line in std::fs::read_to_string(input).unwrap().lines() {
        let (prefix, text) = line.split_once('\t').unwrap();
        let (environment, _, _) = source(prefix).unwrap();
        let mut reader = FormReader::new("term.smt2");
        reader.feed(text.as_bytes()).unwrap();
        reader.finish();
        let ReadOutcome::Item(form) = reader.next_form().unwrap() else {
            panic!("term")
        };
        match prepare(form, &environment, &control, usize::MAX) {
            Ok(graph) => writeln!(
                output,
                "OK\t{}\t{}",
                printer::sort(
                    graph.nodes[graph.root].sort,
                    &graph.sorts,
                    &environment.signature,
                    &control,
                    usize::MAX
                )
                .unwrap(),
                printer::print(&graph, &environment, &control, usize::MAX).unwrap()
            )
            .unwrap(),
            Err(error) => writeln!(output, "ERROR\t{error:?}").unwrap(),
        }
    }
}

#[test]
#[ignore]
fn signature_sample() {
    let input = std::env::var("DT_TEXT_SIGNATURES").expect("input path");
    let output = std::env::var("DT_TEXT_SIGNATURES_PRINTED").expect("output path");
    let control = CheckControl::new(&CheckLimits::default());
    let mut output = std::fs::File::create(output).unwrap();
    let mut count = 0;
    let mut groups = 0;
    for line in std::fs::read_to_string(input).unwrap().lines() {
        let (environment, _, _) = source(line).unwrap();
        let printed = printer::signature(&environment, &control, usize::MAX).unwrap();
        let again = source(&printed).unwrap().0;
        assert!(signature_equal(&environment, &again, &control, usize::MAX).unwrap());
        count += 1;
        groups += environment.signature.groups.len();
        writeln!(output, "{}", printed.replace('\n', " ")).unwrap();
    }
    println!("signatures {count}; declaration groups {groups}");
}
