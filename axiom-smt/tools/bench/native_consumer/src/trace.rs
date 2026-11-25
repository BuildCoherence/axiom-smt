use std::collections::{HashMap, HashSet};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TermRow {
    pub id: usize,
    pub operator: String,
    pub sort: usize,
    pub arguments: Vec<usize>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OpRow {
    pub ordinal: usize,
    pub kind: String,
    pub start: usize,
    pub end: usize,
    pub source_id: Option<usize>,
    pub raw_before: u64,
    pub raw_after: u64,
    pub native_before: u64,
    pub native_after: u64,
    pub data: String,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BindingOrigin {
    pub id: usize,
    pub name_start: usize,
    pub name_end: usize,
    pub value_start: usize,
    pub value_end: usize,
    pub scope_start: usize,
    pub scope_end: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OriginRow {
    pub operation: usize,
    pub ordinal: usize,
    pub root: usize,
    pub start: usize,
    pub end: usize,
    pub expansions: Vec<(usize, usize, usize)>,
    pub bindings: Vec<BindingOrigin>,
    pub substitutions: Vec<(usize, usize, usize)>,
}

#[derive(Clone, Debug, Default)]
pub struct Trace {
    pub sorts: Vec<(usize, String)>,
    pub declarations: Vec<(usize, String, Vec<usize>, usize)>,
    pub definitions: Vec<(usize, String, Vec<usize>, usize, usize, usize)>,
    pub terms: Vec<TermRow>,
    pub operations: Vec<OpRow>,
    pub origins: Vec<OriginRow>,
    pub checks: usize,
}

fn list(items: &[usize]) -> String {
    items
        .iter()
        .map(usize::to_string)
        .collect::<Vec<_>>()
        .join(",")
}

pub fn hex(bytes: &[u8]) -> String {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(bytes.len() * 2);
    for &byte in bytes {
        out.push(char::from(DIGITS[usize::from(byte >> 4)]));
        out.push(char::from(DIGITS[usize::from(byte & 15)]));
    }
    out
}

pub fn unhex(value: &str) -> Result<Vec<u8>, String> {
    if !value.len().is_multiple_of(2) {
        return Err("odd hex length".into());
    }
    value
        .as_bytes()
        .chunks_exact(2)
        .map(|pair| {
            let digit = |byte: u8| match byte {
                b'0'..=b'9' => Some(byte - b'0'),
                b'a'..=b'f' => Some(byte - b'a' + 10),
                _ => None,
            };
            match (digit(pair[0]), digit(pair[1])) {
                (Some(high), Some(low)) => Ok((high << 4) | low),
                _ => Err("nonlowercase hex".into()),
            }
        })
        .collect()
}

fn parse_usize(value: &str) -> Result<usize, String> {
    value
        .parse()
        .map_err(|_| format!("invalid integer: {value}"))
}

fn parse_u64(value: &str) -> Result<u64, String> {
    value
        .parse()
        .map_err(|_| format!("invalid integer: {value}"))
}

fn parse_list(value: &str) -> Result<Vec<usize>, String> {
    if value.is_empty() {
        Ok(Vec::new())
    } else {
        value.split(',').map(parse_usize).collect()
    }
}

fn parse_assumption(value: &str) -> Result<(usize, bool, Vec<usize>), String> {
    let fields = value.split(':').collect::<Vec<_>>();
    if fields.len() != 3 || !matches!(fields[1], "0" | "1") {
        return Err("assumption data invalid".into());
    }
    let expansions = if fields[2].is_empty() {
        Vec::new()
    } else {
        fields[2]
            .split('+')
            .map(parse_usize)
            .collect::<Result<Vec<_>, _>>()?
    };
    Ok((parse_usize(fields[0])?, fields[1] == "1", expansions))
}

type ScopeFrame = (usize, Vec<(char, usize, String)>);

fn add_scope_member(scopes: &mut Vec<ScopeFrame>, depth: usize, member: (char, usize, String)) {
    if scopes
        .last()
        .is_none_or(|(last_depth, _)| *last_depth != depth)
    {
        scopes.push((depth, Vec::new()));
    }
    scopes
        .last_mut()
        .expect("base scope present")
        .1
        .push(member);
}

fn parse_name(value: &str) -> Result<String, String> {
    String::from_utf8(unhex(value)?).map_err(|_| "invalid UTF-8 name".into())
}

fn parse_triples(value: &str) -> Result<Vec<(usize, usize, usize)>, String> {
    if value.is_empty() {
        return Ok(Vec::new());
    }
    value
        .split(',')
        .map(|item| {
            let (id, span) = item.split_once('@').ok_or("invalid origin triple")?;
            let (start, end) = span.split_once(':').ok_or("invalid origin span")?;
            Ok((parse_usize(id)?, parse_usize(start)?, parse_usize(end)?))
        })
        .collect()
}

fn parse_bindings(value: &str) -> Result<Vec<BindingOrigin>, String> {
    if value.is_empty() {
        return Ok(Vec::new());
    }
    value
        .split(',')
        .map(|item| {
            let parts = item.split('@').collect::<Vec<_>>();
            if parts.len() != 4 {
                return Err("invalid origin binding".into());
            }
            let span = |text: &str| -> Result<(usize, usize), String> {
                let (start, end) = text.split_once(':').ok_or("invalid binding span")?;
                Ok((parse_usize(start)?, parse_usize(end)?))
            };
            let (name_start, name_end) = span(parts[1])?;
            let (value_start, value_end) = span(parts[2])?;
            let (scope_start, scope_end) = span(parts[3])?;
            Ok(BindingOrigin {
                id: parse_usize(parts[0])?,
                name_start,
                name_end,
                value_start,
                value_end,
                scope_start,
                scope_end,
            })
        })
        .collect()
}

fn triple_text(rows: &[(usize, usize, usize)]) -> String {
    rows.iter()
        .map(|(id, start, end)| format!("{id}@{start}:{end}"))
        .collect::<Vec<_>>()
        .join(",")
}

fn binding_text(rows: &[BindingOrigin]) -> String {
    rows.iter()
        .map(|row| {
            format!(
                "{}@{}:{}@{}:{}@{}:{}",
                row.id,
                row.name_start,
                row.name_end,
                row.value_start,
                row.value_end,
                row.scope_start,
                row.scope_end
            )
        })
        .collect::<Vec<_>>()
        .join(",")
}

fn term_refs_live(root: usize, terms: &[TermRow], live: &HashSet<usize>) -> Result<bool, String> {
    let mut pending = vec![root];
    let mut seen = HashSet::new();
    while let Some(id) = pending.pop() {
        if !seen.insert(id) {
            continue;
        }
        let term = terms.get(id).ok_or("unknown term reference")?;
        if let Some(reference) = term.operator.strip_prefix("apply:") {
            if !live.contains(&parse_usize(reference)?) {
                return Ok(false);
            }
        }
        pending.extend(term.arguments.iter().copied());
    }
    Ok(true)
}

impl Trace {
    pub fn parse(value: &str, source_len: usize) -> Result<Self, String> {
        let mut lines = value.lines();
        if lines.next() != Some("axiom-smt-native-trace\t1") {
            return Err("unsupported trace version".into());
        }
        let mut trace = Self::default();
        let mut ended = false;
        for line in lines {
            if ended {
                return Err("rows after trace end".into());
            }
            let fields = line.split('\t').collect::<Vec<_>>();
            match fields.as_slice() {
                ["sort", id, name] => trace.sorts.push((parse_usize(id)?, parse_name(name)?)),
                ["decl", id, name, args, result] => trace.declarations.push((
                    parse_usize(id)?,
                    parse_name(name)?,
                    parse_list(args)?,
                    parse_usize(result)?,
                )),
                ["definition", id, name, args, result, start, end] => trace.definitions.push((
                    parse_usize(id)?,
                    parse_name(name)?,
                    parse_list(args)?,
                    parse_usize(result)?,
                    parse_usize(start)?,
                    parse_usize(end)?,
                )),
                ["term", id, operator, sort, args] => trace.terms.push(TermRow {
                    id: parse_usize(id)?,
                    operator: (*operator).to_owned(),
                    sort: parse_usize(sort)?,
                    arguments: parse_list(args)?,
                }),
                ["op", ordinal, kind, start, end, source_id, raw_before, raw_after, native_before, native_after, data] => {
                    trace.operations.push(OpRow {
                        ordinal: parse_usize(ordinal)?,
                        kind: (*kind).to_owned(),
                        start: parse_usize(start)?,
                        end: parse_usize(end)?,
                        source_id: if *source_id == "-" {
                            None
                        } else {
                            Some(parse_usize(source_id)?)
                        },
                        raw_before: parse_u64(raw_before)?,
                        raw_after: parse_u64(raw_after)?,
                        native_before: parse_u64(native_before)?,
                        native_after: parse_u64(native_after)?,
                        data: (*data).to_owned(),
                    })
                }
                ["origin", operation, ordinal, root, start, end, expansions, bindings, substitutions] => {
                    trace.origins.push(OriginRow {
                        operation: parse_usize(operation)?,
                        ordinal: parse_usize(ordinal)?,
                        root: parse_usize(root)?,
                        start: parse_usize(start)?,
                        end: parse_usize(end)?,
                        expansions: parse_triples(expansions)?,
                        bindings: parse_bindings(bindings)?,
                        substitutions: parse_triples(substitutions)?,
                    })
                }
                ["end", operations, checks] => {
                    if parse_usize(operations)? != trace.operations.len() {
                        return Err("trace operation count differs".into());
                    }
                    trace.checks = parse_usize(checks)?;
                    ended = true;
                }
                _ => return Err("malformed trace row".into()),
            }
        }
        if !ended {
            return Err("trace end missing".into());
        }
        trace.validate(source_len)?;
        Ok(trace)
    }

    pub fn render(&self) -> String {
        let mut out = String::from("axiom-smt-native-trace\t1\n");
        for (id, name) in &self.sorts {
            out.push_str(&format!("sort\t{id}\t{}\n", hex(name.as_bytes())));
        }
        for (id, name, arguments, result) in &self.declarations {
            out.push_str(&format!(
                "decl\t{id}\t{}\t{}\t{result}\n",
                hex(name.as_bytes()),
                list(arguments)
            ));
        }
        for (id, name, parameters, result, start, end) in &self.definitions {
            out.push_str(&format!(
                "definition\t{id}\t{}\t{}\t{result}\t{start}\t{end}\n",
                hex(name.as_bytes()),
                list(parameters)
            ));
        }
        for term in &self.terms {
            out.push_str(&format!(
                "term\t{}\t{}\t{}\t{}\n",
                term.id,
                term.operator,
                term.sort,
                list(&term.arguments)
            ));
        }
        for op in &self.operations {
            out.push_str(&format!(
                "op\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                op.ordinal,
                op.kind,
                op.start,
                op.end,
                op.source_id.map_or("-".into(), |id| id.to_string()),
                op.raw_before,
                op.raw_after,
                op.native_before,
                op.native_after,
                op.data
            ));
        }
        for origin in &self.origins {
            out.push_str(&format!(
                "origin\t{}\t{}\t{}\t{}\t{}\t{}\t{}\t{}\n",
                origin.operation,
                origin.ordinal,
                origin.root,
                origin.start,
                origin.end,
                triple_text(&origin.expansions),
                binding_text(&origin.bindings),
                triple_text(&origin.substitutions)
            ));
        }
        out.push_str(&format!(
            "end\t{}\t{}\n",
            self.operations.len(),
            self.checks
        ));
        out
    }

    pub fn validate(&self, source_len: usize) -> Result<(), String> {
        let mut sorts = HashSet::from([0]);
        let mut declarations = HashMap::new();
        for (index, (id, name)) in self.sorts.iter().enumerate() {
            if *id != index + 1 || !sorts.insert(*id) || name.is_empty() {
                return Err("invalid sort identity".into());
            }
        }
        for (index, (id, name, args, result)) in self.declarations.iter().enumerate() {
            if *id != index + 1
                || declarations.insert(*id, (args, result)).is_some()
                || name.is_empty()
            {
                return Err("invalid declaration identity".into());
            }
            if !sorts.contains(result) || args.iter().any(|arg| !sorts.contains(arg)) {
                return Err("declaration references unknown sort".into());
            }
        }
        let mut terms = Vec::new();
        for term in &self.terms {
            if term.id != terms.len() || !sorts.contains(&term.sort) {
                return Err("term identity or sort reference is invalid".into());
            }
            if term.arguments.iter().any(|id| *id >= term.id) {
                return Err("term order or child reference is invalid".into());
            }
            if let Some(id) = term.operator.strip_prefix("apply:") {
                let id = id.parse::<usize>().map_err(|_| "invalid apply reference")?;
                let (args, result) = declarations.get(&id).ok_or("unknown apply declaration")?;
                if term.arguments.len() != args.len() || term.sort != **result {
                    return Err("apply signature mismatch".into());
                }
                for (child, expected) in term.arguments.iter().zip(args.iter()) {
                    if terms[*child] != *expected {
                        return Err("apply argument sort mismatch".into());
                    }
                }
            } else {
                let child_sorts = term
                    .arguments
                    .iter()
                    .map(|id| terms[*id])
                    .collect::<Vec<_>>();
                let valid = match term.operator.as_str() {
                    "bool:0" | "bool:1" => term.arguments.is_empty() && term.sort == 0,
                    "equal" => {
                        child_sorts.len() == 2 && child_sorts[0] == child_sorts[1] && term.sort == 0
                    }
                    "distinct" => {
                        child_sorts.len() >= 2
                            && child_sorts.iter().all(|sort| *sort == child_sorts[0])
                            && term.sort == 0
                    }
                    "not" => child_sorts == [0] && term.sort == 0,
                    "and" | "or" => {
                        child_sorts.len() >= 2
                            && child_sorts.iter().all(|sort| *sort == 0)
                            && term.sort == 0
                    }
                    "implies" | "xor" => child_sorts == [0, 0] && term.sort == 0,
                    "ite" => {
                        child_sorts.len() == 3
                            && child_sorts[0] == 0
                            && child_sorts[1] == child_sorts[2]
                            && term.sort == child_sorts[1]
                    }
                    _ => false,
                };
                if !valid {
                    return Err("term operator, arity, or sort invalid".into());
                }
            }
            terms.push(term.sort);
        }
        let definitions = self
            .definitions
            .iter()
            .map(|row| (row.0, row))
            .collect::<HashMap<_, _>>();
        if definitions.len() != self.definitions.len()
            || self.definitions.iter().enumerate().any(
                |(index, (id, name, args, result, start, end))| {
                    *id != index + 1
                        || name.is_empty()
                        || !sorts.contains(result)
                        || args.iter().any(|arg| !sorts.contains(arg))
                        || start >= end
                        || *end > source_len
                },
            )
        {
            return Err("invalid definition identity, signature, or source".into());
        }
        let mut scopes: Vec<ScopeFrame> = vec![(0, Vec::new())];
        let mut scope_depth = 0usize;
        let mut live_sorts = HashSet::from([0]);
        let mut live_declarations = HashSet::new();
        let mut live_definitions = HashSet::new();
        let mut live_assertions = HashSet::new();
        let mut sort_names = HashSet::from([String::from("Bool")]);
        let mut function_names = HashSet::new();
        let mut assertion_names = HashSet::new();
        let mut next_sort = 1;
        let mut next_declaration = 1;
        let mut next_definition = 1;
        let mut next_assertion = 1;
        let mut last_end = 0usize;
        let mut last_raw = 0u64;
        let mut last_native = 0u64;
        let mut checks = 0;
        let mut mutation_epoch = 0u64;
        let mut native_mutation_epoch = 0u64;
        let mut definition_offset = 0u64;
        for (index, op) in self.operations.iter().enumerate() {
            if op.ordinal != index
                || op.start < last_end
                || op.start >= op.end
                || op.end > source_len
            {
                return Err("source operation order or span invalid".into());
            }
            if op.raw_before != last_raw || op.native_before != last_native {
                return Err("generation transition discontinuity".into());
            }
            let mut mutates = false;
            let expected_source = match op.kind.as_str() {
                "declare-sort" => {
                    let id = next_sort;
                    next_sort += 1;
                    let (_, name) = self
                        .sorts
                        .get(id - 1)
                        .ok_or("sort operation lacks sort record")?;
                    if !sort_names.insert(name.clone()) {
                        return Err("sort redeclared while live".into());
                    }
                    live_sorts.insert(id);
                    add_scope_member(&mut scopes, scope_depth, ('s', id, name.clone()));
                    mutates = true;
                    Some(id)
                }
                "declare-const" | "declare-fun" => {
                    let id = next_declaration;
                    next_declaration += 1;
                    let (_, name, args, result) = self
                        .declarations
                        .get(id - 1)
                        .ok_or("declaration operation lacks record")?;
                    if !live_sorts.contains(result)
                        || args.iter().any(|arg| !live_sorts.contains(arg))
                        || !function_names.insert(name.clone())
                        || assertion_names.contains(name)
                    {
                        return Err("declaration has retired sort or duplicate name".into());
                    }
                    live_declarations.insert(id);
                    add_scope_member(&mut scopes, scope_depth, ('f', id, name.clone()));
                    mutates = true;
                    Some(id)
                }
                "define-fun" => {
                    let id = next_definition;
                    next_definition += 1;
                    let (_, name, args, result, start, end) = self
                        .definitions
                        .get(id - 1)
                        .ok_or("definition operation lacks record")?;
                    if *start != op.start
                        || *end != op.end
                        || !live_sorts.contains(result)
                        || args.iter().any(|arg| !live_sorts.contains(arg))
                        || !function_names.insert(name.clone())
                        || assertion_names.contains(name)
                    {
                        return Err("definition source, signature, or lifetime invalid".into());
                    }
                    live_definitions.insert(id);
                    add_scope_member(&mut scopes, scope_depth, ('d', id, name.clone()));
                    definition_offset += 1;
                    mutates = true;
                    Some(id)
                }
                "assert" => {
                    let id = next_assertion;
                    next_assertion += 1;
                    let mut parts = op.data.splitn(3, ',');
                    let root = parse_usize(parts.next().ok_or("assertion root missing")?)?;
                    let name = parts.next().ok_or("assertion name missing")?;
                    let expansions = parts.next().ok_or("assertion expansions missing")?;
                    if terms.get(root) != Some(&0)
                        || !term_refs_live(root, &self.terms, &live_declarations)?
                    {
                        return Err("assertion root, sort, or declaration lifetime invalid".into());
                    }
                    if name != "-" {
                        let name = parse_name(name)?;
                        if !assertion_names.insert(name.clone()) || function_names.contains(&name) {
                            return Err("named assertion redeclared while live".into());
                        }
                        add_scope_member(&mut scopes, scope_depth, ('n', id, name));
                    }
                    for definition in parse_list(expansions)? {
                        if !live_definitions.contains(&definition) {
                            return Err("assertion references retired definition".into());
                        }
                    }
                    live_assertions.insert(id);
                    add_scope_member(&mut scopes, scope_depth, ('a', id, String::new()));
                    mutates = true;
                    Some(id)
                }
                "push" => {
                    let count = parse_usize(&op.data)?;
                    scope_depth = scope_depth
                        .checked_add(count)
                        .and_then(|next| next.checked_add(1).map(|_| next))
                        .ok_or("scope overflow")?;
                    mutates = count > 0;
                    None
                }
                "pop" => {
                    let count = parse_usize(&op.data)?;
                    let next_depth = scope_depth.checked_sub(count).ok_or("scope underflow")?;
                    while scopes.last().is_some_and(|(depth, _)| *depth > next_depth) {
                        for (kind, id, name) in scopes.pop().ok_or("missing scope")?.1 {
                            match kind {
                                's' => {
                                    live_sorts.remove(&id);
                                    sort_names.remove(&name);
                                }
                                'f' => {
                                    live_declarations.remove(&id);
                                    function_names.remove(&name);
                                }
                                'd' => {
                                    live_definitions.remove(&id);
                                    function_names.remove(&name);
                                }
                                'a' => {
                                    live_assertions.remove(&id);
                                }
                                'n' => {
                                    assertion_names.remove(&name);
                                }
                                _ => return Err("unknown scope member".into()),
                            }
                        }
                    }
                    scope_depth = next_depth;
                    mutates = count > 0;
                    None
                }
                "reset" | "reset-assertions" => {
                    scopes = vec![(0, Vec::new())];
                    scope_depth = 0;
                    live_sorts = HashSet::from([0]);
                    live_declarations.clear();
                    live_definitions.clear();
                    live_assertions.clear();
                    sort_names = HashSet::from([String::from("Bool")]);
                    function_names.clear();
                    assertion_names.clear();
                    mutates = true;
                    None
                }
                "check-sat" | "check-sat-assuming" => {
                    let (head, assumptions) = op
                        .data
                        .split_once(':')
                        .ok_or("check data missing separator")?;
                    let parts = head.split(',').collect::<Vec<_>>();
                    if parts.len() != 4
                        || parse_usize(parts[0])? != checks
                        || parse_u64(parts[1])? != mutation_epoch
                        || parse_u64(parts[2])? != native_mutation_epoch
                        || (parts[3] != "-" && parts[3].parse::<u128>().is_err())
                    {
                        return Err("query mutation epoch or identity invalid".into());
                    }
                    if op.kind == "check-sat" && !assumptions.is_empty() {
                        return Err("plain check has assumptions".into());
                    }
                    if !assumptions.is_empty() {
                        for item in assumptions.split(',') {
                            let (root, _negated, expansions) = parse_assumption(item)?;
                            if terms.get(root) != Some(&0)
                                || !term_refs_live(root, &self.terms, &live_declarations)?
                                || expansions
                                    .iter()
                                    .any(|definition| !live_definitions.contains(definition))
                            {
                                return Err(
                                    "assumption root, expansion, or lifetime invalid".into()
                                );
                            }
                            let atom = if self.terms[root].operator == "not" {
                                *self.terms[root]
                                    .arguments
                                    .first()
                                    .ok_or("empty assumption negation")?
                            } else {
                                root
                            };
                            if !self.terms[atom].operator.starts_with("apply:")
                                || !self.terms[atom].arguments.is_empty()
                            {
                                return Err("nonliteral native assumption".into());
                            }
                        }
                    }
                    let id = checks;
                    checks += 1;
                    Some(id)
                }
                "set-logic" | "set-option" | "get-option" | "set-info" | "get-info" | "exit" => {
                    if !op.data.is_empty() {
                        return Err("metadata operation carries semantic data".into());
                    }
                    None
                }
                _ => return Err("unknown source operation".into()),
            };
            if op.source_id != expected_source {
                return Err("source operation identity invalid".into());
            }
            let raw_delta = u64::from(
                mutates || matches!(op.kind.as_str(), "check-sat" | "check-sat-assuming"),
            );
            let native_delta = u64::from(
                (mutates && op.kind != "define-fun")
                    || matches!(op.kind.as_str(), "check-sat" | "check-sat-assuming"),
            );
            if op.raw_after.checked_sub(op.raw_before) != Some(raw_delta)
                || op.native_after.checked_sub(op.native_before) != Some(native_delta)
            {
                return Err("mutation generation transition invalid".into());
            }
            if mutates {
                mutation_epoch = op.raw_after;
                if op.kind != "define-fun" {
                    native_mutation_epoch = op.native_after;
                }
            }
            if op.raw_after.checked_sub(op.native_after) != Some(definition_offset) {
                return Err("unaccounted source-only definition offset".into());
            }
            last_end = op.end;
            last_raw = op.raw_after;
            last_native = op.native_after;
        }
        let mut origin_keys = HashSet::new();
        for origin in &self.origins {
            let op = self
                .operations
                .get(origin.operation)
                .ok_or("origin operation missing")?;
            if !origin_keys.insert((origin.operation, origin.ordinal))
                || origin.start >= origin.end
                || origin.end > source_len
                || origin.root >= self.terms.len()
            {
                return Err("origin identity, span, or root invalid".into());
            }
            let (expected_root, expected_expansions) = if op.kind == "assert" {
                if origin.ordinal != 0 || origin.start < op.start || origin.end > op.end {
                    return Err("assertion origin outside source operation".into());
                }
                let parts = op.data.splitn(3, ',').collect::<Vec<_>>();
                if parts.len() != 3 {
                    return Err("assertion data missing".into());
                }
                (parse_usize(parts[0])?, parse_list(parts[2])?)
            } else if op.kind == "check-sat-assuming" {
                if origin.start < op.start || origin.end > op.end {
                    return Err("assumption origin outside source operation".into());
                }
                let assumptions = op.data.split_once(':').ok_or("check data missing")?.1;
                let item = assumptions
                    .split(',')
                    .nth(origin.ordinal)
                    .ok_or("assumption origin ordinal missing")?;
                let (root, _, expansions) = parse_assumption(item)?;
                (root, expansions)
            } else {
                return Err("origin attached to nonterm operation".into());
            };
            if expected_root != origin.root {
                return Err("origin root differs from operation".into());
            }
            if expected_expansions
                != origin
                    .expansions
                    .iter()
                    .map(|(id, _, _)| *id)
                    .collect::<Vec<_>>()
            {
                return Err("origin expansions differ from operation".into());
            }
            for (id, start, end) in &origin.expansions {
                if !definitions.contains_key(id) || *start >= *end || *end > source_len {
                    return Err("origin definition expansion invalid".into());
                }
            }
            let mut binding_ids = HashSet::new();
            for binding in &origin.bindings {
                if !binding_ids.insert(binding.id)
                    || binding.name_start >= binding.name_end
                    || binding.name_end > source_len
                    || binding.value_start >= binding.value_end
                    || binding.value_end > source_len
                    || binding.scope_start >= binding.scope_end
                    || binding.scope_end > source_len
                {
                    return Err("origin let binding invalid".into());
                }
            }
            for (id, start, end) in &origin.substitutions {
                if !binding_ids.contains(id) || start >= end || end > &source_len {
                    return Err("origin let substitution invalid".into());
                }
            }
        }
        for op in &self.operations {
            let expected = if op.kind == "assert" {
                1
            } else if op.kind == "check-sat-assuming" {
                let assumptions = op.data.split_once(':').ok_or("check data missing")?.1;
                if assumptions.is_empty() {
                    0
                } else {
                    assumptions.split(',').count()
                }
            } else {
                0
            };
            let actual = self
                .origins
                .iter()
                .filter(|origin| origin.operation == op.ordinal)
                .count();
            if expected != actual {
                return Err("source origin count differs from operation".into());
            }
        }
        if checks != self.checks
            || next_sort != self.sorts.len() + 1
            || next_declaration != self.declarations.len() + 1
            || next_definition != self.definitions.len() + 1
        {
            return Err("check count mismatch".into());
        }
        Ok(())
    }
}
