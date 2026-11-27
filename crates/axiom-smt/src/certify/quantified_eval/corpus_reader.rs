use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::rc::Rc;

use crate::certify::candidate::{CandidateBuilder, CandidateEnvelope, ExactValue, FunctionRow};
use crate::certify::quantified_eval::finite::{
    evaluate_finite, EvaluationBudget, EvaluationOutcome,
};
use crate::query::quantified::{FixtureNode, QuantifiedFixtureBuilder};
use crate::query::{CheckLimits, QuerySnapshot};
use crate::reader::{SExpr, SExprKind};
use crate::session::Session;
use crate::term::quantified::OriginalKind;
use crate::term::{Declaration, Operator, Sort};

use super::super::control;
use super::{atom, forms, list, PinnedValue, Rows};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum RefusalKind {
    UnknownLineKind,
    UnknownConstruct,
    UnknownSymbol,
    OutsideSort,
    MissingRow,
    DuplicateRow,
    InvalidFormat,
    DigestMismatch,
    CountMismatch,
}

#[derive(Debug)]
struct Refusal {
    file: PathBuf,
    line: usize,
    kind: RefusalKind,
    detail: String,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}:{}: {:?}: {}",
            self.file.display(),
            self.line,
            self.kind,
            self.detail
        )
    }
}

type Result<T> = std::result::Result<T, Refusal>;

fn refusal(file: &Path, line: usize, kind: RefusalKind, detail: impl Into<String>) -> Refusal {
    Refusal {
        file: file.to_owned(),
        line,
        kind,
        detail: detail.into(),
    }
}

fn require(
    file: &Path,
    line: usize,
    condition: bool,
    kind: RefusalKind,
    detail: &str,
) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(refusal(file, line, kind, detail))
    }
}

fn names(field: &str) -> Vec<String> {
    if field.is_empty() {
        Vec::new()
    } else {
        field.split(',').map(str::to_owned).collect()
    }
}

fn identifier(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
}

#[derive(Clone, Debug)]
struct Symbol {
    name: String,
    result: String,
    arguments: Vec<String>,
    line: usize,
}

#[derive(Clone, Debug)]
struct Model {
    file: PathBuf,
    domains: BTreeMap<String, Vec<String>>,
    symbols: Vec<Symbol>,
    rows: Rows,
}

impl Model {
    fn parse(file: &Path, source: &str) -> Result<Self> {
        let mut model = Self {
            file: file.to_owned(),
            domains: BTreeMap::new(),
            symbols: Vec::new(),
            rows: BTreeMap::new(),
        };
        let mut declared = BTreeSet::from(["true".to_owned(), "false".to_owned()]);
        let mut facts_started = false;
        for (index, text) in source.lines().enumerate() {
            let line = index + 1;
            let fields = text.split('\t').collect::<Vec<_>>();
            match fields[0] {
                "sort" => {
                    require(
                        file,
                        line,
                        fields.len() == 3 && !facts_started,
                        RefusalKind::InvalidFormat,
                        "invalid sort line",
                    )?;
                    let elements = names(fields[2]);
                    require(
                        file,
                        line,
                        identifier(fields[1]) && fields[1] != "Bool" && !elements.is_empty(),
                        RefusalKind::InvalidFormat,
                        "invalid finite sort",
                    )?;
                    require(
                        file,
                        line,
                        !model.domains.contains_key(fields[1]),
                        RefusalKind::InvalidFormat,
                        "duplicate sort",
                    )?;
                    for element in &elements {
                        require(
                            file,
                            line,
                            identifier(element) && declared.insert(element.clone()),
                            RefusalKind::InvalidFormat,
                            "duplicate or invalid domain constant",
                        )?;
                    }
                    model.domains.insert(fields[1].to_owned(), elements);
                }
                "sym" => {
                    require(
                        file,
                        line,
                        fields.len() == 4 && !facts_started,
                        RefusalKind::InvalidFormat,
                        "invalid symbol line",
                    )?;
                    require(
                        file,
                        line,
                        identifier(fields[1]) && declared.insert(fields[1].to_owned()),
                        RefusalKind::InvalidFormat,
                        "duplicate or invalid symbol",
                    )?;
                    let arguments = names(fields[3]);
                    for sort in arguments.iter().map(String::as_str).chain([fields[2]]) {
                        require(
                            file,
                            line,
                            sort == "Bool" || model.domains.contains_key(sort),
                            RefusalKind::OutsideSort,
                            "undeclared signature sort",
                        )?;
                    }
                    model.symbols.push(Symbol {
                        name: fields[1].to_owned(),
                        result: fields[2].to_owned(),
                        arguments,
                        line,
                    });
                }
                "fact" => {
                    facts_started = true;
                    require(
                        file,
                        line,
                        fields.len() == 3 || fields.len() == 4,
                        RefusalKind::InvalidFormat,
                        "invalid fact line",
                    )?;
                    let symbol = model
                        .symbols
                        .iter()
                        .find(|s| s.name == fields[1])
                        .ok_or_else(|| {
                            refusal(file, line, RefusalKind::UnknownSymbol, fields[1])
                        })?;
                    let (arguments, value) = if fields.len() == 3 {
                        (Vec::new(), fields[2])
                    } else {
                        (names(fields[2]), fields[3])
                    };
                    require(
                        file,
                        line,
                        arguments.len() == symbol.arguments.len(),
                        RefusalKind::OutsideSort,
                        "fact arity differs from signature",
                    )?;
                    for (value, sort) in arguments.iter().zip(&symbol.arguments) {
                        model.value(line, sort, value)?;
                    }
                    let value = model.value(line, &symbol.result, value)?;
                    require(
                        file,
                        line,
                        model
                            .rows
                            .insert((symbol.name.clone(), arguments), value)
                            .is_none(),
                        RefusalKind::DuplicateRow,
                        "duplicate table row",
                    )?;
                }
                other => return Err(refusal(file, line, RefusalKind::UnknownLineKind, other)),
            }
        }
        require(
            file,
            1,
            !model.domains.is_empty() && !model.symbols.is_empty(),
            RefusalKind::InvalidFormat,
            "empty interpretation",
        )?;
        for symbol in &model.symbols {
            let count = symbol
                .arguments
                .iter()
                .try_fold(1usize, |count, sort| {
                    count.checked_mul(if sort == "Bool" {
                        2
                    } else {
                        model.domains[sort].len()
                    })
                })
                .ok_or_else(|| {
                    refusal(
                        file,
                        symbol.line,
                        RefusalKind::CountMismatch,
                        "table size overflow",
                    )
                })?;
            let found = model
                .rows
                .keys()
                .filter(|(name, _)| name == &symbol.name)
                .count();
            require(
                file,
                symbol.line,
                count == found,
                RefusalKind::MissingRow,
                &format!("{}: expected {count} rows, found {found}", symbol.name),
            )?;
        }
        Ok(model)
    }

    fn value(&self, line: usize, sort: &str, value: &str) -> Result<PinnedValue> {
        if sort == "Bool" {
            match value {
                "true" => Ok(PinnedValue::Bool(true)),
                "false" => Ok(PinnedValue::Bool(false)),
                _ => Err(refusal(
                    &self.file,
                    line,
                    RefusalKind::OutsideSort,
                    format!("{value} outside Bool"),
                )),
            }
        } else if self
            .domains
            .get(sort)
            .is_some_and(|values| values.iter().any(|v| v == value))
        {
            Ok(PinnedValue::Element(value.to_owned()))
        } else {
            Err(refusal(
                &self.file,
                line,
                RefusalKind::OutsideSort,
                format!("{value} outside {sort}"),
            ))
        }
    }
}

#[derive(Clone, Debug)]
struct Obligation {
    file: PathBuf,
    line: usize,
    id: String,
    formula: String,
    expected: bool,
}

fn obligations(file: &Path, id: &str, source: &str) -> Result<Vec<Obligation>> {
    source
        .lines()
        .enumerate()
        .map(|(index, text)| {
            let line = index + 1;
            let fields = text.split('\t').collect::<Vec<_>>();
            require(
                file,
                line,
                fields.len() == 3,
                RefusalKind::InvalidFormat,
                "invalid obligation columns",
            )?;
            require(
                file,
                line,
                fields[0] == format!("{id}.o{index}"),
                RefusalKind::InvalidFormat,
                "invalid ordered obligation id",
            )?;
            let expected = match fields[2] {
                "true" => true,
                "false" => false,
                _ => {
                    return Err(refusal(
                        file,
                        line,
                        RefusalKind::InvalidFormat,
                        "undecided expected truth",
                    ))
                }
            };
            Ok(Obligation {
                file: file.to_owned(),
                line,
                id: fields[0].to_owned(),
                formula: fields[1].to_owned(),
                expected,
            })
        })
        .collect()
}

struct Input {
    model: Model,
    obligations: Vec<Obligation>,
}

struct FileEntry {
    id: String,
    model: bool,
    path: PathBuf,
    digest: String,
    lines: usize,
}

fn directory() -> PathBuf {
    super::directory().join("corpus")
}

fn manifest(file: &Path, source: &str) -> Result<Vec<FileEntry>> {
    let mut lines = source.lines();
    for (index, expected) in [
        "# qv-corpus manifest v1",
        "# seed: 0xb1c0e",
        "# interpretations: 120",
        "# obligations: 960",
    ]
    .iter()
    .enumerate()
    {
        require(
            file,
            index + 1,
            lines.next() == Some(*expected),
            RefusalKind::InvalidFormat,
            "invalid corpus header",
        )?;
    }
    let mut seen = BTreeSet::new();
    let mut entries = Vec::new();
    for (index, text) in lines.enumerate() {
        let line = index + 5;
        let fields = text.split('\t').collect::<Vec<_>>();
        require(
            file,
            line,
            fields.len() == 4 && fields[0] == "file",
            RefusalKind::InvalidFormat,
            "invalid manifest row",
        )?;
        let parts = fields[1].split('/').collect::<Vec<_>>();
        require(
            file,
            line,
            parts.len() == 3
                && parts[0] == "interpretations"
                && identifier(parts[1])
                && matches!(parts[2], "model.tsv" | "obligations.tsv"),
            RefusalKind::InvalidFormat,
            "invalid tracked path",
        )?;
        require(
            file,
            line,
            seen.insert(fields[1].to_owned()),
            RefusalKind::InvalidFormat,
            "duplicate tracked file",
        )?;
        require(
            file,
            line,
            fields[2].len() == 64
                && fields[2]
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
            RefusalKind::InvalidFormat,
            "invalid digest",
        )?;
        let count = fields[3]
            .parse::<usize>()
            .map_err(|_| refusal(file, line, RefusalKind::CountMismatch, "invalid line count"))?;
        require(
            file,
            line,
            count > 0 && (parts[2] == "model.tsv" || count == 8),
            RefusalKind::CountMismatch,
            "invalid tracked count",
        )?;
        entries.push(FileEntry {
            id: parts[1].to_owned(),
            model: parts[2] == "model.tsv",
            path: directory().join(fields[1]),
            digest: fields[2].to_owned(),
            lines: count,
        });
    }
    require(
        file,
        1,
        entries.len() == 240,
        RefusalKind::CountMismatch,
        "expected 240 tracked files",
    )?;
    let mut pairs = BTreeMap::<String, (usize, usize)>::new();
    for entry in &entries {
        let pair = pairs.entry(entry.id.clone()).or_default();
        if entry.model {
            pair.0 += 1;
        } else {
            pair.1 += 1;
        }
    }
    require(
        file,
        1,
        pairs.len() == 120 && pairs.values().all(|pair| *pair == (1, 1)),
        RefusalKind::CountMismatch,
        "expected 120 model/obligation pairs",
    )?;
    Ok(entries)
}

fn checked_sources(entries: &[FileEntry]) -> Result<BTreeMap<PathBuf, String>> {
    let output =
        Command::new("/nix/store/hqkszxk2c0cxvd04xa4gsaqs182dw8l2-coreutils-9.8/bin/sha256sum")
            .args(entries.iter().map(|entry| &entry.path))
            .output()
            .map_err(|e| refusal(&directory(), 0, RefusalKind::DigestMismatch, e.to_string()))?;
    require(
        &directory(),
        0,
        output.status.success(),
        RefusalKind::DigestMismatch,
        "digest command failed",
    )?;
    let output = String::from_utf8(output.stdout)
        .map_err(|e| refusal(&directory(), 0, RefusalKind::DigestMismatch, e.to_string()))?;
    let digests = output
        .lines()
        .map(|line| line.split_whitespace().next().unwrap_or(""))
        .collect::<Vec<_>>();
    require(
        &directory(),
        0,
        digests.len() == entries.len(),
        RefusalKind::DigestMismatch,
        "digest result count",
    )?;
    let mut sources = BTreeMap::new();
    for (entry, digest) in entries.iter().zip(digests) {
        require(
            &entry.path,
            0,
            digest == entry.digest,
            RefusalKind::DigestMismatch,
            "file digest differs from manifest",
        )?;
        let source = fs::read_to_string(&entry.path)
            .map_err(|e| refusal(&entry.path, 0, RefusalKind::InvalidFormat, e.to_string()))?;
        require(
            &entry.path,
            0,
            source.lines().count() == entry.lines,
            RefusalKind::CountMismatch,
            "file line count differs from manifest",
        )?;
        sources.insert(entry.path.clone(), source);
    }
    Ok(sources)
}

fn read() -> Result<Vec<Input>> {
    let path = directory().join("manifest.tsv");
    let source = fs::read_to_string(&path)
        .map_err(|e| refusal(&path, 0, RefusalKind::InvalidFormat, e.to_string()))?;
    let entries = manifest(&path, &source)?;
    let sources = checked_sources(&entries)?;
    let mut inputs = BTreeMap::<String, (Option<Model>, Option<Vec<Obligation>>)>::new();
    for entry in entries {
        let pair = inputs.entry(entry.id.clone()).or_default();
        if entry.model {
            pair.0 = Some(Model::parse(&entry.path, &sources[&entry.path])?);
        } else {
            pair.1 = Some(obligations(&entry.path, &entry.id, &sources[&entry.path])?);
        }
    }
    let inputs = inputs
        .into_values()
        .map(|(model, obligations)| Input {
            model: model.unwrap(),
            obligations: obligations.unwrap(),
        })
        .collect::<Vec<_>>();
    require(
        &path,
        1,
        inputs
            .iter()
            .map(|input| input.obligations.len())
            .sum::<usize>()
            == 960,
        RefusalKind::CountMismatch,
        "expected 960 obligations",
    )?;
    Ok(inputs)
}

#[derive(Clone)]
enum Binding {
    Bound(usize, Sort),
    Alias(Rc<SExpr>, Rc<Vec<(String, Binding)>>),
}

#[derive(Clone, Copy)]
struct TypedNode {
    node: FixtureNode,
    sort: Sort,
}

struct Context<'a> {
    model: &'a Model,
    seed: QuerySnapshot,
    sorts: BTreeMap<String, Sort>,
    declarations: BTreeMap<String, (Declaration, Sort)>,
}

impl<'a> Context<'a> {
    fn new(model: &'a Model) -> Result<Self> {
        let mut session = Session::new();
        let mut sorts = BTreeMap::from([("Bool".to_owned(), session.bool_sort())]);
        let mut declarations = BTreeMap::new();
        for (name, elements) in &model.domains {
            let sort = session.declare_sort(name).map_err(|e| {
                refusal(&model.file, 1, RefusalKind::InvalidFormat, format!("{e:?}"))
            })?;
            sorts.insert(name.clone(), sort);
            for element in elements {
                let declaration = session.declare(element, &[], sort).map_err(|e| {
                    refusal(&model.file, 1, RefusalKind::InvalidFormat, format!("{e:?}"))
                })?;
                declarations.insert(element.clone(), (declaration, sort));
            }
        }
        for symbol in &model.symbols {
            let arguments = symbol
                .arguments
                .iter()
                .map(|sort| sorts[sort])
                .collect::<Vec<_>>();
            let result = sorts[&symbol.result];
            let declaration = session
                .declare(&symbol.name, &arguments, result)
                .map_err(|e| {
                    refusal(
                        &model.file,
                        symbol.line,
                        RefusalKind::InvalidFormat,
                        format!("{e:?}"),
                    )
                })?;
            declarations.insert(symbol.name.clone(), (declaration, result));
        }
        let yes = session.bool_const(true).unwrap();
        session.assert(yes, None).unwrap();
        let seed = session.prepare_query(&[], CheckLimits::default()).unwrap();
        Ok(Self {
            model,
            seed,
            sorts,
            declarations,
        })
    }

    fn candidate(&self, snapshot: &QuerySnapshot) -> CandidateEnvelope {
        let mut builder = CandidateBuilder::new(snapshot).unwrap();
        let booleans = [
            builder.value(ExactValue::Bool(false)),
            builder.value(ExactValue::Bool(true)),
        ];
        let mut elements = BTreeMap::new();
        for (name, domain) in &self.model.domains {
            let sort = self.sorts[name];
            let members = domain
                .iter()
                .enumerate()
                .map(|(ordinal, element)| {
                    let value = builder.value(ExactValue::Uninterpreted {
                        sort,
                        ordinal: ordinal as u32,
                    });
                    elements.insert(element.clone(), value);
                    builder.interpretation(
                        self.declarations[element].0,
                        Some(value),
                        vec![FunctionRow::new(Vec::new(), value)],
                    );
                    value
                })
                .collect::<Vec<_>>();
            builder.domain(sort, members);
        }
        let value = |value: &PinnedValue| match value {
            PinnedValue::Bool(value) => booleans[usize::from(*value)],
            PinnedValue::Element(name) => elements[name],
        };
        let argument = |name: &str| match name {
            "false" => booleans[0],
            "true" => booleans[1],
            _ => elements[name],
        };
        for symbol in &self.model.symbols {
            let table = self
                .model
                .rows
                .iter()
                .filter(|((name, _), _)| name == &symbol.name)
                .map(|((_, arguments), result)| {
                    FunctionRow::new(
                        arguments.iter().map(|name| argument(name)).collect(),
                        value(result),
                    )
                })
                .collect::<Vec<_>>();
            // Exhaustive rows make the required fallback unreachable; its value comes from an explicit fact.
            builder.interpretation(
                self.declarations[&symbol.name].0,
                Some(table[0].result),
                table,
            );
        }
        for id in 0..snapshot.term_table().query_len() as u32 {
            assert_eq!(
                snapshot.term_table().node(id).operator,
                Operator::BoolConst(true)
            );
            builder.reconstructed_term(id, booleans[1]);
        }
        CandidateEnvelope::finite(builder.finish())
    }

    fn evaluate(
        &self,
        obligation: &Obligation,
        negate: bool,
    ) -> Result<
        std::result::Result<
            EvaluationOutcome,
            crate::certify::quantified_eval::finite::EvaluationFailure,
        >,
    > {
        let parsed = forms(&obligation.formula).map_err(|e| {
            refusal(
                &obligation.file,
                obligation.line,
                RefusalKind::UnknownConstruct,
                e,
            )
        })?;
        require(
            &obligation.file,
            obligation.line,
            parsed.len() == 1,
            RefusalKind::UnknownConstruct,
            "expected one closed formula",
        )?;
        let builder = QuantifiedFixtureBuilder::new(&self.seed).unwrap();
        let mut compiler = Compiler {
            context: self,
            builder,
            binders: Vec::new(),
            next: 0,
            obligation,
        };
        let root = compiler.translate(&parsed[0], &[])?;
        require(
            &obligation.file,
            obligation.line,
            root.sort == self.seed.bool_sort(),
            RefusalKind::UnknownConstruct,
            "non-Boolean obligation",
        )?;
        let node = if negate {
            compiler
                .ground(Operator::Not, self.seed.bool_sort(), &[root])?
                .node
        } else {
            root.node
        };
        compiler
            .builder
            .assertion(self.seed.assertions()[0].id, node)
            .unwrap();
        let snapshot = compiler.builder.finish(&control()).unwrap();
        let candidate = self.candidate(&snapshot);
        Ok(evaluate_finite(
            &snapshot,
            &candidate,
            &control(),
            EvaluationBudget::default(),
        ))
    }
}

struct Compiler<'a, 'b> {
    context: &'a Context<'b>,
    builder: QuantifiedFixtureBuilder<'a>,
    binders: Vec<(usize, Sort)>,
    next: usize,
    obligation: &'a Obligation,
}

impl Compiler<'_, '_> {
    fn error(&self, kind: RefusalKind, detail: impl Into<String>) -> Refusal {
        refusal(&self.obligation.file, self.obligation.line, kind, detail)
    }

    fn shape(&self, condition: bool, detail: &str) -> Result<()> {
        if condition {
            Ok(())
        } else {
            Err(self.error(RefusalKind::UnknownConstruct, detail))
        }
    }

    fn ground(
        &mut self,
        operator: Operator,
        sort: Sort,
        arguments: &[TypedNode],
    ) -> Result<TypedNode> {
        let arguments = arguments.iter().map(|arg| arg.node).collect::<Vec<_>>();
        let node = self
            .builder
            .ground(operator, sort, &arguments)
            .map_err(|e| self.error(RefusalKind::UnknownConstruct, format!("{e:?}")))?;
        Ok(TypedNode { node, sort })
    }

    fn translate(&mut self, form: &SExpr, environment: &[(String, Binding)]) -> Result<TypedNode> {
        if let SExprKind::Atom(_) = form.kind {
            let name = atom(form).map_err(|e| self.error(RefusalKind::UnknownConstruct, e))?;
            if let Some((_, binding)) = environment.iter().rev().find(|(bound, _)| bound == name) {
                return match binding {
                    Binding::Bound(identity, sort) => {
                        let index = self
                            .binders
                            .iter()
                            .rev()
                            .position(|(id, _)| id == identity)
                            .ok_or_else(|| {
                                self.error(RefusalKind::UnknownSymbol, "expired lexical binder")
                            })?;
                        let sorts = self
                            .binders
                            .iter()
                            .map(|(_, sort)| *sort)
                            .collect::<Vec<_>>();
                        let node = self.builder.bound(&sorts, index as u32).map_err(|e| {
                            self.error(RefusalKind::UnknownConstruct, format!("{e:?}"))
                        })?;
                        Ok(TypedNode { node, sort: *sort })
                    }
                    Binding::Alias(form, defining_environment) => {
                        self.translate(form, defining_environment)
                    }
                };
            }
            match name {
                "true" => {
                    return self.ground(
                        Operator::BoolConst(true),
                        self.context.seed.bool_sort(),
                        &[],
                    )
                }
                "false" => {
                    return self.ground(
                        Operator::BoolConst(false),
                        self.context.seed.bool_sort(),
                        &[],
                    )
                }
                _ => {}
            }
            let (declaration, sort) = self
                .context
                .declarations
                .get(name)
                .copied()
                .ok_or_else(|| self.error(RefusalKind::UnknownSymbol, name))?;
            return self.ground(Operator::Apply(declaration), sort, &[]);
        }
        let fields = list(form).map_err(|e| self.error(RefusalKind::UnknownConstruct, e))?;
        self.shape(!fields.is_empty(), "empty expression")?;
        let name = atom(&fields[0]).map_err(|e| self.error(RefusalKind::UnknownConstruct, e))?;
        if matches!(name, "lambda" | "match" | "!" | "as" | "_") {
            return Err(self.error(
                RefusalKind::UnknownConstruct,
                format!("unsupported construct {name}"),
            ));
        }
        if matches!(name, "forall" | "exists") {
            self.shape(fields.len() == 3, "invalid quantifier")?;
            let sorted =
                list(&fields[1]).map_err(|e| self.error(RefusalKind::UnknownConstruct, e))?;
            self.shape(!sorted.is_empty(), "empty binder group")?;
            let prefix = self
                .binders
                .iter()
                .map(|(_, sort)| *sort)
                .collect::<Vec<_>>();
            let mut names = BTreeSet::new();
            let mut sorts = Vec::new();
            let mut nested = environment.to_vec();
            for binder in sorted {
                let pair =
                    list(binder).map_err(|e| self.error(RefusalKind::UnknownConstruct, e))?;
                self.shape(pair.len() == 2, "invalid sorted binder")?;
                let name =
                    atom(&pair[0]).map_err(|e| self.error(RefusalKind::UnknownConstruct, e))?;
                self.shape(
                    names.insert(name.to_owned()),
                    "duplicate name in binder group",
                )?;
                let name_sort =
                    atom(&pair[1]).map_err(|e| self.error(RefusalKind::UnknownConstruct, e))?;
                let sort = self
                    .context
                    .sorts
                    .get(name_sort)
                    .copied()
                    .ok_or_else(|| self.error(RefusalKind::UnknownSymbol, name_sort))?;
                let identity = self.next;
                self.next += 1;
                self.binders.push((identity, sort));
                nested.push((name.to_owned(), Binding::Bound(identity, sort)));
                sorts.push(sort);
            }
            let body = self.translate(&fields[2], &nested);
            self.binders.truncate(prefix.len());
            let body = body?;
            let node = self
                .builder
                .quantifier(
                    &prefix,
                    if name == "forall" {
                        OriginalKind::Forall
                    } else {
                        OriginalKind::Exists
                    },
                    &sorts,
                    body.node,
                )
                .map_err(|e| self.error(RefusalKind::UnknownConstruct, format!("{e:?}")))?;
            return Ok(TypedNode {
                node,
                sort: self.context.seed.bool_sort(),
            });
        }
        if name == "let" {
            self.shape(fields.len() == 3, "invalid let")?;
            let bindings =
                list(&fields[1]).map_err(|e| self.error(RefusalKind::UnknownConstruct, e))?;
            self.shape(!bindings.is_empty(), "empty let group")?;
            let defining_environment = Rc::new(environment.to_vec());
            let mut nested = environment.to_vec();
            let mut names = BTreeSet::new();
            for binding in bindings {
                let pair =
                    list(binding).map_err(|e| self.error(RefusalKind::UnknownConstruct, e))?;
                self.shape(pair.len() == 2, "invalid let binding")?;
                let name =
                    atom(&pair[0]).map_err(|e| self.error(RefusalKind::UnknownConstruct, e))?;
                self.shape(names.insert(name.to_owned()), "duplicate let name")?;
                self.translate(&pair[1], environment)?;
                nested.push((
                    name.to_owned(),
                    Binding::Alias(Rc::new(pair[1].clone()), Rc::clone(&defining_environment)),
                ));
            }
            return self.translate(&fields[2], &nested);
        }
        self.shape(
            !environment.iter().any(|(bound, _)| bound == name),
            "bound name used as function",
        )?;
        let arguments = fields[1..]
            .iter()
            .map(|form| self.translate(form, environment))
            .collect::<Result<Vec<_>>>()?;
        let boolean = self.context.seed.bool_sort();
        let (operator, sort) = match name {
            "not" => (Operator::Not, boolean),
            "and" => (Operator::And, boolean),
            "or" => (Operator::Or, boolean),
            "=>" => (Operator::Implies, boolean),
            "xor" => (Operator::Xor, boolean),
            "=" => (Operator::Equal, boolean),
            "distinct" => (Operator::Distinct, boolean),
            "ite" => {
                self.shape(arguments.len() == 3, "invalid ite arity")?;
                (Operator::Ite, arguments[1].sort)
            }
            other => {
                let (declaration, sort) = self
                    .context
                    .declarations
                    .get(other)
                    .copied()
                    .ok_or_else(|| self.error(RefusalKind::UnknownSymbol, other))?;
                (Operator::Apply(declaration), sort)
            }
        };
        self.ground(operator, sort, &arguments)
    }
}

#[derive(Debug)]
struct Disagreement {
    id: String,
    formula: String,
    expected: bool,
    ours: bool,
}

#[derive(Default, Debug)]
struct Comparison {
    evaluated: usize,
    agreed: usize,
    disagreements: Vec<Disagreement>,
    refused: Vec<String>,
    indeterminate: Vec<String>,
    negations: usize,
}

impl Comparison {
    fn check(&mut self, model: &Model, obligations: &[Obligation]) {
        let context = match Context::new(model) {
            Ok(context) => context,
            Err(error) => {
                self.refused.push(error.to_string());
                return;
            }
        };
        for obligation in obligations {
            let mut truths = [None, None];
            for (polarity, negate) in [false, true].into_iter().enumerate() {
                match context.evaluate(obligation, negate) {
                    Ok(Ok(EvaluationOutcome::Satisfied(_))) => truths[polarity] = Some(true),
                    Ok(Ok(EvaluationOutcome::False { .. })) => truths[polarity] = Some(false),
                    Ok(other) => self
                        .indeterminate
                        .push(format!("{} negated={negate}: {other:?}", obligation.id)),
                    Err(error) => self.refused.push(error.to_string()),
                }
            }
            if let Some(ours) = truths[0] {
                self.evaluated += 1;
                if ours == obligation.expected {
                    self.agreed += 1;
                } else {
                    self.disagreements.push(Disagreement {
                        id: obligation.id.clone(),
                        formula: obligation.formula.clone(),
                        expected: obligation.expected,
                        ours,
                    });
                }
            }
            if let [Some(value), Some(negation)] = truths {
                if value != negation {
                    self.negations += 1;
                }
            }
        }
    }
}

#[cfg(test)]
#[path = "corpus_tests.rs"]
mod tests;
