use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::certify::candidate::{
    CandidateBuilder, CandidateEnvelope, ExactValue, FunctionRow, ValueRef,
};
use crate::certify::quantified_eval::finite::{FiniteEvaluation, WitnessId, WitnessKind};
use crate::query::quantified::{FixtureNode, QuantifiedFixtureBuilder};
use crate::query::{CheckLimits, QuerySnapshot};
use crate::reader::{ReadOutcome, SExpr, SExprKind, SExprReader, TokenKind};
use crate::session::Session;
use crate::term::quantified::{OriginalFormulaRef, OriginalKind, OriginalNodeId};
use crate::term::{Declaration, Operator, Sort};

use super::control;

#[path = "corpus_reader.rs"]
mod corpus;

type Result<T> = std::result::Result<T, String>;

fn require(condition: bool, message: &str) -> Result<()> {
    if condition {
        Ok(())
    } else {
        Err(message.to_owned())
    }
}

fn list(form: &SExpr) -> Result<&[SExpr]> {
    match &form.kind {
        SExprKind::List(items) => Ok(items),
        _ => Err("expected a list".to_owned()),
    }
}

fn atom(form: &SExpr) -> Result<&str> {
    match &form.kind {
        SExprKind::Atom(token) if token.kind != TokenKind::String => Ok(&token.text),
        SExprKind::Atom(_) => Err("unsupported string token".to_owned()),
        _ => Err("expected an atom".to_owned()),
    }
}

fn forms(source: &str) -> Result<Vec<SExpr>> {
    let mut reader = SExprReader::new("finite-reference");
    reader
        .feed(source.as_bytes())
        .map_err(|e| format!("{e:?}"))?;
    reader.finish();
    collect_forms(&mut reader)
}

pub(super) fn collect_forms(reader: &mut SExprReader) -> Result<Vec<SExpr>> {
    let mut forms = Vec::new();
    loop {
        match reader.next_form().map_err(|e| format!("{e:?}"))? {
            ReadOutcome::Item(form) => forms.push(form),
            ReadOutcome::Eof => return Ok(forms),
            ReadOutcome::NeedMore => return Err("unfinished reference input".to_owned()),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) enum PinnedValue {
    Bool(bool),
    Element(String),
}

pub(super) type Rows = BTreeMap<(String, Vec<String>), PinnedValue>;

struct Signature {
    name: String,
    arguments: Vec<String>,
    result: String,
}

pub(super) struct ManifestEntry {
    pub(super) file: String,
    pub(super) sha256: String,
    pub(super) sat: bool,
}

pub(super) fn directory() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/quantified-certification")
}

pub(super) fn manifest(source: &str) -> Result<Vec<ManifestEntry>> {
    let mut lines = source.lines();
    require(
        lines.next() == Some("file\tsha256\texpected_status\tcvc5\tz3"),
        "invalid manifest header",
    )?;
    let mut seen = BTreeSet::new();
    let mut entries = Vec::new();
    for line in lines {
        let fields = line.split('\t').collect::<Vec<_>>();
        require(fields.len() == 5, "invalid manifest columns")?;
        require(
            Path::new(fields[0]).components().count() == 1 && fields[0].ends_with(".smt2"),
            "invalid fixture name",
        )?;
        require(seen.insert(fields[0].to_owned()), "duplicate fixture")?;
        require(
            fields[1].len() == 64
                && fields[1]
                    .bytes()
                    .all(|b| b.is_ascii_hexdigit() && !b.is_ascii_uppercase()),
            "invalid sha256",
        )?;
        require(
            matches!(fields[2], "sat" | "unsat"),
            "undecided reference status",
        )?;
        require(
            fields[3] == fields[2] && fields[4] == fields[2],
            "reference disagreement",
        )?;
        entries.push(ManifestEntry {
            file: fields[0].to_owned(),
            sha256: fields[1].to_owned(),
            sat: fields[2] == "sat",
        });
    }
    require(entries.len() == 6, "expected six reference fixtures")?;
    Ok(entries)
}

pub(super) fn read(entry: &ManifestEntry) -> Result<Reference> {
    let path = directory().join(&entry.file);
    let digest =
        Command::new("/nix/store/hqkszxk2c0cxvd04xa4gsaqs182dw8l2-coreutils-9.8/bin/sha256sum")
            .arg(&path)
            .output()
            .map_err(|e| e.to_string())?;
    require(digest.status.success(), "sha256 command failed")?;
    let digest = String::from_utf8(digest.stdout).map_err(|e| e.to_string())?;
    require(
        digest.split_whitespace().next() == Some(entry.sha256.as_str()),
        "fixture sha256 mismatch",
    )?;
    let source = fs::read_to_string(&path).map_err(|e| e.to_string())?;
    let reference = Reference::parse(&source)?;
    require(
        reference.sat == entry.sat,
        "file status differs from manifest",
    )?;
    Ok(reference)
}

pub(super) struct Reference {
    pub(super) snapshot: QuerySnapshot,
    pub(super) rows: Rows,
    pub(super) elements: Vec<String>,
    pub(super) sat: bool,
    universe: Sort,
    signatures: Vec<Signature>,
    declarations: BTreeMap<String, Declaration>,
    obligation: SExpr,
}

impl Reference {
    pub(super) fn parse(source: &str) -> Result<Self> {
        let mut sort_name = None;
        let mut signatures = Vec::new();
        let mut assertions = Vec::new();
        let mut status = None;
        let mut logic = false;
        let mut checked = false;
        let mut exited = false;
        for form in forms(source)? {
            require(!exited, "input after exit")?;
            let fields = list(&form)?;
            require(!fields.is_empty(), "empty command")?;
            match atom(&fields[0])? {
                "set-logic" => {
                    require(
                        fields.len() == 2 && atom(&fields[1])? == "UF" && !logic,
                        "invalid logic",
                    )?;
                    logic = true;
                }
                "declare-sort" => {
                    require(
                        fields.len() == 3
                            && atom(&fields[2])? == "0"
                            && sort_name.is_none()
                            && assertions.is_empty(),
                        "invalid sort declaration",
                    )?;
                    sort_name = Some(atom(&fields[1])?.to_owned());
                }
                "declare-fun" => {
                    require(
                        fields.len() == 4 && assertions.is_empty(),
                        "invalid function declaration",
                    )?;
                    let name = atom(&fields[1])?.to_owned();
                    require(
                        !signatures.iter().any(|s: &Signature| s.name == name),
                        "duplicate declaration",
                    )?;
                    signatures.push(Signature {
                        name,
                        arguments: list(&fields[2])?
                            .iter()
                            .map(|a| atom(a).map(str::to_owned))
                            .collect::<Result<_>>()?,
                        result: atom(&fields[3])?.to_owned(),
                    });
                }
                "assert" => {
                    require(fields.len() == 2 && !checked, "invalid assertion command")?;
                    assertions.push(fields[1].clone());
                }
                "set-info" => {
                    require(
                        fields.len() == 3 && atom(&fields[1])? == ":status" && status.is_none(),
                        "unknown metadata",
                    )?;
                    let value = atom(&fields[2])?;
                    require(matches!(value, "sat" | "unsat"), "undecided file status")?;
                    status = Some(value == "sat");
                }
                "check-sat" => {
                    require(fields.len() == 1 && !checked, "invalid check command")?;
                    checked = true;
                }
                "exit" => {
                    require(fields.len() == 1 && checked, "invalid exit command")?;
                    exited = true;
                }
                other => return Err(format!("unknown command {other}")),
            }
        }
        require(logic && checked && exited, "missing reference commands")?;
        let sort_name = sort_name.ok_or("missing sort")?;
        let sat = status.ok_or("missing file status")?;
        require(assertions.len() >= 3, "missing pins or obligation")?;
        let distinct = list(&assertions[0])?;
        require(
            distinct.len() == 3 && atom(&distinct[0])? == "distinct",
            "expected two distinct elements",
        )?;
        let elements = distinct[1..]
            .iter()
            .map(|e| atom(e).map(str::to_owned))
            .collect::<Result<Vec<_>>>()?;
        require(elements[0] != elements[1], "duplicate domain element")?;
        let closure = list(&assertions[1])?;
        require(
            closure.len() == 3 && atom(&closure[0])? == "forall",
            "missing finite closure",
        )?;
        let binders = list(&closure[1])?;
        require(binders.len() == 1, "invalid closure binder")?;
        let binder = list(&binders[0])?;
        require(
            binder.len() == 2 && atom(&binder[1])? == sort_name,
            "invalid closure sort",
        )?;
        let variable = atom(&binder[0])?;
        require(
            !elements.iter().any(|element| element == variable),
            "closure binder shadows a domain constant",
        )?;
        let disjunction = list(&closure[2])?;
        require(
            disjunction.len() == 3 && atom(&disjunction[0])? == "or",
            "invalid closure body",
        )?;
        let mut closed = BTreeSet::new();
        for clause in &disjunction[1..] {
            let equality = list(clause)?;
            require(
                equality.len() == 3
                    && atom(&equality[0])? == "="
                    && atom(&equality[1])? == variable,
                "invalid closure equality",
            )?;
            closed.insert(atom(&equality[2])?.to_owned());
        }
        require(
            closed == elements.iter().cloned().collect(),
            "closure does not match distinct elements",
        )?;

        let mut session = Session::new();
        let universe = session
            .declare_sort(&sort_name)
            .map_err(|e| format!("{e:?}"))?;
        let mut declarations = BTreeMap::new();
        let mut rows = Rows::new();
        for signature in &signatures {
            require(
                signature.arguments.len() <= 2
                    && signature.arguments.iter().all(|sort| sort == &sort_name),
                "unsupported argument sort or arity",
            )?;
            require(
                signature.result == sort_name || signature.result == "Bool",
                "unsupported result sort",
            )?;
            let result = if signature.result == "Bool" {
                session.bool_sort()
            } else {
                universe
            };
            let declaration = session
                .declare(
                    &signature.name,
                    &vec![universe; signature.arguments.len()],
                    result,
                )
                .map_err(|e| format!("{e:?}"))?;
            declarations.insert(signature.name.clone(), declaration);
            if signature.arguments.is_empty() && signature.result == sort_name {
                require(
                    elements.contains(&signature.name),
                    "unfixed domain constant",
                )?;
                rows.insert(
                    (signature.name.clone(), vec![]),
                    PinnedValue::Element(signature.name.clone()),
                );
            }
        }
        require(
            elements.iter().all(|e| declarations.contains_key(e)),
            "undeclared domain element",
        )?;
        require(
            elements.iter().all(|element| {
                signatures.iter().any(|signature| {
                    &signature.name == element
                        && signature.arguments.is_empty()
                        && signature.result == sort_name
                })
            }),
            "domain elements must be nullary universe constants",
        )?;
        for pin in &assertions[2..assertions.len() - 1] {
            let fields = list(pin)?;
            require(!fields.is_empty(), "empty pin")?;
            let (application, value) = match atom(&fields[0])? {
                "=" => {
                    require(fields.len() == 3, "invalid function pin")?;
                    let element = atom(&fields[2])?.to_owned();
                    require(elements.contains(&element), "pin outside finite universe")?;
                    (&fields[1], PinnedValue::Element(element))
                }
                "not" => {
                    require(fields.len() == 2, "invalid negative pin")?;
                    (&fields[1], PinnedValue::Bool(false))
                }
                _ => (pin, PinnedValue::Bool(true)),
            };
            let call = list(application)?;
            require(!call.is_empty(), "empty pinned application")?;
            let name = atom(&call[0])?;
            let signature = signatures
                .iter()
                .find(|s| s.name == name)
                .ok_or("unknown pinned declaration")?;
            let arguments = call[1..]
                .iter()
                .map(|a| atom(a).map(str::to_owned))
                .collect::<Result<Vec<_>>>()?;
            require(
                arguments.len() == signature.arguments.len()
                    && arguments.iter().all(|a| elements.contains(a)),
                "invalid pinned arguments",
            )?;
            require(
                matches!(&value, PinnedValue::Bool(_)) == (signature.result == "Bool"),
                "pin result sort mismatch",
            )?;
            require(
                rows.insert((name.to_owned(), arguments), value).is_none(),
                "duplicate table pin",
            )?;
        }
        for signature in &signatures {
            let count = rows
                .keys()
                .filter(|(name, _)| name == &signature.name)
                .count();
            require(
                count == 2usize.pow(signature.arguments.len() as u32),
                "incomplete function table",
            )?;
        }
        let yes = session.bool_const(true).map_err(|e| format!("{e:?}"))?;
        session.assert(yes, None).map_err(|e| format!("{e:?}"))?;
        let seed = session
            .prepare_query(&[], CheckLimits::default())
            .map_err(|e| format!("{e:?}"))?;
        let obligation = assertions.pop().ok_or("missing obligation")?;
        let mut builder = QuantifiedFixtureBuilder::new(&seed).map_err(|e| format!("{e:?}"))?;
        let root = translate(
            &obligation,
            &[],
            &mut builder,
            &seed,
            universe,
            &sort_name,
            &declarations,
        )?;
        builder
            .assertion(seed.assertions()[0].id, root)
            .map_err(|e| format!("{e:?}"))?;
        let snapshot = builder.finish(&control()).map_err(|e| format!("{e:?}"))?;
        Ok(Self {
            snapshot,
            rows,
            elements,
            sat,
            universe,
            signatures,
            declarations,
            obligation,
        })
    }

    pub(super) fn candidate(&self, rows: &Rows) -> CandidateEnvelope {
        let mut builder = CandidateBuilder::new(&self.snapshot).unwrap();
        let booleans = [
            builder.value(ExactValue::Bool(false)),
            builder.value(ExactValue::Bool(true)),
        ];
        let elements = (0..self.elements.len())
            .map(|i| {
                builder.value(ExactValue::Uninterpreted {
                    sort: self.universe,
                    ordinal: i as u32,
                })
            })
            .collect::<Vec<_>>();
        builder.domain(self.universe, elements.clone());
        let value = |value: &PinnedValue| match value {
            PinnedValue::Bool(b) => booleans[usize::from(*b)],
            PinnedValue::Element(name) => {
                elements[self.elements.iter().position(|e| e == name).unwrap()]
            }
        };
        for signature in &self.signatures {
            let table = rows
                .iter()
                .filter(|((name, _), _)| name == &signature.name)
                .map(|((_, arguments), result)| {
                    FunctionRow::new(
                        arguments
                            .iter()
                            .map(|name| {
                                elements[self.elements.iter().position(|e| e == name).unwrap()]
                            })
                            .collect(),
                        value(result),
                    )
                })
                .collect::<Vec<_>>();
            builder.interpretation(
                self.declarations[&signature.name],
                Some(table[0].result),
                table,
            );
        }
        for id in 0..self.snapshot.term_table().query_len() as u32 {
            assert_eq!(
                self.snapshot.term_table().node(id).operator,
                Operator::BoolConst(true)
            );
            builder.reconstructed_term(id, booleans[1]);
        }
        CandidateEnvelope::finite(builder.finish())
    }

    pub(super) fn flipped(&self) -> Rows {
        let mut rows = self.rows.clone();
        let a = &self.elements[0];
        let b = &self.elements[1];
        let key = if self.declarations.contains_key("f") {
            ("f".to_owned(), vec![a.clone()])
        } else if self.declarations.contains_key("q") {
            (
                "q".to_owned(),
                vec![a.clone(), if self.sat { a.clone() } else { b.clone() }],
            )
        } else {
            ("p".to_owned(), vec![b.clone()])
        };
        let value = rows.get_mut(&key).unwrap();
        *value = match value {
            PinnedValue::Bool(value) => PinnedValue::Bool(!*value),
            PinnedValue::Element(value) => {
                PinnedValue::Element(if value == a { b.clone() } else { a.clone() })
            }
        };
        assert_eq!(
            rows.iter()
                .filter(|(key, value)| self.rows.get(*key) != Some(*value))
                .count(),
            1
        );
        rows
    }

    pub(super) fn counterexample(
        &self,
        candidate: &CandidateEnvelope,
        evaluation: &FiniteEvaluation,
        id: WitnessId,
    ) -> Vec<String> {
        assert_eq!(
            evaluate(&self.obligation, &[], &self.rows, &self.elements).unwrap(),
            PinnedValue::Bool(false)
        );
        let mut witness = evaluation.witness(id);
        if let WitnessKind::ExhaustedExistential {
            assignments,
            counterexample,
        } = witness.kind
        {
            assert_eq!(assignments, self.elements.len());
            witness = evaluation.witness(counterexample.unwrap());
        }
        assert_eq!(witness.kind, WitnessKind::FalseUniversal);
        let OriginalFormulaRef::Syntax(root) = self
            .snapshot
            .original_view()
            .unwrap()
            .assertions()
            .next()
            .unwrap()
            .root
        else {
            panic!("expected syntax root")
        };
        let (formula, outer) =
            locate(&self.snapshot, root, witness.node, &self.obligation, &[]).unwrap();
        let fields = list(formula).unwrap();
        let binders = list(&fields[1]).unwrap();
        assert_eq!(outer.len(), witness.environment.len());
        assert_eq!(binders.len(), witness.assignment.len());
        let element = |value: &ValueRef| match candidate.candidate().exact_value(*value).unwrap() {
            ExactValue::Uninterpreted { sort, ordinal } => {
                assert_eq!(*sort, self.universe);
                self.elements[*ordinal as usize].clone()
            }
            _ => panic!("expected a finite domain element"),
        };
        let mut environment = outer
            .into_iter()
            .zip(witness.environment.iter().map(&element))
            .map(|(name, value)| (name, PinnedValue::Element(value)))
            .collect::<Vec<_>>();
        let names = witness.assignment.iter().map(element).collect::<Vec<_>>();
        for (binder, value) in binders.iter().zip(&names) {
            environment.push((
                atom(&list(binder).unwrap()[0]).unwrap().to_owned(),
                PinnedValue::Element(value.clone()),
            ));
        }
        assert_eq!(
            evaluate(&fields[2], &environment, &self.rows, &self.elements).unwrap(),
            PinnedValue::Bool(false)
        );
        names
    }

    pub(super) fn independent_truth(&self, rows: &Rows) -> bool {
        let PinnedValue::Bool(value) =
            evaluate(&self.obligation, &[], rows, &self.elements).unwrap()
        else {
            panic!("Boolean obligation")
        };
        value
    }
}

fn translate(
    form: &SExpr,
    environment: &[(String, Sort)],
    builder: &mut QuantifiedFixtureBuilder<'_>,
    seed: &QuerySnapshot,
    universe: Sort,
    sort_name: &str,
    declarations: &BTreeMap<String, Declaration>,
) -> Result<FixtureNode> {
    if let SExprKind::Atom(_) = &form.kind {
        let name = atom(form)?;
        if let Some(index) = environment
            .iter()
            .rev()
            .position(|(bound, _)| bound == name)
        {
            return builder
                .bound(
                    &environment
                        .iter()
                        .map(|(_, sort)| *sort)
                        .collect::<Vec<_>>(),
                    index as u32,
                )
                .map_err(|e| format!("{e:?}"));
        }
        let declaration = declarations
            .get(name)
            .ok_or_else(|| format!("unknown symbol {name}"))?;
        let signature = seed
            .declaration(*declaration)
            .ok_or("missing declaration")?;
        return builder
            .ground(Operator::Apply(*declaration), signature.result, &[])
            .map_err(|e| format!("{e:?}"));
    }
    let fields = list(form)?;
    require(!fields.is_empty(), "empty term")?;
    let name = atom(&fields[0])?;
    if matches!(name, "forall" | "exists") {
        require(fields.len() == 3, "invalid quantified term")?;
        let binders = list(&fields[1])?;
        require(binders.len() == 1, "unsupported binder group")?;
        let binder = list(&binders[0])?;
        require(
            binder.len() == 2 && atom(&binder[1])? == sort_name,
            "unsupported binder sort",
        )?;
        let mut nested = environment.to_vec();
        nested.push((atom(&binder[0])?.to_owned(), universe));
        let body = translate(
            &fields[2],
            &nested,
            builder,
            seed,
            universe,
            sort_name,
            declarations,
        )?;
        return builder
            .quantifier(
                &environment
                    .iter()
                    .map(|(_, sort)| *sort)
                    .collect::<Vec<_>>(),
                if name == "forall" {
                    OriginalKind::Forall
                } else {
                    OriginalKind::Exists
                },
                &[universe],
                body,
            )
            .map_err(|e| format!("{e:?}"));
    }
    let (operator, sort) = match name {
        _ if environment.iter().any(|(bound, _)| bound == name) => {
            return Err("bound variable used as function".to_owned());
        }
        "not" => (Operator::Not, seed.bool_sort()),
        "=" => {
            require(fields.len() == 3, "unsupported equality arity")?;
            (Operator::Equal, seed.bool_sort())
        }
        "or" => (Operator::Or, seed.bool_sort()),
        "=>" => (Operator::Implies, seed.bool_sort()),
        other => {
            let declaration = declarations
                .get(other)
                .ok_or_else(|| format!("unknown term {other}"))?;
            (
                Operator::Apply(*declaration),
                seed.declaration(*declaration)
                    .ok_or("missing declaration")?
                    .result,
            )
        }
    };
    let arguments = fields[1..]
        .iter()
        .map(|child| {
            translate(
                child,
                environment,
                builder,
                seed,
                universe,
                sort_name,
                declarations,
            )
        })
        .collect::<Result<Vec<_>>>()?;
    builder
        .ground(operator, sort, &arguments)
        .map_err(|e| format!("{e:?}"))
}

fn locate<'a>(
    snapshot: &QuerySnapshot,
    node: OriginalNodeId,
    target: OriginalNodeId,
    formula: &'a SExpr,
    environment: &[String],
) -> Option<(&'a SExpr, Vec<String>)> {
    if node == target {
        return Some((formula, environment.to_vec()));
    }
    let SExprKind::List(fields) = &formula.kind else {
        return None;
    };
    let quantifier = matches!(atom(&fields[0]).ok()?, "forall" | "exists");
    let mut nested = environment.to_vec();
    let children = if quantifier {
        for binder in list(&fields[1]).ok()? {
            nested.push(atom(&list(binder).ok()?[0]).ok()?.to_owned());
        }
        &fields[2..]
    } else {
        &fields[1..]
    };
    let view = snapshot.original_view().ok()?;
    let syntax = view.node(node).ok()?;
    assert_eq!(syntax.arguments.len(), children.len());
    for (&child, formula) in syntax.arguments.iter().zip(children) {
        if let Some(found) = locate(snapshot, child, target, formula, &nested) {
            return Some(found);
        }
    }
    None
}

fn evaluate(
    form: &SExpr,
    environment: &[(String, PinnedValue)],
    rows: &Rows,
    elements: &[String],
) -> Result<PinnedValue> {
    if let SExprKind::Atom(_) = &form.kind {
        let name = atom(form)?;
        return environment
            .iter()
            .rev()
            .find(|(bound, _)| bound == name)
            .map(|(_, value)| value.clone())
            .or_else(|| rows.get(&(name.to_owned(), vec![])).cloned())
            .ok_or_else(|| format!("unknown value {name}"));
    }
    let fields = list(form)?;
    let name = atom(&fields[0])?;
    if matches!(name, "forall" | "exists") {
        let binders = list(&fields[1])?;
        require(binders.len() == 1, "unsupported reference binder group")?;
        let variable = atom(&list(&binders[0])?[0])?;
        let universal = name == "forall";
        for element in elements {
            let mut nested = environment.to_vec();
            nested.push((variable.to_owned(), PinnedValue::Element(element.clone())));
            let value = evaluate(&fields[2], &nested, rows, elements)?;
            require(
                matches!(value, PinnedValue::Bool(_)),
                "non-Boolean reference body",
            )?;
            if value == PinnedValue::Bool(!universal) {
                return Ok(value);
            }
        }
        return Ok(PinnedValue::Bool(universal));
    }
    let arguments = fields[1..]
        .iter()
        .map(|arg| evaluate(arg, environment, rows, elements))
        .collect::<Result<Vec<_>>>()?;
    let boolean = |index: usize| match &arguments[index] {
        PinnedValue::Bool(value) => Ok(*value),
        _ => Err("non-Boolean reference operand".to_owned()),
    };
    Ok(match name {
        "=" => PinnedValue::Bool(arguments[0] == arguments[1]),
        "not" => PinnedValue::Bool(!boolean(0)?),
        "or" => PinnedValue::Bool(
            (0..arguments.len())
                .map(boolean)
                .collect::<Result<Vec<_>>>()?
                .into_iter()
                .any(|b| b),
        ),
        "=>" => PinnedValue::Bool(!boolean(0)? || boolean(1)?),
        _ => {
            let arguments = arguments
                .into_iter()
                .map(|value| match value {
                    PinnedValue::Element(name) => Ok(name),
                    _ => Err("non-domain table argument".to_owned()),
                })
                .collect::<Result<Vec<_>>>()?;
            rows.get(&(name.to_owned(), arguments))
                .cloned()
                .ok_or_else(|| format!("missing table value {name}"))?
        }
    })
}
