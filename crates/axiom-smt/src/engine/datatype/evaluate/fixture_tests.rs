//! The evaluator on every reference-solver model of the datatype reference table: each model is
//! evaluated on the original assertions of its row, read by the reader and translated by the
//! exporter.

use std::collections::BTreeMap;

use crate::certify::dt_eval as e;
use crate::check_control::CheckControl;
use crate::query::CheckLimits;
use crate::term::{Declaration, Operator, Sort, Term};

use super::fixture_format::{gunzip, parse_json, Json};
use super::{export_assertions, Symbols};
use crate::engine::datatype::Input;

const MODELS: &[u8] = include_bytes!("../../../../tests/fixtures/dt/dt_models.jsonl.gz");
const SCRIPTS: &[u8] = include_bytes!("../../../../tests/fixtures/dt/dt_scripts.tsv.gz");
const TABLE: &str = include_str!("../../../../tests/fixtures/dt/dt_rows.tsv");

fn debug(error: impl std::fmt::Debug) -> String {
    format!("{error:?}")
}

fn name(input: &Input, declaration: Declaration) -> String {
    input
        .context
        .declaration(declaration)
        .map(|view| view.name.to_string())
        .unwrap_or_default()
}

/// The declared constants and functions of the row's script by name.
fn named(input: &Input) -> (BTreeMap<String, Term>, BTreeMap<String, Declaration>) {
    let (mut constants, mut functions) = (BTreeMap::new(), BTreeMap::new());
    for term in &input.terms {
        if let Operator::Apply(declaration) = term.operator {
            if term.arguments.is_empty() {
                constants.insert(name(input, declaration), term.term);
            } else {
                functions.insert(name(input, declaration), declaration);
            }
        }
    }
    (constants, functions)
}

/// A table's rows: the argument values and the result.
type Rows = Vec<(Vec<e::Value>, e::Value)>;

struct Translation<'a> {
    input: &'a Input,
    symbols: &'a Symbols,
    model: e::DtModelBuilder<'a>,
}

impl Translation<'_> {
    /// The fixture value `json`, of the reader sort `sort`.
    fn value(&mut self, json: &Json, sort: Sort) -> Result<e::Value, String> {
        if let Some(Json::Bool(value)) = json.get("bool") {
            return self.model.bool(*value).map_err(debug);
        }
        if let Some(Json::Number(ordinal)) = json.get("uninterp").and_then(|u| u.get("ordinal")) {
            let declared = *self.symbols.sorts.get(&sort).ok_or("undeclared sort")?;
            let ordinal = usize::try_from(*ordinal).map_err(|e| e.to_string())?;
            return self.model.uninterp(declared, ordinal).map_err(debug);
        }
        let (Some(Json::Number(ctor)), Some(Json::List(fields))) =
            (json.get("ctor"), json.get("fields"))
        else {
            return Err(format!("unreadable value {json:?}"));
        };
        let instance = self
            .input
            .signature
            .sort_index(sort)
            .ok_or("constructor value of a non-datatype sort")?;
        let ctor = usize::try_from(*ctor).map_err(|e| e.to_string())?;
        let declared = self.input.signature.sorts[instance]
            .constructors
            .get(ctor)
            .ok_or("constructor out of range")?;
        let field_sorts = declared.fields.clone();
        if field_sorts.len() != fields.len() {
            return Err("constructor value arity".into());
        }
        let mut values = Vec::with_capacity(fields.len());
        for (field, sort) in fields.iter().zip(field_sorts) {
            values.push(self.value(field, sort)?);
        }
        let ctor = self.symbols.constructors[instance][ctor];
        self.model.tree(ctor, &values).map_err(debug)
    }

    fn table(
        &mut self,
        json: &Json,
        arguments: &[Sort],
        result: Sort,
    ) -> Result<(e::Value, Rows), String> {
        let default = self.value(json.get("default").ok_or("no default")?, result)?;
        let Some(Json::List(rows)) = json.get("rows") else {
            return Err("no rows".into());
        };
        let mut converted = Vec::with_capacity(rows.len());
        for row in rows {
            let argument = row.get("argument").ok_or("row without argument")?;
            let [sort] = arguments else {
                return Err("fixture rows have one argument".into());
            };
            let argument = self.value(argument, *sort)?;
            let result = self.value(row.get("result").ok_or("row without result")?, result)?;
            converted.push((vec![argument], result));
        }
        Ok((default, converted))
    }
}

/// The evaluator's model of one fixture document over the row's translated symbols.
fn model(
    input: &Input,
    symbols: &Symbols,
    doc: &Json,
    control: &CheckControl,
) -> Result<e::DtModel, String> {
    let (constants, functions) = named(input);
    let mut translation = Translation {
        input,
        symbols,
        model: e::DtModelBuilder::new(&symbols.declarations, control),
    };
    if let Some(Json::Object(values)) = doc.get("constants") {
        for (constant, json) in values {
            let Some(term) = constants.get(constant) else {
                continue;
            };
            let Some(&declared) = symbols.constants.get(term) else {
                continue;
            };
            let sort = input.context.term_sort(*term).map_err(debug)?;
            let value = translation.value(json, sort)?;
            translation.model.constant(declared, value).map_err(debug)?;
        }
    }
    if let Some(Json::Object(tables)) = doc.get("function_tables") {
        for (function, json) in tables {
            let Some(declaration) = functions.get(function) else {
                continue;
            };
            let Some(&declared) = symbols.functions.get(declaration) else {
                continue;
            };
            let view = input.context.declaration(*declaration).map_err(debug)?;
            let (arguments, result) = (view.arguments.to_vec(), view.result);
            let (default, rows) = translation.table(json, &arguments, result)?;
            translation
                .model
                .function(declared, default, &rows)
                .map_err(debug)?;
        }
    }
    if let Some(Json::Object(tables)) = doc.get("selector_tables") {
        for (selector, json) in tables {
            if matches!(json, Json::Null) {
                continue;
            }
            let Some(declaration) = functions.get(selector) else {
                continue;
            };
            let Some(&declared) = symbols.selectors.get(declaration) else {
                continue;
            };
            let view = input.context.declaration(*declaration).map_err(debug)?;
            let (arguments, result) = (view.arguments.to_vec(), view.result);
            let (default, rows) = translation.table(json, &arguments, result)?;
            let rows: Vec<_> = rows
                .into_iter()
                .map(|(arguments, result)| (arguments[0], result))
                .collect();
            translation
                .model
                .selector(declared, default, &rows)
                .map_err(debug)?;
        }
    }
    Ok(translation.model.finish())
}

/// The outcome class of one document: accepted, false, or the refusal's kind.
fn evaluate(script: &str, doc: &Json) -> String {
    let control = CheckControl::new(&CheckLimits::default());
    let (input, _) = match crate::engine::datatype::input_for_test(script) {
        Ok(read) => read,
        Err(error) => return format!("unread script: {error}"),
    };
    let (symbols, vocabulary, assertions) = match export_assertions(&input, &control, usize::MAX) {
        Ok(exported) => exported,
        Err(error) => return format!("untranslated assertions: {error}"),
    };
    let model = match model(&input, &symbols, doc, &control) {
        Ok(model) => model,
        Err(error) => return format!("unbuilt model: {error}"),
    };
    let mut evaluator = e::DtEvaluator::new(
        &symbols.declarations,
        &vocabulary,
        &model,
        &control,
        usize::MAX,
    );
    match evaluator.run(&assertions) {
        Ok(()) => "accepted".into(),
        Err(e::DtOutcome::Refused(refusal)) => {
            let kind = format!("{refusal:?}");
            format!("refused {}", kind.split(['(', ' ']).next().unwrap_or(&kind))
        }
        Err(other) => format!("{other:?}"),
    }
}

#[test]
fn every_reference_model_of_a_sat_row_is_true_or_a_listed_refusal() {
    let verdicts: BTreeMap<&str, &str> = TABLE
        .lines()
        .filter_map(|line| match line.split(' ').collect::<Vec<_>>()[..] {
            [row, "QF_DT" | "QF_UFDT", verdict] => Some((row, verdict)),
            _ => None,
        })
        .collect();
    let scripts = String::from_utf8(gunzip(SCRIPTS).unwrap()).unwrap();
    let scripts: BTreeMap<&str, &str> = scripts
        .lines()
        .map(|line| {
            let mut columns = line.splitn(3, '\t');
            let row = columns.next().unwrap();
            (row, columns.nth(1).unwrap())
        })
        .collect();
    let documents = String::from_utf8(gunzip(MODELS).unwrap()).unwrap();
    let mut classes: BTreeMap<String, usize> = BTreeMap::new();
    let mut refused = Vec::new();
    let mut rows = 0;
    for line in documents.lines() {
        let doc = parse_json(line).unwrap();
        let (Some(Json::Text(row)), Some(Json::Text(solver))) = (doc.get("row"), doc.get("solver"))
        else {
            panic!("a document without its row and solver");
        };
        assert_eq!(verdicts.get(row.as_str()), Some(&"sat"), "{row}");
        let class = evaluate(scripts[row.as_str()], &doc);
        if class != "accepted" {
            refused.push(format!("{row} {solver}: {class}"));
        }
        *classes.entry(class).or_default() += 1;
        rows += 1;
    }
    println!("documents {rows}, outcomes {classes:?}");
    for line in &refused {
        println!("{line}");
    }
    assert_eq!(rows, 4188);
    // The two listed refusal classes: the models omit the selector's value on the other
    // constructor, and one solver's constant is defined through that omitted value.
    let listed = [
        "refused MissingSelectorValue",
        "refused MissingConstantValue",
    ];
    for (class, count) in &classes {
        assert!(
            class == "accepted" || listed.contains(&class.as_str()),
            "{class}: {count}\n{refused:#?}"
        );
    }
    assert_eq!(classes.get("accepted"), Some(&4172));
    assert_eq!(classes.get(listed[0]), Some(&8));
    assert_eq!(classes.get(listed[1]), Some(&8));
    assert!(refused.iter().all(|line| line.contains("-sel-wrong-sat ")));
}
