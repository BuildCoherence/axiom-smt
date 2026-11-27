use std::collections::HashMap;
use std::fs::{self, OpenOptions};
use std::io::Write;
use std::panic::{catch_unwind, AssertUnwindSafe};
use std::sync::{Arc, RwLock};
use std::time::Instant;

use crate::certify::array_eval::{
    ArrayRole, ArrayRow, ArrayValue, EvalValue, EvaluationBudget, ModelEntry, RoleTable,
    ScalarValue,
};
use crate::certify::array_handoff::{certify_array, ArrayCertification};
use crate::certify::array_instances::{self, InstanceBudget};
use crate::certify::candidate::ExactValue;
use crate::check_control::CheckControl;
#[cfg(feature = "certify")]
use crate::engine::encode::solve_checked;
use crate::engine::encode::{solve, EngineAnswer, EngineStats};
use crate::engine::ir::IrArena;
use crate::model::{FiniteModel, ModelValue};
use crate::query::{
    Assumption, CaptureInputs, CheckLimits, LiveSignature, QuerySnapshot, SessionConfig,
};
use crate::term::{Context, Declaration, Sort, Term};

use super::admit::admit;
use super::lift::{lift, LiftBudget, LiftInput, LiftRefusal, LiftedModel};
use super::reduce::{reduce, reduce_with, ArrayInstance, WitnessCache};
use super::{ArrayBudget, ArrayRefusal, ArrayRoles};

const STAGES: [&str; 9] = [
    "parse",
    "admission",
    "reduction",
    "engine",
    "lift",
    "conversion",
    "evaluation",
    "matcher",
    "certified_check",
];

fn debug_error(error: impl std::fmt::Debug) -> String {
    format!("{error:?}")
}

struct Problem {
    context: Context,
    sorts: HashMap<String, Sort>,
    declarations: HashMap<String, Declaration>,
    roots: Vec<Term>,
    roles: Vec<ArrayRoles>,
    /// One cache for every reduction of this problem, so a repeated run measures reuse.
    witnesses: WitnessCache,
}

impl Problem {
    fn read(text: &str, roles: &str) -> Result<Self, String> {
        // The one reader of an abstract problem and its role table: reference_table's.
        let parsed =
            super::reference_table::problem_from_text("chain", text).map_err(debug_error)?;
        let roles = super::reference_table::parse_roles(&parsed, "chain", None, roles)
            .map_err(debug_error)?;
        Ok(Self::from_reference(parsed, roles))
    }

    fn from_reference(parsed: super::reference_table::Problem, roles: Vec<ArrayRoles>) -> Self {
        Self {
            context: parsed.context,
            sorts: parsed.sorts.into_iter().collect(),
            declarations: parsed.declarations.into_iter().collect(),
            roots: parsed.assertions,
            roles,
            witnesses: WitnessCache::default(),
        }
    }

    fn declaration(&self, name: &str) -> Result<Declaration, String> {
        self.declarations
            .get(name)
            .copied()
            .ok_or_else(|| format!("unknown declaration {name}"))
    }
}

fn snapshot(context: &Context, roots: &[Term]) -> Result<QuerySnapshot, String> {
    let stats = context.storage_stats();
    let (owner, generation, _) = context.bool_sort().identity_key();
    QuerySnapshot::capture_with_ir(
        context,
        CaptureInputs {
            scope: None,
            assertion_depths: Vec::new(),
            generation: 0,
            assertions: Vec::new(),
            assumptions: roots
                .iter()
                .map(|&term| Assumption {
                    term,
                    atom: term,
                    negated: false,
                })
                .collect(),
            assumption_sources: vec![None; roots.len()],
            config: SessionConfig::default(),
            limits: CheckLimits::default(),
            signature: LiveSignature {
                arrays: Vec::new(),
                sorts: (1..stats.live_sorts)
                    .map(|index| {
                        Sort::from_identity_key((owner, generation, u32::try_from(index).unwrap()))
                    })
                    .collect(),
                declarations: (0..stats.live_declarations)
                    .map(|index| context.declaration_at(u32::try_from(index).unwrap()))
                    .collect(),
                definitions: Vec::new(),
                #[cfg(feature = "proofs")]
                sort_aliases: Default::default(),
            },
        },
        Arc::new(RwLock::new(
            IrArena::try_new(context.bool_sort()).map_err(debug_error)?,
        )),
    )
    .map_err(debug_error)
}

fn scalar_values(model: &FiniteModel) -> Result<HashMap<ModelValue, ScalarValue>, String> {
    let mut values = HashMap::new();
    for domain in model.domains() {
        for (ordinal, &value) in domain.values().iter().enumerate() {
            let scalar = match value.as_bool() {
                Some(boolean) => ScalarValue::Boolean(boolean),
                None => ScalarValue::Uninterpreted(ExactValue::Uninterpreted {
                    sort: value.sort(),
                    ordinal: u32::try_from(ordinal).map_err(debug_error)?,
                }),
            };
            values.insert(value, scalar);
        }
    }
    Ok(values)
}

fn convert(
    context: &mut Context,
    lifted: &LiftedModel,
    model: &FiniteModel,
    fresh_defaults: bool,
) -> Result<Vec<ModelEntry>, String> {
    let scalars = scalar_values(model)?;
    let scalar = |value: ModelValue| {
        scalars
            .get(&value)
            .copied()
            .ok_or_else(|| format!("value outside model domain {value:?}"))
    };
    let mut arrays = HashMap::new();
    let mut unconstrained = HashMap::new();
    for sort in &lifted.arrays {
        for (position, array) in sort.arrays.iter().enumerate() {
            let default = if fresh_defaults {
                ScalarValue::Uninterpreted(ExactValue::Uninterpreted {
                    sort: sort.default.sort(),
                    ordinal: u32::try_from(
                        model
                            .domain(sort.default.sort())
                            .map_err(debug_error)?
                            .len()
                            + position,
                    )
                    .map_err(debug_error)?,
                })
            } else {
                scalar(sort.default)?
            };
            let rows = array
                .rows
                .iter()
                .map(|&(index, element)| {
                    Ok(ArrayRow {
                        index: scalar(index)?,
                        element: scalar(element)?,
                    })
                })
                .collect::<Result<Vec<_>, String>>()?;
            arrays.insert(array.value, ArrayValue::from_sample(default, &rows));
        }
        for array in &sort.unconstrained {
            unconstrained.insert(
                array.declaration,
                ArrayValue::from_sample(scalar(sort.default)?, &[]),
            );
        }
    }
    let mut entries = Vec::new();
    for &(declaration, value) in &lifted.constants {
        let constant = context.apply(declaration, &[]).map_err(debug_error)?;
        let value = match arrays.get(&value) {
            Some(array) => EvalValue::Array(array.clone()),
            None => EvalValue::Scalar(scalar(value)?),
        };
        entries.push(ModelEntry { constant, value });
    }
    for (declaration, array) in unconstrained {
        entries.push(ModelEntry {
            constant: context.apply(declaration, &[]).map_err(debug_error)?,
            value: EvalValue::Array(array),
        });
    }
    Ok(entries)
}

fn eval_roles(roles: &[ArrayRoles]) -> RoleTable {
    RoleTable::new(
        roles
            .iter()
            .map(|role| ArrayRole {
                array_sort: role.array,
                index_sort: role.index,
                element_sort: role.element,
                select: role.select,
                store: role.store,
                const_array: role.constant_array,
            })
            .collect(),
    )
}

fn match_roles(roles: &[ArrayRoles]) -> array_instances::RoleTable {
    array_instances::RoleTable::new(
        roles
            .iter()
            .map(|role| array_instances::ArrayRole {
                array_sort: role.array,
                index_sort: role.index,
                element_sort: role.element,
                select: role.select,
                store: role.store,
            })
            .collect(),
    )
}

#[derive(Default)]
struct Row {
    status: String,
    stage: usize,
    times: [f64; 9],
    arrays: usize,
    index_terms: usize,
    witnesses: usize,
    lemmas: [usize; 3],
    instances: u64,
    nodes: [usize; 2],
    declarations: [usize; 2],
    evaluated: bool,
    matched: bool,
    matched_counts: [usize; 3],
    certified: String,
    engine_status: String,
    active: Option<Instant>,
}

impl Row {
    fn begin(&mut self, stage: usize) -> Instant {
        self.stage = stage;
        let start = Instant::now();
        self.active = Some(start);
        start
    }
    fn finish(&mut self, start: Instant) {
        self.times[self.stage] += start.elapsed().as_secs_f64();
        self.active = None;
    }
    fn serialize(&self, file: &str, expected: &str, iteration: usize) -> String {
        let mut fields = vec![
            file.into(),
            expected.into(),
            self.status.clone(),
            STAGES[self.stage].into(),
            self.engine_status.clone(),
            self.arrays.to_string(),
            self.index_terms.to_string(),
            self.witnesses.to_string(),
        ];
        fields.extend(self.lemmas.map(|value| value.to_string()));
        fields.push(self.instances.to_string());
        fields.extend(self.nodes.map(|value| value.to_string()));
        fields.extend(self.declarations.map(|value| value.to_string()));
        fields.push(self.evaluated.to_string());
        fields.push(self.matched.to_string());
        fields.extend(self.matched_counts.map(|value| value.to_string()));
        fields.push(self.certified.clone());
        fields.push(iteration.to_string());
        fields.extend(self.times.map(|value| format!("{value:.9}")));
        fields
            .iter()
            .map(|value| {
                value
                    .replace('\t', "\\t")
                    .replace('\n', "\\n")
                    .replace('\r', "\\r")
            })
            .collect::<Vec<_>>()
            .join("\t")
            + "\n"
    }
}

fn env_bound(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .map(|value| value.parse().expect("numeric budget"))
        .unwrap_or(default)
}

fn array_refusal(error: ArrayRefusal) -> String {
    let category = match error {
        ArrayRefusal::Incomplete { .. } | ArrayRefusal::Stopped(_) => "unknown",
        _ => "refused",
    };
    format!("{category}({error:?})")
}

fn lift_refusal(error: LiftRefusal) -> String {
    let category = match error {
        LiftRefusal::Incomplete { .. } | LiftRefusal::Stopped(_) => "unknown",
        _ => "refused",
    };
    format!("{category}({error:?})")
}

fn chain(problem: &mut Problem, plant: &str, row: &mut Row) -> Result<(), String> {
    let control = CheckControl::new(&CheckLimits::default());
    let budget = ArrayBudget {
        nodes: env_bound("ARRAY_CHAIN_NODES", ArrayBudget::default().nodes),
        lemmas: env_bound("ARRAY_CHAIN_LEMMAS", ArrayBudget::default().lemmas),
    };
    let start = row.begin(1);
    let shape = admit(
        &problem.context,
        &problem.roots,
        &[],
        &problem.roles,
        &budget,
        &control,
    );
    row.finish(start);
    let shape = match shape {
        Ok(shape) => shape,
        Err(error) => {
            row.status = array_refusal(error);
            return Ok(());
        }
    };
    row.arrays = shape.arrays.iter().map(|array| array.terms.len()).sum();
    row.index_terms = shape.indices.iter().map(|index| index.terms.len()).sum();
    row.instances = shape.instances;
    let original = snapshot(&problem.context, &problem.roots)?;
    let before = problem.context.storage_stats();
    row.nodes[0] = before.live_terms;
    row.declarations[0] = before.live_declarations;
    let start = row.begin(2);
    let reduction = reduce_with(
        &mut problem.context,
        &shape,
        &mut problem.witnesses,
        &budget,
        &control,
    );
    row.finish(start);
    let after = problem.context.storage_stats();
    row.nodes[1] = after.live_terms;
    row.declarations[1] = after.live_declarations;
    let reduction = match reduction {
        Ok(reduction) => reduction,
        Err(error) => {
            row.status = array_refusal(error);
            return Ok(());
        }
    };
    row.witnesses = reduction.witnesses.len();
    for lemma in &reduction.lemmas {
        let class = match lemma.instance {
            ArrayInstance::Extensionality { .. } => 0,
            ArrayInstance::SameIndex { .. } => 1,
            ArrayInstance::OtherIndex { .. } => 2,
        };
        row.lemmas[class] += 1;
    }
    let mut final_roots = problem.roots.clone();
    final_roots.extend(reduction.lemmas.iter().filter(|lemma| plant != "omit-witness-rows" || !matches!(lemma.instance, ArrayInstance::OtherIndex { index, .. } if reduction.witnesses.iter().any(|witness| witness.term == index))).map(|lemma| lemma.term));
    let start = row.begin(3);
    let check = snapshot(&problem.context, &final_roots)?;
    let answer = solve(&check, &control, &mut EngineStats::default());
    match answer {
        EngineAnswer::Sat(mut candidate) => {
            row.engine_status = "sat".into();
            candidate.reconstruct(&check).map_err(debug_error)?;
            let (values, artifacts) = candidate.into_parts();
            artifacts.validate_for(&check).map_err(debug_error)?;
            let completed = crate::model::complete_term_values(&check, &values, &control)
                .map_err(debug_error)?;
            let certified = match crate::certify::qf_uf::check_qf_uf(&check, completed, &control)
                .map_err(debug_error)?
            {
                crate::certify::qf_uf::Certification::Certified(candidate) => candidate,
                _ => return Err("UF model certification did not accept".into()),
            };
            let model = FiniteModel::from_certified(check.clone(), certified, &control)
                .map_err(debug_error)?;
            row.finish(start);
            let mut witness_groups = HashMap::<Sort, Vec<Term>>::new();
            for witness in &reduction.witnesses {
                witness_groups
                    .entry(
                        problem
                            .context
                            .term_sort(witness.term)
                            .map_err(debug_error)?,
                    )
                    .or_default()
                    .push(witness.term);
            }
            let witnesses = witness_groups
                .iter()
                .map(|(&sort, terms)| (sort, terms.as_slice()))
                .collect::<Vec<_>>();
            let start = row.begin(4);
            let lifted = lift(
                &LiftInput {
                    context: &problem.context,
                    roles: &problem.roles,
                    shape: &shape,
                    original: &original,
                    check: &check,
                    witnesses: &witnesses,
                },
                &model,
                &LiftBudget {
                    rows: env_bound("ARRAY_CHAIN_ROWS", LiftBudget::default().rows),
                },
                &control,
            );
            row.finish(start);
            let lifted = match lifted {
                Ok(lifted) => lifted,
                Err(error) => {
                    row.status = lift_refusal(error);
                    return Ok(());
                }
            };
            let start = row.begin(5);
            let entries = convert(
                &mut problem.context,
                &lifted,
                &model,
                plant == "fresh-defaults",
            )?;
            row.finish(start);
            let start = row.begin(6);
            let verdict = certify_array(
                &problem.context,
                &problem.roots,
                &[],
                eval_roles(&problem.roles),
                entries,
                EvaluationBudget::default(),
                &control,
            );
            row.finish(start);
            row.status = match verdict {
                ArrayCertification::Accepted(candidate) => {
                    candidate
                        .authorize(candidate.entries())
                        .map_err(debug_error)?;
                    row.evaluated = true;
                    "sat".into()
                }
                ArrayCertification::Veto { obligation } => format!("vetoed({obligation:?})"),
                ArrayCertification::Refused(error) => format!("refused({error:?})"),
                ArrayCertification::Incomplete(error) => format!("unknown({error:?})"),
                ArrayCertification::Stopped(error) => format!("unknown({error:?})"),
            };
        }
        EngineAnswer::Unsat(artifacts) => {
            row.engine_status = "unsat".into();
            artifacts.validate_for(&check).map_err(debug_error)?;
            row.finish(start);
            let start = row.begin(7);
            let mut matched_roots = final_roots.clone();
            if plant == "alter-lemma" {
                if let Some(lemma) = matched_roots.get_mut(problem.roots.len()) {
                    *lemma = problem.context.not(*lemma).map_err(debug_error)?;
                }
            }
            let verdict = array_instances::match_array_instances(
                &problem.context,
                &problem.roots,
                &[],
                &matched_roots,
                &match_roles(&problem.roles),
                InstanceBudget::unbounded(),
                &control,
            );
            row.finish(start);
            row.status = match verdict {
                array_instances::Verdict::Accepted(counts) => {
                    row.matched = true;
                    row.matched_counts =
                        [counts.extensionality, counts.same_index, counts.other_index];
                    "unsat".into()
                }
                array_instances::Verdict::Refused(error) => {
                    format!("refused({:?})", error.refusals())
                }
                array_instances::Verdict::Incomplete { bound, operation } => {
                    format!("unknown({bound:?}, {operation:?})")
                }
                array_instances::Verdict::Stopped(error) => format!("unknown({error:?})"),
            };
            #[cfg(feature = "certify")]
            if row.matched {
                let start = row.begin(8);
                let (answer, evidence) =
                    solve_checked(&check, &control, &mut EngineStats::default());
                row.finish(start);
                row.certified = match answer {
                    EngineAnswer::Unsat(_) if evidence.is_some() => "true".into(),
                    EngineAnswer::CertificateFailure(error) => format!("rejected({error:?})"),
                    EngineAnswer::Rejected(error) => format!("rejected({error:?})"),
                    EngineAnswer::Stopped(error) => format!("unknown({error:?})"),
                    _ => "rejected(no accepted unsat evidence)".into(),
                };
                if row.certified != "true" {
                    row.status = row.certified.clone();
                }
            }
        }
        EngineAnswer::Rejected(error) => {
            row.finish(start);
            row.status = format!("refused({error:?})");
        }
        EngineAnswer::Stopped(error) => {
            row.finish(start);
            row.status = format!("unknown({error:?})");
        }
        EngineAnswer::Incomplete => {
            row.finish(start);
            row.status = "unknown(engine incomplete)".into();
        }
        EngineAnswer::CertificateFailure(error) => match error {},
    }
    Ok(())
}

#[test]
#[ignore]
fn library_chain_sample() {
    let list = std::env::var("ARRAY_CHAIN_LIST").unwrap();
    let output = std::env::var("ARRAY_CHAIN_OUTPUT").unwrap();
    let plant = std::env::var("ARRAY_CHAIN_PLANT").unwrap_or_default();
    assert!(
        ["", "omit-witness-rows", "fresh-defaults", "alter-lemma"].contains(&plant.as_str()),
        "unknown plant"
    );
    let repeats = env_bound("ARRAY_CHAIN_REPEATS", 1);
    let mut output = OpenOptions::new()
        .create(true)
        .append(true)
        .open(output)
        .unwrap();
    for line in fs::read_to_string(list).unwrap().lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        assert_eq!(fields.len(), 4, "file, expected, abstract, roles");
        let mut problem = None;
        for iteration in 0..repeats {
            let mut row = Row::default();
            let start = row.begin(0);
            let result = catch_unwind(AssertUnwindSafe(|| {
                if problem.is_none() {
                    let text = fs::read_to_string(fields[2]).map_err(debug_error)?;
                    let roles = fs::read_to_string(fields[3]).map_err(debug_error)?;
                    problem = Some(Problem::read(&text, &roles)?);
                    row.finish(start);
                }
                chain(problem.as_mut().unwrap(), &plant, &mut row)
            }));
            match result {
                Ok(Ok(())) => {}
                Ok(Err(error)) => row.status = format!("error({error})"),
                Err(payload) => {
                    let message = payload
                        .downcast_ref::<String>()
                        .cloned()
                        .or_else(|| payload.downcast_ref::<&str>().map(|value| (*value).into()))
                        .unwrap_or_else(|| "non-string panic".into());
                    row.status = format!("error(unwind: {message})");
                }
            }
            if let Some(start) = row.active {
                row.finish(start);
            }
            output
                .write_all(
                    row.serialize(fields[0], fields[1], usize::try_from(iteration).unwrap())
                        .as_bytes(),
                )
                .unwrap();
            output.flush().unwrap();
            output.sync_data().unwrap();
        }
    }
    if let Ok(path) = std::env::var("ARRAY_CHAIN_MEMORY") {
        let peak = peak_resident_kib().expect("the process status names its peak resident set");
        fs::write(path, format!("{peak}\n")).unwrap();
    }
}

/// This process's peak resident set in KiB (`VmHWM`): the high-water mark of its own address
/// space, which exec starts afresh, so nothing of the launching process is counted.
fn peak_resident_kib() -> Option<u64> {
    fs::read_to_string("/proc/self/status")
        .ok()?
        .lines()
        .find_map(|line| line.strip_prefix("VmHWM:"))?
        .trim()
        .strip_suffix("kB")?
        .trim()
        .parse()
        .ok()
}

#[test]
fn peak_resident_set_counts_memory_this_process_touched() {
    const HELD: usize = 64 << 20;
    let before = peak_resident_kib().unwrap();
    let held = vec![1u8; HELD];
    assert_eq!(
        held.iter().map(|&byte| u64::from(byte)).sum::<u64>(),
        HELD as u64
    );
    let after = peak_resident_kib().unwrap();
    assert!(after >= (HELD >> 10) as u64, "{before} -> {after} KiB");
}

/// Every admitted row of the reference table, read by the table's own reader, through the whole
/// chain: the table's status, every sat answer lifted and evaluated true on the originals, every
/// unsat lemma set accepted by the matcher with the reduction's class counts (and certified in
/// certify builds).
#[test]
fn every_admitted_table_row_is_answered_and_shown_through_the_chain() {
    use super::reference_table::{self as table, Expected, SolverStatus};

    let reference = table::load_table().expect("the reference table reads");
    let (mut sat, mut unsat) = (0, 0);
    for entry in reference
        .rows
        .iter()
        .filter(|entry| entry.expected == Expected::Admitted)
    {
        let loaded = table::load_row(entry).unwrap_or_else(|error| panic!("{error:?}"));
        let mut problem = Problem::from_reference(loaded.problem, loaded.roles);
        let mut row = Row::default();
        chain(&mut problem, "", &mut row).unwrap_or_else(|error| panic!("{}: {error}", entry.name));
        let expected = match entry.cvc5 {
            SolverStatus::Sat => "sat",
            SolverStatus::Unsat => "unsat",
        };
        assert_eq!(row.status, expected, "{}: the chain's answer", entry.name);
        assert_eq!(
            row.engine_status, expected,
            "{}: the engine's answer",
            entry.name
        );
        if expected == "sat" {
            assert!(
                row.evaluated,
                "{}: the lifted model is evaluated",
                entry.name
            );
            sat += 1;
        } else {
            assert!(row.matched, "{}: the lemma set is matched", entry.name);
            assert_eq!(
                row.matched_counts, row.lemmas,
                "{}: the matcher's class counts are the reduction's",
                entry.name
            );
            #[cfg(feature = "certify")]
            assert_eq!(
                row.certified, "true",
                "{}: the unsat is certified",
                entry.name
            );
            unsat += 1;
        }
    }
    assert_eq!((sat, unsat), (20, 13), "the admitted rows split");
}

/// The repeated run of one problem in one context: after the first chain, a repeat adds no term
/// and no declaration, in the reduction or anywhere else in the chain.
#[test]
fn repeated_chains_of_one_problem_add_no_terms_after_the_first() {
    use super::reference_table as table;

    let reference = table::load_table().expect("the reference table reads");
    let entry = reference
        .rows
        .iter()
        .find(|entry| entry.name == "storeinv_storeinv_invalid_t3_np_nf_ai_00002_001")
        .expect("the measured row");
    let loaded = table::load_row(entry).unwrap_or_else(|error| panic!("{error:?}"));
    let mut problem = Problem::from_reference(loaded.problem, loaded.roles);
    let mut sizes = Vec::new();
    for _ in 0..10 {
        let mut row = Row::default();
        chain(&mut problem, "", &mut row).unwrap();
        assert_eq!(row.status, "sat");
        assert!(row.evaluated);
        let stats = problem.context.storage_stats();
        sizes.push((stats.live_terms, stats.live_declarations));
    }
    assert!(
        sizes.iter().all(|&size| size == sizes[0]),
        "context size per repeat: {sizes:?}"
    );
}

#[test]
fn same_witness_display_name_has_a_fresh_declaration_identity() {
    let mut fixture = super::test_support::Fixture::new();
    let user =
        super::test_support::constant(&mut fixture.context, "__array_w0", fixture.roles.index);
    let equality = fixture.context.equal(fixture.a, fixture.b).unwrap();
    let select = fixture.select(fixture.a, user);
    let scalar = fixture.context.equal(select, fixture.e).unwrap();
    let roots = [equality, scalar];
    let shape = fixture.check(&roots);
    let control = CheckControl::new(&CheckLimits::default());
    let first = reduce(
        &mut fixture.context,
        &shape,
        &ArrayBudget::default(),
        &control,
    )
    .unwrap();
    let second = reduce(
        &mut fixture.context,
        &shape,
        &ArrayBudget::default(),
        &control,
    )
    .unwrap();
    assert_ne!(first.witnesses[0].term, user);
    assert_ne!(
        first.witnesses[0].declaration,
        second.witnesses[0].declaration
    );
    for reduction in [first, second] {
        let mut final_roots = roots.to_vec();
        final_roots.extend(reduction.lemmas.iter().map(|lemma| lemma.term));
        assert!(matches!(
            array_instances::match_array_instances(
                &fixture.context,
                &roots,
                &[],
                &final_roots,
                &match_roles(&[fixture.roles]),
                InstanceBudget::unbounded(),
                &control
            ),
            array_instances::Verdict::Accepted(_)
        ));
    }
    let mut problem = Problem {
        context: fixture.context,
        sorts: HashMap::new(),
        declarations: HashMap::new(),
        roots: roots.to_vec(),
        roles: vec![fixture.roles],
        witnesses: WitnessCache::default(),
    };
    let mut row = Row::default();
    chain(&mut problem, "", &mut row).unwrap();
    assert_eq!(row.status, "sat");
    assert!(row.evaluated);
}

#[test]
fn abstract_let_bindings_are_parallel_and_share_their_terms() {
    let text = "(declare-sort I 0) (declare-fun x () I) (declare-fun y () I) (assert (let ((x y) (y x)) (= x y))) (check-sat)";
    let problem = Problem::read(text, "").unwrap();
    let view = problem.context.term(problem.roots[0]).unwrap();
    assert_eq!(
        problem.context.term(view.argument(0)).unwrap().operator,
        crate::term::Operator::Apply(problem.declarations["y"])
    );
    assert_eq!(
        problem.context.term(view.argument(1)).unwrap().operator,
        crate::term::Operator::Apply(problem.declarations["x"])
    );
}

#[test]
fn constant_constructor_role_survives_problem_read() {
    let text = "(declare-sort I 0) (declare-sort E 0) (declare-sort A 0) (declare-fun sel (A I) E) (declare-fun sto (A I E) A) (declare-fun kon (E) A) (declare-fun e () E) (assert (= (kon e) (kon e))) (check-sat)";
    let problem = Problem::read(text, "A\tI\tE\tsel\tsto\tkon\n").unwrap();
    let symbol = problem.declaration("kon").unwrap();
    assert_eq!(problem.roles[0].constant_array, Some(symbol));
    assert_eq!(
        admit(
            &problem.context,
            &problem.roots,
            &[],
            &problem.roles,
            &ArrayBudget::default(),
            &CheckControl::new(&CheckLimits::default())
        ),
        Err(ArrayRefusal::ConstantArray { symbol })
    );
}

#[test]
fn definitions_row_keeps_the_expanded_input_term_sets() {
    let fixture =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/array/abstract");
    let name = "swap_swap_invalid_t3_np_nf_ai_00009_005";
    let mut problem = Problem::read(
        &std::fs::read_to_string(fixture.join(format!("{name}.smt2"))).unwrap(),
        &std::fs::read_to_string(fixture.join(format!("{name}.roles"))).unwrap(),
    )
    .unwrap();
    let shape = admit(
        &problem.context,
        &problem.roots,
        &[],
        &problem.roles,
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    assert_eq!(shape.arrays[0].stores.len(), 28);
    assert_eq!(shape.arrays[0].pairs.len(), 1);
    assert_eq!(shape.indices[0].terms.len(), 8);
    assert_eq!(shape.instances, 253);
    let result = reduce(
        &mut problem.context,
        &shape,
        &ArrayBudget::default(),
        &CheckControl::new(&CheckLimits::default()),
    )
    .unwrap();
    let name_of = |term| {
        let view = problem.context.term(term).unwrap();
        let crate::term::Operator::Apply(symbol) = view.operator else {
            panic!("index is not a declared constant")
        };
        assert_eq!(view.arguments().count(), 0);
        problem.context.declaration(symbol).unwrap().name.to_owned()
    };
    let names = shape.indices[0]
        .terms
        .iter()
        .map(|&term| name_of(term))
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(
        names,
        ["i0", "i1", "i2", "i3", "i4", "i5", "i7", "i8"]
            .map(str::to_owned)
            .into()
    );
    let store = shape.arrays[0]
        .stores
        .iter()
        .find(|store| name_of(store.index) == "i3")
        .unwrap();
    let others = result
        .lemmas
        .iter()
        .filter_map(|lemma| match lemma.instance {
            ArrayInstance::OtherIndex {
                store: actual,
                index,
                ..
            } if actual.term == store.term => Some(name_of(index)),
            _ => None,
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(
        others,
        ["i0", "i1", "i2", "i4", "i5", "i7", "i8", "__array_w0"]
            .map(str::to_owned)
            .into()
    );
    assert_eq!(result.lemmas.len(), 253);
    if let Ok(path) = std::env::var("ARRAY_COUNT_INDEX_LIST") {
        std::fs::write(
            path,
            others.into_iter().collect::<Vec<_>>().join("\n") + "\n",
        )
        .unwrap();
    }
}

#[test]
#[ignore = "requires the generated and table input list"]
fn all_emitted_instances_match_the_trusted_shapes() {
    let path = std::env::var("ARRAY_COUNT_ADMITTED_LIST").unwrap();
    let inputs = std::fs::read_to_string(path).unwrap();
    let mut count = 0;
    for line in inputs.lines() {
        let fields = line.split('\t').collect::<Vec<_>>();
        let mut problem = Problem::read(
            &std::fs::read_to_string(fields[0]).unwrap(),
            &std::fs::read_to_string(fields[1]).unwrap(),
        )
        .unwrap();
        let control = CheckControl::new(&CheckLimits::default());
        let shape = admit(
            &problem.context,
            &problem.roots,
            &[],
            &problem.roles,
            &ArrayBudget::default(),
            &control,
        )
        .unwrap();
        let result = reduce(
            &mut problem.context,
            &shape,
            &ArrayBudget::default(),
            &control,
        )
        .unwrap();
        assert_eq!(shape.instances, result.lemmas.len() as u64, "{}", fields[0]);
        let mut final_roots = problem.roots.clone();
        final_roots.extend(result.lemmas.iter().map(|lemma| lemma.term));
        let verdict = array_instances::match_array_instances(
            &problem.context,
            &problem.roots,
            &[],
            &final_roots,
            &match_roles(&problem.roles),
            InstanceBudget::unbounded(),
            &control,
        );
        let array_instances::Verdict::Accepted(counts) = verdict else {
            panic!("trusted matcher refused {}: {verdict:?}", fields[0]);
        };
        assert_eq!(
            (counts.same_index + counts.other_index + counts.extensionality) as u64,
            shape.instances,
            "{}",
            fields[0]
        );
        count += 1;
    }
    assert_eq!(count, 5033);
}
