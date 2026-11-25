use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use rug::Integer;

use super::model::{Model, Value};
use super::term::{Arena, Id, Node, Script, Signature, Sort};
use crate::check_control::CheckControl;
use crate::reader::SExpr;

mod binding;
mod circuit;
mod syntax;
pub(in crate::script_route) use binding::literal_false_root;
pub(super) use syntax::{application, literal, sort};

pub(super) fn native(
    commands: &[&SExpr],
    logic: crate::query::Logic,
    control: &CheckControl,
) -> Result<Result<String, crate::certify::UnsatEvidenceLevel>, String> {
    native_with_term_limit(
        commands,
        logic,
        control,
        crate::elaboration::MAX_EXPANDED_NODES,
    )
}

fn native_with_term_limit(
    commands: &[&SExpr],
    logic: crate::query::Logic,
    control: &CheckControl,
    term_limit: usize,
) -> Result<Result<String, crate::certify::UnsatEvidenceLevel>, String> {
    use crate::query::{CheckLimits, SessionConfig};
    use crate::session::Session;
    let limits = || CheckLimits {
        timeout: control.remaining(),
        cancellation: control.cancellation(),
    };
    let config = SessionConfig {
        logic,
        ..SessionConfig::default()
    };
    let mut session = match control.runtime() {
        Some(runtime) => Session::try_with_runtime(config, runtime),
        None => Session::try_with_config(config),
    }
    .map_err(|e| format!("{e:?}"))?;
    for command in commands {
        check_native_term_limit(&session, term_limit, control)?;
        crate::command::execute(&mut session, (*command).clone(), limits())
            .map_err(|e| format!("{e:?}"))?;
        check_native_term_limit(&session, term_limit, control)?;
    }
    check_native_term_limit(&session, term_limit, control)?;
    let status = session.check(&[], limits()).map_err(|e| format!("{e:?}"))?;
    finish_native(session, status, control)
}

fn check_native_term_limit(
    session: &crate::session::Session,
    term_limit: usize,
    control: &CheckControl,
) -> Result<(), String> {
    control.poll().map_err(|e| format!("{e:?}"))?;
    if session.stored_term_count() > term_limit {
        control
            .exhaust(crate::check_control::ResourceKind::Memory)
            .map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

fn finish_native(
    session: crate::session::Session,
    status: crate::session::CheckStatus,
    control: &CheckControl,
) -> Result<Result<String, crate::certify::UnsatEvidenceLevel>, String> {
    use crate::session::CheckStatus;
    match status {
        CheckStatus::Sat => {
            let handle = session.current_model_handle().ok_or("no native model")?;
            Ok(Ok(session
                .serialize_model(handle)
                .map_err(|e| format!("{e:?}"))?))
        }
        CheckStatus::Unsat => Ok(Err(session
            .unsat_evidence_level()
            .ok_or("no native UNSAT evidence")?)),
        CheckStatus::Unknown(crate::session::UnknownReason::Stopped(
            crate::check_control::StopReason::ResourceExhausted(kind),
        )) => {
            let reason = control
                .exhaust(kind)
                .expect_err("resource exhaustion stops native replay");
            Err(format!("{reason:?}"))
        }
        _ => Err("native route incomplete".into()),
    }
}

fn numeric(sort: &Sort, real: bool) -> Sort {
    match sort {
        Sort::BitVec(_) if real => Sort::Real,
        Sort::BitVec(_) => Sort::Int,
        Sort::Array(index, element) => Sort::Array(
            Box::new(numeric(index, real)),
            Box::new(numeric(element, real)),
        ),
        sort => sort.clone(),
    }
}

type WordConstants = Vec<(String, u32, Vec<String>)>;

#[derive(Clone)]
struct Candidate {
    script: Script,
    mapped: Vec<Id>,
    bits: HashMap<(Id, u32), Vec<Id>>,
    boolean_words: bool,
    word_constants: WordConstants,
    circuits: HashMap<Id, binding::Circuit>,
}

pub(super) struct Refutation {
    receipt: Receipt,
}

enum Receipt {
    Words(Box<binding::AcceptedComposite>),
    False(Box<binding::AcceptedFalse>),
}

impl Refutation {
    pub(super) fn level(
        &self,
        levels: &[Vec<SExpr>],
        control: &CheckControl,
    ) -> Option<crate::certify::UnsatEvidenceLevel> {
        match &self.receipt {
            Receipt::Words(receipt) => receipt.bound_level(levels, control),
            Receipt::False(receipt) => receipt.bound_level(levels, control),
        }
    }
}

pub(super) fn solve(
    script: &Script,
    levels: &[Vec<SExpr>],
    real: bool,
    control: &Rc<CheckControl>,
) -> Result<Result<Model, Refutation>, String> {
    if let Some(accepted) = binding::false_refutation(levels, script, real, control)? {
        if accepted.current(levels, script, control) {
            return Ok(Err(Refutation {
                receipt: Receipt::False(Box::new(accepted)),
            }));
        }
        return Err("stale false root receipt".into());
    }
    let initial = lower(script, levels, real, control)?;
    let frozen = binding::FrozenLive::capture(levels, script, real, &initial);
    let Candidate {
        script: mut candidate,
        word_constants,
        ..
    } = initial;
    // A refutation binds the candidate encoding, not the original mixed formula.
    match super::refine::solve(
        &mut candidate,
        real,
        false,
        crate::certify::UnsatEvidenceLevel::Trusted,
        control,
    ) {
        super::refine::Outcome::Sat(mut model) => {
            for (name, width, bits) in word_constants {
                let mut value = Integer::new();
                for (index, bit) in bits.iter().enumerate() {
                    match model.constants.get(bit) {
                        Some(Value::Bool(bit)) => {
                            value.set_bit(index as u32, *bit);
                        }
                        _ => return Err("missing Boolean word value".into()),
                    }
                }
                model.constants.insert(name, Value::BitVec(value, width));
            }
            for (name, sort) in &script.constants {
                if let Some(value) = model.constants.get_mut(name) {
                    *value = restore(value, sort)?;
                }
            }
            for (name, signature) in &script.functions {
                if let Some(table) = model.functions.get_mut(name) {
                    for (args, result) in &mut table.rows {
                        for (value, sort) in args.iter_mut().zip(&signature.arguments) {
                            *value = restore(value, sort)?;
                        }
                        *result = restore(result, &signature.result)?;
                    }
                    if let Some(value) = &mut table.default {
                        *value = restore(value, &signature.result)?;
                    }
                }
            }
            model
                .constants
                .retain(|name, _| script.constants.iter().any(|(n, _)| n == name));
            Ok(Ok(model))
        }
        super::refine::Outcome::Unsat(_) => {
            let accepted = frozen.derive(control)?.replay(levels, script, control)?;
            if accepted.level(levels, script, control).is_none() {
                return Err("stale mixed composite".into());
            }
            Ok(Err(Refutation {
                receipt: Receipt::Words(Box::new(accepted)),
            }))
        }
        super::refine::Outcome::Unknown(reason) => Err(reason),
    }
}

fn lower(
    script: &Script,
    levels: &[Vec<SExpr>],
    real: bool,
    control: &CheckControl,
) -> Result<Candidate, String> {
    let mut lowered = Lowering {
        arena: Arena::new(),
        roots: Vec::new(),
        mapped: Vec::new(),
        control,
        real,
        boolean_words: false,
        bits: HashMap::new(),
        constants: Vec::new(),
        circuits: HashMap::new(),
        names: script
            .constants
            .iter()
            .map(|(name, _)| name.clone())
            .chain(script.functions.keys().cloned())
            .chain(binding::source_names(levels))
            .collect(),
    };
    let mut live = vec![false; script.arena.len()];
    let mut pending = script.roots.clone();
    for (name, _) in &script.constants {
        if let Some(id) = script.arena.lookup(&Node::Var(name.clone())) {
            pending.push(id);
        }
    }
    while let Some(id) = pending.pop() {
        if std::mem::replace(&mut live[id as usize], true) {
            continue;
        }
        if let Node::App(_, args) = script.arena.node(id) {
            pending.extend(args);
        }
    }
    lowered.boolean_words = real && equality_words(script, &live);
    for (index, &reachable) in live.iter().enumerate() {
        if !reachable {
            let zero = lowered.number(Integer::new());
            lowered.mapped.push(zero);
            continue;
        }
        control.poll().map_err(|e| format!("{e:?}"))?;
        let source = index as Id;
        let sort = script.arena.sort(source);
        let mut id = match script.arena.node(source) {
            Node::Number(value) => lowered
                .arena
                .intern(Node::Number(value.clone()), numeric(sort, real)),
            Node::Bool(value) => lowered.arena.intern(Node::Bool(*value), Sort::Bool),
            Node::Var(name) => lowered
                .arena
                .intern(Node::Var(name.clone()), numeric(sort, real)),
            Node::Fresh(n) => lowered.arena.intern(Node::Fresh(*n), numeric(sort, real)),
            Node::Param(..) => {
                return Err("live definition parameter".into());
            }
            Node::App(head, args) => {
                let mapped: Vec<Id> = args.iter().map(|&a| lowered.mapped[a as usize]).collect();
                if let Some(value) = syntax::decimal_constant(head)? {
                    lowered.number(value)
                } else if matches!(head.as_str(), "bv2nat" | "ubv_to_int") {
                    mapped[0]
                } else if head.indexed_text().is_some_and(|name| {
                    name.starts_with("(_ int2bv ") || name.starts_with("(_ nat2bv ")
                }) {
                    let Sort::BitVec(width) = sort else {
                        return Err("conversion result sort".into());
                    };
                    let modulus = lowered.number(Integer::from(1) << *width);
                    lowered
                        .arena
                        .app("mod", vec![mapped[0], modulus], Sort::Int)
                } else if lowered.boolean_words
                    && matches!(head.as_str(), "=" | "distinct")
                    && matches!(script.arena.sort(args[0]), Sort::BitVec(_))
                {
                    let Sort::BitVec(width) = script.arena.sort(args[0]) else {
                        unreachable!()
                    };
                    lowered.compare_words(head, &mapped, *width)?
                } else if lowered.boolean_words && head == "ite" && matches!(sort, Sort::BitVec(_))
                {
                    let Sort::BitVec(width) = sort else {
                        unreachable!()
                    };
                    let yes = lowered.bits(mapped[1], *width)?;
                    let no = lowered.bits(mapped[2], *width)?;
                    let bits = yes
                        .into_iter()
                        .zip(no)
                        .map(|(yes, no)| {
                            lowered
                                .arena
                                .app("ite", vec![mapped[0], yes, no], Sort::Bool)
                        })
                        .collect();
                    let value = lowered.arena.app(head, mapped, numeric(sort, real));
                    lowered.bits.insert((value, *width), bits);
                    value
                } else if syntax::operation(head).is_some() {
                    lowered.bv(source, head, args, &mapped, &script.arena, sort)?
                } else {
                    lowered.arena.app(head, mapped, numeric(sort, real))
                }
            }
        };
        if let Sort::BitVec(width) = sort {
            if real {
                let bits = lowered.bits(id, *width)?;
                if lowered.boolean_words {
                    lowered.bits.remove(&(id, *width));
                    id = lowered.arena.intern(Node::Fresh(source), Sort::Real);
                    lowered.bits.insert((id, *width), bits);
                }
            }
            if !lowered.boolean_words {
                let zero = lowered.number(Integer::new());
                let bound = lowered.number(Integer::from(1) << *width);
                let nonnegative = lowered.arena.bool_app("<=", vec![zero, id]);
                let below = lowered.arena.bool_app("<", vec![id, bound]);
                lowered.roots.extend([nonnegative, below]);
            }
        }
        lowered.mapped.push(id);
    }
    lowered
        .roots
        .extend(script.roots.iter().map(|&a| lowered.mapped[a as usize]));
    let mut word_constants = Vec::new();
    if lowered.boolean_words {
        for (name, sort) in &script.constants {
            if let Sort::BitVec(width) = sort {
                let source = script
                    .arena
                    .lookup(&Node::Var(name.clone()))
                    .ok_or("missing word constant")?;
                let bits = lowered.bits(lowered.mapped[source as usize], *width)?;
                let names = bits
                    .into_iter()
                    .map(|id| match lowered.arena.node(id) {
                        Node::Var(name) => Ok(name.clone()),
                        _ => Err("non-variable constant bit"),
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                word_constants.push((name.clone(), *width, names));
            }
        }
    }
    let candidate = Script {
        arena: lowered.arena,
        roots: lowered.roots,
        constants: script
            .constants
            .iter()
            .filter(|(_, sort)| !lowered.boolean_words || !matches!(sort, Sort::BitVec(_)))
            .map(|(n, s)| (n.clone(), numeric(s, real)))
            .chain(lowered.constants)
            .collect(),
        functions: script
            .functions
            .iter()
            .map(|(n, s)| {
                (
                    n.clone(),
                    Signature {
                        arguments: s.arguments.iter().map(|s| numeric(s, real)).collect(),
                        result: numeric(&s.result, real),
                    },
                )
            })
            .collect(),
        function_order: script.function_order.clone(),
    };
    Ok(Candidate {
        script: candidate,
        mapped: lowered.mapped,
        bits: lowered.bits,
        boolean_words: lowered.boolean_words,
        word_constants,
        circuits: lowered.circuits,
    })
}

fn equality_words(script: &Script, live: &[bool]) -> bool {
    if !script.functions.is_empty() || script.constants.iter().any(|(_, sort)| sort.is_array()) {
        return false;
    }
    for (index, &reachable) in live.iter().enumerate() {
        if !reachable {
            continue;
        }
        if let Node::App(head, args) = script.arena.node(index as Id) {
            if matches!(script.arena.sort(index as Id), Sort::BitVec(_))
                && head != "ite"
                && !matches!(syntax::decimal_constant(head), Ok(Some(_)))
            {
                return false;
            }
            if args
                .iter()
                .any(|&id| matches!(script.arena.sort(id), Sort::BitVec(_)))
                && !matches!(head.as_str(), "=" | "distinct" | "ite")
            {
                return false;
            }
        }
    }
    true
}

struct Lowering<'a> {
    arena: Arena,
    roots: Vec<Id>,
    mapped: Vec<Id>,
    control: &'a CheckControl,
    real: bool,
    boolean_words: bool,
    bits: HashMap<(Id, u32), Vec<Id>>,
    constants: Vec<(String, Sort)>,
    names: HashSet<String>,
    circuits: HashMap<Id, binding::Circuit>,
}

impl Lowering<'_> {
    fn number_sort(&self) -> Sort {
        if self.real {
            Sort::Real
        } else {
            Sort::Int
        }
    }

    fn number(&mut self, n: Integer) -> Id {
        self.arena
            .intern(Node::Number(n.into()), self.number_sort())
    }

    fn bits(&mut self, value: Id, width: u32) -> Result<Vec<Id>, String> {
        if let Some(bits) = self.bits.get(&(value, width)) {
            return Ok(bits.clone());
        }
        let mut bits = Vec::new();
        for i in 0..width {
            self.control.poll().map_err(|e| format!("{e:?}"))?;
            let bit = if let Node::Number(n) = self.arena.node(value) {
                if n.denom() != &1 {
                    return Err("fractional bit-vector value".into());
                }
                self.arena
                    .intern(Node::Bool(n.numer().get_bit(i)), Sort::Bool)
            } else {
                let mut index = self.constants.len();
                let name = loop {
                    let name = format!("__bv_bit_{index}");
                    if self.names.insert(name.clone()) {
                        break name;
                    }
                    index += 1;
                };
                self.constants.push((name.clone(), Sort::Bool));
                self.arena.intern(Node::Var(name), Sort::Bool)
            };
            bits.push(bit);
        }
        if !self.boolean_words {
            let sum = self.sum(&bits);
            let same = self.arena.equal(value, sum);
            self.roots.push(same);
        }
        self.bits.insert((value, width), bits.clone());
        Ok(bits)
    }

    fn compare_words(&mut self, head: &str, words: &[Id], width: u32) -> Result<Id, String> {
        let words = words
            .iter()
            .map(|&word| self.bits(word, width))
            .collect::<Result<Vec<_>, _>>()?;
        let mut comparisons = Vec::new();
        for (index, left) in words.iter().enumerate() {
            let right_words = if head == "=" {
                &words[index + 1..(index + 2).min(words.len())]
            } else {
                &words[index + 1..]
            };
            for right in right_words {
                self.control.poll().map_err(|e| format!("{e:?}"))?;
                let bits: Vec<_> = left
                    .iter()
                    .zip(right)
                    .map(|(&a, &b)| self.arena.equal(a, b))
                    .collect();
                let equal = if bits.len() == 1 {
                    bits[0]
                } else {
                    self.arena.bool_app("and", bits)
                };
                comparisons.push(if head == "distinct" {
                    self.arena.bool_app("not", vec![equal])
                } else {
                    equal
                });
            }
        }
        Ok(if comparisons.len() == 1 {
            comparisons[0]
        } else {
            self.arena.bool_app("and", comparisons)
        })
    }

    fn sum(&mut self, bits: &[Id]) -> Id {
        let zero = self.number(Integer::new());
        let mut sum = Vec::new();
        for (i, &bit) in bits.iter().enumerate() {
            let weight = self.number(Integer::from(1) << i);
            sum.push(
                self.arena
                    .app("ite", vec![bit, weight, zero], self.number_sort()),
            );
        }
        if sum.len() == 1 {
            sum[0]
        } else {
            self.arena.app("+", sum, self.number_sort())
        }
    }
}

fn restore(value: &Value, sort: &Sort) -> Result<Value, String> {
    match (value, sort) {
        (Value::Number(n), Sort::BitVec(width)) if n.denom() == &1 => {
            let modulus = Integer::from(1) << *width;
            let mut n = Integer::from(n.numer() % &modulus);
            if n < 0 {
                n += modulus;
            }
            Ok(Value::BitVec(n, *width))
        }
        (Value::Array(array), Sort::Array(index, element)) => {
            let mut output = super::model::ArrayValue::constant(restore(&array.default, element)?);
            for (key, value) in &array.entries {
                let key = match restore(&Value::Number(key.clone()), index)? {
                    Value::Number(n) => n,
                    Value::BitVec(n, _) => n.into(),
                    _ => return Err("non-numeric array index".into()),
                };
                output.set(key, restore(value, element)?);
            }
            Ok(Value::Array(Rc::new(output)))
        }
        _ => Ok(value.clone()),
    }
}

#[cfg(test)]
mod tests {
    use crate::reader::{FormReader, ReadOutcome};

    fn native_commands() -> Vec<crate::reader::SExpr> {
        let mut reader = FormReader::new("native-replay.smt2");
        reader.feed(b"(declare-const p Bool)(assert p)").unwrap();
        reader.finish();
        let mut commands = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            commands.push(form.to_sexpr());
        }
        commands
    }

    #[test]
    fn native_replay_term_limit_stops_parent() {
        use crate::check_control::{ResourceKind, StopReason};
        let commands = native_commands();
        let refs = commands.iter().collect::<Vec<_>>();
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        let result = super::native_with_term_limit(&refs, crate::query::Logic::QfUfBv, &control, 0);
        assert!(result.is_err());
        assert_eq!(
            control.poll(),
            Err(StopReason::ResourceExhausted(ResourceKind::Memory))
        );
    }

    #[test]
    fn native_child_resource_stop_stops_parent() {
        use crate::check_control::{ResourceKind, StopReason};
        use crate::session::{Session, UnknownReason};
        let reason = StopReason::ResourceExhausted(ResourceKind::Memory);
        let mut session = Session::new();
        session
            .withhold_assertion(UnknownReason::Stopped(reason))
            .unwrap();
        let status = session
            .check(&[], crate::query::CheckLimits::default())
            .unwrap();
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        assert!(super::finish_native(session, status, &control).is_err());
        assert_eq!(control.poll(), Err(reason));
    }

    #[test]
    fn native_replay_term_limit_preserves_small_sat_and_cancellation() {
        let commands = native_commands();
        let refs = commands.iter().collect::<Vec<_>>();
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        assert!(super::native_with_term_limit(
            &refs,
            crate::query::Logic::QfUfBv,
            &control,
            usize::MAX
        )
        .unwrap()
        .is_ok());
        assert_eq!(control.poll(), Ok(()));
        let cancellation = crate::query::CancellationToken::new();
        cancellation.cancel();
        let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits {
            cancellation: Some(cancellation),
            ..Default::default()
        });
        assert!(super::native_with_term_limit(
            &refs,
            crate::query::Logic::QfUfBv,
            &control,
            usize::MAX
        )
        .is_err());
        assert_eq!(
            control.poll(),
            Err(crate::check_control::StopReason::Cancelled)
        );
    }

    #[test]
    fn word_equality_specialization_keeps_numeric_consumers() {
        for (source, expected) in [
            (
                "(declare-const x (_ BitVec 1))(declare-const p Bool)
                (assert (= x (ite p #b0 #b1)))",
                true,
            ),
            ("(declare-const a (Array (_ BitVec 1) Real))", false),
            ("(declare-fun f (Real) Real)", false),
            (
                "(declare-const x (_ BitVec 1))(assert (= (bvadd x x) x))",
                false,
            ),
            ("(declare-const x (_ BitVec 1))(assert (bvult x x))", false),
            (
                "(declare-const x (_ BitVec 1))(assert (= (bv2nat x) (bv2nat x)))",
                false,
            ),
        ] {
            let mut reader = FormReader::new("word-equality");
            reader.feed(source.as_bytes()).unwrap();
            reader.finish();
            let mut commands = Vec::new();
            while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
                commands.push(form.to_sexpr());
            }
            let mut cache = super::super::term::ReadCache::mixed(true);
            let script = cache.read(&[commands]).unwrap();
            assert_eq!(
                super::equality_words(&script, &vec![true; script.arena.len()]),
                expected,
                "{source}"
            );
        }
    }

    #[test]
    fn cached_word_comparisons_preserve_cancellation() {
        let token = crate::query::CancellationToken::new();
        let control = std::rc::Rc::new(crate::check_control::CheckControl::new(
            &crate::query::CheckLimits {
                timeout: None,
                cancellation: Some(token.clone()),
            },
        ));
        let mut lowering = super::Lowering {
            arena: super::Arena::new(),
            roots: Vec::new(),
            mapped: Vec::new(),
            control: &control,
            real: true,
            boolean_words: true,
            bits: std::collections::HashMap::new(),
            constants: Vec::new(),
            names: std::collections::HashSet::new(),
            circuits: std::collections::HashMap::new(),
        };
        let zero = lowering.number(rug::Integer::new());
        let one = lowering.number(rug::Integer::from(1));
        lowering.bits(zero, 1).unwrap();
        lowering.bits(one, 1).unwrap();
        token.cancel();
        assert_eq!(
            lowering.compare_words("=", &[zero, one], 1),
            Err("Cancelled".into())
        );
    }

    fn judge(assertion: &str, model: &str) -> Result<(), String> {
        let mut reader = FormReader::new("mixed-original");
        reader.feed(assertion.as_bytes()).unwrap();
        reader.finish();
        let mut commands = Vec::new();
        while let ReadOutcome::Item(form) = reader.next_form().unwrap() {
            commands.push(form.to_sexpr());
        }
        super::super::judge::judge(&commands.iter().collect::<Vec<_>>(), model)
    }

    #[test]
    fn native_replay_preserves_stopped_checks() {
        let token = crate::query::CancellationToken::new();
        token.cancel();
        let control = crate::check_control::CheckControl::new(&crate::query::CheckLimits {
            timeout: None,
            cancellation: Some(token),
        });
        assert!(super::native(&[], crate::query::Logic::QfUfBv, &control).is_err());
        let control =
            crate::check_control::CheckControl::new(&crate::query::CheckLimits::default());
        assert!(super::native(&[], crate::query::Logic::QfUfBv, &control)
            .unwrap()
            .is_ok());
    }

    #[test]
    fn false_conversion_values_and_sibling_operations_fail_original_evaluation() {
        let source = "(assert (= (bv2nat x) 15))(assert (= ((_ int2bv 4) i) x))";
        assert!(judge(
            source,
            "((define-fun x () (_ BitVec 4) #b1111)(define-fun i () Int (- 1)))"
        )
        .is_ok());
        assert!(judge(
            source,
            "((define-fun x () (_ BitVec 4) #b0111)(define-fun i () Int (- 1)))"
        )
        .is_err());
        assert!(judge(
            source,
            "((define-fun x () (_ BitVec 4) #b1111)(define-fun i () Int 1))"
        )
        .is_err());
        assert!(judge("(assert (= (bvand #b1010 #b1100) #b1110))", "()").is_err());
        assert!(judge("(assert (bvult #b1111 #b0000))", "()").is_err());
        assert!(judge("(assert (bvult #b0010 #b1111))", "()").is_ok());
    }

    #[test]
    fn model_domains_must_match_original_bit_vector_declarations() {
        let source = "(declare-const a (Array (_ BitVec 1) Int))
            (declare-const b (Array (_ BitVec 1) Int))
            (assert (= (select a #b0) (select b #b0)))
            (assert (= (select a #b1) (select b #b1)))
            (assert (distinct a b))";
        let model = "((define-fun a () (Array (_ BitVec 2) Int)
            ((as const (Array (_ BitVec 2) Int)) 0))
            (define-fun b () (Array (_ BitVec 2) Int)
            (store (store ((as const (Array (_ BitVec 2) Int)) 1) #b00 0) #b01 0)))";
        assert!(judge(source, model).is_err());
        let source = "(declare-fun f (Int) (_ BitVec 1))
            (assert (distinct (f 0) (f 1) (f 2)))";
        let model = "((define-fun f ((x Int)) (_ BitVec 2)
            (ite (= x 0) #b00 (ite (= x 1) #b01 #b10))))";
        assert!(judge(source, model).is_err());
        assert!(judge(
            "(declare-const x (_ BitVec 1))(assert (= x x))",
            "((define-fun x () (_ BitVec 2) #b10))"
        )
        .is_err());
    }

    #[test]
    fn finite_index_arrays_compare_every_value_when_defaults_differ() {
        let model = "((define-fun a () (Array (_ BitVec 1) (_ BitVec 1))
            ((as const (Array (_ BitVec 1) (_ BitVec 1))) #b0))
            (define-fun b () (Array (_ BitVec 1) (_ BitVec 1))
            (store (store ((as const (Array (_ BitVec 1) (_ BitVec 1))) #b1) #b0 #b0) #b1 #b0)))";
        assert!(judge("(assert (= a b))", model).is_ok());
        assert!(judge("(assert (distinct a b))", model).is_err());
        let partial = model.replace("#b1 #b0)))", "#b1 #b1)))");
        assert!(judge("(assert (= a b))", &partial).is_err());
        assert!(judge("(assert (distinct a b))", &partial).is_ok());
    }
}
