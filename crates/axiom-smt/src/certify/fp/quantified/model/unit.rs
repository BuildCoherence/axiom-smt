//! Try small values for free scalars in quantified floating-point queries.
//! The binder samples can disprove a universal. Only independent replay
//! of the original assertions can establish a model.
use super::*;

// An encoding witness can constrain a rounded output without fixing the
// operands that produce it. Keep the other projected encodings, vary a
// small set of unprotected inputs, then recompute the ground equalities.
// The original assertions must admit the resulting encodings as well.
pub(super) fn operands(
    commands: &[&SExpr],
    prepared: &[&SExpr],
    originals: &HashMap<String, Value>,
    protected: &HashSet<String>,
    proposals: &[Value],
    parent: &CheckControl,
) -> Option<(String, Environment)> {
    if protected.is_empty() || proposals.is_empty() {
        return None;
    }
    let control = &parent.within_work(1 << 19);
    let mut inputs = Vec::new();
    for (name, value) in originals {
        control.poll().ok()?;
        if let Value::Float(f, _) = value {
            if !protected.contains(name) {
                inputs.push((name, *f));
                if inputs.len() > 2 {
                    return None;
                }
            }
        }
    }
    if inputs.is_empty() {
        return None;
    }
    inputs.sort_by_key(|(name, _)| *name);
    for mut index in 0..3usize.pow(inputs.len() as u32) {
        control.poll().ok()?;
        let mut values = originals.clone();
        for value in values.values_mut() {
            if let Value::Rounding(m) = value {
                *m = 0;
            }
        }
        for (name, f) in &inputs {
            let bits = match index % 3 {
                0 => 0,
                n => (f.bias() as u128 + n as u128 - 1) << (f.precision - 1),
            };
            values.insert((*name).clone(), Value::Float(*f, bits));
            index /= 3;
        }
        let trial = &control.within_work(1 << 16);
        let Ok(Some(recomputed)) =
            repair_equalities(commands, prepared, values, &HashSet::new(), trial)
        else {
            continue;
        };
        // Leave ordinary outputs to the existing repairs, including the
        // NaN proposal for unconstrained coefficients and their aliases.
        if !protected
            .iter()
            .any(|name| originals.get(name) != recomputed.get(name))
        {
            continue;
        }
        let printed = printed_model(recomputed);
        if let Ok(env) = judge_with_samples(commands, &printed, proposals, trial) {
            return Some((printed, env));
        }
    }
    None
}

// Close the body with the proposed values alone. An empty interval
// cover excludes all witnesses to the existential, or all counterexamples
// to the universal. A surviving interval establishes neither.
pub(super) fn refutes_counterexample(
    env: &Environment,
    body: &SExpr,
    binders: &[(String, Sort)],
    existential: bool,
    parent: &CheckControl,
) -> Option<()> {
    if !matches!(binders, [(_, Sort::Float(_))])
        || !env.functions.is_empty()
        || !env.aliases.is_empty()
        || env.values.values().any(|v| {
            !matches!(
                v,
                Value::Float(..) | Value::Bits(..) | Value::Boolean(_) | Value::Rounding(_)
            )
        })
    {
        return None;
    }
    let probe = &parent.within_work(MAX_PREPARATION);
    let (mut closed, term) = substitute(env, body, &env.values, binders, probe).ok()?;
    let condition = if existential {
        term
    } else {
        call(body, "not", vec![term])
    };
    closed.push(call(body, "assert", vec![condition]));
    let refs = closed.iter().collect::<Vec<_>>();
    matches!(
        finite::interval::check(&refs, probe),
        Some(finite::Outcome::Unsat)
    )
    .then_some(())
}

pub(super) fn propose(commands: &[&SExpr], parent: &CheckControl) -> Option<(String, Environment)> {
    let control = &parent.within_work(1 << 21);
    let reader = Environment::default();
    let mut names = Vec::new();
    let mut format = None;
    let mut env = Environment::default();
    let mut ground = Vec::new();
    let mut projection = Vec::new();
    let mut quantified = false;
    let mut words = false;
    for &command in commands {
        control.poll().ok()?;
        let (head, args) = items(command).ok()?.split_first()?;
        match (atom(head)?, args) {
            ("declare-const", [name, sort]) | ("declare-fun", [name, _, sort]) => {
                if args.len() == 3 && !items(&args[1]).ok()?.is_empty() {
                    return None;
                }
                let name = symbol(name).ok()?.to_owned();
                match reader.read_sort(sort).ok()? {
                    Sort::Float(f) if format.is_none_or(|other| other == f) => {
                        format = Some(f);
                        names.push(name);
                        if 2usize.pow(names.len() as u32) > MAX_SAMPLES {
                            return None;
                        }
                    }
                    Sort::Bits(width) if width <= 128 => {
                        words = true;
                        env.values.insert(name, Value::Bits(width, 1.into()));
                    }
                    Sort::Rounding => {
                        env.values.insert(name, Value::Rounding(0));
                    }
                    _ => return None,
                }
            }
            ("assert", [body]) => {
                if has_quantifier(body, control).ok()? {
                    quantified = true;
                    continue;
                }
                ground.push(body);
            }
            _ => return None,
        }
        projection.push(command);
    }
    // Require a ground filter before trying unit flags. Otherwise each
    // assignment can spend the entire trial on quantified word encodings.
    if !quantified || env.values.is_empty() || (words && ground.is_empty()) {
        return None;
    }
    let f = format?;
    let sign = 1u128 << (f.width() - 1);
    let one = (f.bias() as u128) << (f.precision - 1);
    let two = one + (1u128 << (f.precision - 1));
    let points = [0, one, sign | one, two, sign | two].map(|bits| Value::Float(f, bits));
    let mut neighbors = Vec::new();
    if !ground.is_empty() {
        // The next larger magnitude lies just outside an inclusive
        // bound. Only sample closed expressions under the chosen modes.
        let terms = super::super::refutation::instance_terms(&projection, control).ok()?;
        let infinity = ((1u128 << f.exponent) - 1) << (f.precision - 1);
        for term in terms.get(&Sort::Float(f)).into_iter().flatten() {
            if let Ok(Value::Float(_, bits)) = env.eval(term, &HashMap::new(), control) {
                if bits & !sign >= infinity {
                    continue;
                }
                let next = Value::Float(f, bits + 1);
                if !neighbors.contains(&next) {
                    neighbors.push(next);
                }
            }
        }
    }
    let radix = if 3usize.pow(names.len() as u32) <= MAX_SAMPLES {
        3usize
    } else {
        2
    };
    let units = radix.pow(names.len() as u32);
    let total = (units + neighbors.len() * names.len()).min(MAX_SAMPLES);
    for trial in 0..total {
        control.poll().ok()?;
        let mut index = if trial < units { trial } else { 0 };
        for name in &names {
            env.values
                .insert(name.clone(), points[index % radix].clone());
            index /= radix;
        }
        if let Some(extra) = trial.checked_sub(units) {
            env.values.insert(
                names[extra % names.len()].clone(),
                neighbors[extra / names.len()].clone(),
            );
        }
        if !ground.iter().all(|body| {
            matches!(
                env.eval(body, &HashMap::new(), control),
                Ok(Value::Boolean(true))
            )
        }) {
            continue;
        }
        let printed = printed_model(env.values.clone());
        if let Ok(env) =
            judge_with_samples(commands, &printed, &points, &control.within_work(1 << 16))
        {
            return Some((printed, env));
        }
    }
    None
}
