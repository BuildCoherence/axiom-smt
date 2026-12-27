//! Propose a shared word for several guarded decompositions. A literal
//! between two unknown pieces suggests a split, as does a known length.
//! Every choice, including guard polarity, is checked on the original.
use super::*;

struct Layout<'a> {
    joins: Vec<(usize, usize, usize)>,
    lengths: Vec<(usize, &'a Form)>,
    literals: BTreeSet<Vec<CodePoint>>,
}

impl Layout<'_> {
    fn split(
        &self,
        names: &FxHashMap<&str, usize>,
        known: &mut [Option<ConstantValue>],
        control: &CheckControl,
    ) -> Option<bool> {
        let mut lengths = vec![None; known.len()];
        let mut changed = false;
        for &(index, term) in &self.lengths {
            if let Some(ConstantValue::Int(n)) = value(term, names, known, control, 0) {
                let len = usize::try_from(n.as_small()?).ok()?;
                lengths[index] = Some(len);
                if len == 0 && known[index].is_none() {
                    known[index] = Some(ConstantValue::Word(Vec::new()));
                    changed = true;
                }
            }
        }
        for &(root, left, right) in &self.joins {
            control.poll().ok()?;
            if known[left].is_some() || known[right].is_some() {
                continue;
            }
            let Some(ConstantValue::Word(word)) = &known[root] else {
                continue;
            };
            let split = lengths[left]
                .or_else(|| word.len().checked_sub(lengths[right]?))
                .or_else(|| self.anchor(left, right, word, known, control));
            let Some(at) = split.filter(|&at| at <= word.len()) else {
                continue;
            };
            let (prefix, suffix) = word.split_at(at);
            let (a, b) = (prefix.to_vec(), suffix.to_vec());
            known[left] = Some(ConstantValue::Word(a));
            known[right] = Some(ConstantValue::Word(b));
            changed = true;
        }
        Some(changed)
    }

    fn anchor(
        &self,
        left: usize,
        right: usize,
        word: &[CodePoint],
        known: &[Option<ConstantValue>],
        control: &CheckControl,
    ) -> Option<usize> {
        for &(parent, prefix, suffix) in &self.joins {
            control.poll().ok()?;
            let index = if parent == left {
                suffix
            } else if parent == right {
                prefix
            } else {
                continue;
            };
            let Some(ConstantValue::Word(literal)) = &known[index] else {
                continue;
            };
            if literal.is_empty() {
                continue;
            }
            if let Some(at) = word.windows(literal.len()).position(|w| w == literal) {
                return Some(if parent == left {
                    at + literal.len()
                } else {
                    at
                });
            }
        }
        None
    }
}

fn attempt(lowered: &Lowered, control: &Rc<CheckControl>) -> Option<Recovery> {
    let names: FxHashMap<_, _> = lowered
        .declarations
        .iter()
        .enumerate()
        .map(|(i, d)| (d.name.as_str(), i))
        .collect();
    let index = |form: &Form| names.get(form.sym_text()?).copied();
    let mut guards = BTreeSet::new();
    let mut layout = Layout {
        joins: Vec::new(),
        lengths: Vec::new(),
        literals: BTreeSet::new(),
    };
    let mut popularity = vec![0usize; names.len()];
    let mut inputs = vec![0usize; names.len()];
    let mut derived = vec![false; names.len()];
    let mut aliases = Vec::new();
    let mut inline = BTreeSet::new();
    let mut markers = Vec::new();
    let mut guarded_roots = BTreeSet::new();
    let mut pending: Vec<_> = lowered.assertions.iter().map(|f| (f, None)).collect();
    while let Some((form, guard)) = pending.pop() {
        control.poll().ok()?;
        match (form.head(), form.args()) {
            (Some("ite"), Some([condition, yes, _])) => {
                let id = index(condition)?;
                guards.insert(id);
                pending.push((yes, Some(id)));
            }
            (Some("and"), Some(args)) => pending.extend(args.iter().map(|f| (f, guard))),
            (Some("="), Some([a, b])) => {
                for (lhs, rhs) in [(a, b), (b, a)] {
                    if let (Some("str.len"), Some([word])) = (lhs.head(), lhs.args()) {
                        if let Some(i) = index(word) {
                            layout.lengths.push((i, rhs));
                        }
                    }
                    let Some(i) = index(lhs) else {
                        continue;
                    };
                    if let Some(j) = index(rhs) {
                        aliases.push((i, j));
                    }
                    if let Form::Str(literal) = rhs {
                        if !literal.is_empty() && literal.len() <= WORD_LENGTH {
                            layout.literals.insert(literal.clone());
                            if let Some(id) = guard {
                                markers.push((id, literal));
                            }
                        }
                    }
                    if let (Some("str.++"), Some([x, y])) = (rhs.head(), rhs.args()) {
                        derived[i] = true;
                        for (word, fixed) in [(x, y), (y, x)] {
                            if let (Some(j), Form::Str(literal)) = (index(word), fixed) {
                                if !literal.is_empty() && literal.len() <= WORD_LENGTH {
                                    inputs[j] += 1;
                                    inline.insert(literal);
                                }
                            }
                        }
                        if let (Some(l), Some(r)) = (index(x), index(y)) {
                            layout.joins.push((i, l, r));
                            popularity[i] += 1;
                            if let Some(id) = guard {
                                guarded_roots.insert((id, i));
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }

    let (root, &count) = popularity.iter().enumerate().max_by_key(|&(_, n)| n)?;
    let shared_input = count < 2;
    let (root, mut words) = if shared_input {
        // Several outputs share a free piece next to a literal. Start with
        // that piece empty and let lengths determine the remaining splits.
        let (input, &uses) = inputs.iter().enumerate().max_by_key(|&(_, n)| n)?;
        if uses < 2 {
            return None;
        }
        loop {
            let mut changed = false;
            for &(i, j) in &aliases {
                control.poll().ok()?;
                if derived[j] && !derived[i] {
                    derived[i] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if derived[input] {
            return None;
        }
        (input, vec![Vec::new()])
    } else {
        if !(2..=12).contains(&layout.literals.len())
            || layout.literals.iter().map(Vec::len).sum::<usize>() > WORD_LENGTH
        {
            return None;
        }
        (root, layout.literals.iter().cloned().collect::<Vec<_>>())
    };
    words.sort_by_key(|w| w.len() == 1);
    let mut plans = Vec::new();
    if !shared_input && inline.len() <= 12 {
        // Search markers can extend prefixes used to construct fields.
        // Try a word made from just the matching fields and separators.
        let supported =
            |word: &Vec<CodePoint>| inline.iter().any(|p| p.len() > 1 && word.starts_with(p));
        if words.iter().filter(|w| supported(w)).take(2).count() == 2 {
            let mut absent = BTreeSet::new();
            for (id, marker) in markers.iter().copied() {
                control.poll().ok()?;
                if marker.len() > 1 && !supported(marker) {
                    absent.insert(id);
                }
            }
            if !absent.is_empty() {
                let fields = words
                    .iter()
                    .filter(|w| w.len() == 1 || supported(w))
                    .cloned()
                    .collect::<Vec<_>>();
                plans.push((fields, absent));
            }
        }
    }
    plans.push((words, BTreeSet::new()));
    for (mut words, absent) in plans {
        // Prefer positive decompositions of the chosen word. An occurrence
        // in a different word may be absent, so try dropping one such guard.
        for _ in 0..words.len() {
            let separate = guards
                .iter()
                .copied()
                .filter(|&id| !guarded_roots.contains(&(id, root)));
            let mut flips = std::iter::once(None)
                .chain(separate.map(Some))
                .collect::<Vec<_>>();
            if shared_input {
                // A search for a marker absent from the constructed words is
                // more likely to take the negative branch.
                flips.sort_by_key(|flip| {
                    !markers
                        .iter()
                        .any(|&(id, literal)| *flip == Some(id) && !inline.contains(literal))
                });
            }
            for flip in flips {
                let mut known = vec![None; names.len()];
                for &index in &guards {
                    known[index] = Some(ConstantValue::Bool(
                        !absent.contains(&index) && Some(index) != flip,
                    ));
                }
                known[root] = Some(ConstantValue::Word(words.concat()));
                for _ in 0..=known.len() {
                    propagate(&lowered.assertions, &names, &mut known, control)?;
                    if !layout.split(&names, &mut known, control)? {
                        break;
                    }
                }
                if shared_input {
                    for (i, d) in lowered.declarations.iter().enumerate() {
                        if known[i].is_none() && !derived[i] && d.sort.sym_text() == Some("String")
                        {
                            known[i] = defaults(&d.sort);
                        }
                    }
                    propagate(&lowered.assertions, &names, &mut known, control)?;
                }
                #[allow(unused_mut, reason = "Only a planted-model build changes the values.")]
                let mut values = known
                    .into_iter()
                    .zip(&lowered.declarations)
                    .map(|(value, d)| value.or_else(|| defaults(&d.sort)))
                    .collect::<Option<Vec<_>>>()?;
                #[cfg(any(test, feature = "test-panic-injection"))]
                plant_values(&mut values);
                match publish_sat(lowered, &values, control) {
                    ScriptAnswer::Sat => return Some(Recovery::Sat),
                    ScriptAnswer::Stopped(reason) => return Some(Recovery::Stopped(reason)),
                    _ => {}
                }
            }
            words.rotate_left(1);
        }
    }
    None
}

pub(super) fn recover(lowered: &Lowered, control: &Rc<CheckControl>) -> Option<Recovery> {
    if lowered.declarations.len() > VARIABLES * 2
        || lowered.assertions.len() > NODES
        || !lowered
            .assertions
            .iter()
            .any(|form| form.head() == Some("ite"))
    {
        return None;
    }
    let local = Rc::new(control.within_work(WORK));
    let answer = attempt(lowered, &local);
    if let Err(reason) = control.propagate_stop(&local) {
        return Some(Recovery::Stopped(reason));
    }
    if local.work_exhausted() {
        return None;
    }
    answer
}
