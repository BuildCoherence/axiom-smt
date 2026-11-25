use super::*;
use crate::engine::hash::{FxHashMap, FxHashSet};

pub(crate) trait Interpretation: std::fmt::Debug {
    fn eval(
        &self,
        model: &Model,
        formula: &Formula,
        state: &State,
        control: &CheckControl,
    ) -> Result<Option<Value>, Incomplete>;
    fn handles(&self, declaration: Declaration) -> bool;
    fn equal(&self, a: Value, b: Value) -> Option<bool>;
}

#[derive(Debug)]
pub(super) struct Application {
    pub(super) args: Vec<Value>,
    pub(super) value: Value,
}

#[derive(Debug, Default)]
struct ApplicationIndex {
    outputs: FxHashMap<Value, Vec<usize>>,
    arguments: Vec<FxHashMap<Value, Vec<usize>>>,
}

impl ApplicationIndex {
    fn record(
        &mut self,
        row: usize,
        arguments: &[Value],
        output: Value,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        fn insert(
            index: &mut FxHashMap<Value, Vec<usize>>,
            value: Value,
            row: usize,
            control: &CheckControl,
        ) -> Result<(), Incomplete> {
            control.poll().map_err(Incomplete::Stopped)?;
            index.try_reserve(1).map_err(|_| memory_stop(control))?;
            push(index.entry(value).or_default(), row, control)
        }
        insert(&mut self.outputs, output, row, control)?;
        if self.arguments.len() < arguments.len() {
            let additional = arguments.len() - self.arguments.len();
            reserve(&mut self.arguments, additional, control)?;
            self.arguments
                .resize_with(arguments.len(), FxHashMap::default);
        }
        for (index, &value) in self.arguments.iter_mut().zip(arguments) {
            insert(index, value, row, control)?;
        }
        Ok(())
    }

    fn candidates(
        &self,
        target: Option<Value>,
        arguments: &[Option<Value>],
        control: &CheckControl,
    ) -> Result<Option<&[usize]>, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        let mut best = target.map(|value| self.outputs.get(&value).map_or(&[][..], Vec::as_slice));
        for (position, value) in arguments.iter().enumerate() {
            control.poll().map_err(Incomplete::Stopped)?;
            let Some(value) = value else { continue };
            let rows = self
                .arguments
                .get(position)
                .and_then(|index| index.get(value))
                .map_or(&[][..], Vec::as_slice);
            if best.is_none_or(|selected| rows.len() < selected.len()) {
                best = Some(rows);
            }
        }
        Ok(best)
    }
}
#[derive(Debug)]
pub(crate) struct Model {
    interpretation: Option<Box<dyn Interpretation>>,
    pub(super) apps: HashMap<Declaration, Vec<Application>>,
    pub(super) lookup: FxHashMap<Declaration, FxHashMap<Vec<Value>, Value>>,
    row_indices: FxHashMap<Declaration, ApplicationIndex>,
    pub(super) witnesses: Vec<Option<Value>>,
    pub(super) atoms: Vec<Option<Value>>,
    pub(super) disequalities: FxHashSet<(u32, u32)>,
}
impl Model {
    #[cfg(any(test, feature = "certify"))]
    pub(crate) fn from_ground(
        snapshot: &QuerySnapshot,
        values: &[u32],
        export: crate::engine::reconstruct::GroundExport,
        declarations: &HashMap<Declaration, Declaration>,
        witnesses: &[Term],
        atoms: &[Term],
        control: &CheckControl,
    ) -> Result<Self, Incomplete> {
        let crate::engine::reconstruct::GroundExport {
            roots,
            disequalities: pairs,
            undefined,
        } = export;
        let table = snapshot.term_table();
        let value = |id: u32| -> Option<Value> {
            if undefined.binary_search(&id).is_ok() {
                return None;
            }
            let v = *values.get(id as usize)?;
            if table.node(id).sort == snapshot.bool_sort() {
                Some(Value::Bool(v != 0))
            } else {
                roots.get(v as usize).copied().map(Value::Class)
            }
        };
        let mut inverse = HashMap::new();
        inverse
            .try_reserve(declarations.len())
            .map_err(|_| memory_stop(control))?;
        for (&source, &private) in declarations {
            control.poll().map_err(Incomplete::Stopped)?;
            inverse.insert(private, source);
        }
        let mut model = Self {
            interpretation: None,
            apps: HashMap::new(),
            lookup: FxHashMap::default(),
            row_indices: FxHashMap::default(),
            witnesses: Vec::new(),
            atoms: Vec::new(),
            disequalities: FxHashSet::default(),
        };
        for id in 0..table.query_len() as u32 {
            control.poll().map_err(Incomplete::Stopped)?;
            let Operator::Apply(private) = table.node(id).operator else {
                continue;
            };
            let Some(&decl) = inverse.get(&private) else {
                continue;
            };
            let Some(v) = value(id) else {
                continue;
            };
            let mut args = Vec::new();
            reserve(&mut args, table.args(id).len(), control)?;
            let mut known = true;
            for &a in table.args(id) {
                control.poll().map_err(Incomplete::Stopped)?;
                if let Some(v) = value(a) {
                    args.push(v);
                } else {
                    known = false;
                    break;
                }
            }
            if !known {
                continue;
            }
            model.insert_application(decl, args, v, control)?;
        }
        let get = |terms: &[Term]| -> Result<Vec<Option<Value>>, Incomplete> {
            let mut out = Vec::new();
            reserve(&mut out, terms.len(), control)?;
            for &t in terms {
                control.poll().map_err(Incomplete::Stopped)?;
                out.push(table.find(t).and_then(&value));
            }
            Ok(out)
        };
        let mut disequalities = FxHashSet::default();
        disequalities
            .try_reserve(pairs.len())
            .map_err(|_| memory_stop(control))?;
        for pair in pairs {
            control.poll().map_err(Incomplete::Stopped)?;
            disequalities.insert(pair);
        }
        model.witnesses = get(witnesses)?;
        model.atoms = get(atoms)?;
        model.disequalities = disequalities;
        Ok(model)
    }
    pub(crate) fn observed(
        applications: Vec<(Declaration, Vec<Value>, Value)>,
        witnesses: Vec<Option<Value>>,
        atoms: Vec<Option<Value>>,
        interpretation: Box<dyn Interpretation>,
        control: &CheckControl,
    ) -> Result<Self, Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        let mut model = Self {
            interpretation: Some(interpretation),
            apps: HashMap::new(),
            lookup: FxHashMap::default(),
            row_indices: FxHashMap::default(),
            witnesses,
            atoms,
            disequalities: FxHashSet::default(),
        };
        for (declaration, args, value) in applications {
            control.poll().map_err(Incomplete::Stopped)?;
            model.insert_application(declaration, args, value, control)?;
        }
        Ok(model)
    }

    pub(super) fn insert_application(
        &mut self,
        declaration: Declaration,
        args: Vec<Value>,
        value: Value,
        control: &CheckControl,
    ) -> Result<(), Incomplete> {
        control.poll().map_err(Incomplete::Stopped)?;
        self.lookup
            .try_reserve(1)
            .map_err(|_| memory_stop(control))?;
        let values = self.lookup.entry(declaration).or_default();
        if values.contains_key(args.as_slice()) {
            return Ok(());
        }
        self.apps.try_reserve(1).map_err(|_| memory_stop(control))?;
        let rows = self.apps.entry(declaration).or_default();
        self.row_indices
            .try_reserve(1)
            .map_err(|_| memory_stop(control))?;
        self.row_indices.entry(declaration).or_default().record(
            rows.len(),
            &args,
            value,
            control,
        )?;
        values.try_reserve(1).map_err(|_| memory_stop(control))?;
        values.insert(copied(&args, control)?, value);
        push(rows, Application { args, value }, control)
    }

    pub(super) fn candidate_rows(
        &self,
        declaration: Declaration,
        target: Option<Value>,
        arguments: &[Option<Value>],
        control: &CheckControl,
    ) -> Result<Option<&[usize]>, Incomplete> {
        match self.row_indices.get(&declaration) {
            Some(index) => index.candidates(target, arguments, control),
            None => Ok(None),
        }
    }

    pub(super) fn interpreted(&self, formula: &Formula) -> bool {
        matches!(formula, Formula::Ground { operator: Operator::Apply(d), .. }
            if self.interpretation.as_ref().is_some_and(|i| i.handles(*d)))
    }

    pub(super) fn has_interpretation(&self) -> bool {
        self.interpretation.is_some()
    }

    pub(super) fn equal(&self, a: Value, b: Value) -> Option<bool> {
        if a == b {
            return Some(true);
        }
        if let Some(value) = self.interpretation.as_ref().and_then(|i| i.equal(a, b)) {
            return Some(value);
        }
        match (a, b) {
            (Value::Bool(_), Value::Bool(_)) => Some(false),
            (Value::Class(a), Value::Class(b))
                if self.disequalities.contains(&(a.min(b), a.max(b))) =>
            {
                Some(false)
            }
            _ => None,
        }
    }
    pub(crate) fn eval(
        &self,
        f: &Formula,
        state: &State,
        control: &CheckControl,
    ) -> Result<Option<Value>, Incomplete> {
        Evaluation {
            model: self,
            control,
            arguments: Vec::new(),
            depth_used: 0,
            cache: None,
        }
        .eval_at(f, state, 0)
    }
}

pub(super) struct Evaluation<'a, 'f> {
    model: &'a Model,
    control: &'a CheckControl,
    arguments: Vec<Value>,
    depth_used: usize,
    cache: Option<EvaluationCache<'f>>,
}

#[derive(Default)]
struct EvaluationCache<'f> {
    closed: FxHashMap<FormulaKey<'f>, bool>,
    values: FxHashMap<FormulaKey<'f>, (Value, usize)>,
}

#[derive(Clone, Copy)]
struct FormulaKey<'f>(&'f Formula);

impl PartialEq for FormulaKey<'_> {
    fn eq(&self, other: &Self) -> bool {
        std::ptr::eq(self.0, other.0)
    }
}

impl Eq for FormulaKey<'_> {}

impl std::hash::Hash for FormulaKey<'_> {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        std::ptr::hash(self.0, state);
    }
}

impl<'a, 'f> Evaluation<'a, 'f> {
    pub(super) fn new(model: &'a Model, control: &'a CheckControl) -> Self {
        Self {
            model,
            control,
            arguments: Vec::new(),
            depth_used: 0,
            cache: model
                .interpretation
                .is_none()
                .then(EvaluationCache::default),
        }
    }

    pub(super) fn eval(
        &mut self,
        formula: &'f Formula,
        state: &State,
    ) -> Result<Option<Value>, Incomplete> {
        self.eval_at(formula, state, 0)
    }

    fn eval_at(
        &mut self,
        f: &'f Formula,
        state: &State,
        depth: usize,
    ) -> Result<Option<Value>, Incomplete> {
        let control = self.control;
        control.poll().map_err(Incomplete::Stopped)?;
        self.depth_used = self.depth_used.max(depth + 1);
        if depth >= MAX_DEPTH {
            return Ok(None);
        }
        if !matches!(f, Formula::Ground { arguments, .. } if !arguments.is_empty()) {
            return self.eval_uncached(f, state, depth);
        }
        let key = FormulaKey(f);
        let closed = if let Some(cache) = &mut self.cache {
            match cache.closed.get(&key) {
                Some(&closed) => closed,
                None => {
                    let closed = closed_with(f, control)?;
                    cache
                        .closed
                        .try_reserve(1)
                        .map_err(|_| memory_stop(control))?;
                    cache.closed.insert(key, closed);
                    closed
                }
            }
        } else {
            false
        };
        if closed {
            if let Some(&(value, needed)) =
                self.cache.as_ref().and_then(|cache| cache.values.get(&key))
            {
                if needed <= MAX_DEPTH - depth {
                    self.depth_used = self.depth_used.max(depth + needed);
                    return Ok(Some(value));
                }
            }
        }
        let inherited = self.depth_used;
        self.depth_used = depth + 1;
        let result = self.eval_uncached(f, state, depth);
        let needed = self.depth_used - depth;
        self.depth_used = self.depth_used.max(inherited);
        let value = result?;
        if let Some(value) = value.filter(|_| closed) {
            let cache = self.cache.as_mut().expect("closed formula cache");
            cache
                .values
                .try_reserve(1)
                .map_err(|_| memory_stop(control))?;
            cache
                .values
                .entry(key)
                .and_modify(|(_, depth)| *depth = (*depth).min(needed))
                .or_insert((value, needed));
        }
        Ok(value)
    }

    fn eval_uncached(
        &mut self,
        f: &'f Formula,
        state: &State,
        depth: usize,
    ) -> Result<Option<Value>, Incomplete> {
        let control = self.control;
        if let Some(interpretation) = &self.model.interpretation {
            if let Some(value) = interpretation.eval(self.model, f, state, control)? {
                return Ok(Some(value));
            }
        }
        macro_rules! known {
            ($value:expr) => {
                match $value {
                    Some(value) => value,
                    None => return Ok(None),
                }
            };
        }
        let value = match f {
            Formula::Bound { index, .. } => state.get(*index as usize).copied().flatten(),
            Formula::Witness { symbol, .. } => self
                .model
                .witnesses
                .get(*symbol as usize)
                .copied()
                .flatten(),
            Formula::Atom(a) => self.model.atoms.get(a.0 as usize).copied().flatten(),
            Formula::Forall { .. } => None,
            Formula::Ground {
                operator,
                arguments: args,
                ..
            } => {
                macro_rules! ev {
                    ($i:expr) => {
                        self.eval_at(&args[$i], state, depth + 1)
                    };
                }
                macro_rules! boolean {
                    ($i:expr) => {
                        match ev!($i)? {
                            Some(Value::Bool(b)) => Some(b),
                            _ => None,
                        }
                    };
                }
                let b = match operator {
                    Operator::BoolConst(b) => *b,
                    Operator::Apply(d) => {
                        let start = self.arguments.len();
                        reserve(&mut self.arguments, args.len(), control)?;
                        let result = (|| {
                            for arg in args {
                                control.poll().map_err(Incomplete::Stopped)?;
                                let value = known!(self.eval_at(arg, state, depth + 1)?);
                                self.arguments.push(value);
                            }
                            Ok(self
                                .model
                                .lookup
                                .get(d)
                                .and_then(|values| values.get(&self.arguments[start..]))
                                .copied())
                        })();
                        self.arguments.truncate(start);
                        return result;
                    }
                    Operator::Not => !known!(boolean!(0)),
                    Operator::And | Operator::Or => {
                        let decisive = matches!(operator, Operator::Or);
                        let mut unknown = false;
                        let mut decided = false;
                        for i in 0..args.len() {
                            control.poll().map_err(Incomplete::Stopped)?;
                            match boolean!(i) {
                                Some(b) if b == decisive => {
                                    decided = true;
                                    break;
                                }
                                None => unknown = true,
                                _ => {}
                            }
                        }
                        if decided {
                            decisive
                        } else if unknown {
                            return Ok(None);
                        } else {
                            !decisive
                        }
                    }
                    Operator::Implies => {
                        let n = args.len() - 1;
                        let mut unknown = false;
                        let mut false_ant = false;
                        for i in 0..n {
                            control.poll().map_err(Incomplete::Stopped)?;
                            match boolean!(i) {
                                Some(false) => {
                                    false_ant = true;
                                    break;
                                }
                                None => unknown = true,
                                _ => {}
                            }
                        }
                        if false_ant {
                            true
                        } else {
                            match boolean!(n) {
                                Some(true) => true,
                                Some(false) if !unknown => false,
                                _ => return Ok(None),
                            }
                        }
                    }
                    Operator::Ite => {
                        let index = if known!(boolean!(0)) { 1 } else { 2 };
                        return ev!(index);
                    }
                    Operator::Xor => {
                        let mut v = false;
                        for i in 0..args.len() {
                            control.poll().map_err(Incomplete::Stopped)?;
                            v ^= known!(boolean!(i));
                        }
                        v
                    }
                    Operator::Equal => {
                        let a = known!(ev!(0)?);
                        let mut unknown = false;
                        let mut diff = false;
                        for i in 1..args.len() {
                            control.poll().map_err(Incomplete::Stopped)?;
                            match self.model.equal(a, known!(ev!(i)?)) {
                                Some(false) => diff = true,
                                None => unknown = true,
                                _ => {}
                            }
                        }
                        if diff {
                            false
                        } else if unknown {
                            return Ok(None);
                        } else {
                            true
                        }
                    }
                    Operator::Distinct => {
                        let mut values = Vec::new();
                        reserve(&mut values, args.len(), control)?;
                        for arg in args {
                            control.poll().map_err(Incomplete::Stopped)?;
                            values.push(known!(self.eval_at(arg, state, depth + 1)?));
                        }
                        let mut same = false;
                        let mut unknown = false;
                        for i in 0..args.len() {
                            control.poll().map_err(Incomplete::Stopped)?;
                            for j in i + 1..args.len() {
                                control.poll().map_err(Incomplete::Stopped)?;
                                match self.model.equal(values[i], values[j]) {
                                    Some(true) => same = true,
                                    None => unknown = true,
                                    _ => {}
                                }
                            }
                        }
                        if same {
                            false
                        } else if unknown {
                            return Ok(None);
                        } else {
                            true
                        }
                    }
                    _ => return Ok(None),
                };
                Some(Value::Bool(b))
            }
        };
        Ok(value)
    }
}
