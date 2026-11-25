use super::clause::{Arena, CRef};
use crate::engine::lit::{Lit, Var};

const STOP_POLL_TICKS: u64 = 4_096;
const MAX_WEIGHT_BREAK: u32 = 20;
const SEED: u64 = 0x9e37_79b9_7f4a_7c15;
const NIL: usize = usize::MAX;
const RADIX_BUCKETS: usize = 256;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Clause {
    Binary([Lit; 2]),
    Long(CRef),
}

impl Clause {
    pub(super) fn lits<'a>(&'a self, arena: &'a Arena) -> &'a [Lit] {
        match self {
            Self::Binary(lits) => lits,
            Self::Long(cref) => arena.lits(*cref),
        }
    }
}

#[derive(Default)]
pub(super) struct Workspace {
    pub(super) binaries: Vec<(Lit, Lit)>,
    binary_scratch: Vec<(Lit, Lit)>,
    pub(super) clauses: Vec<Clause>,
    pub(super) phases: Vec<bool>,
    pub(super) fixed: Vec<bool>,
    best: Vec<bool>,
    occurrences: Vec<Vec<usize>>,
    satisfied: Vec<u32>,
    unsatisfied: Vec<usize>,
    unsatisfied_pos: Vec<usize>,
    candidates: Vec<(Var, u64)>,
}

impl Workspace {
    pub(super) fn clear(&mut self) {
        self.binaries.clear();
        self.binary_scratch.clear();
        self.clauses.clear();
        self.phases.clear();
        self.fixed.clear();
        self.best.clear();
    }

    pub(super) fn clear_search(&mut self, stop: &mut dyn FnMut() -> bool) -> bool {
        let mut poll = SetupPoll::new();
        let mut completed = true;
        for bucket in &mut self.occurrences {
            if completed && !poll.inspect(stop) {
                completed = false;
            }
            bucket.clear();
        }
        self.satisfied.clear();
        self.unsatisfied.clear();
        self.unsatisfied_pos.clear();
        self.candidates.clear();
        completed
    }

    pub(super) fn sort_binaries(
        &mut self,
        poll: &mut SetupPoll,
        stop: &mut dyn FnMut() -> bool,
    ) -> bool {
        self.binary_scratch.clear();
        for _ in 0..self.binaries.len() {
            if !poll.inspect(stop) {
                return false;
            }
            self.binary_scratch.push((Lit(0), Lit(0)));
        }
        for byte in 0..std::mem::size_of::<u64>() {
            let bucket = |&(first, second): &(Lit, Lit)| {
                (((u64::from(first.0) << 32 | u64::from(second.0)) >> (byte * 8))
                    & (RADIX_BUCKETS as u64 - 1)) as usize
            };
            let mut counts = [0usize; RADIX_BUCKETS];
            for pair in &self.binaries {
                if !poll.inspect(stop) {
                    return false;
                }
                counts[bucket(pair)] += 1;
            }
            if counts.contains(&self.binaries.len()) {
                continue;
            }
            let mut offset = 0;
            for count in &mut counts {
                let end = offset + *count;
                *count = offset;
                offset = end;
            }
            for &pair in &self.binaries {
                if !poll.inspect(stop) {
                    return false;
                }
                let index = bucket(&pair);
                self.binary_scratch[counts[index]] = pair;
                counts[index] += 1;
            }
            std::mem::swap(&mut self.binaries, &mut self.binary_scratch);
        }
        let mut unique = 0;
        for index in 0..self.binaries.len() {
            if !poll.inspect(stop) {
                return false;
            }
            if unique == 0 || self.binaries[index] != self.binaries[unique - 1] {
                self.binaries[unique] = self.binaries[index];
                unique += 1;
            }
        }
        self.binaries.truncate(unique);
        true
    }

    pub(super) fn best(&self) -> &[bool] {
        &self.best
    }
}

pub(super) struct WalkResult {
    pub(super) improved: bool,
    pub(super) ticks: u64,
    pub(super) stopped: bool,
}

pub(super) struct SetupPoll {
    remaining: u64,
}

impl SetupPoll {
    pub(super) fn new() -> Self {
        Self { remaining: 0 }
    }

    pub(super) fn inspect(&mut self, stop: &mut dyn FnMut() -> bool) -> bool {
        if self.remaining == 0 {
            if stop() {
                return false;
            }
            self.remaining = STOP_POLL_TICKS;
        }
        self.remaining -= 1;
        true
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(SEED);
        let mut value = self.0;
        value = (value ^ (value >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value = (value ^ (value >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }

    fn below(&mut self, limit: u64) -> u64 {
        self.next() % limit
    }
}

struct Effort<'a> {
    ticks: u64,
    limit: u64,
    next_poll: u64,
    stop: &'a mut dyn FnMut() -> bool,
    stopped: bool,
}

impl Effort<'_> {
    fn spend(&mut self, amount: u64) -> bool {
        if amount > self.limit.saturating_sub(self.ticks) {
            return false;
        }
        let end = self.ticks + amount;
        while self.next_poll <= end {
            self.ticks = self.next_poll;
            self.next_poll = self.next_poll.saturating_add(STOP_POLL_TICKS);
            if (self.stop)() {
                self.stopped = true;
                return false;
            }
        }
        self.ticks = end;
        true
    }
}

pub(super) fn seed(walk: u64, variables: usize, clauses: usize) -> u64 {
    SEED ^ walk.wrapping_mul(0xbf58_476d_1ce4_e5b9)
        ^ (variables as u64).wrapping_mul(0x94d0_49bb_1331_11eb)
        ^ (clauses as u64).wrapping_mul(0xd6e8_feb8_6659_fd93)
}

pub(super) fn search(
    workspace: &mut Workspace,
    arena: &Arena,
    budget: u64,
    random_seed: u64,
    stop: &mut dyn FnMut() -> bool,
) -> WalkResult {
    if !workspace.clear_search(stop) {
        return WalkResult {
            improved: false,
            ticks: 0,
            stopped: true,
        };
    }
    let mut setup_poll = SetupPoll::new();
    let Workspace {
        clauses,
        phases,
        fixed,
        best,
        occurrences,
        satisfied,
        unsatisfied,
        unsatisfied_pos,
        candidates,
        ..
    } = workspace;
    debug_assert_eq!(phases.len(), fixed.len());
    best.clear();
    while occurrences.len() < phases.len() * 2 {
        if !setup_poll.inspect(stop) {
            return WalkResult {
                improved: false,
                ticks: 0,
                stopped: true,
            };
        }
        occurrences.push(Vec::new());
    }
    unsatisfied.reserve(clauses.len());
    let mut effort = Effort {
        ticks: 0,
        limit: budget,
        next_poll: STOP_POLL_TICKS,
        stop,
        stopped: false,
    };
    for (clause_index, clause) in clauses.iter().enumerate() {
        if !setup_poll.inspect(effort.stop) {
            return WalkResult {
                improved: false,
                ticks: effort.ticks,
                stopped: true,
            };
        }
        satisfied.push(0);
        unsatisfied_pos.push(NIL);
        let lits = clause.lits(arena);
        if candidates.capacity() < lits.len() {
            candidates.reserve(lits.len());
        }
        for &lit in lits {
            debug_assert!(lit.var().index() < phases.len());
            if !effort.spend(1) {
                return WalkResult {
                    improved: false,
                    ticks: effort.ticks,
                    stopped: effort.stopped,
                };
            }
            occurrences[lit.index()].push(clause_index);
            if phases[lit.var().index()] != lit.is_negated() {
                satisfied[clause_index] += 1;
            }
        }
    }

    for (clause_index, &count) in satisfied.iter().enumerate() {
        if !setup_poll.inspect(effort.stop) {
            return WalkResult {
                improved: false,
                ticks: effort.ticks,
                stopped: true,
            };
        }
        if count == 0 {
            unsatisfied_pos[clause_index] = unsatisfied.len();
            unsatisfied.push(clause_index);
        }
    }
    let mut best_count = unsatisfied.len();
    let mut improved = false;
    let mut rng = Rng(random_seed);

    while !unsatisfied.is_empty() && effort.ticks < effort.limit {
        let clause_index = unsatisfied[rng.below(unsatisfied.len() as u64) as usize];
        candidates.clear();
        let mut total_weight = 0u64;
        for &lit in clauses[clause_index].lits(arena) {
            if !effort.spend(1) {
                break;
            }
            let variable = lit.var().index();
            if fixed[variable] {
                continue;
            }
            let mut breaks = 0u32;
            for &affected in &occurrences[(!lit).index()] {
                if !effort.spend(1) {
                    break;
                }
                breaks += u32::from(satisfied[affected] == 1);
            }
            if effort.stopped || effort.ticks == effort.limit {
                break;
            }
            let weight = 1u64 << (MAX_WEIGHT_BREAK - breaks.min(MAX_WEIGHT_BREAK));
            total_weight += weight;
            candidates.push((lit.var(), weight));
        }
        if effort.stopped || effort.ticks == effort.limit {
            break;
        }
        if candidates.is_empty() {
            continue;
        }
        let mut choice = rng.below(total_weight);
        let mut variable = candidates[0].0;
        for &(candidate, weight) in candidates.iter() {
            if choice < weight {
                variable = candidate;
                break;
            }
            choice -= weight;
        }

        let old_lit = variable.lit(!phases[variable.index()]);
        let new_lit = !old_lit;
        let update_ticks =
            (occurrences[old_lit.index()].len() + occurrences[new_lit.index()].len()) as u64;
        if !effort.spend(update_ticks) {
            break;
        }
        phases[variable.index()] = !phases[variable.index()];
        for &affected in &occurrences[old_lit.index()] {
            satisfied[affected] -= 1;
            if satisfied[affected] == 0 {
                unsatisfied_pos[affected] = unsatisfied.len();
                unsatisfied.push(affected);
            }
        }
        for &affected in &occurrences[new_lit.index()] {
            if satisfied[affected] == 0 {
                let position = unsatisfied_pos[affected];
                let moved = *unsatisfied.last().expect("unsatisfied clause");
                unsatisfied.swap_remove(position);
                unsatisfied_pos[affected] = NIL;
                if position < unsatisfied.len() {
                    unsatisfied_pos[moved] = position;
                }
            }
            satisfied[affected] += 1;
        }
        if unsatisfied.len() < best_count {
            best_count = unsatisfied.len();
            best.clear();
            for &phase in phases.iter() {
                if !setup_poll.inspect(effort.stop) {
                    effort.stopped = true;
                    break;
                }
                best.push(phase);
            }
            if effort.stopped {
                break;
            }
            improved = true;
        }
    }

    WalkResult {
        improved: improved && !effort.stopped,
        ticks: effort.ticks,
        stopped: effort.stopped,
    }
}

#[cfg(test)]
pub(super) struct SnapshotResult {
    pub(super) phases: Option<Vec<bool>>,
    pub(super) ticks: u64,
    pub(super) stopped: bool,
}

#[cfg(test)]
pub(super) fn search_snapshot(
    clauses: &[Vec<Lit>],
    mut phases: Vec<bool>,
    fixed: &[bool],
    budget: u64,
    random_seed: u64,
    stop: &mut dyn FnMut() -> bool,
) -> SnapshotResult {
    debug_assert_eq!(phases.len(), fixed.len());
    let mut effort = Effort {
        ticks: 0,
        limit: budget,
        next_poll: STOP_POLL_TICKS,
        stop,
        stopped: false,
    };
    let mut occurrences = vec![Vec::new(); phases.len() * 2];
    let mut satisfied = vec![0u32; clauses.len()];
    for (clause_index, clause) in clauses.iter().enumerate() {
        for &lit in clause {
            debug_assert!(lit.var().index() < phases.len());
            if !effort.spend(1) {
                return SnapshotResult {
                    phases: None,
                    ticks: effort.ticks,
                    stopped: effort.stopped,
                };
            }
            occurrences[lit.index()].push(clause_index);
            if phases[lit.var().index()] != lit.is_negated() {
                satisfied[clause_index] += 1;
            }
        }
    }

    let mut unsatisfied = Vec::new();
    let mut unsatisfied_pos = vec![NIL; clauses.len()];
    for (clause_index, &count) in satisfied.iter().enumerate() {
        if count == 0 {
            unsatisfied_pos[clause_index] = unsatisfied.len();
            unsatisfied.push(clause_index);
        }
    }
    let mut best_count = unsatisfied.len();
    let mut best = None;
    let mut rng = Rng(random_seed);
    let mut candidates = Vec::new();

    while !unsatisfied.is_empty() && effort.ticks < effort.limit {
        let clause_index = unsatisfied[rng.below(unsatisfied.len() as u64) as usize];
        candidates.clear();
        let mut total_weight = 0u64;
        for &lit in &clauses[clause_index] {
            if !effort.spend(1) {
                break;
            }
            let variable = lit.var().index();
            if fixed[variable] {
                continue;
            }
            let mut breaks = 0u32;
            for &affected in &occurrences[(!lit).index()] {
                if !effort.spend(1) {
                    break;
                }
                breaks += u32::from(satisfied[affected] == 1);
            }
            if effort.stopped || effort.ticks == effort.limit {
                break;
            }
            let weight = 1u64 << (MAX_WEIGHT_BREAK - breaks.min(MAX_WEIGHT_BREAK));
            total_weight += weight;
            candidates.push((lit.var(), weight));
        }
        if effort.stopped || effort.ticks == effort.limit {
            break;
        }
        if candidates.is_empty() {
            continue;
        }
        let mut choice = rng.below(total_weight);
        let mut variable = candidates[0].0;
        for &(candidate, weight) in &candidates {
            if choice < weight {
                variable = candidate;
                break;
            }
            choice -= weight;
        }

        let old_lit = variable.lit(!phases[variable.index()]);
        let new_lit = !old_lit;
        let update_ticks =
            (occurrences[old_lit.index()].len() + occurrences[new_lit.index()].len()) as u64;
        if !effort.spend(update_ticks) {
            break;
        }
        phases[variable.index()] = !phases[variable.index()];
        for &affected in &occurrences[old_lit.index()] {
            satisfied[affected] -= 1;
            if satisfied[affected] == 0 {
                unsatisfied_pos[affected] = unsatisfied.len();
                unsatisfied.push(affected);
            }
        }
        for &affected in &occurrences[new_lit.index()] {
            if satisfied[affected] == 0 {
                let position = unsatisfied_pos[affected];
                let moved = *unsatisfied.last().expect("unsatisfied clause");
                unsatisfied.swap_remove(position);
                unsatisfied_pos[affected] = NIL;
                if position < unsatisfied.len() {
                    unsatisfied_pos[moved] = position;
                }
            }
            satisfied[affected] += 1;
        }
        if unsatisfied.len() < best_count {
            best_count = unsatisfied.len();
            best = Some(phases.clone());
        }
    }

    SnapshotResult {
        phases: best,
        ticks: effort.ticks,
        stopped: effort.stopped,
    }
}
