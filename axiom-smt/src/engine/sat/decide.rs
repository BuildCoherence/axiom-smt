use crate::engine::lit::{LBool, Lit, Var};

const NIL: u32 = u32::MAX;
const SCORE_LIMIT: f64 = 1e150;

/// EVSIDS: a max-heap on exponentially growing bump increments (MiniSat).
#[derive(Default)]
pub(super) struct ScoreHeap {
    score: Vec<f64>,
    heap: Vec<u32>,
    /// Position of each variable in `heap`, or `NIL`.
    pos: Vec<u32>,
    inc: f64,
}

impl ScoreHeap {
    pub(super) fn new() -> Self {
        Self {
            inc: 1.0,
            ..Self::default()
        }
    }

    pub(super) fn add_var(&mut self) {
        self.score.push(0.0);
        self.pos.push(NIL);
    }

    #[inline]
    pub(super) fn contains(&self, v: u32) -> bool {
        self.pos[v as usize] != NIL
    }

    pub(super) fn insert(&mut self, v: u32) {
        if self.contains(v) {
            return;
        }
        self.pos[v as usize] = self.heap.len() as u32;
        self.heap.push(v);
        self.sift_up(self.heap.len() - 1);
    }

    #[inline]
    pub(super) fn top(&self) -> Option<u32> {
        self.heap.first().copied()
    }

    #[inline]
    pub(super) fn score(&self, v: u32) -> f64 {
        self.score[v as usize]
    }

    pub(super) fn pop(&mut self) -> Option<u32> {
        let top = *self.heap.first()?;
        let last = self.heap.pop().expect("nonempty heap");
        self.pos[top as usize] = NIL;
        if !self.heap.is_empty() {
            self.heap[0] = last;
            self.pos[last as usize] = 0;
            self.sift_down(0);
        }
        Some(top)
    }

    pub(super) fn bump(&mut self, v: u32) {
        let score = &mut self.score[v as usize];
        *score += self.inc;
        if *score > SCORE_LIMIT {
            for s in &mut self.score {
                *s /= SCORE_LIMIT;
            }
            self.inc /= SCORE_LIMIT;
        }
        let pos = self.pos[v as usize];
        if pos != NIL {
            self.sift_up(pos as usize);
        }
    }

    pub(super) fn decay(&mut self, factor: f64) {
        self.inc /= factor;
    }

    /// Empties the heap and keeps the scores.
    pub(super) fn clear(&mut self) {
        for &v in &self.heap {
            self.pos[v as usize] = NIL;
        }
        self.heap.clear();
    }

    /// Replaces the heap contents with `vars`.
    pub(super) fn rebuild(&mut self, vars: impl Iterator<Item = u32>) {
        self.clear();
        self.heap.extend(vars);
        for (i, &v) in self.heap.iter().enumerate() {
            self.pos[v as usize] = i as u32;
        }
        for i in (0..self.heap.len() / 2).rev() {
            self.sift_down(i);
        }
    }

    fn sift_up(&mut self, mut i: usize) {
        let v = self.heap[i];
        let s = self.score[v as usize];
        while i > 0 {
            let parent = (i - 1) / 2;
            let p = self.heap[parent];
            if self.score[p as usize] >= s {
                break;
            }
            self.heap[i] = p;
            self.pos[p as usize] = i as u32;
            i = parent;
        }
        self.heap[i] = v;
        self.pos[v as usize] = i as u32;
    }

    fn sift_down(&mut self, mut i: usize) {
        let v = self.heap[i];
        let s = self.score[v as usize];
        let n = self.heap.len();
        loop {
            let left = 2 * i + 1;
            if left >= n {
                break;
            }
            let right = left + 1;
            let child = if right < n
                && self.score[self.heap[right] as usize] > self.score[self.heap[left] as usize]
            {
                right
            } else {
                left
            };
            let c = self.heap[child];
            if self.score[c as usize] <= s {
                break;
            }
            self.heap[i] = c;
            self.pos[c as usize] = i as u32;
            i = child;
        }
        self.heap[i] = v;
        self.pos[v as usize] = i as u32;
    }
}

/// Variable-move-to-front queue (CaDiCaL): bumped variables move to the back, decisions scan
/// backwards from `search`, behind which every variable is assigned.
pub(super) struct Vmtf {
    prev: Vec<u32>,
    next: Vec<u32>,
    stamp: Vec<u64>,
    last: u32,
    search: u32,
    bumped: u64,
}

impl Vmtf {
    pub(super) fn new() -> Self {
        Self {
            prev: Vec::new(),
            next: Vec::new(),
            stamp: Vec::new(),
            last: NIL,
            search: NIL,
            bumped: 0,
        }
    }

    pub(super) fn add_var(&mut self, v: u32) {
        self.prev.push(NIL);
        self.next.push(NIL);
        self.stamp.push(0);
        self.enqueue(v);
        self.search = v;
    }

    #[inline]
    pub(super) fn stamp(&self, v: u32) -> u64 {
        self.stamp[v as usize]
    }

    fn enqueue(&mut self, v: u32) {
        self.prev[v as usize] = self.last;
        self.next[v as usize] = NIL;
        if self.last != NIL {
            self.next[self.last as usize] = v;
        }
        self.last = v;
        self.bumped += 1;
        self.stamp[v as usize] = self.bumped;
    }

    fn dequeue(&mut self, v: u32) {
        let (p, n) = (self.prev[v as usize], self.next[v as usize]);
        if p != NIL {
            self.next[p as usize] = n;
        }
        if n == NIL {
            self.last = p;
        } else {
            self.prev[n as usize] = p;
        }
    }

    pub(super) fn remove(&mut self, v: u32) {
        let index = v as usize;
        if self.prev[index] == NIL && self.next[index] == NIL && self.last != v {
            return;
        }
        if self.search == v {
            self.search = self.prev[index];
        }
        self.dequeue(v);
        self.prev[index] = NIL;
        self.next[index] = NIL;
    }

    /// Callers bump in increasing stamp order so bumped variables keep their relative order.
    pub(super) fn bump(&mut self, v: u32, unassigned: bool) {
        if self.next[v as usize] == NIL {
            return;
        }
        self.dequeue(v);
        self.enqueue(v);
        if unassigned {
            self.search = v;
        }
    }

    #[inline]
    pub(super) fn on_unassign(&mut self, v: u32) {
        if self.stamp[v as usize] > self.stamp[self.search as usize] {
            self.search = v;
        }
    }

    #[cfg(not(any(test, feature = "certify")))]
    pub(super) fn next_unassigned(&mut self, values: &[LBool]) -> Option<u32> {
        let mut v = self.search;
        while v != NIL && !values[Var(v).pos().index()].is_undef() {
            v = self.prev[v as usize];
        }
        if v != NIL {
            self.search = v;
        }
        (v != NIL).then_some(v)
    }

    #[cfg(any(test, feature = "certify"))]
    pub(super) fn next_unassigned_live(
        &mut self,
        values: &[LBool],
        retired: &[bool],
    ) -> Option<u32> {
        let mut variable = self.search;
        while variable != NIL
            && (retired[variable as usize] || !values[Var(variable).pos().index()].is_undef())
        {
            variable = self.prev[variable as usize];
        }
        if variable != NIL {
            self.search = variable;
        }
        (variable != NIL).then_some(variable)
    }

    /// Restarts the scan at the most recently bumped variable.
    pub(super) fn reset_search(&mut self) {
        self.search = self.last;
    }
}

/// Knuth's reluctant doubling: yields the Luby sequence 1, 1, 2, 1, 1, 2, 4, ...
pub(super) struct Reluctant {
    u: u64,
    v: u64,
}

impl Reluctant {
    pub(super) fn new() -> Self {
        Self { u: 1, v: 1 }
    }

    pub(super) fn current(&self) -> u64 {
        self.v
    }

    pub(super) fn advance(&mut self) {
        if self.u & self.u.wrapping_neg() == self.v {
            self.u += 1;
            self.v = 1;
        } else {
            self.v *= 2;
        }
    }
}

/// Bias-corrected exponential moving average (Biere and Froehlich, POS 2015).
pub(super) struct Ema {
    value: f64,
    biased: f64,
    alpha: f64,
    exp: f64,
}

impl Ema {
    pub(super) fn new(alpha: f64) -> Self {
        Self {
            value: 0.0,
            biased: 0.0,
            alpha,
            exp: 1.0,
        }
    }

    #[inline]
    pub(super) fn update(&mut self, y: f64) {
        self.biased += self.alpha * (y - self.biased);
        if self.exp > 0.0 {
            self.exp *= 1.0 - self.alpha;
            if self.exp < 1e-12 {
                self.exp = 0.0;
            }
            self.value = self.biased / (1.0 - self.exp);
        } else {
            self.value = self.biased;
        }
    }

    #[inline]
    pub(super) fn value(&self) -> f64 {
        self.value
    }
}

/// Saved, target and best phases (Biere and Fleury, POS 2020); `0` marks an unset phase.
/// A forced phase takes precedence over the others at every decision (CaDiCaL `phase`).
#[derive(Default)]
pub(super) struct Phases {
    pub(super) initial: Vec<bool>,
    pub(super) saved: Vec<bool>,
    pub(super) target: Vec<i8>,
    pub(super) best: Vec<i8>,
    pub(super) forced: Vec<i8>,
    pub(super) target_assigned: usize,
    pub(super) best_assigned: usize,
}

impl Phases {
    pub(super) fn add_var(&mut self, initial: bool) {
        self.initial.push(initial);
        self.saved.push(initial);
        self.target.push(0);
        self.best.push(0);
        self.forced.push(0);
    }

    /// Records the phases of the conflict-free prefix `trail` if it is the longest seen so far.
    pub(super) fn update(&mut self, trail: &[Lit], stable: bool) {
        let n = trail.len();
        if stable && n > self.target_assigned {
            for &lit in trail {
                self.target[lit.var().index()] = if lit.is_negated() { -1 } else { 1 };
            }
            self.target_assigned = n;
        }
        if n > self.best_assigned {
            for &lit in trail {
                self.best[lit.var().index()] = if lit.is_negated() { -1 } else { 1 };
            }
            self.best_assigned = n;
        }
    }
}
