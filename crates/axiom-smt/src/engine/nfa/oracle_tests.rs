//! An independent enumerator: regular expressions over the fixed alphabet
//! interpreted by structural recursion on the expression and the word only,
//! plus the exhaustive agreement of that interpretation with the NFA
//! operations, the language laws, and the construction traps. The
//! enumerator never calls the operations or the production membership.

use crate::check_control::CheckControl;
use crate::engine::hash::FxHashSet;
use crate::query::CheckLimits;
use crate::regular_language::{CodePoint, Interval, Nfa, NfaContents, NfaSource, NfaStateId};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::OnceLock;
use std::thread;

use super::boolean::{complement, determinize, difference, emptiness, intersection};
use super::operations::*;
use super::provenance::{recheck_step, OperationCounts, ProvenanceRefusal, Provenanced};
use super::{NfaBudget, NfaBuilder, NfaOperation};

/// The three symbols the word corpus is built from: code point 0, 'a', 'b'.
const SYMBOLS: [u32; 3] = [0, 0x61, 0x62];

/// The deterministic power copy counts and bounded-loop bound pairs the
/// corpus uses.
const POWER_COUNTS: [u32; 4] = [0, 1, 2, 3];
const LOOP_BOUNDS: [(u32, u32); 4] = [(0, 1), (1, 2), (0, 0), (2, 1)];

/// The fixed seed of the depth-three expression generator.
const SEED: u64 = 0x9E37_79B9_7F4A_7C15;
const SEEDED_DEPTH3: usize = 240;

/// One expression node; atom indices 0..=6 are the fixed atoms, the other
/// variants reference earlier node indices.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Node {
    Atom(u8),
    Union(u32, u32),
    Concat(u32, u32),
    Star(u32),
    Plus(u32),
    OptionOp(u32),
    Power(u32, u32),
    Loop(u32, u32, u32),
    Complement(u32),
    Inter(u32, u32),
    Diff(u32, u32),
}

/// The deterministic corpus: every expression of nesting depth at most two
/// over the atoms, then the seeded depth-three expressions.
struct Corpus {
    nodes: Vec<Node>,
}

impl Corpus {
    fn push(&mut self, node: Node) -> u32 {
        let index = self.nodes.len() as u32;
        self.nodes.push(node);
        index
    }

    fn get(&self, index: u32) -> &Node {
        &self.nodes[index as usize]
    }
}

/// One membership row per (node, substring) of one word: `SLOTS` is the
/// maximum number of substrings of a length-five word.
const SLOTS: usize = 21;

/// The slot of the substring (i, j) of one word, counted in the fixed
/// (i, j)-order.
fn slot_of(len: usize, i: usize, j: usize) -> usize {
    let before = i * (len + 1) - i * i.saturating_sub(1) / 2;
    before + (j - i)
}

/// Maps (i, j) of one word to its slot; invalid pairs map to `SLOTS`.
fn slot_map(len: usize) -> Vec<usize> {
    let mut map = vec![SLOTS; (len + 1) * (len + 1)];
    for i in 0..=len {
        for j in i..=len {
            map[i * (len + 1) + j] = slot_of(len, i, j);
        }
    }
    map
}

fn atom_membership(index: u8, word: &[u32]) -> bool {
    match index {
        0 => false,
        1 => word.is_empty(),
        2 => *word == [0x61],
        3 => *word == [0x62],
        4 => *word == [0x61, 0x62],
        5 => word.len() == 1 && word[0] >= 0x61 && word[0] <= 0x62,
        6 => word.len() == 1 && word[0] <= 0x2FFFF,
        _ => false,
    }
}

/// The table bit of one earlier node on one substring of the word.
fn bit(table: &[u8], word: &[u32], map: &[usize], index: u32, range: &[u32]) -> bool {
    // `range` is always a contiguous substring slice of `word`.
    let len = word.len();
    let i = unsafe { range.as_ptr().offset_from(word.as_ptr()) } as usize;
    let j = i + range.len();
    table[(index as usize) * SLOTS + map[i * (len + 1) + j]] != 0
}

/// Star on one substring: the substring is empty, or some non-empty prefix
/// is in the operand and the rest is in the star; dynamic programming over
/// positions so a nullable operand cannot loop.
fn star_range(table: &[u8], word: &[u32], map: &[usize], operand: u32, range: &[u32]) -> bool {
    let l = range.len();
    let mut dp = [false; 6];
    dp[l] = true;
    for p in (0..l).rev() {
        let mut ok = false;
        for q in (p + 1)..=l {
            if dp[q] && bit(table, word, map, operand, &range[p..q]) {
                ok = true;
                break;
            }
        }
        dp[p] = ok;
    }
    dp[0]
}

/// Plus on one substring: a prefix in the operand (possibly empty, when the
/// operand is nullable), the rest in the star of the operand.
fn plus_range(table: &[u8], word: &[u32], map: &[usize], operand: u32, range: &[u32]) -> bool {
    let l = range.len();
    for q in 0..=l {
        if bit(table, word, map, operand, &range[..q])
            && star_range(table, word, map, operand, &range[q..])
        {
            return true;
        }
    }
    false
}

/// Power on one substring: exactly `copies` pieces, each piece in the
/// operand, possibly empty.
fn power_range(
    table: &[u8],
    word: &[u32],
    map: &[usize],
    operand: u32,
    copies: u32,
    range: &[u32],
) -> bool {
    if copies == 0 {
        return range.is_empty();
    }
    let l = range.len();
    for q in 0..=l {
        if bit(table, word, map, operand, &range[..q])
            && power_range(table, word, map, operand, copies - 1, &range[q..])
        {
            return true;
        }
    }
    false
}

/// Bounded loop on one substring: `lo` to `hi` copies, or nothing when
/// `lo > hi`.
fn loop_range(
    table: &[u8],
    word: &[u32],
    map: &[usize],
    operand: u32,
    lo: u32,
    hi: u32,
    range: &[u32],
) -> bool {
    if lo > hi {
        return false;
    }
    let mut k = lo;
    while k <= hi {
        if power_range(table, word, map, operand, k, range) {
            return true;
        }
        k += 1;
    }
    false
}

/// One node's membership on every substring of one word, reading only the
/// earlier nodes' table rows.
fn eval_node(
    table: &mut [u8],
    corpus: &Corpus,
    index: u32,
    word: &[u32],
    map: &[usize],
    len: usize,
) {
    let base = (index as usize) * SLOTS;
    for i in 0..=len {
        for j in i..=len {
            let range = &word[i..j];
            let value = match corpus.get(index) {
                Node::Atom(atom) => atom_membership(*atom, range),
                Node::Union(a, b) => {
                    bit(table, word, map, *a, range) || bit(table, word, map, *b, range)
                }
                Node::Concat(a, b) => (0..=range.len()).any(|k| {
                    bit(table, word, map, *a, &range[..k]) && bit(table, word, map, *b, &range[k..])
                }),
                Node::Star(a) => star_range(table, word, map, *a, range),
                Node::Plus(a) => plus_range(table, word, map, *a, range),
                Node::OptionOp(a) => range.is_empty() || bit(table, word, map, *a, range),
                Node::Power(a, n) => power_range(table, word, map, *a, *n, range),
                Node::Loop(a, lo, hi) => loop_range(table, word, map, *a, *lo, *hi, range),
                Node::Complement(a) => !bit(table, word, map, *a, range),
                Node::Inter(a, b) => {
                    bit(table, word, map, *a, range) && bit(table, word, map, *b, range)
                }
                Node::Diff(a, b) => {
                    bit(table, word, map, *a, range) && !bit(table, word, map, *b, range)
                }
            };
            table[base + map[i * (len + 1) + j]] = value as u8;
        }
    }
}

/// The words over the three symbols of length at most five: 364 words.
fn words() -> Vec<Vec<u32>> {
    let mut all = vec![Vec::new()];
    let mut depth = vec![Vec::new()];
    for _ in 0..5 {
        let next: Vec<Vec<u32>> = depth
            .iter()
            .flat_map(|word| {
                SYMBOLS.iter().map(|&symbol| {
                    let mut grown = word.clone();
                    grown.push(symbol);
                    grown
                })
            })
            .collect();
        all.extend(next.iter().cloned());
        depth = next;
    }
    all
}

/// Every expression of nesting depth at most two, in fixed order: 7 atoms,
/// 280 depth-one expressions, 68635 depth-two expressions, then 240 seeded
/// depth-three expressions. The boolean operators enter at depth one over
/// the atoms; at depth two, complement covers every depth-at-most-one
/// operand and the difference covers the atom pairs, with arbitrary
/// operands exercised by the seeded depth-three sample.
fn build_corpus() -> Corpus {
    let mut corpus = Corpus { nodes: Vec::new() };
    let mut atoms = Vec::new();
    for atom in 0..7u8 {
        atoms.push(corpus.push(Node::Atom(atom)));
    }
    let mut depth1 = Vec::new();
    for &x in &atoms {
        for &y in &atoms {
            depth1.push(corpus.push(Node::Union(x, y)));
            depth1.push(corpus.push(Node::Concat(x, y)));
        }
    }
    for &x in &atoms {
        depth1.push(corpus.push(Node::Star(x)));
        depth1.push(corpus.push(Node::Plus(x)));
        depth1.push(corpus.push(Node::OptionOp(x)));
    }
    for &x in &atoms {
        for &n in &POWER_COUNTS {
            depth1.push(corpus.push(Node::Power(x, n)));
        }
    }
    for &x in &atoms {
        for &(lo, hi) in &LOOP_BOUNDS {
            depth1.push(corpus.push(Node::Loop(x, lo, hi)));
        }
    }
    for &x in &atoms {
        depth1.push(corpus.push(Node::Complement(x)));
    }
    for &x in &atoms {
        for &y in &atoms {
            depth1.push(corpus.push(Node::Inter(x, y)));
            depth1.push(corpus.push(Node::Diff(x, y)));
        }
    }
    let mut depth_le1 = Vec::new();
    depth_le1.extend(atoms.iter().copied());
    depth_le1.extend(depth1.iter().copied());
    for &x in &depth_le1 {
        for &y in &depth_le1 {
            corpus.push(Node::Union(x, y));
            corpus.push(Node::Concat(x, y));
        }
    }
    for &x in &depth_le1 {
        corpus.push(Node::Star(x));
        corpus.push(Node::Plus(x));
        corpus.push(Node::OptionOp(x));
    }
    for &x in &depth_le1 {
        for &n in &POWER_COUNTS {
            corpus.push(Node::Power(x, n));
        }
    }
    for &x in &depth_le1 {
        for &(lo, hi) in &LOOP_BOUNDS {
            corpus.push(Node::Loop(x, lo, hi));
        }
    }
    for &x in &depth_le1 {
        corpus.push(Node::Complement(x));
    }
    for &x in &atoms {
        for &y in &atoms {
            corpus.push(Node::Inter(x, y));
            corpus.push(Node::Diff(x, y));
        }
    }
    corpus
}

/// The deterministic SplitMix64 successor of one state.
fn splitmix_next(state: &mut u64) -> u64 {
    *state = state.wrapping_add(0x9E37_79B9_7F4A_7C15);
    let mut z = *state;
    z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
    z ^ (z >> 31)
}

/// Appends `SEEDED_DEPTH3` depth-three expressions with one fixed seed: each
/// is one operator applied to operands drawn from the existing corpus.
fn extend_with_seeded_depth3(corpus: &mut Corpus) {
    let mut state = SEED;
    let base = corpus.nodes.len() as u64;
    for _ in 0..SEEDED_DEPTH3 {
        let kind = splitmix_next(&mut state) % 10;
        let a = (splitmix_next(&mut state) % base) as u32;
        let b = (splitmix_next(&mut state) % base) as u32;
        match kind {
            0 => {
                corpus.push(Node::Union(a, b));
            }
            1 => {
                corpus.push(Node::Concat(a, b));
            }
            2 => {
                corpus.push(Node::Star(a));
            }
            3 => {
                corpus.push(Node::Plus(a));
            }
            4 => {
                corpus.push(Node::OptionOp(a));
            }
            5 => {
                let n = POWER_COUNTS[splitmix_next(&mut state) as usize % POWER_COUNTS.len()];
                corpus.push(Node::Power(a, n));
            }
            6 => {
                let (lo, hi) = LOOP_BOUNDS[splitmix_next(&mut state) as usize % LOOP_BOUNDS.len()];
                corpus.push(Node::Loop(a, lo, hi));
            }
            7 => {
                corpus.push(Node::Complement(a));
            }
            8 => {
                corpus.push(Node::Inter(a, b));
            }
            _ => {
                corpus.push(Node::Diff(a, b));
            }
        }
    }
}

/// The corpus, built once per process.
fn corpus() -> &'static Corpus {
    static CORPUS: OnceLock<Corpus> = OnceLock::new();
    CORPUS.get_or_init(|| {
        let mut corpus = build_corpus();
        extend_with_seeded_depth3(&mut corpus);
        corpus
    })
}

/// The code-point form of one corpus symbol.
fn cp(symbol: u32) -> CodePoint {
    CodePoint::new(symbol).expect("corpus symbols are in the alphabet")
}

/// A control that stops nothing.
fn live_control() -> CheckControl {
    CheckControl::new(&CheckLimits::default())
}

/// The state bound of the suite's budget: far below machine memory, and
/// far above every automaton these suites build.
const TEST_STATES: u32 = 4_000_000;

/// The budget the suites carry: a hard ceiling below machine memory. If
/// the budget gate is ever missing, a construction that overruns it is
/// caught by `within_test_budget` at the first such automaton, rather
/// than exhausting the scope.
fn test_budget() -> NfaBudget {
    NfaBudget::new(TEST_STATES, 16_000_000, 4_000_000_000)
}

/// The assertion on the size reached: an automaton built by this suite
/// must stay inside the test budget.
fn within_test_budget(nfa: &Provenanced) {
    assert!(
        nfa.contents().state_count() <= TEST_STATES,
        "a constructed automaton exceeds the test budget"
    );
}

/// Builds the automaton of every corpus node bottom-up: a node's operand
/// automata are already built when the node is reached.
fn build_automata(corpus: &Corpus, control: &CheckControl) -> Vec<Provenanced> {
    let budget = test_budget();
    let mut nfas: Vec<Provenanced> = Vec::with_capacity(corpus.nodes.len());
    for &node in &corpus.nodes {
        let nfa = match node {
            Node::Atom(atom) => match atom {
                0 => Nfa::empty(),
                1 => Nfa::epsilon(),
                2 => Nfa::literal(&[cp(0x61)]),
                3 => Nfa::literal(&[cp(0x62)]),
                4 => Nfa::literal(&[cp(0x61), cp(0x62)]),
                5 => Nfa::range(cp(0x61), cp(0x62)),
                6 => Nfa::allchar(),
                _ => panic!("atom out of range"),
            },
            Node::Union(a, b) => union(&nfas[a as usize], &nfas[b as usize], &budget, control)
                .expect("the corpus fits the test budget"),
            Node::Concat(a, b) => concat(&nfas[a as usize], &nfas[b as usize], &budget, control)
                .expect("the corpus fits the test budget"),
            Node::Star(a) => {
                star(&nfas[a as usize], &budget, control).expect("the corpus fits the test budget")
            }
            Node::Plus(a) => {
                plus(&nfas[a as usize], &budget, control).expect("the corpus fits the test budget")
            }
            Node::OptionOp(a) => option(&nfas[a as usize], &budget, control)
                .expect("the corpus fits the test budget"),
            Node::Power(a, n) => power(&nfas[a as usize], n, &budget, control)
                .expect("the corpus fits the test budget"),
            Node::Loop(a, lo, hi) => loop_(&nfas[a as usize], lo, hi, &budget, control)
                .expect("the corpus fits the test budget"),
            Node::Complement(a) => complement(&nfas[a as usize], &budget, control)
                .expect("the corpus fits the test budget"),
            Node::Inter(a, b) => {
                intersection(&nfas[a as usize], &nfas[b as usize], &budget, control)
                    .expect("the corpus fits the test budget")
            }
            Node::Diff(a, b) => difference(&nfas[a as usize], &nfas[b as usize], &budget, control)
                .expect("the corpus fits the test budget"),
        };
        within_test_budget(&nfa);
        nfas.push(nfa);
    }
    nfas
}

/// The automata of every corpus node, built once per process.
fn automata() -> &'static Vec<Provenanced> {
    static NFS: OnceLock<Vec<Provenanced>> = OnceLock::new();
    NFS.get_or_init(|| {
        let control = CheckControl::new(&CheckLimits::default());
        build_automata(corpus(), &control)
    })
}

/// Compares the production membership of one node against the enumerator
/// over all 364 words, using the per-word substring table; returns the
/// number of comparisons.
fn compare_word_table(
    corpus: &Corpus,
    nfas: &[Provenanced],
    word: &[u32],
    word_cp: &[CodePoint],
    table: &mut [u8],
    control: &CheckControl,
) -> u64 {
    let len = word.len();
    let map = slot_map(len);
    let full_slot = slot_of(len, 0, len);
    let budget = NfaBudget::unbounded();
    let mut comparisons = 0u64;
    for (index, node) in corpus.nodes.iter().enumerate() {
        let index = index as u32;
        eval_node(table, corpus, index, word, &map, len);
        let expected = table[(index as usize) * SLOTS + full_slot] != 0;
        let actual = membership(&nfas[index as usize], word_cp, &budget, control)
            .expect("membership fits the unbounded budget");
        assert_eq!(
            actual, expected,
            "node {index} ({node:?}) disagrees on word {word:?}"
        );
        comparisons += 1;
    }
    comparisons
}

/// The exhaustive pass, kept out of the ordinary suite: 168,807 expressions
/// times 364 words is 61,445,748 membership comparisons, about two minutes
/// on four cores. The ordinary suite carries
/// `the_sampled_corpus_agrees_with_the_independent_enumerator` instead.
/// Run the pass with:
///
/// ```text
/// cargo test --no-default-features --lib engine::nfa::oracle_tests::every_corpus_expression_agrees_with_the_independent_enumerator -- --ignored
/// ```
#[test]
#[ignore]
fn every_corpus_expression_agrees_with_the_independent_enumerator() {
    let corpus = corpus();
    let nfas = automata();
    let word_list = words();
    assert_eq!(word_list.len(), 364);
    let words_cp: Vec<Vec<CodePoint>> = word_list
        .iter()
        .map(|word| word.iter().map(|&symbol| cp(symbol)).collect())
        .collect();
    let words_cp = &words_cp;
    let node_count = corpus.nodes.len();
    let table_size = node_count * SLOTS;
    let chunk = word_list.len().div_ceil(4);
    let comparisons = AtomicU64::new(0);
    thread::scope(|scope| {
        let workers = word_list
            .chunks(chunk)
            .enumerate()
            .map(|(worker, words_chunk)| {
                scope.spawn(move || {
                    let control = CheckControl::new(&CheckLimits::default());
                    let mut table = vec![0u8; table_size];
                    let mut local = 0u64;
                    for (offset, word) in words_chunk.iter().enumerate() {
                        let global = worker * chunk + offset;
                        local += compare_word_table(
                            corpus,
                            nfas,
                            word,
                            &words_cp[global],
                            &mut table,
                            &control,
                        );
                    }
                    local
                })
            });
        for worker in workers {
            comparisons.fetch_add(worker.join().unwrap(), Ordering::SeqCst);
        }
    });
    assert_eq!(
        comparisons.load(Ordering::SeqCst),
        (node_count * 364) as u64
    );
}

/// The ordinary-suite half of the enumerator pass: every atom, every depth-
/// one expression, and a depth-two layer over 24 composites — 287 depth-
/// at-most-one expressions plus 408 depth-two: 695.
fn build_sample_corpus(full: &Corpus) -> Corpus {
    let mut corpus = Corpus { nodes: Vec::new() };
    for &node in full.nodes.iter().take(287) {
        corpus.push(node);
    }
    let (a, b, ab, range, allchar) = (2u32, 3, 4, 5, 6);
    let c: [u32; 24] = [
        corpus.push(Node::Union(a, b)),
        corpus.push(Node::Concat(a, ab)),
        corpus.push(Node::Star(a)),
        corpus.push(Node::Star(range)),
        corpus.push(Node::Plus(a)),
        corpus.push(Node::Plus(ab)),
        corpus.push(Node::OptionOp(a)),
        corpus.push(Node::OptionOp(allchar)),
        corpus.push(Node::Power(a, 0)),
        corpus.push(Node::Power(a, 2)),
        corpus.push(Node::Power(allchar, 3)),
        corpus.push(Node::Loop(a, 0, 1)),
        corpus.push(Node::Loop(b, 1, 2)),
        corpus.push(Node::Loop(a, 2, 1)),
        corpus.push(Node::Complement(a)),
        corpus.push(Node::Complement(range)),
        corpus.push(Node::Complement(allchar)),
        corpus.push(Node::Inter(a, range)),
        corpus.push(Node::Inter(a, b)),
        corpus.push(Node::Diff(a, b)),
        corpus.push(Node::Diff(a, range)),
        corpus.push(Node::Diff(allchar, a)),
        corpus.push(Node::Union(a, range)),
        corpus.push(Node::Concat(range, allchar)),
    ];
    for &node in c.iter() {
        corpus.push(Node::Star(node));
        corpus.push(Node::Plus(node));
        corpus.push(Node::OptionOp(node));
    }
    for &node in c.iter() {
        for &n in &POWER_COUNTS {
            corpus.push(Node::Power(node, n));
        }
    }
    for &node in c.iter() {
        for &(lo, hi) in &LOOP_BOUNDS {
            corpus.push(Node::Loop(node, lo, hi));
        }
    }
    for &node in c.iter() {
        corpus.push(Node::Complement(node));
    }
    for i in 0..24usize {
        let j = (i + 1) % 24;
        corpus.push(Node::Union(c[i], c[j]));
        corpus.push(Node::Concat(c[i], c[j]));
        corpus.push(Node::Inter(c[i], c[j]));
        corpus.push(Node::Diff(c[i], c[j]));
    }
    corpus
}

#[test]
fn the_sampled_corpus_agrees_with_the_independent_enumerator() {
    let full = corpus();
    let corpus = build_sample_corpus(full);
    assert_eq!(
        corpus.nodes.len(),
        695,
        "7 atoms, 280 depth-one, 24 composites, 408 depth-two"
    );
    let nfas = build_automata(&corpus, &live_control());
    let word_list = words();
    let words_cp: Vec<Vec<CodePoint>> = word_list
        .iter()
        .map(|word| word.iter().map(|&symbol| cp(symbol)).collect())
        .collect();
    let mut table = vec![0u8; corpus.nodes.len() * SLOTS];
    let control = live_control();
    let mut comparisons = 0u64;
    for (word, word_cp) in word_list.iter().zip(words_cp.iter()) {
        comparisons += compare_word_table(&corpus, &nfas, word, word_cp, &mut table, &control);
    }
    assert_eq!(comparisons, (695 * 364) as u64);
}

#[test]
fn the_corpus_is_168567_bounded_plus_240_seeded_expressions_over_364_words() {
    let corpus = corpus();
    assert_eq!(
        corpus.nodes.len(),
        168_807,
        "168567 depth-at-most-2 expressions plus 240 seeded depth-three"
    );
    let words = words();
    assert_eq!(
        words.len(),
        364,
        "all words of length at most 5 over three symbols"
    );
}

fn same_language(lhs: &Nfa, rhs: &Nfa) {
    let control = live_control();
    for word in words() {
        let word_cp: Vec<CodePoint> = word.iter().map(|&symbol| cp(symbol)).collect();
        let lhs_word = membership(lhs, &word_cp, &NfaBudget::unbounded(), &control)
            .expect("membership completes");
        let rhs_word = membership(rhs, &word_cp, &NfaBudget::unbounded(), &control)
            .expect("membership completes");
        assert_eq!(
            lhs_word, rhs_word,
            "the two languages differ on the word {word:?}"
        );
    }
}

#[test]
fn concat_with_the_empty_word_language_on_either_side_is_the_operand() {
    let control = live_control();
    let x = union(
        &Nfa::literal(&[cp(0x61)]),
        &Nfa::literal(&[cp(0x62)]),
        &NfaBudget::unbounded(),
        &control,
    )
    .expect("build fits");
    let epsilon = Nfa::epsilon();
    same_language(
        &concat(&x, &epsilon, &NfaBudget::unbounded(), &control).expect("build fits"),
        &x,
    );
    same_language(
        &concat(&epsilon, &x, &NfaBudget::unbounded(), &control).expect("build fits"),
        &x,
    );
}

#[test]
fn concat_with_the_empty_language_is_empty() {
    let control = live_control();
    let x = Nfa::literal(&[cp(0x61)]);
    let none = Nfa::empty();
    same_language(
        &concat(&x, &none, &NfaBudget::unbounded(), &control).expect("build fits"),
        &none,
    );
    same_language(
        &concat(&none, &x, &NfaBudget::unbounded(), &control).expect("build fits"),
        &none,
    );
}

#[test]
fn star_of_the_empty_languages_is_the_empty_word_language() {
    let control = live_control();
    let epsilon = Nfa::epsilon();
    same_language(
        &star(&Nfa::empty(), &NfaBudget::unbounded(), &control).expect("build fits"),
        &epsilon,
    );
    same_language(
        &star(&epsilon, &NfaBudget::unbounded(), &control).expect("build fits"),
        &epsilon,
    );
}

#[test]
fn star_of_star_equals_star() {
    let control = live_control();
    let x = Nfa::literal(&[cp(0x61)]);
    let once = star(&x, &NfaBudget::unbounded(), &control).expect("build fits");
    same_language(
        &star(&once, &NfaBudget::unbounded(), &control).expect("build fits"),
        &once,
    );
}

#[test]
fn plus_equals_concat_of_the_operand_with_its_star() {
    let control = live_control();
    let x = Nfa::literal(&[cp(0x61)]);
    same_language(
        &plus(&x, &NfaBudget::unbounded(), &control).expect("build fits"),
        &concat(
            &x,
            &star(&x, &NfaBudget::unbounded(), &control).expect("build fits"),
            &NfaBudget::unbounded(),
            &control,
        )
        .expect("build fits"),
    );
}

#[test]
fn option_equals_union_with_the_empty_word() {
    let control = live_control();
    let x = Nfa::literal(&[cp(0x61)]);
    same_language(
        &option(&x, &NfaBudget::unbounded(), &control).expect("build fits"),
        &union(&x, &Nfa::epsilon(), &NfaBudget::unbounded(), &control).expect("build fits"),
    );
}

#[test]
fn power_two_equals_concat_with_itself() {
    let control = live_control();
    let x = Nfa::literal(&[cp(0x61)]);
    same_language(
        &power(&x, 2, &NfaBudget::unbounded(), &control).expect("build fits"),
        &concat(&x, &x, &NfaBudget::unbounded(), &control).expect("build fits"),
    );
}

#[test]
fn loop_with_equal_bounds_equals_power() {
    let control = live_control();
    let x = Nfa::literal(&[cp(0x61)]);
    for n in [1u32, 2] {
        same_language(
            &loop_(&x, n, n, &NfaBudget::unbounded(), &control).expect("build fits"),
            &power(&x, n, &NfaBudget::unbounded(), &control).expect("build fits"),
        );
    }
}

#[test]
fn union_is_commutative_and_concat_is_associative_and_union_associative() {
    let control = live_control();
    let a = Nfa::literal(&[cp(0x61)]);
    let b = Nfa::literal(&[cp(0x62)]);
    let c = Nfa::literal(&[cp(0x61), cp(0x62)]);
    same_language(
        &union(&a, &b, &NfaBudget::unbounded(), &control).expect("build fits"),
        &union(&b, &a, &NfaBudget::unbounded(), &control).expect("build fits"),
    );
    same_language(
        &union(
            &union(&a, &b, &NfaBudget::unbounded(), &control).expect("build fits"),
            &c,
            &NfaBudget::unbounded(),
            &control,
        )
        .expect("build fits"),
        &union(
            &a,
            &union(&b, &c, &NfaBudget::unbounded(), &control).expect("build fits"),
            &NfaBudget::unbounded(),
            &control,
        )
        .expect("build fits"),
    );
    same_language(
        &concat(
            &concat(&a, &b, &NfaBudget::unbounded(), &control).expect("build fits"),
            &c,
            &NfaBudget::unbounded(),
            &control,
        )
        .expect("build fits"),
        &concat(
            &a,
            &concat(&b, &c, &NfaBudget::unbounded(), &control).expect("build fits"),
            &NfaBudget::unbounded(),
            &control,
        )
        .expect("build fits"),
    );
}

fn epsilon_cycle_operand() -> Nfa {
    let mut builder = NfaBuilder::with_budget(NfaBudget::unbounded(), NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    builder.set_start(s0).expect("start flag fits");
    builder.add_epsilon(s0, s1).expect("edge fits");
    builder.add_epsilon(s1, s0).expect("edge fits");
    builder.set_accepting(s1).expect("accepting flag fits");
    builder.freeze().expect("build fits")
}

#[test]
fn an_epsilon_cycle_operand_under_star_and_membership() {
    let control = live_control();
    let a = epsilon_cycle_operand();
    let empty = [];
    assert!(
        membership(&a, &empty, &NfaBudget::unbounded(), &control).expect("membership completes"),
        "the closure over the epsilon cycle reaches the accepting state"
    );
    let star_result = star(&a, &NfaBudget::unbounded(), &control).expect("build fits");
    assert!(
        membership(&star_result, &empty, &NfaBudget::unbounded(), &control)
            .expect("membership completes"),
        "star of the epsilon cycle language is the empty word"
    );
    assert!(
        !membership(&star_result, &[cp(0x61)], &NfaBudget::unbounded(), &control)
            .expect("membership completes"),
        "star of the empty word language is the empty word language"
    );
}

fn nullable_operand() -> Nfa {
    let mut builder = NfaBuilder::with_budget(NfaBudget::unbounded(), NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    let s2 = builder.add_state().expect("state fits");
    builder.set_start(s0).expect("start flag fits");
    builder
        .add_labelled(s0, 0x61, 0x61, s1)
        .expect("label fits");
    builder.add_epsilon(s0, s2).expect("edge fits");
    builder.set_accepting(s1).expect("accepting flag fits");
    builder.set_accepting(s2).expect("accepting flag fits");
    builder.freeze().expect("build fits")
}

#[test]
fn a_nullable_operand_under_star_and_plus() {
    let control = live_control();
    let a = nullable_operand();
    let star_result = star(&a, &NfaBudget::unbounded(), &control).expect("build fits");
    let plus_result = plus(&a, &NfaBudget::unbounded(), &control).expect("build fits");
    let budget = NfaBudget::unbounded();
    for (word, star_expected, plus_expected) in [
        (&[] as &[CodePoint], true, true),
        (&[cp(0x61)] as &[CodePoint], true, true),
        (&[cp(0x61), cp(0x61)] as &[CodePoint], true, true),
        (&[cp(0x62)] as &[CodePoint], false, false),
    ] {
        assert_eq!(
            membership(&star_result, word, &budget, &control).expect("membership completes"),
            star_expected,
            "star of the nullable operand on {word:?}"
        );
        assert_eq!(
            membership(&plus_result, word, &budget, &control).expect("membership completes"),
            plus_expected,
            "plus of the nullable operand on {word:?}"
        );
    }
}

fn accepting_start_with_incoming_edges() -> Nfa {
    let mut builder = NfaBuilder::with_budget(NfaBudget::unbounded(), NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    builder.set_start(s0).expect("start flag fits");
    builder.set_accepting(s0).expect("accepting flag fits");
    builder.add_epsilon(s0, s0).expect("edge fits");
    builder.freeze().expect("build fits")
}

#[test]
fn an_accepting_start_with_incoming_edges_under_concat_and_star() {
    let control = live_control();
    let b = accepting_start_with_incoming_edges();
    let a = Nfa::literal(&[cp(0x61)]);
    let budget = NfaBudget::unbounded();
    let after = concat(&b, &a, &budget, &control).expect("build fits");
    let before = concat(&a, &b, &budget, &control).expect("build fits");
    let star_result = star(&b, &budget, &control).expect("build fits");
    for (word, after_expected, before_expected, star_expected) in [
        (&[] as &[CodePoint], false, false, true),
        (&[cp(0x61)] as &[CodePoint], true, true, false),
        (&[cp(0x62)] as &[CodePoint], false, false, false),
        (&[cp(0x61), cp(0x61)] as &[CodePoint], false, false, false),
    ] {
        assert_eq!(
            membership(&after, word, &budget, &control).expect("membership completes"),
            after_expected,
            "concat(b, a) on {word:?}"
        );
        assert_eq!(
            membership(&before, word, &budget, &control).expect("membership completes"),
            before_expected,
            "concat(a, b) on {word:?}"
        );
        assert_eq!(
            membership(&star_result, word, &budget, &control).expect("membership completes"),
            star_expected,
            "star of b on {word:?}"
        );
    }
}

/// One operand whose start state has a labelled incoming edge and whose
/// language is `{a (ab)^k : k >= 0}`; reusing the operand's start as the
/// star's loop target would accept `ab`.
fn start_with_labelled_incoming_edges() -> Nfa {
    let mut builder = NfaBuilder::with_budget(NfaBudget::unbounded(), NfaSource::Mathematical);
    let s0 = builder.add_state().expect("state fits");
    let s1 = builder.add_state().expect("state fits");
    builder.set_start(s0).expect("start flag fits");
    builder
        .add_labelled(s0, 0x61, 0x61, s1)
        .expect("label fits");
    builder
        .add_labelled(s1, 0x62, 0x62, s0)
        .expect("label fits");
    builder.set_accepting(s1).expect("accepting flag fits");
    builder.freeze().expect("build fits")
}

#[test]
fn the_stars_loop_target_is_never_the_operands_start() {
    let control = live_control();
    let a = start_with_labelled_incoming_edges();
    let star_result = star(&a, &NfaBudget::unbounded(), &control).expect("build fits");
    let budget = NfaBudget::unbounded();
    for (word, expected) in [
        (&[] as &[CodePoint], true),
        (&[cp(0x61)] as &[CodePoint], true),
        (&[cp(0x62)] as &[CodePoint], false),
        (&[cp(0x61), cp(0x62)] as &[CodePoint], false),
        (&[cp(0x61), cp(0x62), cp(0x61)] as &[CodePoint], true),
    ] {
        assert_eq!(
            membership(&star_result, word, &budget, &control).expect("membership completes"),
            expected,
            "star on {word:?}"
        );
    }
}

#[test]
fn union_of_an_automaton_with_itself_is_that_language() {
    let control = live_control();
    let a = Nfa::literal(&[cp(0x61)]);
    let self_union = union(&a, &a, &NfaBudget::unbounded(), &control).expect("build fits");
    let budget = NfaBudget::unbounded();
    for (word, expected) in [
        (&[] as &[CodePoint], false),
        (&[cp(0x61)] as &[CodePoint], true),
        (&[cp(0x62)] as &[CodePoint], false),
        (&[cp(0x61), cp(0x61)] as &[CodePoint], false),
    ] {
        assert_eq!(
            membership(&self_union, word, &budget, &control).expect("membership completes"),
            expected,
            "self union on {word:?}"
        );
    }
}

#[test]
fn literal_words_of_the_alphabet_extremes_under_every_operation() {
    let control = live_control();
    let budget = NfaBudget::unbounded();
    for code in [0u32, 0xD800, 0x2FFFF] {
        let c = cp(code);
        let word = [c];
        let literal = Nfa::literal(&word);
        assert!(
            membership(&literal, &word, &budget, &control).expect("membership completes"),
            "the literal of code {code:#x} accepts its word"
        );
        assert!(membership(
            &union(&literal, &Nfa::empty(), &budget, &control).expect("build fits"),
            &word,
            &budget,
            &control
        )
        .expect("membership completes"));
        assert!(membership(
            &concat(&literal, &literal, &budget, &control).expect("build fits"),
            &[c, c],
            &budget,
            &control
        )
        .expect("membership completes"));
        assert!(
            !membership(
                &concat(&Nfa::literal(&[cp(0x61)]), &literal, &budget, &control)
                    .expect("build fits"),
                &word,
                &budget,
                &control
            )
            .expect("membership completes"),
            "the concatenation needs both symbols"
        );
        assert!(membership(
            &star(&literal, &budget, &control).expect("build fits"),
            &word,
            &budget,
            &control
        )
        .expect("membership completes"));
        assert!(membership(
            &plus(&literal, &budget, &control).expect("build fits"),
            &word,
            &budget,
            &control
        )
        .expect("membership completes"));
        assert!(membership(
            &option(&literal, &budget, &control).expect("build fits"),
            &word,
            &budget,
            &control
        )
        .expect("membership completes"));
        assert!(membership(
            &power(&literal, 2, &budget, &control).expect("build fits"),
            &[c, c],
            &budget,
            &control
        )
        .expect("membership completes"));
        assert!(membership(
            &loop_(&literal, 1, 2, &budget, &control).expect("build fits"),
            &word,
            &budget,
            &control
        )
        .expect("membership completes"));
    }
}

// --- Global laws, each decided by emptiness on a symmetric difference over
// --- the seeded corpus.

/// The seeded corpus starts here: the deterministic depth-at-most-2
/// expressions come first.
const SEED_START: usize = 168_567;

/// Language equality decided by the emptiness of both halves of the
/// symmetric difference: `lhs \ rhs` and `rhs \ lhs` must both be empty.
fn assert_same_language_via_emptiness(lhs: &Nfa, rhs: &Nfa, control: &CheckControl) {
    let budget = NfaBudget::unbounded();
    let comp_lhs = complement(lhs, &budget, control).expect("complement fits");
    let comp_rhs = complement(rhs, &budget, control).expect("complement fits");
    let lhs_only = intersection(lhs, &comp_rhs, &budget, control).expect("the product fits");
    let rhs_only = intersection(rhs, &comp_lhs, &budget, control).expect("the product fits");
    assert!(
        emptiness(&lhs_only, &budget, control)
            .expect("emptiness completes")
            .is_none(),
        "the left half of the symmetric difference is not empty"
    );
    assert!(
        emptiness(&rhs_only, &budget, control)
            .expect("emptiness completes")
            .is_none(),
        "the right half of the symmetric difference is not empty"
    );
}

fn seeded(index: usize) -> &'static Provenanced {
    &automata()[SEED_START + index % SEEDED_DEPTH3]
}

#[test]
fn complement_twice_is_the_same_language() {
    let control = live_control();
    let budget = NfaBudget::unbounded();
    for i in 0..SEEDED_DEPTH3 {
        let a = seeded(i);
        let once = complement(a, &budget, &control).expect("complement fits");
        let twice = complement(&once, &budget, &control).expect("complement fits");
        assert_same_language_via_emptiness(&twice, a, &control);
    }
}

#[test]
fn intersection_with_the_complement_is_empty() {
    let control = live_control();
    let budget = NfaBudget::unbounded();
    for i in 0..SEEDED_DEPTH3 {
        let a = seeded(i);
        let comp = complement(a, &budget, &control).expect("complement fits");
        let both = intersection(a, &comp, &budget, &control).expect("the product fits");
        assert!(emptiness(&both, &budget, &control)
            .expect("emptiness completes")
            .is_none(),);
    }
}

#[test]
fn union_with_the_complement_is_everything() {
    let control = live_control();
    let budget = NfaBudget::unbounded();
    for i in 0..SEEDED_DEPTH3 {
        let a = seeded(i);
        let comp = complement(a, &budget, &control).expect("complement fits");
        let all = union(a, &comp, &budget, &control).expect("the union fits");
        assert_same_language_via_emptiness(&all, &Nfa::universal(), &control);
    }
}

#[test]
fn de_morgan_union() {
    let control = live_control();
    let budget = NfaBudget::unbounded();
    for i in 0..SEEDED_DEPTH3 {
        let a = seeded(i);
        let b = seeded(i + 1);
        let lhs = complement(
            &union(a, b, &budget, &control).expect("the union fits"),
            &budget,
            &control,
        )
        .expect("complement fits");
        let comp_a = complement(a, &budget, &control).expect("complement fits");
        let comp_b = complement(b, &budget, &control).expect("complement fits");
        let rhs = intersection(&comp_a, &comp_b, &budget, &control).expect("the product fits");
        assert_same_language_via_emptiness(&lhs, &rhs, &control);
    }
}

#[test]
fn de_morgan_intersection() {
    let control = live_control();
    let budget = NfaBudget::unbounded();
    for i in 0..SEEDED_DEPTH3 {
        let a = seeded(i);
        let b = seeded(i + 1);
        let lhs = complement(
            &intersection(a, b, &budget, &control).expect("the product fits"),
            &budget,
            &control,
        )
        .expect("complement fits");
        let comp_a = complement(a, &budget, &control).expect("complement fits");
        let comp_b = complement(b, &budget, &control).expect("complement fits");
        let rhs = union(&comp_a, &comp_b, &budget, &control).expect("the union fits");
        assert_same_language_via_emptiness(&lhs, &rhs, &control);
    }
}

#[test]
fn the_determinized_automaton_is_the_same_language() {
    let control = live_control();
    for i in 0..SEEDED_DEPTH3 {
        let a = seeded(i);
        let det = determinize(a, &NfaBudget::unbounded(), &control).expect("determinization fits");
        assert_same_language_via_emptiness(&det, a, &control);
    }
}

#[test]
fn intersection_is_commutative() {
    let control = live_control();
    let budget = NfaBudget::unbounded();
    for i in 0..SEEDED_DEPTH3 {
        let a = seeded(i);
        let b = seeded(i + 1);
        let lhs = intersection(a, b, &budget, &control).expect("the product fits");
        let rhs = intersection(b, a, &budget, &control).expect("the product fits");
        assert_same_language_via_emptiness(&lhs, &rhs, &control);
    }
}

#[test]
fn intersection_is_associative() {
    let control = live_control();
    let budget = NfaBudget::unbounded();
    for i in 0..SEEDED_DEPTH3 {
        let a = seeded(i);
        let b = seeded(i + 1);
        let c = seeded(i + 2);
        let lhs = intersection(
            &intersection(a, b, &budget, &control).expect("the product fits"),
            c,
            &budget,
            &control,
        )
        .expect("the product fits");
        let rhs = intersection(
            a,
            &intersection(b, c, &budget, &control).expect("the product fits"),
            &budget,
            &control,
        )
        .expect("the product fits");
        assert_same_language_via_emptiness(&lhs, &rhs, &control);
    }
}

#[test]
fn intersection_distributes_over_union() {
    let control = live_control();
    let budget = NfaBudget::unbounded();
    for i in 0..SEEDED_DEPTH3 {
        let a = seeded(i);
        let b = seeded(i + 1);
        let c = seeded(i + 2);
        let lhs = intersection(
            a,
            &union(b, c, &budget, &control).expect("the union fits"),
            &budget,
            &control,
        )
        .expect("the product fits");
        let rhs = union(
            &intersection(a, b, &budget, &control).expect("the product fits"),
            &intersection(a, c, &budget, &control).expect("the product fits"),
            &budget,
            &control,
        )
        .expect("the union fits");
        assert_same_language_via_emptiness(&lhs, &rhs, &control);
    }
}

#[test]
fn difference_is_intersection_with_the_complement() {
    let control = live_control();
    let budget = NfaBudget::unbounded();
    for i in 0..SEEDED_DEPTH3 {
        let a = seeded(i);
        let b = seeded(i + 1);
        let lhs = difference(a, b, &budget, &control).expect("difference fits");
        let comp_b = complement(b, &budget, &control).expect("complement fits");
        let rhs = intersection(a, &comp_b, &budget, &control).expect("the product fits");
        assert_same_language_via_emptiness(&lhs, &rhs, &control);
    }
}

// ---------------------------------------------------------------------------
// Altered automata: one change at a time to the frozen contents of every
// operation's result, each either separated from the original by an
// enumerator word or shown language-preserving by the Boolean operations.
// ---------------------------------------------------------------------------

/// The frozen contents in one mutable shape: state count, start flags,
/// accepting flags, epsilon edges, labelled edges. The test-only route:
/// the library exposes no mutator for frozen contents.
type ContentsClone = (
    u32,
    Vec<bool>,
    Vec<bool>,
    Vec<Vec<NfaStateId>>,
    Vec<Vec<(Interval, NfaStateId)>>,
);

fn clone_contents(contents: &NfaContents) -> ContentsClone {
    let state_count = contents.state_count();
    let mut starts = Vec::with_capacity(state_count as usize);
    let mut accepting = Vec::with_capacity(state_count as usize);
    let mut epsilon = Vec::with_capacity(state_count as usize);
    let mut labelled = Vec::with_capacity(state_count as usize);
    for state in 0..state_count {
        let state = NfaStateId::from_index(state);
        starts.push(contents.is_start(state));
        accepting.push(contents.is_accepting(state));
        epsilon.push(contents.epsilon(state).to_vec());
        labelled.push(contents.labelled(state).to_vec());
    }
    (state_count, starts, accepting, epsilon, labelled)
}

fn frozen_from(clone: ContentsClone) -> Nfa {
    let (state_count, starts, accepting, epsilon, labelled) = clone;
    Nfa::frozen(
        NfaContents::new(state_count, starts, accepting, epsilon, labelled),
        NfaSource::Mathematical,
    )
    .expect("a small identity is reserved")
}

/// Epsilon closure by iteration, one epsilon step at a time.
fn epsilon_close(contents: &NfaContents, current: &mut FxHashSet<u32>) {
    let mut changed = true;
    while changed {
        changed = false;
        let round: Vec<u32> = current.iter().copied().collect();
        for state in round {
            for &to in contents.epsilon(NfaStateId::from_index(state)) {
                if current.insert(to.index()) {
                    changed = true;
                }
            }
        }
    }
}

/// Independent acceptance of one word over frozen contents: iterative
/// epsilon closures and one symbol step at a time, a different code path
/// from the library's budgeted membership.
fn accepts(contents: &NfaContents, word: &[u32]) -> bool {
    let mut current = FxHashSet::default();
    for state in 0..contents.state_count() {
        if contents.is_start(NfaStateId::from_index(state)) {
            current.insert(state);
        }
    }
    epsilon_close(contents, &mut current);
    for &symbol in word {
        let mut next = FxHashSet::default();
        for &state in &current {
            for &(label, to) in contents.labelled(NfaStateId::from_index(state)) {
                if label.lo().as_u32() <= symbol && symbol <= label.hi().as_u32() {
                    next.insert(to.index());
                }
            }
        }
        current = next;
        if current.is_empty() {
            return false;
        }
        epsilon_close(contents, &mut current);
    }
    for &state in &current {
        if contents.is_accepting(NfaStateId::from_index(state)) {
            return true;
        }
    }
    false
}

/// One transition's target moved to a different state, preferring a target
/// whose accepting flag differs from the old one's.
fn retarget(clone: &ContentsClone) -> Option<ContentsClone> {
    let state_count = clone.0 as usize;
    if state_count < 2 {
        return None;
    }
    let mut found = None;
    for state in 0..state_count {
        if let Some(edge) = clone.4[state].first() {
            found = Some((state, edge.1.index() as usize));
            break;
        }
        if let Some(to) = clone.3[state].first() {
            found = Some((state, to.index() as usize));
            break;
        }
    }
    let (state, to) = found?;
    let fallback = (to + 1) % state_count;
    let new = (0..state_count)
        .find(|&s| clone.2[s] != clone.2[to])
        .unwrap_or(fallback);
    let mut altered = clone.clone();
    if !altered.4[state].is_empty() {
        altered.4[state][0].1 = NfaStateId::from_index(new as u32);
    } else {
        altered.3[state][0] = NfaStateId::from_index(new as u32);
    }
    Some(altered)
}

/// One transition's interval moved by one code point at one end, in the
/// direction that gains or loses one of the word symbols (0, 'a', 'b').
fn interval_step(clone: &ContentsClone) -> Option<ContentsClone> {
    for state in 0..clone.0 as usize {
        for edge in &clone.4[state] {
            let lo = edge.0.lo().as_u32();
            let hi = edge.0.hi().as_u32();
            let moved = if lo == 0 {
                Some((1, hi))
            } else if lo == 0x61 {
                Some((0x62, hi))
            } else if hi == 0x61 {
                Some((lo, 0x60))
            } else if lo == 0x62 {
                Some((0x63, hi))
            } else if hi == 0x62 {
                Some((lo, 0x61))
            } else if lo > 0x62 {
                Some((lo - 1, hi))
            } else if hi < 0x61 {
                Some((lo, hi + 1))
            } else {
                None
            };
            let Some((nlo, nhi)) = moved else {
                continue;
            };
            if nlo <= nhi {
                let mut altered = clone.clone();
                altered.4[state][0].0 =
                    Interval::new(cp(nlo), cp(nhi)).expect("the moved interval is ordered");
                return Some(altered);
            }
        }
    }
    None
}

/// One accepting flag flipped: the first accepting state loses its flag, or
/// state 0 gains it when no state accepts.
fn accept_flag(clone: &ContentsClone) -> ContentsClone {
    let state = clone.2.iter().position(|&accepting| accepting).unwrap_or(0);
    let mut altered = clone.clone();
    altered.2[state] = !altered.2[state];
    altered
}

/// One start state moved: the first start state loses its flag, a different
/// state gains it.
fn start_state(clone: &ContentsClone) -> Option<ContentsClone> {
    let from = clone.1.iter().position(|&start| start)?;
    let to = (0..clone.0 as usize).find(|&s| !clone.1[s] && s != from)?;
    let mut altered = clone.clone();
    altered.1[from] = false;
    altered.1[to] = true;
    Some(altered)
}

#[test]
fn every_operation_result_is_alterable_and_classified() {
    let sample = build_sample_corpus(corpus());
    let nfas = build_automata(&sample, &live_control());
    let budget = NfaBudget::unbounded();
    let control = live_control();
    let a = &nfas[2];
    let b = &nfas[3];
    let range = &nfas[5];
    let allchar = &nfas[6];
    let results: Vec<(&str, Provenanced)> = vec![
        (
            "union",
            union(a, b, &budget, &control).expect("the union fits"),
        ),
        (
            "union-all",
            union(range, allchar, &budget, &control).expect("the union fits"),
        ),
        (
            "concat",
            concat(a, b, &budget, &control).expect("the concat fits"),
        ),
        (
            "concat-all",
            concat(range, allchar, &budget, &control).expect("the concat fits"),
        ),
        ("star", star(a, &budget, &control).expect("the star fits")),
        (
            "star-all",
            star(range, &budget, &control).expect("the star fits"),
        ),
        ("plus", plus(a, &budget, &control).expect("the plus fits")),
        (
            "plus-all",
            plus(range, &budget, &control).expect("the plus fits"),
        ),
        (
            "option",
            option(a, &budget, &control).expect("the option fits"),
        ),
        (
            "option-all",
            option(range, &budget, &control).expect("the option fits"),
        ),
        (
            "power",
            power(a, 2, &budget, &control).expect("the power fits"),
        ),
        (
            "power-all",
            power(range, 3, &budget, &control).expect("the power fits"),
        ),
        (
            "loop",
            loop_(a, 0, 2, &budget, &control).expect("the loop fits"),
        ),
        (
            "loop-all",
            loop_(range, 1, 2, &budget, &control).expect("the loop fits"),
        ),
        (
            "determinize",
            determinize(a, &budget, &control).expect("the determinization fits"),
        ),
        (
            "determinize-all",
            determinize(range, &budget, &control).expect("the determinization fits"),
        ),
        (
            "complement",
            complement(a, &budget, &control).expect("the complement fits"),
        ),
        (
            "complement-all",
            complement(range, &budget, &control).expect("the complement fits"),
        ),
        (
            "intersection",
            intersection(a, range, &budget, &control).expect("the product fits"),
        ),
        (
            "intersection-all",
            intersection(b, allchar, &budget, &control).expect("the product fits"),
        ),
        (
            "difference",
            difference(a, range, &budget, &control).expect("the difference fits"),
        ),
        (
            "difference-all",
            difference(allchar, b, &budget, &control).expect("the difference fits"),
        ),
    ];
    assert_eq!(results.len(), 22);
    let mut separated = 0u64;
    let mut preserving = 0u64;
    let mut neither: Vec<String> = Vec::new();
    for (label, result) in &results {
        let clone = clone_contents(result.contents());
        let cases = [
            ("retarget", retarget(&clone)),
            ("interval", interval_step(&clone)),
            ("accept", Some(accept_flag(&clone))),
            ("start", start_state(&clone)),
        ];
        for (kind, altered_opt) in cases {
            let Some(altered_clone) = altered_opt else {
                continue;
            };
            let altered = frozen_from(altered_clone);
            assert_ne!(
                altered.structural(),
                result.structural(),
                "{kind} on {label} must change the content identity"
            );
            let words = words();
            let separated_by = words
                .iter()
                .find(|word| accepts(result.contents(), word) != accepts(altered.contents(), word));
            match separated_by {
                Some(word) => {
                    separated += 1;
                    eprintln!("{label} {kind}: separated by {:?}", word);
                }
                None => {
                    let d1 = difference(result, &altered, &budget, &control)
                        .expect("the difference fits");
                    let d2 = difference(&altered, result, &budget, &control)
                        .expect("the difference fits");
                    let e1 = emptiness(&d1, &budget, &control).expect("emptiness fits");
                    let e2 = emptiness(&d2, &budget, &control).expect("emptiness fits");
                    if e1.is_none() && e2.is_none() {
                        preserving += 1;
                        eprintln!("{label} {kind}: language-preserving, both differences empty");
                    } else {
                        neither.push(format!("{label} {kind}"));
                    }
                }
            }
        }
    }
    assert!(
        neither.is_empty(),
        "alterations neither separated nor shown preserving: {neither:?}"
    );
    assert!(separated > 0, "some alteration must change the language");
    let tried = separated + preserving + neither.len() as u64;
    eprintln!(
        "altered automata: tried {tried}, separated by a word {separated}, language-preserving and shown so {preserving}, neither 0"
    );
}

#[test]
fn a_retargated_copy_of_union_with_itself_is_shown_language_preserving() {
    let sample = build_sample_corpus(corpus());
    let nfas = build_automata(&sample, &live_control());
    let budget = NfaBudget::unbounded();
    let control = live_control();
    let a = &nfas[2];
    let result = union(a, a, &budget, &control).expect("the union fits");
    // The result: a fresh start (state 0) with epsilon edges to both
    // copies' starts; the first copy at states 1 (start) and 2
    // (accepting), the second at states 3 and 4.
    let clone = clone_contents(result.contents());
    assert_eq!(clone.0, 5);
    let mut altered_clone = clone;
    altered_clone.4[1][0].1 = NfaStateId::from_index(4);
    let altered = frozen_from(altered_clone);
    assert_ne!(
        altered.structural(),
        result.structural(),
        "the retargeted copy has different content"
    );
    assert!(
        words()
            .iter()
            .all(|word| accepts(result.contents(), word) == accepts(altered.contents(), word)),
        "state 4 has the same future as state 2, so no word separates the two"
    );
    let d1 = difference(&result, &altered, &budget, &control).expect("the difference fits");
    let d2 = difference(&altered, &result, &budget, &control).expect("the difference fits");
    assert!(emptiness(&d1, &budget, &control)
        .expect("emptiness fits")
        .is_none());
    assert!(emptiness(&d2, &budget, &control)
        .expect("emptiness fits")
        .is_none());
}

#[test]
fn an_altered_result_under_the_originals_provenance_is_refused() {
    let sample = build_sample_corpus(corpus());
    let nfas = build_automata(&sample, &live_control());
    let budget = NfaBudget::unbounded();
    let control = live_control();
    let a = &nfas[2];
    let b = &nfas[3];
    let results: Vec<(&str, Provenanced)> = vec![
        (
            "union",
            union(a, b, &budget, &control).expect("the union fits"),
        ),
        (
            "concat",
            concat(a, b, &budget, &control).expect("the concat fits"),
        ),
        ("star", star(a, &budget, &control).expect("the star fits")),
        ("plus", plus(a, &budget, &control).expect("the plus fits")),
        (
            "option",
            option(a, &budget, &control).expect("the option fits"),
        ),
        (
            "power",
            power(a, 2, &budget, &control).expect("the power fits"),
        ),
        (
            "loop",
            loop_(a, 0, 2, &budget, &control).expect("the loop fits"),
        ),
        (
            "determinize",
            determinize(a, &budget, &control).expect("the determinization fits"),
        ),
        (
            "complement",
            complement(a, &budget, &control).expect("the complement fits"),
        ),
        (
            "intersection",
            intersection(a, b, &budget, &control).expect("the product fits"),
        ),
        (
            "difference",
            difference(a, b, &budget, &control).expect("the difference fits"),
        ),
    ];
    for (label, result) in &results {
        let altered = frozen_from(accept_flag(&clone_contents(result.contents())));
        let wearing = Provenanced::new(altered, result.provenance().clone());
        assert_ne!(
            wearing.structural(),
            result.structural(),
            "{label}: the altered identity differs from the recorded one"
        );
        let other = &nfas[4];
        // The genuine downstream step records the result's identity as its
        // first operand; presenting the altered result in its place must be
        // refused by identity.
        let downstream = concat(result, other, &budget, &control).expect("the concat fits");
        let presented: [&Nfa; 2] = [&wearing, other];
        assert_eq!(
            recheck_step(
                &downstream,
                NfaOperation::Concat,
                &presented,
                OperationCounts::Plain
            ),
            Err(ProvenanceRefusal::OperandIdentity {
                position: 0,
                recorded: result.structural().clone(),
                presented: wearing.structural().clone(),
            }),
            "{label}: the altered result under the original's provenance is refused"
        );
    }
    assert_eq!(results.len(), 11);
}

/// Every operation result re-checks cleanly against the operands it was
/// actually built from, in the recorded order, with the recorded counts:
/// a recording that swaps, drops, or miscounts an operand fails here.
#[test]
fn every_operation_result_rechecks_cleanly_against_its_own_operands() {
    let a = Nfa::literal(&[cp(0x61)]);
    let b = Nfa::literal(&[cp(0x62)]);
    let budget = NfaBudget::unbounded();
    let control = live_control();
    let two = |result: &Provenanced, operation: NfaOperation| {
        let presented: [&Nfa; 2] = [&a, &b];
        assert_eq!(
            recheck_step(result, operation, &presented, OperationCounts::Plain),
            Ok(()),
            "{operation:?} must re-check against its own operands"
        );
    };
    let one = |result: &Provenanced, operation: NfaOperation, counts: OperationCounts| {
        let presented: [&Nfa; 1] = [&a];
        assert_eq!(
            recheck_step(result, operation, &presented, counts),
            Ok(()),
            "{operation:?} must re-check against its own operand"
        );
    };
    two(
        &union(&a, &b, &budget, &control).expect("the union fits"),
        NfaOperation::Union,
    );
    two(
        &concat(&a, &b, &budget, &control).expect("the concat fits"),
        NfaOperation::Concat,
    );
    one(
        &star(&a, &budget, &control).expect("the star fits"),
        NfaOperation::Star,
        OperationCounts::Plain,
    );
    one(
        &plus(&a, &budget, &control).expect("the plus fits"),
        NfaOperation::Plus,
        OperationCounts::Plain,
    );
    one(
        &option(&a, &budget, &control).expect("the option fits"),
        NfaOperation::Option,
        OperationCounts::Plain,
    );
    one(
        &power(&a, 2, &budget, &control).expect("the power fits"),
        NfaOperation::Power,
        OperationCounts::Power(2),
    );
    one(
        &loop_(&a, 0, 2, &budget, &control).expect("the loop fits"),
        NfaOperation::Loop,
        OperationCounts::Loop { lo: 0, hi: 2 },
    );
    one(
        &determinize(&a, &budget, &control).expect("the determinization fits"),
        NfaOperation::Determinize,
        OperationCounts::Plain,
    );
    one(
        &complement(&a, &budget, &control).expect("the complement fits"),
        NfaOperation::Complement,
        OperationCounts::Plain,
    );
    two(
        &intersection(&a, &b, &budget, &control).expect("the product fits"),
        NfaOperation::Intersection,
    );
    two(
        &difference(&a, &b, &budget, &control).expect("the difference fits"),
        NfaOperation::Difference,
    );
}
