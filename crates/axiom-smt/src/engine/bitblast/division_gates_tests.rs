//! The width-2 quotient gates rebuilt by hand in the recipe's order and
//! compared node for node, the divider's gate counts at each width, the
//! sharing of the quotient and remainder on the same operands, and the time to
//! build width 100 in a debug build.
use crate::engine::aig::{Aig, AigLit};
use crate::engine::bitblast::{input_word, or, sub_borrow, Word};

use super::{bvsdiv, bvsmod, bvsrem, bvudiv, bvurem, ite};

// The bvudiv circuit at width 2, written by hand in the recipe's cell order:
// the two loop steps, each with the shift, the trial subtraction, the quotient
// bit, and the remainder select, in that order.
fn hand_bvudiv_width2(aig: &mut Aig, a: &Word, b: &Word) -> Word {
    let mut r0 = AigLit::FALSE;
    let mut r1 = AigLit::FALSE;
    // Step for i = 1 (the top bit comes down first).
    let top = r1;
    let s0 = a.bit(1);
    let s1 = r0;
    let s_word = Word::of(vec![s0, s1]);
    let (d, borrow) = sub_borrow(aig, &s_word, b, AigLit::FALSE).unwrap();
    let q1 = or(aig, top, borrow.negate());
    r0 = ite(aig, q1, d[0], s0);
    r1 = ite(aig, q1, d[1], s1);
    // Step for i = 0.
    let top = r1;
    let s0 = a.bit(0);
    let s1 = r0;
    let s_word = Word::of(vec![s0, s1]);
    let (d, borrow) = sub_borrow(aig, &s_word, b, AigLit::FALSE).unwrap();
    let q0 = or(aig, top, borrow.negate());
    r0 = ite(aig, q0, d[0], s0);
    r1 = ite(aig, q0, d[1], s1);
    let _ = Word::of(vec![r0, r1]);
    Word::of(vec![q0, q1])
}

#[test]
fn the_width_two_quotient_gates_match_the_hand_recipe_node_for_node() {
    let mut production = Aig::new();
    let a = input_word(&mut production, 2).unwrap();
    let b = input_word(&mut production, 2).unwrap();
    bvudiv(&mut production, &a, &b).unwrap();

    let mut hand = Aig::new();
    let a = input_word(&mut hand, 2).unwrap();
    let b = input_word(&mut hand, 2).unwrap();
    hand_bvudiv_width2(&mut hand, &a, &b);

    assert_eq!(
        production.node_count(),
        hand.node_count(),
        "the graphs have the same node count"
    );
    for node in 0..production.node_count() {
        assert_eq!(
            production.node_kind(node),
            hand.node_kind(node),
            "node {node} differs between the production circuit and the recipe"
        );
    }
}

// The divider's gate counts at each width, printed for the report.
#[test]
fn the_divider_gate_counts_at_each_width() {
    let widths = [8u32, 16, 32, 64, 100];
    let ops = ["bvudiv", "bvurem", "bvsdiv", "bvsrem", "bvsmod"];
    eprintln!("# divider gate counts (node_count, gates)");
    for width in widths {
        let mut line = format!("width {width}:");
        for name in ops {
            let mut aig = Aig::new();
            let a = input_word(&mut aig, width).unwrap();
            let b = input_word(&mut aig, width).unwrap();
            match name {
                "bvudiv" => {
                    bvudiv(&mut aig, &a, &b).unwrap();
                }
                "bvurem" => {
                    bvurem(&mut aig, &a, &b).unwrap();
                }
                "bvsdiv" => {
                    bvsdiv(&mut aig, &a, &b).unwrap();
                }
                "bvsrem" => {
                    bvsrem(&mut aig, &a, &b).unwrap();
                }
                _ => {
                    bvsmod(&mut aig, &a, &b).unwrap();
                }
            }
            let nodes = aig.node_count();
            let gates = nodes - 2 * width - 1;
            line.push_str(&format!(" {name}={nodes}(g{gates})"));
        }
        eprintln!("{line}");
    }
}

// The quotient and remainder built together share the divider.
#[test]
fn the_quotient_and_remainder_share_the_divider() {
    let width = 16;
    let mut solo_quotient = Aig::new();
    {
        let a = input_word(&mut solo_quotient, width).unwrap();
        let b = input_word(&mut solo_quotient, width).unwrap();
        bvudiv(&mut solo_quotient, &a, &b).unwrap();
    }
    let count_udiv = solo_quotient.node_count();

    let mut solo_remainder = Aig::new();
    {
        let a = input_word(&mut solo_remainder, width).unwrap();
        let b = input_word(&mut solo_remainder, width).unwrap();
        bvurem(&mut solo_remainder, &a, &b).unwrap();
    }
    let count_urem = solo_remainder.node_count();

    let mut together = Aig::new();
    {
        let a = input_word(&mut together, width).unwrap();
        let b = input_word(&mut together, width).unwrap();
        bvudiv(&mut together, &a, &b).unwrap();
        bvurem(&mut together, &a, &b).unwrap();
    }
    let count_both = together.node_count();

    assert_eq!(
        count_udiv, count_urem,
        "one quotient and one remainder build the same divider"
    );
    assert!(
        count_both < count_udiv + count_urem,
        "building both shares the divider"
    );
    eprintln!(
        "# divider sharing at width {width}: udiv={count_udiv} urem={count_urem} both={count_both} (sum of the two alone={})",
        count_udiv + count_urem
    );
}

// The time to build the width-100 circuits, printed for the report.
#[test]
fn the_width_100_build_time_in_a_debug_build() {
    let width = 100;
    let mut aig = Aig::new();
    let a = input_word(&mut aig, width).unwrap();
    let b = input_word(&mut aig, width).unwrap();
    let started = std::time::Instant::now();
    bvudiv(&mut aig, &a, &b).unwrap();
    bvurem(&mut aig, &a, &b).unwrap();
    bvsdiv(&mut aig, &a, &b).unwrap();
    bvsrem(&mut aig, &a, &b).unwrap();
    let smod = bvsmod(&mut aig, &a, &b).unwrap();
    let elapsed = started.elapsed();
    assert!(smod.width() == width);
    eprintln!(
        "# width-100 build of all five operators: {:.4}s (nodes={})",
        elapsed.as_secs_f64(),
        aig.node_count()
    );
}
