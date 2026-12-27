//! A bounded family of sign implications for products sharing one
//! integer variable. Use small factor groups to avoid a quadratic scan
//! over every product. Coefficients come from the current problem.
use super::*;
use std::collections::BTreeSet;

fn integer(n: i32) -> String {
    if n < 0 {
        format!("(- {})", n.unsigned_abs())
    } else {
        n.to_string()
    }
}

pub(super) fn generate(
    original: &Originals,
    abstraction: &Abstraction,
    reachable: &[bool],
    meter: &mut Meter<'_>,
) -> Option<Vec<(String, Claim)>> {
    let mut by_factor = BTreeMap::<u32, Vec<(u32, u8)>>::new();
    let mut products = BTreeMap::new();
    let mut lemmas = Vec::new();
    let name = |id: u32| &abstraction.names[id as usize];
    let mut scales = BTreeSet::from([-1, 1]);
    for (i, node) in original.nodes.iter().enumerate() {
        meter.take(1).ok()?;
        if !reachable[i] {
            continue;
        }
        if node.kind == K::IntNumeral {
            if let Some(k) = node
                .constant
                .as_ref()?
                .numerator()
                .to_i32()
                .filter(|&x| x > 0)
            {
                scales.extend([k, -k]);
            }
        }
        if !abstraction.fresh[i] || node.kind != K::Mul || node.args.len() != 2 {
            continue;
        }
        // Keep one representative in each factor group. Bind the other
        // abstraction variables to it with separate checked equalities.
        let kind = |j: usize| original.nodes[node.args[j] as usize].kind;
        if let (K::Variable(x), K::Variable(y)) = (kind(0), kind(1)) {
            let other = *products.entry((x.min(y), x.max(y))).or_insert(i as u32);
            // On large product graphs a partial set of implications costs
            // the later model search most of its time.
            if products.len() > 128 {
                return None;
            }
            if other != i as u32 {
                lemmas.push((
                    format!("(= {} {})", name(i as u32), name(other)),
                    Claim {
                        node: i as u32,
                        schema: Schema::SameProduct { other },
                    },
                ));
                if lemmas.len() == 2048 {
                    return Some(lemmas);
                }
                continue;
            }
        }
        for (side, &factor) in node.args.iter().enumerate() {
            if let K::Variable(x) = original.nodes[factor as usize].kind {
                by_factor.entry(x).or_default().push((i as u32, side as u8));
            }
        }
    }
    if scales.len() > 32 {
        return None;
    }
    for group in by_factor.values().filter(|g| (2..=3).contains(&g.len())) {
        for &(node, shared_left) in group {
            let left = &original.nodes[node as usize].args;
            let a = name(left[shared_left as usize]);
            let b = name(left[1 - shared_left as usize]);
            let p = name(node);
            for &(other, shared_right) in group {
                if node == other {
                    continue;
                }
                let c = name(original.nodes[other as usize].args[1 - shared_right as usize]);
                let q = name(other);
                for &scale in &scales {
                    for offset in [0, -1, 1] {
                        meter.take(1).ok()?;
                        let k = integer(scale);
                        let h = integer(offset);
                        let lhs = format!("(+ {b} (* {k} {c}) {h})");
                        let rhs = format!("(+ {p} (* {k} {q}) (* {h} {a}))");
                        let sign = |op: &str| format!("(=> ({op} {lhs} 0) ({op} {rhs} 0))");
                        let text = format!("(=> (>= {a} 0) (and {} {}))", sign(">="), sign("<="));
                        let schema = Schema::ProductCombination {
                            other,
                            shared_left,
                            shared_right,
                            scale,
                            offset,
                        };
                        lemmas.push((text, Claim { node, schema }));
                        if lemmas.len() == 2048 {
                            return Some(lemmas);
                        }
                    }
                }
            }
        }
    }
    // A variable in just one product cannot form a pair. Its bounds
    // can still interact with the combinations through the other factor.
    // At a scale k, compare (x - k) * y with zero using checked planes.
    if !lemmas.is_empty() && scales.len() > 2 {
        let limit = (lemmas.len() + 128).min(2048);
        for group in by_factor.values() {
            let &[(node, side)] = group.as_slice() else {
                continue;
            };
            let factors = original.nodes[node as usize]
                .args
                .as_ref()
                .try_into()
                .ok()?;
            for &scale in &scales {
                if lemmas.len() + 2 > limit {
                    return Some(lemmas);
                }
                meter.take(1).ok()?;
                let mut anchors = [Rational::new(), Rational::new()];
                anchors[side as usize] = Rational::from(scale);
                lemmas.extend(refinement::integer_planes(
                    &abstraction.names,
                    node,
                    factors,
                    [&anchors[0], &anchors[1]],
                    meter.bits,
                ));
            }
        }
    }
    (!lemmas.is_empty()).then_some(lemmas)
}
