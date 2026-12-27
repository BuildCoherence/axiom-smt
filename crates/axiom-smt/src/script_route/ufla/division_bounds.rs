//! Necessary linear consequences of Euclidean integer division.
use super::{Id, Node, Script, Sort};
use rug::Rational;

pub(super) fn operands(script: &Script, id: Id, op: &str) -> Option<(Id, Id)> {
    let Node::App(super::super::term::Head::Symbol(name), args) = script.arena.node(id) else {
        return None;
    };
    let &[term, divisor] = args.as_slice() else {
        return None;
    };
    (name == op
        && !matches!(script.arena.node(divisor), Node::Number(_))
        && [id, term, divisor]
            .iter()
            .all(|&i| script.arena.sort(i) == &Sort::Int))
    .then_some((term, divisor))
}

pub(super) fn constrain_quotients(script: &mut Script, quotients: &[Id]) -> Option<()> {
    if quotients.is_empty() {
        return Some(());
    }
    let zero = script
        .arena
        .intern(Node::Number(Rational::from(0)), Sort::Int);
    let one = script
        .arena
        .intern(Node::Number(Rational::from(1)), Sort::Int);
    for &q in quotients {
        let (n, d) = operands(script, q, "div")?;
        let arena = &mut script.arena;
        let unit = arena.equal(d, one);
        let unchanged = arena.equal(q, n);
        script.roots.push(arena.implies(vec![unit], unchanged));

        let positive = arena.bool_app("<", vec![zero, d]);
        let natural = arena.bool_app("<=", vec![zero, n]);
        let lower = arena.bool_app("<=", vec![zero, q]);
        let upper = arena.bool_app("<=", vec![q, n]);
        let small = arena.bool_app("<", vec![n, d]);
        let quotient_zero = arena.equal(q, zero);
        let threshold = arena.equal(small, quotient_zero);
        let bounds = arena.bool_app("and", vec![lower, upper, threshold]);
        script
            .roots
            .push(arena.implies(vec![positive, natural], bounds));

        for &p in quotients {
            if p == q {
                continue;
            }
            let (m, e) = operands(script, p, "div")?;
            if n != m && d != e {
                continue;
            }
            let arena = &mut script.arena;
            let ordered = arena.bool_app("<=", vec![n, m]);
            let other_positive = arena.bool_app("<", vec![zero, e]);
            // For 0 <= n <= m, d,e > 0, q=floor(n/d), p=floor(m/e):
            // e <= d gives q*e <= q*d <= m, hence q <= p.
            // e <= q gives d*e <= d*q <= m, hence d <= p.
            for (limit, bound) in [(d, q), (q, d)] {
                let premise = arena.bool_app("<=", vec![e, limit]);
                let conclusion = arena.bool_app("<=", vec![bound, p]);
                script.roots.push(arena.implies(
                    vec![natural, positive, other_positive, ordered, premise],
                    conclusion,
                ));
            }
        }
    }
    Some(())
}
