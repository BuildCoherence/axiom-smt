//! Independent nonlinear schema admission over one captured query and relaxed preparation.

use super::*;

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum Schema {
    ProductZero,
    SameProduct {
        other: u32,
    },
    ProductSign {
        left_positive: bool,
        right_positive: bool,
    },
    ProductPlane {
        lower: bool,
        a: Rational,
        b: Rational,
    },
    ProductOrder {
        other: u32,
        shared_left: u8,
        shared_right: u8,
        positive: bool,
    },
    ProductCombination {
        other: u32,
        shared_left: u8,
        shared_right: u8,
        scale: i32,
        offset: i32,
    },
    FixedRealDivisor {
        divisor: Rational,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Claim {
    pub node: u32,
    pub schema: Schema,
}

pub(crate) struct SchemaReceipt<'a> {
    original: &'a [RealNode],
    original_roots: &'a [RealRoot],
    original_symbols: &'a [RealSymbol],
    relaxed_symbols: &'a [RealSymbol],
    relaxed: &'a [RealNode],
    roots: &'a [RealRoot],
    claims: &'a [Claim],
}

impl SchemaReceipt<'_> {
    pub(crate) fn matches(
        &self,
        original: &RealGraph<'_>,
        relaxed: &RealGraph<'_>,
        claims: &[Claim],
    ) -> bool {
        std::ptr::eq(self.original, original.nodes)
            && std::ptr::eq(self.original_roots, original.roots)
            && std::ptr::eq(self.original_symbols, original.symbols)
            && std::ptr::eq(self.relaxed_symbols, relaxed.symbols)
            && std::ptr::eq(self.relaxed, relaxed.nodes)
            && std::ptr::eq(self.roots, relaxed.roots)
            && std::ptr::eq(self.claims, claims)
    }
}

enum Formula {
    Original(u32),
    Number(Rational),
    Operation(RealNodeKind, Vec<Formula>),
}

fn op(kind: RealNodeKind, args: Vec<Formula>) -> Formula {
    Formula::Operation(kind, args)
}
fn term(id: u32) -> Formula {
    Formula::Original(id)
}
fn number(value: &Rational) -> Formula {
    Formula::Number(value.clone())
}
fn compare(kind: RealNodeKind, id: u32, value: &Rational) -> Formula {
    op(kind, vec![term(id), number(value)])
}

fn formula(
    claim: &Claim,
    original: &RealGraph<'_>,
    bits: usize,
) -> Result<Formula, RelaxationRefusal> {
    use RealNodeKind as K;
    let source = node(original, claim.node)?;
    let mismatch = RelaxationRefusal::Mismatch {
        original: claim.node,
        relaxed: claim.node,
    };
    let &[x, y] = source.args.as_ref() else {
        return Err(mismatch);
    };
    if !matches!(source.sort, RealSort::Real | RealSort::Int)
        || [x, y]
            .iter()
            .any(|&id| node(original, id).map_or(true, |n| n.sort != source.sort))
    {
        return Err(mismatch);
    }
    let t = claim.node;
    let zero = Rational::new();
    let expected_kind = match claim.schema {
        Schema::FixedRealDivisor { .. } => K::Div,
        _ => K::Mul,
    };
    if source.kind != expected_kind {
        return Err(mismatch);
    }
    Ok(match &claim.schema {
        Schema::ProductZero => op(
            K::Equal,
            vec![
                compare(K::Equal, t, &zero),
                op(
                    K::Or,
                    vec![compare(K::Equal, x, &zero), compare(K::Equal, y, &zero)],
                ),
            ],
        ),
        Schema::ProductSign {
            left_positive,
            right_positive,
        } => {
            let relation = |positive| {
                if positive {
                    K::GreaterThan
                } else {
                    K::LessThan
                }
            };
            op(
                K::Implies,
                vec![
                    op(
                        K::And,
                        vec![
                            compare(relation(*left_positive), x, &zero),
                            compare(relation(*right_positive), y, &zero),
                        ],
                    ),
                    compare(relation(left_positive == right_positive), t, &zero),
                ],
            )
        }
        Schema::ProductPlane { lower, a, b } => {
            let product = Rational::from(a * b);
            if ![a, b, &product].iter().all(|v| within(v, bits))
                || (source.sort == RealSort::Int && [a, b].iter().any(|v| *v.denom() != 1))
            {
                return Err(mismatch);
            }
            let upper = if *lower {
                K::GreaterEqual
            } else {
                K::LessEqual
            };
            let lower = if *lower {
                K::LessEqual
            } else {
                K::GreaterEqual
            };
            let guard = op(
                K::Or,
                vec![
                    op(
                        K::And,
                        vec![compare(K::GreaterEqual, x, a), compare(upper, y, b)],
                    ),
                    op(
                        K::And,
                        vec![compare(K::LessEqual, x, a), compare(lower, y, b)],
                    ),
                ],
            );
            let plane = op(
                K::Sub,
                vec![
                    op(
                        K::Add,
                        vec![
                            op(K::Mul, vec![number(b), term(x)]),
                            op(K::Mul, vec![number(a), term(y)]),
                        ],
                    ),
                    number(&product),
                ],
            );
            op(K::Implies, vec![guard, op(upper, vec![term(t), plane])])
        }
        Schema::SameProduct { other } => {
            let q = node(original, *other)?;
            let &[u, v] = q.args.as_ref() else {
                return Err(mismatch);
            };
            if source.sort != RealSort::Int
                || q.kind != K::Mul
                || q.sort != RealSort::Int
                || t == *other
            {
                return Err(mismatch);
            }
            let variable = |id| {
                let n = node(original, id).ok()?;
                let K::Variable(symbol) = n.kind else {
                    return None;
                };
                (n.sort == RealSort::Int
                    && n.args.is_empty()
                    && symbol_sort(original, symbol).ok()? == RealSort::Int)
                    .then_some(symbol)
            };
            let [Some(a), Some(b), Some(c), Some(d)] = [x, y, u, v].map(variable) else {
                return Err(mismatch);
            };
            if !((a == c && b == d) || (a == d && b == c)) {
                return Err(mismatch);
            }
            op(K::Equal, vec![term(t), term(*other)])
        }
        Schema::ProductOrder {
            other,
            shared_left,
            shared_right,
            ..
        }
        | Schema::ProductCombination {
            other,
            shared_left,
            shared_right,
            ..
        } => {
            let q = node(original, *other)?;
            if source.sort != RealSort::Int
                || q.sort != RealSort::Int
                || q.kind != K::Mul
                || q.args.len() != 2
                || *other == t
                || *shared_left > 1
                || *shared_right > 1
                || q.args
                    .iter()
                    .any(|&id| node(original, id).map_or(true, |n| n.sort != RealSort::Int))
            {
                return Err(mismatch);
            }
            let shared_left = usize::from(*shared_left);
            let shared_right = usize::from(*shared_right);
            let a = source.args[shared_left];
            let left = node(original, a)?;
            let right = node(original, q.args[shared_right])?;
            match (left.kind, right.kind) {
                (K::Variable(a), K::Variable(b))
                    if a == b && symbol_sort(original, a)? == RealSort::Int => {}
                _ => return Err(mismatch),
            }
            let b = source.args[1 - shared_left];
            let c = q.args[1 - shared_right];
            // If p = a*b and q = a*c, the weighted sum of the products
            // plus h*a equals a*(b + k*c + h). For nonnegative a this
            // preserves either weak sign, including the zero boundary.
            if let Schema::ProductCombination { scale, offset, .. } = claim.schema {
                let k = Rational::from(scale);
                let h = Rational::from(offset);
                if !within(&k, bits) || !within(&h, bits) {
                    return Err(mismatch);
                }
                let times = |n: &Rational, x| op(K::Mul, vec![number(n), term(x)]);
                let sign = |kind| {
                    let lhs = op(K::Add, vec![term(b), times(&k, c), number(&h)]);
                    let rhs = op(K::Add, vec![term(t), times(&k, *other), times(&h, a)]);
                    op(
                        K::Implies,
                        vec![
                            op(kind, vec![lhs, number(&zero)]),
                            op(kind, vec![rhs, number(&zero)]),
                        ],
                    )
                };
                return Ok(op(
                    K::Implies,
                    vec![
                        compare(K::GreaterEqual, a, &zero),
                        op(K::And, vec![sign(K::GreaterEqual), sign(K::LessEqual)]),
                    ],
                ));
            }
            let Schema::ProductOrder { positive, .. } = &claim.schema else {
                return Err(mismatch);
            };
            op(
                K::Implies,
                vec![
                    compare(
                        if *positive {
                            K::GreaterThan
                        } else {
                            K::LessThan
                        },
                        a,
                        &zero,
                    ),
                    op(
                        K::Equal,
                        vec![
                            op(K::LessEqual, vec![term(b), term(c)]),
                            op(
                                if *positive {
                                    K::LessEqual
                                } else {
                                    K::GreaterEqual
                                },
                                vec![term(t), term(*other)],
                            ),
                        ],
                    ),
                ],
            )
        }
        Schema::FixedRealDivisor { divisor } => {
            if source.sort != RealSort::Real || *divisor == 0 || !within(divisor, bits) {
                return Err(mismatch);
            }
            op(
                K::Implies,
                vec![
                    compare(K::Equal, y, divisor),
                    op(
                        K::Equal,
                        vec![term(t), op(K::Div, vec![term(x), number(divisor)])],
                    ),
                ],
            )
        }
    })
}

pub(crate) fn check<'a>(
    original: &RealGraph<'a>,
    relaxed: &RealGraph<'a>,
    claims: &'a [Claim],
    bound: usize,
    bits: usize,
    control: &CheckControl,
) -> Result<SchemaReceipt<'a>, RelaxationRefusal> {
    if relaxed.roots.len() != original.roots.len() + claims.len() {
        return Err(RelaxationRefusal::RootCount {
            original: original.roots.len() + claims.len(),
            relaxed: relaxed.roots.len(),
        });
    }
    let mut reachable = HashSet::new();
    let mut pending: Vec<_> = original.roots.iter().map(|root| root.node).collect();
    while let Some(id) = pending.pop() {
        control.poll().map_err(RelaxationRefusal::Stopped)?;
        if reachable.insert(id) {
            if reachable.len() > bound {
                return Err(RelaxationRefusal::Bound(bound));
            }
            let source = node(original, id)?;
            pending.extend_from_slice(&source.args);
        }
    }
    let integer = reachable
        .iter()
        .any(|&id| original.nodes[id as usize].sort == RealSort::Int);
    let arithmetic_sort = if integer {
        RealSort::Int
    } else {
        RealSort::Real
    };
    for &id in &reachable {
        control.poll().map_err(RelaxationRefusal::Stopped)?;
        let source = node(original, id)?;
        let allowed = if integer {
            matches!(
                source.kind,
                RealNodeKind::Variable(_)
                    | RealNodeKind::IntNumeral
                    | RealNodeKind::BoolLiteral(_)
                    | RealNodeKind::Add
                    | RealNodeKind::Sub
                    | RealNodeKind::UnaryMinus
                    | RealNodeKind::Mul
                    | RealNodeKind::LessThan
                    | RealNodeKind::LessEqual
                    | RealNodeKind::GreaterThan
                    | RealNodeKind::GreaterEqual
                    | RealNodeKind::Equal
                    | RealNodeKind::Distinct
                    | RealNodeKind::Not
                    | RealNodeKind::And
                    | RealNodeKind::Or
                    | RealNodeKind::Xor
                    | RealNodeKind::Implies
                    | RealNodeKind::Itte
            )
        } else {
            !refused(source.kind)
                && !matches!(source.kind, RealNodeKind::IntDiv | RealNodeKind::IntMod)
        };
        let integer_numeral = source.kind != RealNodeKind::IntNumeral
            || (source.sort == RealSort::Int
                && source.args.is_empty()
                && source.constant.as_ref().is_some_and(|value| {
                    *value.denominator() == 1
                        && within(&Rational::from(value.numerator().clone()), bits)
                }));
        if !allowed
            || (source.sort != RealSort::Boolean && source.sort != arithmetic_sort)
            || (integer && !integer_numeral)
        {
            return Err(RelaxationRefusal::Mismatch {
                original: id,
                relaxed: id,
            });
        }
    }
    let values = ground_values(relaxed.nodes, bits, control)?;
    let mut pairs = Vec::new();
    let mut visited = 0;
    for (claim, root) in claims.iter().zip(&relaxed.roots[original.roots.len()..]) {
        if !reachable.contains(&claim.node) {
            return Err(RelaxationRefusal::Index);
        }
        if let Schema::ProductOrder { other, .. }
        | Schema::ProductCombination { other, .. }
        | Schema::SameProduct { other } = claim.schema
        {
            if !reachable.contains(&other) {
                return Err(RelaxationRefusal::Index);
            }
        }
        let expected = formula(claim, original, bits)?;
        let mut work = vec![(expected, root.node)];
        while let Some((expected, id)) = work.pop() {
            control.poll().map_err(RelaxationRefusal::Stopped)?;
            visited += 1;
            if visited > bound {
                return Err(RelaxationRefusal::Bound(bound));
            }
            let actual = node(relaxed, id)?;
            let mismatch = RelaxationRefusal::Mismatch {
                original: claim.node,
                relaxed: id,
            };
            match expected {
                Formula::Original(original) => pairs.push((original, id)),
                Formula::Number(expected) => {
                    if integer && expected < 0 && actual.kind == RealNodeKind::UnaryMinus {
                        if actual.sort != RealSort::Int
                            || actual.args.len() != 1
                            || actual.constant.is_some()
                        {
                            return Err(mismatch);
                        }
                        work.push((Formula::Number(-expected), actual.args[0]));
                        continue;
                    }
                    let matches = if integer {
                        actual.kind == RealNodeKind::IntNumeral
                            && actual.args.is_empty()
                            && *expected.denom() == 1
                            && actual.constant.as_ref().is_some_and(|value| {
                                *value.denominator() == 1 && value.numerator() == expected.numer()
                            })
                    } else {
                        value(&values, id) == Some(&expected)
                    };
                    if actual.sort != arithmetic_sort || !matches {
                        return Err(mismatch);
                    }
                }
                Formula::Operation(kind, args) => {
                    let sort = if matches!(
                        kind,
                        RealNodeKind::Add
                            | RealNodeKind::Sub
                            | RealNodeKind::Mul
                            | RealNodeKind::Div
                    ) {
                        arithmetic_sort
                    } else {
                        RealSort::Boolean
                    };
                    if actual.kind != kind
                        || actual.sort != sort
                        || actual.args.len() != args.len()
                        || actual.constant.is_some()
                    {
                        return Err(mismatch);
                    }
                    work.extend(args.into_iter().zip(actual.args.iter().copied()));
                }
            }
        }
    }
    let prefix = RealGraph {
        nodes: relaxed.nodes,
        roots: &relaxed.roots[..original.roots.len()],
        symbols: relaxed.symbols,
    };
    check_pairs(original, &prefix, &pairs, bound, bits, control)?;
    control.poll().map_err(RelaxationRefusal::Stopped)?;
    Ok(SchemaReceipt {
        original: original.nodes,
        original_roots: original.roots,
        original_symbols: original.symbols,
        relaxed_symbols: relaxed.symbols,
        relaxed: relaxed.nodes,
        roots: relaxed.roots,
        claims,
    })
}
