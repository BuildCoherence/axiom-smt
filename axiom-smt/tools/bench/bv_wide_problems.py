"""Seeded full-signature problems with exact arbitrary-width witnesses."""

import random

from bv_lower_problems import CORE, OPERATORS

SEED = 0x627678
SHIFTS = ["bvshl", "bvlshr", "bvashr"]
BITWISE = "bvnot bvand bvor bvxor bvnand bvnor bvxnor".split()
SHAPES = "concat extract repeat zero_extend sign_extend rotate_left rotate_right".split()
DIVISION = "bvudiv bvurem bvsdiv bvsrem bvsmod".split()
SIGNATURES = OPERATORS + SHIFTS + BITWISE + SHAPES + ["bvneg"] + DIVISION + ["word-ite", "bvcomp"]
WIDTHS = [1, 4, 8, 64, 65, 100, 128]


def signed(value, width):
    return value if value < 1 << (width - 1) else value - (1 << width)


def literal(value, width):
    return "#b" + format(value % (1 << width), f"0{width}b")


def word_operation(operator, width, a, b, flag, rng):
    modulus, mask = 1 << width, (1 << width) - 1
    sa, sb = signed(a, width), signed(b, width)
    if operator == "word-ite":
        return "(ite flag z a)", a if flag else b, width
    if operator == "bvcomp":
        return "(bvcomp z a)", int(a == b), 1
    if operator == "concat":
        return "(concat z a)", (a << width) | b, width * 2
    if operator == "extract":
        low = rng.randrange(width)
        high = rng.randrange(low, width)
        return f"((_ extract {high} {low}) z)", (a >> low) & ((1 << (high - low + 1)) - 1), high - low + 1
    if operator == "repeat":
        count = rng.randrange(1, min(3, 128 // width) + 1)
        value = sum(a << (width * index) for index in range(count))
        return f"((_ repeat {count}) z)", value, width * count
    if operator in {"zero_extend", "sign_extend"}:
        extra = rng.randrange(min(width, 128 - width) + 1)
        value = a if operator == "zero_extend" else sa % (1 << (width + extra))
        return f"((_ {operator} {extra}) z)", value, width + extra
    if operator in {"rotate_left", "rotate_right"}:
        amount = rng.randrange(width * 3 + 1)
        reduced = amount % width
        if operator == "rotate_left":
            value = ((a << reduced) | (a >> (width - reduced))) & mask
        else:
            value = ((a >> reduced) | (a << (width - reduced))) & mask
        return f"((_ {operator} {amount}) z)", value, width
    unary = operator in {"bvnot", "bvneg"}
    expression = f"({operator} z{' a' if not unary else ''})"
    if operator == "bvnot": value = ~a
    elif operator == "bvneg": value = -a
    elif operator == "bvand": value = a & b
    elif operator == "bvor": value = a | b
    elif operator == "bvxor": value = a ^ b
    elif operator == "bvnand": value = ~(a & b)
    elif operator == "bvnor": value = ~(a | b)
    elif operator == "bvxnor": value = ~(a ^ b)
    elif operator == "bvadd": value = a + b
    elif operator == "bvsub": value = a - b
    elif operator == "bvmul": value = a * b
    elif operator == "bvshl": value = 0 if b >= width else a << b
    elif operator == "bvlshr": value = 0 if b >= width else a >> b
    elif operator == "bvashr": value = (-1 if sa < 0 else 0) if b >= width else sa >> b
    elif operator == "bvudiv": value = mask if b == 0 else a // b
    elif operator == "bvurem": value = a if b == 0 else a % b
    elif operator == "bvsdiv":
        magnitude = mask if sb == 0 else abs(sa) // abs(sb)
        value = -magnitude if (sa < 0) != (sb < 0) else magnitude
    elif operator == "bvsrem":
        magnitude = abs(sa) if sb == 0 else abs(sa) % abs(sb)
        value = -magnitude if sa < 0 else magnitude
    elif operator == "bvsmod": value = sa if sb == 0 else sa % sb
    else: raise ValueError(f"not a word operator: {operator}")
    return expression, value % modulus, width


def problem(operator, width, expected_sat, rng, edge):
    if operator == "concat":
        width = min(width, 64)
    modulus = 1 << width
    a, b, c = [rng.randrange(modulus) for _ in range(3)]
    if edge % 8 == 0: b = 0
    elif edge % 8 == 1: a, b = modulus // 2, modulus - 1
    elif edge % 8 == 2: a, b = modulus - 1, 1
    elif edge % 8 == 3: b = a
    elif edge % 8 == 4: b = width % modulus
    elif edge % 8 == 5: b = (width - 1) % modulus
    flag = bool(rng.getrandbits(1))
    seen = {"ite" if operator == "word-ite" else operator, "=", "and", "=>", "ite"}
    sa, sb = signed(a, width), signed(b, width)
    overflow = lambda value: value < -modulus // 2 or value >= modulus // 2
    if operator in CORE:
        left, right = "(bvult z a)", "(bvsgt a |word name|)"
        first, second = a < b, sb > signed(c, width)
        seen.update(["bvult", "bvsgt"])
        if operator == "not": base, truth = f"(not {left})", not first
        elif operator == "and": base, truth = f"(and {left} {right} flag)", first and second and flag
        elif operator == "or": base, truth = f"(or {left} {right} flag)", first or second or flag
        elif operator == "xor": base, truth = f"(xor {left} {right} flag)", first ^ second ^ flag
        elif operator == "=>": base, truth = f"(=> {left} {right} flag)", (not first) or (not second) or flag
        elif operator == "=": base, truth = "(= z a |word name| z a)", a == b == c
        elif operator == "distinct": base, truth = "(distinct z a |word name|)", len({a, b, c}) == 3
        else: base, truth = f"(ite flag {left} {right})", first if flag else second
    elif operator in OPERATORS[11:]:
        truth = {
            "bvult": a < b, "bvule": a <= b, "bvugt": a > b, "bvuge": a >= b,
            "bvslt": sa < sb, "bvsle": sa <= sb, "bvsgt": sa > sb, "bvsge": sa >= sb,
            "bvnego": overflow(-sa), "bvuaddo": a + b >= modulus,
            "bvsaddo": overflow(sa + sb), "bvusubo": a < b,
            "bvssubo": overflow(sa - sb), "bvumulo": a * b >= modulus,
            "bvsmulo": overflow(sa * sb), "bvsdivo": sa == -modulus // 2 and sb == -1,
        }[operator]
        base = f"({operator} {'z' if operator == 'bvnego' else 'z a'})"
    else:
        expression, value, result_width = word_operation(operator, width, a, b, flag, rng)
        base, truth = f"(= {expression} {literal(value, result_width)})", True
    positive = f"(and {base} (=> flag (ite flag {base} {base})))"
    if truth != expected_sat:
        positive = f"(not {positive})"
        seen.add("not")
    script = "\n".join([
        "(set-logic QF_BV)",
        f"(declare-const z (_ BitVec {width}))",
        f"(declare-const a (_ BitVec {width}))",
        f"(declare-const |word name| (_ BitVec {width}))",
        "(declare-const flag Bool)",
        f"(assert (= z {literal(a, width)}))",
        f"(assert (= a {literal(b, width)}))",
        f"(assert (= |word name| {literal(c, width)}))",
        f"(assert (= flag {'true' if flag else 'false'}))",
        f"(assert {positive})", "(check-sat)", "",
    ])
    return {"script": script, "width": width, "assertions": 5,
            "signature": operator, "operators": sorted(seen),
            "expected_hint": "sat" if expected_sat else "unsat"}


def generate_problems(count=3000):
    rng = random.Random(SEED)
    rows = []
    seen = set()
    index = 0
    while len(rows) < count:
        signature = SIGNATURES[(index // 2) % len(SIGNATURES)]
        width = WIDTHS[(index // (2 * len(SIGNATURES))) % len(WIDTHS)]
        row = problem(signature, width, index % 2 == 0, rng, index // (2 * len(SIGNATURES)))
        index += 1
        if row["script"] not in seen:
            seen.add(row["script"])
            rows.append(row)
    return rows
