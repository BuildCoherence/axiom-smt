"""Seeded formulas within the dormant composition's admitted signature."""

import random

CORE = ["not", "and", "or", "xor", "=>", "=", "distinct", "ite"]
OPERATORS = (
    CORE + ["bvadd", "bvsub", "bvmul"]
    + "bvult bvule bvugt bvuge bvslt bvsle bvsgt bvsge".split()
    + "bvnego bvuaddo bvsaddo bvusubo bvssubo bvumulo bvsmulo bvsdivo".split()
)
SEED = 0x62766C


def generate_problems(count=3000):
    rng = random.Random(SEED)
    rows = []
    for index in range(count):
        width = index % 4 + 1
        modulus = 1 << width
        witness = {name: rng.randrange(modulus) for name in ["z", "a", "|word name|"]}
        flag = bool(rng.getrandbits(1))
        seen = set()
        signed = lambda value: value if value < modulus // 2 else value - modulus
        overflow = lambda value: value < -modulus // 2 or value >= modulus // 2

        def word(depth=0):
            if depth >= 2 or rng.randrange(3) == 0:
                if rng.randrange(4) == 0:
                    value = rng.randrange(modulus)
                    return f"(_ bv{value} {width})", value
                name = rng.choice(list(witness))
                return name, witness[name]
            op = rng.choice(["bvadd", "bvsub", "bvmul"])
            seen.add(op)
            left, a = word(depth + 1)
            right, b = word(depth + 1)
            value = {"bvadd": a + b, "bvsub": a - b, "bvmul": a * b}[op] % modulus
            return f"({op} {left} {right})", value

        def predicate(op=None):
            op = op or rng.choice(OPERATORS[8:])
            seen.add(op)
            left, a = word()
            right, b = word()
            if op in ["bvadd", "bvsub", "bvmul"]:
                seen.add("=")
                value = {"bvadd": a + b, "bvsub": a - b, "bvmul": a * b}[op] % modulus
                return f"(= ({op} {left} {right}) (_ bv{(a + b) % modulus} {width}))", value == (a + b) % modulus
            sa, sb = signed(a), signed(b)
            values = {
                "bvult": a < b, "bvule": a <= b, "bvugt": a > b, "bvuge": a >= b,
                "bvslt": sa < sb, "bvsle": sa <= sb, "bvsgt": sa > sb, "bvsge": sa >= sb,
                "bvnego": overflow(-sa), "bvuaddo": a + b >= modulus,
                "bvsaddo": overflow(sa + sb), "bvusubo": a < b,
                "bvssubo": overflow(sa - sb), "bvumulo": a * b >= modulus,
                "bvsmulo": overflow(sa * sb), "bvsdivo": sa == -modulus // 2 and sb == -1,
            }
            arguments = left if op == "bvnego" else f"{left} {right}"
            return f"({op} {arguments})", values[op]

        def boolean(depth=0, forced=None):
            if forced is None and (depth >= 2 or rng.randrange(3) == 0):
                if rng.randrange(8) == 0:
                    return "flag", flag
                return predicate()
            op = forced or rng.choice(CORE)
            seen.add(op)
            if op in ["=", "distinct"]:
                values = [word() for _ in range(rng.choice([2, 3] if op == "distinct" else [2, 3, 5]))]
                numbers = [v for _, v in values]
                result = len(set(numbers)) == (1 if op == "=" else len(numbers))
                return f"({op} {' '.join(t for t, _ in values)})", result
            if op == "not":
                text, value = boolean(depth + 1)
                return f"(not {text})", not value
            arity = 3 if op == "ite" else rng.choice([2, 3, 4])
            values = [boolean(depth + 1) for _ in range(arity)]
            numbers = [v for _, v in values]
            if op == "and": result = all(numbers)
            elif op == "or": result = any(numbers)
            elif op == "xor": result = sum(numbers) % 2 == 1
            elif op == "=>": result = not all(numbers[:-1]) or numbers[-1]
            else: result = numbers[1] if numbers[0] else numbers[2]
            return f"({op} {' '.join(t for t, _ in values)})", result

        assertions = []
        first_op = OPERATORS[index % len(OPERATORS)]
        count_assertions = index % 12 + 1
        for assertion in range(count_assertions):
            op = first_op if assertion == 0 else None
            text, value = boolean(forced=op) if op in CORE or op is None else predicate(op)
            if (index // 4) % 2 == 0 and not value:
                text = f"(not {text})"
                seen.add("not")
            assertions.append(text)
        prefix = "(set-logic QF_BV)\n"
        for name in reversed(list(witness)):
            prefix += f"(declare-const {name} (_ BitVec {width}))\n"
        prefix += "(declare-const flag Bool)\n"
        if index % 9 == 0:
            prefix += f"(define-fun twice ((p (_ BitVec {width}))) (_ BitVec {width}) (bvadd p p))\n"
            assertions[0] = f"(let ((v (twice a))) (and {assertions[0]} (= v (bvadd a a))))"
            seen.update(["bvadd", "and", "="])
        script = prefix + "".join(f"(assert {text})\n" for text in assertions) + "(check-sat)\n"
        rows.append({"script": script, "width": width, "assertions": count_assertions, "operators": sorted(seen)})
    return rows
