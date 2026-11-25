"""Regenerate deterministic arithmetic term fixtures with Python's standard library."""
from pathlib import Path
import random
SEED = 0x51A7E5
rng = random.Random(SEED)
rows = []
for logic, count in [("QF_LIA",1000),("QF_UFLIA",500),("QF_IDL",250),("QF_UFIDL",250)]:
    uf = logic in ["QF_UFLIA","QF_UFIDL"]
    difference = logic in ["QF_IDL","QF_UFIDL"]
    for local in range(count):
        n = rng.getrandbits([4,16,64,129,512][local%5])
        k = 1+rng.randrange(15)
        scalar = f"(- {k})" if (local//10)%2 else str(k)
        values = [
            (str(n),str(n),"numeral"),
            (f"(- {n})",f"(- {n})","unary"),
            ("(- 10 3 2)","(- 10 3 2)","subtraction"),
            (f"(+ x {n})",f"(+ x {n})","addition"),
            ("(let ((a 7)) (let ((a 1) (b a)) (+ a b)))","(let ((a 7)) (let ((a 1) (b a)) (+ a b)))","parallel-let"),
            ("(=> false true false)","(=> false true false)","implication"),
            ("(distinct 0 1 0)","(distinct 0 1 0)","distinct"),
            ("(< 0 1 2 0)","(< 0 1 2 0)","chain"),
            (f"(<= (- x y) {n})",f"(<= (- x y) {n})","difference"),
            ("(= x y z)","(= x y z)","equality"),
            ("(xor b c d)","(xor b c d)","xor"),
            ("(ite b x y)","(ite b x y)","ite"),
            ("(h 10 2)","(h 10 2)","ground-definition"),
            ("(h x y)","(h x y)","definition"),
            ("(as x Int)","(as x Int)","qualified"),
            (f"(! (= x {n}) :named term_name)",f"(! (= x {n}) :named term_name)","annotation"),
            ("(let ((prepared_value_1 9)) (+ prepared_value_1 x))","(let ((prepared_value_1 9)) (+ prepared_value_1 x))","capture"),
            ("|quoted name|","|quoted name|","quoted"),
            ("(and b c d)","(and b c d)","and"),
            ("(or b c d)","(or b c d)","or"),
            ("(not b)","(not b)","not"),
            (f"(>= x {n})",f"(>= x {n})","bound"),
            ("(= (- x y) 0)","(= (- x y) 0)","difference-equality"),
            ("(+ k 4)","(+ k 4)","constant-definition"),
        ]
        if not difference:
            index = "18446744073709551617" if (local//10)%2 else str(k)
            term = f"(+ x {n})"
            values += [
                (f"(* {scalar} x)",f"(* {scalar} x)","product"),
                ("(div (- 7) 3)","(div (- 7) 3)","div-ground"),
                ("(div x (- 3))","(div x (- 3))","div"),
                ("(div 20 2 3)","(div 20 2 3)","div-nary"),
                ("(mod (- 7) (- 3))","(mod (- 7) (- 3))","mod-ground"),
                ("(mod x 3)","(mod x 3)","mod"),
                (f"(abs (- {n}))",f"(abs (- {n}))","abs"),
                ("(abs x)","(abs x)","abs-variable"),
                (f"((_ divisible {index}) {term})",f"(= (mod {term} {index}) 0)","translated-divisibility"),
                ("(m 3 x)","(m 3 x)","macro-specialization"),
                ("(m 3 7)","(m 3 7)","ground-product-definition"),
                ("(ddiv x 3)","(ddiv x 3)","macro-divisor"),
            ]
        if uf:
            values += [
                ("(f x)","(f x)","uf"),
                ("(= (f x) (f y))","(= (f x) (f y))","uf-equality"),
                ("(<= (- (f x) (ite b y z)) 3)","(<= (- (f x) (ite b y z)) 3)","uf-difference"),
                ("(u b x)","(u b x)","uf-boolean"),
                ("(distinct p q)","(distinct p q)","sort-equality"),
                ("(ite b p q)","(ite b p q)","sort-ite"),
            ]
        native, oracle, family = values[local%len(values)]

        nonce = len(rows) + 1
        boolean = {"implication","distinct","chain","difference","equality","xor","and","or","not","bound","difference-equality","annotation","translated-divisibility","uf-equality","uf-difference","uf-boolean","sort-equality"}
        if family in boolean:
            native,oracle = f"(xor {native} (= x {nonce}))",f"(xor {oracle} (= x {nonce}))"
        elif family == "sort-ite":
            native,oracle = f"(ite (= x {nonce}) {native} p)",f"(ite (= x {nonce}) {oracle} p)"
        else:
            native,oracle = f"(+ {native} {nonce})",f"(+ {oracle} {nonce})"
        rows.append((len(rows),logic,native,oracle,family))
Path(__file__).with_name("terms.tsv").write_text("".join("\t".join(map(str,row))+"\n" for row in rows))
