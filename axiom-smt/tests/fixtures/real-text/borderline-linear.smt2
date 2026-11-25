; Twenty borderline product/division forms, each asked of both solvers under
; (set-logic QF_LRA). The reader's decision and the two solvers' answers are
; recorded in the comment. "ours" is the reader's linearity decision;
; "cvc5" and "z3" are the solver answers (sat / error / unknown).
;
; The preamble declares the symbols the forms use.
(set-logic QF_LRA)
(declare-const x Real)
(declare-const y Real)

; 01: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (* 2 3 x))))

; 02: ours=accept, cvc5=sat, z3=error  (finding: z3 does not fold (+ 1 2))
(assert (not (= 0 (* (+ 1 2) x))))

; 03: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (/ x (- 2)))))

; 04: ours=reject ZeroDivisor, cvc5=error, z3=unknown  (finding: z3 is lenient)
(assert (not (= 0 (/ x 0))))

; 05: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (* x (/ 1 3)))))

; 06: ours=reject NotLinearDivisor, cvc5=error, z3=error
(assert (not (= 0 (/ 1 x))))

; 07: ours=reject NotLinearProduct, cvc5=error, z3=error
(assert (not (= 0 (* x y))))

; 08: ours=reject NotLinearProduct, cvc5=error, z3=error
(assert (not (= 0 (* x x))))

; 09: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (* 0 x))))

; 10: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (* 1 x))))

; 11: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (/ x 1))))

; 12: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (- x))))

; 13: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (+ x (* 2 y)))))

; 14: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (- (* 2 x) y))))

; 15: ours=reject NotLinearProduct, cvc5=error, z3=error
(assert (not (= 0 (* x (+ y 0)))))

; 16: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (/ x 2.5))))

; 17: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (* 2.5 3 x))))

; 18: ours=reject ZeroDivisor, cvc5=error, z3=error
(assert (not (= 0 (/ x (- 2 2)))))

; 19: ours=accept, cvc5=sat, z3=sat
(assert (not (= 0 (* 0 0))))

; 20: ours=reject NotLinearDivisor, cvc5=error, z3=error
(assert (not (= 0 (/ 0 x))))

(check-sat)
