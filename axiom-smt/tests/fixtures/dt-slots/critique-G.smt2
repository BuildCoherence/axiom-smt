; DT-SLOTS-1 critique, counterexample G.
; Hole 4: the "ground list taller than N is false" rule is valid only against a bounded place. Here both sides are the
; same ground list of height 2 > N, so the equality is true, but the rule makes it false. The term context does no
; folding, so (= t t) survives elaboration.
; Expected answer: sat. Census: admitted, N = 1.
; The reduced query is unsat.
(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A) (B))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (q L)))))
(declare-datatypes ((Act 0)) (((mv) (idle))))
(declare-fun s0 () R)
(declare-fun b () Bool)
(assert (= (p s0) (cons A nil)))
(assert (= (q s0) nil))
(assert (or b (= (cons A (cons B nil)) (cons A (cons B nil)))))
(assert (not b))
(check-sat)
(exit)
