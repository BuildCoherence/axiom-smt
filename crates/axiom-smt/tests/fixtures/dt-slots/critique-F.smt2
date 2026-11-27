; DT-SLOTS-1 critique, counterexample F.
; Hole 4: the "ground list taller than N is false" rule is valid only against a bounded place. Here the tall ground
; term sits inside a list-valued ite, not in a direct comparison; translated by cons shifts it truncates to [A] at
; N = 1 and equals (p s0).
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
(assert b)
(assert (not (= (p s0) (ite b (cons A (cons A nil)) (p s0)))))
(check-sat)
(exit)
