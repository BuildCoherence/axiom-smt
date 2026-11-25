; DT-SLOTS-1 critique, counterexample Crec.
; Hole 5 (S7): record-valued terms hide free fields. The nested record equality with a constructor term observes the
; free fields of s0, but S7 sees no place in it. It needs (p s0) of height 2 > N.
; Expected answer: sat. Census: admitted, N = 1.
; The reduced query is unsat (the field-wise comparison with a ground list taller than N is false, or truncates).
(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A) (B))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (q L)))))
(declare-datatypes ((Act 0)) (((mv) (idle))))
(declare-fun s0 () R)
(declare-fun s1 () R)
(declare-fun b () Bool)
(assert (= (p s1) (cons A nil)))
(assert (= (q s1) nil))
(assert (or b (= s0 (mk (cons A (cons A nil)) nil))))
(assert (not b))
(check-sat)
(exit)
