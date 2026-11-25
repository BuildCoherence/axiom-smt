; DT-SLOTS-1 critique, counterexample C4.
; Hole 5 (S7): record-valued terms hide free fields. (distinct s1 s2 s3 s4) observes the free q fields, but S7 sees
; no place in it. With N = 1, q has only 3 bounded values ([], [A], [B]) while the four records need 4 distinct q.
; Expected answer: sat. Census: admitted, N = 1.
; The reduced query is unsat.
(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A) (B))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (q L)))))
(declare-datatypes ((Act 0)) (((mv) (idle))))
(declare-fun s1 () R)
(declare-fun s2 () R)
(declare-fun s3 () R)
(declare-fun s4 () R)
(assert (= (p s1) (cons A nil)))
(assert (= (p s2) (cons A nil)))
(assert (= (p s3) (cons A nil)))
(assert (= (p s4) (cons A nil)))
(assert (distinct s1 s2 s3 s4))
(check-sat)
(exit)
