; DT-SLOTS-1 critique, counterexample A.
; Hole 1 (S6): a ground place outside the root is not bounded by N. N counts only the root records a step reads;
; the bare list variable x is ground with height 3.
; Expected answer: sat. Census: admitted, N = 1.
; Under the design's reduction, (= x <ground of height 3>) is a comparison with a ground list taller than N, so it
; becomes false and the reduced query is unsat.
(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A) (B))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (q L)))))
(declare-datatypes ((Act 0)) (((mv) (idle))))
(declare-fun t0 () R)
(declare-fun c0 () Act)
(declare-fun x () L)
(assert (= (p t0) (cons A nil)))
(assert (= (q t0) nil))
(declare-fun t1 () R)
(assert (ite (and (= c0 mv) ((_ is cons) (p t0))) (= (p t1) (tl (p t0))) (= (p t1) (p t0))))
(assert (ite (and (= c0 mv) ((_ is cons) (p t0))) (= (q t1) (cons (hd (p t0)) (q t0))) (= (q t1) (q t0))))
(assert (= x (cons A (cons A (cons A nil)))))
(check-sat)
(exit)
