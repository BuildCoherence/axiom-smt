; DT-SLOTS-1 critique, counterexample E.
; Hole 6 (guard semantics; a census-only defect): census.py reads the chained (= c mv idle) as (= c mv). In SMT-LIB it
; is always false, so with c = mv the inner branch pushes onto q without a pop, a branch the census case split never
; visits. Two such steps make (q t2) = [A, A], taller than N. The product's datatype elaboration splits chained = into
; binary equalities (bridge.rs), so the validator must evaluate (= mv idle) correctly or refuse it.
; Expected answer: sat. Census: admitted, N = 1.
; The reduced query is unsat.
(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A) (B))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (q L)))))
(declare-datatypes ((Act 0)) (((mv) (idle))))
(declare-fun t0 () R)
(declare-fun c0 () Act)
(declare-fun c1 () Act)
(declare-fun b () Bool)
(assert (= (p t0) (cons A nil)))
(assert (= (q t0) nil))
(declare-fun t1 () R)
(assert (ite (= c0 mv idle) (= (p t1) (p t0)) (= (p t1) (p t0))))
(assert (ite (= c0 mv idle) (= (q t1) (q t0)) (ite (and (= c0 mv) ((_ is cons) (p t0))) (= (q t1) (cons (hd (p t0)) (q t0))) (= (q t1) (q t0)))))
(declare-fun t2 () R)
(assert (ite (= c1 mv idle) (= (p t2) (p t1)) (= (p t2) (p t1))))
(assert (ite (= c1 mv idle) (= (q t2) (q t1)) (ite (and (= c1 mv) ((_ is cons) (p t1))) (= (q t2) (cons (hd (p t1)) (q t1))) (= (q t2) (q t1)))))
(assert (or b (= (q t2) (cons A (cons A nil)))))
(assert (not b))
(check-sat)
(exit)
