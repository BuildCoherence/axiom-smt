; Counterexample MC2: K1 split over two checks; both are sat.
; Hole K, counterexample K1: a Boolean record field inside a record constructor of a top-level record
; equality is never inspected. It hides a comparison of two ground lists, one taller than N = 1, that
; cons truncation makes equal in the reduction.
; Expected: sat (f s1 = true; [A, A] differs from [A]).
(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A) (B))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (f Bool)))))
(declare-fun s0 () R)
(declare-fun s1 () R)
(assert (= (p s0) (cons A nil)))
(assert (= s1 (mk (p s0) (not (= (cons A (cons A nil)) (cons A nil))))))
(check-sat)
(assert (f s1))
(check-sat)
(exit)
