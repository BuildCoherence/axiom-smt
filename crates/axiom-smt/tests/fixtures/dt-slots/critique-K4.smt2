; Hole K, counterexample K4: both sides record constructors. The Boolean arguments of a top-level
; (= (mk ..) (mk ..)) are never inspected; they hide (distinct x y z) over free lists.
; Expected: sat.
(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (f Bool)))))
(declare-fun s0 () R)
(declare-fun x () L)
(declare-fun y () L)
(declare-fun z () L)
(assert (= (p s0) (cons A nil)))
(assert (= (mk (p s0) true) (mk (p s0) (distinct x y z))))
(check-sat)
(exit)
