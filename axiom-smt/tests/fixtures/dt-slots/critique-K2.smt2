; Hole K, counterexample K2: an enumeration record field inside a record constructor of a top-level
; record equality is never inspected. It hides (distinct x y z) over three free list variables,
; which with N = 1 and one element (nil, [A] only) has no bounded model.
; Expected: sat (x = nil, y = [A], z = [A, A]).
(set-logic QF_DT)
(declare-datatypes ((E 0)) (((A))))
(declare-datatypes ((Flag 0)) (((yes) (no))))
(declare-datatypes ((L 0)) (((cons (hd E) (tl L)) (nil))))
(declare-datatypes ((R 0)) (((mk (p L) (g Flag)))))
(declare-fun s0 () R)
(declare-fun s1 () R)
(declare-fun x () L)
(declare-fun y () L)
(declare-fun z () L)
(assert (= (p s0) (cons A nil)))
(assert (= s1 (mk (p s0) (ite (distinct x y z) yes no))))
(assert (= (g s1) yes))
(check-sat)
(exit)
