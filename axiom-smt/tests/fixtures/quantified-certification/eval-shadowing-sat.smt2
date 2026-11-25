; Fixed interpretation. The domain U has exactly two distinct elements a and b.
; p holds of both a and b.
; The obligation is nested: for all x, for all y, if x = y then (for all x, p(x)),
; where the innermost binder reuses the name x of the outer binder.
; For x = y = a the body is (p(a) and p(b)), both true, so the obligation holds.
; The script is therefore satisfiable.
(set-logic UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun p (U) Bool)
(assert (distinct a b))
(assert (forall ((x U)) (or (= x a) (= x b))))
(assert (p a))
(assert (p b))
(assert (forall ((x U)) (forall ((y U)) (=> (= x y) (forall ((x U)) (p x))))))
(set-info :status sat)
(check-sat)
(exit)
