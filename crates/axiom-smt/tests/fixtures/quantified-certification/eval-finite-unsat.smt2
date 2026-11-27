; Fixed interpretation. The domain U has exactly two distinct elements a and b.
; f swaps them: f(a) = b, f(b) = a. p holds of a and not of b.
; The obligation says: for every x, if p(x) then p(f(x)).
; It is false here: p(a) holds, but p(f(a)) = p(b) does not, so x = a violates it.
; The table pins every value, so no model exists: the script is unsatisfiable.
(set-logic UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun f (U) U)
(declare-fun p (U) Bool)
(assert (distinct a b))
(assert (forall ((x U)) (or (= x a) (= x b))))
(assert (= (f a) b))
(assert (= (f b) a))
(assert (p a))
(assert (not (p b)))
(assert (forall ((x U)) (=> (p x) (p (f x)))))
(set-info :status unsat)
(check-sat)
(exit)
