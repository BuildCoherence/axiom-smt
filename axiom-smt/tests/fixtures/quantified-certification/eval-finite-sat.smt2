; Fixed interpretation. The domain U has exactly two distinct elements a and b.
; f swaps them: f(a) = b, f(b) = a. p holds of a and not of b.
; The obligation says: for every x, p(x) and p(f(x)) differ.
; It is true here: p(a) differs from p(f(a)) = p(b), and p(b) differs from p(f(b)) = p(a).
; The script is therefore satisfiable: the fixed interpretation is a model.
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
(assert (forall ((x U)) (not (= (p x) (p (f x))))))
(set-info :status sat)
(check-sat)
(exit)
