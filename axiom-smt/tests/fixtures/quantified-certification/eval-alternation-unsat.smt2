; Fixed interpretation. The domain U has exactly two distinct elements a and b.
; The relation q holds on the diagonal only: q(a,a) and q(b,b) hold; q(a,b) and q(b,a) do not.
; The obligation is the reversed reading: there is a single y related to every x (exists-then-for-all).
; It is false here: y = a fails at x = b, and y = b fails at x = a.
; The table pins every value, so no model exists: the script is unsatisfiable.
; (The for-all-then-exists reading would be true here, which is what makes the two readings differ.)
(set-logic UF)
(declare-sort U 0)
(declare-fun a () U)
(declare-fun b () U)
(declare-fun q (U U) Bool)
(assert (distinct a b))
(assert (forall ((x U)) (or (= x a) (= x b))))
(assert (q a a))
(assert (not (q a b)))
(assert (not (q b a)))
(assert (q b b))
(assert (exists ((y U)) (forall ((x U)) (q x y))))
(set-info :status unsat)
(check-sat)
(exit)
