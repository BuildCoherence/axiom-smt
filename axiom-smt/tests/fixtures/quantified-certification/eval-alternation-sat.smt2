; Fixed interpretation. The domain U has exactly two distinct elements a and b.
; The relation q holds on the diagonal only: q(a,a) and q(b,b) hold; q(a,b) and q(b,a) do not.
; The obligation says: for every x there is some y with q(x,y) (for-all-then-exists).
; It is true here: x = a is witnessed by y = a, and x = b is witnessed by y = b.
; The reversed reading (exists y such that for all x, q(x,y)) is false here: no y is related to both a and b.
; The script is therefore satisfiable: the fixed interpretation is a model.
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
(assert (forall ((x U)) (exists ((y U)) (q x y))))
(set-info :status sat)
(check-sat)
(exit)
