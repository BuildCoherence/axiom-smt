(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))(assert (let ((u (f x)) (v (f (bvor x x)))) (distinct u v)))
(check-sat)
