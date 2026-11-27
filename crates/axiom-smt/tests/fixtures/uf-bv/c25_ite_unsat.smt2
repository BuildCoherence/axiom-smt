(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const p Bool)(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (distinct (f (ite p x y)) (ite p (f x) (f y))))
(check-sat)
