(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-fun g ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))(assert (distinct (f x) (g x)))
(check-sat)
