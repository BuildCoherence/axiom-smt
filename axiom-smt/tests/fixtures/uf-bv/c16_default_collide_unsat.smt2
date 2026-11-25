(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))(assert (= (f #x1) #x0))(assert (= (f x) #x3))(assert (= x #x1))
(check-sat)
