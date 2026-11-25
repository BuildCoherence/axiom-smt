(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(assert (distinct (f (_ bv5 4)) (f #x5)))
(check-sat)
