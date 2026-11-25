(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(assert (distinct (f #x0) (f #b0000)))
(check-sat)
