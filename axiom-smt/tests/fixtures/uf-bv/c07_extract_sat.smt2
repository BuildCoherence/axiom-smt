(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 8))(assert (distinct (f ((_ extract 3 0) x)) (f ((_ extract 7 4) x))))
(check-sat)
