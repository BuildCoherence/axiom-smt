(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 63)) (_ BitVec 64))(declare-const x (_ BitVec 64))(assert (distinct (f ((_ extract 62 0) x)) (f ((_ extract 63 1) x))))
(check-sat)
