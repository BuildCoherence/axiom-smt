(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 8))(assert (= ((_ extract 3 0) x) ((_ extract 3 0) y)))(assert (distinct (f ((_ extract 3 0) x)) (f ((_ extract 3 0) y))))
(check-sat)
