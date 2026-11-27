(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 1)) (_ BitVec 2))(declare-const a (_ BitVec 1))(declare-const b (_ BitVec 1))(declare-const c (_ BitVec 1))(assert (distinct (f a) (f b) (f c)))
(check-sat)
