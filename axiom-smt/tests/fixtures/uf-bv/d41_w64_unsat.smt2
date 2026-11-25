(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 64)) (_ BitVec 64))(declare-const x (_ BitVec 64))(assert (distinct (f (bvadd x #xFFFFFFFFFFFFFFFF)) (f (bvsub x #x0000000000000001))))
(check-sat)
