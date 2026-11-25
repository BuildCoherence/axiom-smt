(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))(assert (distinct (f (bvudiv x #x0)) (f #xF)))
(check-sat)
