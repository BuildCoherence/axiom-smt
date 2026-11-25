(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 1)) (_ BitVec 4))(declare-const x (_ BitVec 4))(assert (distinct (f (bvcomp x x)) (f #b1)))
(check-sat)
