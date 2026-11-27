(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 8)) (_ BitVec 8))(declare-const x (_ BitVec 4))(assert (distinct (f ((_ sign_extend 4) x)) (f (concat #x0 x))))
(check-sat)
