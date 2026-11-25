(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 8)) (_ BitVec 8))(declare-const x (_ BitVec 4))(assert (distinct (f ((_ repeat 2) x)) (f (concat x #x0))))
(check-sat)
