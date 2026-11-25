(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))(assert (= (f x) x))(assert (distinct (f (f x)) x))
(check-sat)
