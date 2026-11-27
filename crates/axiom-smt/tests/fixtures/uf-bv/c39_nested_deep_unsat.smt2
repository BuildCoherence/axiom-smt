(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 3)) (_ BitVec 3))(declare-const x (_ BitVec 3))(assert (= (f (f (f x))) x))(assert (= (f (f x)) x))(assert (distinct (f x) x))
(check-sat)
