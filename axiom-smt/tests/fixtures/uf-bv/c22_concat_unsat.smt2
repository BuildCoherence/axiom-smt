(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 8)) (_ BitVec 4))(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (= x y))(assert (distinct (f (concat x y)) (f (concat y x))))
(check-sat)
