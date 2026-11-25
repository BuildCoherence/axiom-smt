(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 8)) (_ BitVec 8))(declare-const x (_ BitVec 8))(declare-const y (_ BitVec 8))(assert (distinct (f (bvadd x y)) (f (bvadd y x))))
(check-sat)
