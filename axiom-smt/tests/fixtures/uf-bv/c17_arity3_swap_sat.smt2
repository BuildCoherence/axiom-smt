(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4) (_ BitVec 4) Bool) (_ BitVec 4))(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(declare-const p Bool)(assert (distinct x y))(assert (distinct (f x y p) (f y x p)))
(check-sat)
