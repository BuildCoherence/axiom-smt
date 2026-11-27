(set-logic QF_UFBV)
(declare-fun f ((_ BitVec 4)) (_ BitVec 4))(declare-const x (_ BitVec 4))(declare-const y (_ BitVec 4))(assert (distinct x y))(assert (= (f x) #x0))(assert (= (f y) #x0))(assert (distinct (f (bvadd x y)) #x0))
(check-sat)
