(set-logic QF_BVLRA)
(define-fun f ((p (_ BitVec 4))) Bool (! (= p #x0) :named L))
(assert (not L))
(check-sat)
