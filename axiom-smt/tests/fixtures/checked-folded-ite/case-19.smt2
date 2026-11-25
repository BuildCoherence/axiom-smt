(declare-sort U1 0)
(declare-fun b5 () U1)
(assert (= b5 (ite false b5 b5) b5))
(check-sat)
