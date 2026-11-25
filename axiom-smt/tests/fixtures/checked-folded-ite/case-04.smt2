(declare-sort U0 0)
(declare-const a1 U0)
(assert (not (not (= a1 (ite false a1 a1)))))
(check-sat)
