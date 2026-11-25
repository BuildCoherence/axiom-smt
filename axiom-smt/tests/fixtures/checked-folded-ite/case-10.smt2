(declare-sort U0 0)
(declare-const a2 U0)
(assert (not (not (= a2 (ite false a2 a2)))))
(check-sat)
