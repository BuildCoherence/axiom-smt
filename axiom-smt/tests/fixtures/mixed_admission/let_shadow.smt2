(set-logic QF_UFBVLIA)
(assert (let ((false true)) false))
(check-sat)
