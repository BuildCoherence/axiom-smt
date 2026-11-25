(declare-fun p (Bool) Bool)
(define-fun flag () Bool (p true))
(check-sat-assuming (flag))

