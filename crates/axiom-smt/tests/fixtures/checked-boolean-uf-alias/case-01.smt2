(declare-fun f8 (Bool) Bool)(assert (f8 (not (not (f8 false)))))(check-sat)
