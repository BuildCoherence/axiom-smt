(declare-const p6 Bool)(declare-fun f9 (Bool Bool Bool) Bool)(declare-fun f10 (Bool) Bool)(assert (= false (f9 false false true)))(assert (f9 false p6 true))(assert (f10 (= p6 true)))(check-sat)
