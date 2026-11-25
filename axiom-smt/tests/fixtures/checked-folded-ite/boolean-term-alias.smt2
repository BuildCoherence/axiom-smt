(declare-sort U 0)(declare-const p Bool)(declare-fun f (Bool) U)(assert (not (= (f (or p p)) (f false))))(check-sat-assuming ((not p)))
