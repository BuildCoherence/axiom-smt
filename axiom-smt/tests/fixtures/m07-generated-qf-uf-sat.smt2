; Generated for this repository with Python random.Random(7001).
; Four independent Boolean constants; each assertion fixes one truth value.
(set-info :smt-lib-version 2.6)
(set-logic QF_UF)
(set-info :category "crafted")
(set-info :status sat)

(declare-fun b1e1185d9 () Bool)
(declare-fun bb45ba2e1 () Bool)
(declare-fun b5218dea1 () Bool)
(declare-fun bef53d48a () Bool)

(assert (! b1e1185d9
         :named premise1))
(assert (! bb45ba2e1
         :named premise2))
(assert (! (not
               b5218dea1)
         :named premise3))
(assert (! (not
               (not
                   bef53d48a))
         :named conclusion))
(check-sat)
(exit)
