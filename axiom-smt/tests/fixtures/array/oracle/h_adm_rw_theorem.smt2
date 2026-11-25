(set-logic QF_UF)
(set-info
 :smt-lib-version
 2.6)
(set-info
 :status
 sat)
(declare-sort Idx 0)
(declare-sort Elem 0)
(declare-sort __Ary0 0)
(declare-fun i1 () Idx)
(declare-fun i2 () Idx)
(declare-fun e1 () Elem)
(declare-fun e2 () Elem)
(declare-fun e3 () Elem)
(declare-fun a () __Ary0)
(declare-fun sel_0 (__Ary0 Idx) Elem)
(declare-fun sto_0 (__Ary0 Idx Elem) __Ary0)
(assert
 (and
 (=
 (sel_0
 (sto_0
 a
 i1
 e1)
 i1)
 e1)
 (=
 (sel_0
 (sto_0
 a
 i1
 e1)
 i2)
 e2)
 (=
 (sel_0
 a
 i2)
 e2)))
(assert
 (=
 (sel_0
 (sto_0
 a
 i1
 e1)
 i1)
 e1))
(assert
 (or
 (=
 i1
 i2)
 (=
 (sel_0
 (sto_0
 a
 i1
 e1)
 i2)
 (sel_0
 a
 i2))))
(check-sat)
(exit)
