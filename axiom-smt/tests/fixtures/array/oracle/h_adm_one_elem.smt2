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
(declare-fun e () Elem)
(declare-fun e0 () Elem)
(declare-fun a () __Ary0)
(declare-fun b () __Ary0)
(declare-fun sel_0 (__Ary0 Idx) Elem)
(declare-fun sto_0 (__Ary0 Idx Elem) __Ary0)
(assert
 (and
 (=
 (sel_0
 a
 i1)
 e)
 (=
 (sel_0
 a
 i1)
 (sel_0
 b
 i1))
 (not
 (=
 e
 e0))))
(check-sat)
(exit)
