/-
`mathri_log2p1f_in` (docs/log2p1f.md): the strict binary32 ends of `log2 (1 + x)` in every rounding
mode, on the arms, exceptions and checks of `mathri_log2p1f_cr` with FMA
(`Mathri.Log2p1.F32.CR.GenFma`) and without (`Mathri.Log2p1.F32.CR.Gen`), under their axiom
`Mathri.TMD.log2p1f_cell` and no other.
-/
module

public import Mathri.Log2p1.F32.IN.Spec
public import Mathri.Log2p1.F32.CR.Gen
public import Mathri.Log2p1.F32.CR.GenFma
public import Mathri.Log2p1.Promise
public import Mathri.Promise.AnyModeIn
import Mathri.Log2.F32.CR.CellPoly.Poly

@[expose] public section

namespace Mathri.Log2p1.F32.IN.Inst

open Mathri.Log2p1

/-- `mathri_log2p1f_in` with FMA. -/
def fn : Mathri.IR.Fn1I :=
  lpfInFn "log2p1f_inf_ker" Log2.F32.CR.CellPoly.Gen.W Log2.F32.CR.CellPoly.GenFma.C
    Mathri.Log2p1.F32.CR.Fma.Data.E Mathri.Log2p1.F32.CR.Fma.Data.H "mathri_log2p1f_in"

/-- `mathri_log2p1f_in` without FMA. -/
def fnNoFma : Mathri.IR.Fn1I :=
  lpfInFn "log2p1f_in_ker" Log2.F32.CR.CellPoly.Gen.W Log2.F32.CR.CellPoly.Gen.C
    Mathri.Log2p1.F32.CR.Data.E Mathri.Log2p1.F32.CR.Data.H "mathri_log2p1f_in"

set_option maxRecDepth 100000 in
/-- **`mathri_log2p1f_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Log2p1Spec32In (fn.runM m) :=
  lpfInFn_spec "log2p1f_inf_ker" Log2.F32.CR.CellPoly.Gen.tab Log2.F32.CR.CellPoly.GenFma.ok.inst
    (Log2.cpAcc_of_ok Log2.F32.CR.CellPoly.Gen.poly) Mathri.Log2p1.F32.CR.Fma.CertHash.ok
    Mathri.TMD.log2p1f_cell Mathri.Log2p1.F32.CR.Fma.CertExc.excOK
    Mathri.Log2p1.F32.CR.Fma.CertExc.nearExc Mathri.Log2p1.F32.CR.Fma.CertExc.evalOK
    (fun m => by
      rw [show Mathri.Log2p1.F32.CR.Fma.Data.ev = Mathri.Log2p1.F32.CR.Fma.Data.ev0 ++
        Mathri.Log2p1.F32.CR.Fma.Data.ev1 ++ Mathri.Log2p1.F32.CR.Fma.Data.ev2 from rfl]
      cases m with
      | nearest => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.Fma.CertRun00.run Mathri.Log2p1.F32.CR.Fma.CertRun01.run) Mathri.Log2p1.F32.CR.Fma.CertRun02.run)
      | nearestAway => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.Fma.CertRun10.run Mathri.Log2p1.F32.CR.Fma.CertRun11.run) Mathri.Log2p1.F32.CR.Fma.CertRun12.run)
      | down => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.Fma.CertRun20.run Mathri.Log2p1.F32.CR.Fma.CertRun21.run) Mathri.Log2p1.F32.CR.Fma.CertRun22.run)
      | up => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.Fma.CertRun30.run Mathri.Log2p1.F32.CR.Fma.CertRun31.run) Mathri.Log2p1.F32.CR.Fma.CertRun32.run)
      | towardZero => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.Fma.CertRun40.run Mathri.Log2p1.F32.CR.Fma.CertRun41.run) Mathri.Log2p1.F32.CR.Fma.CertRun42.run)
      | away => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.Fma.CertRun50.run Mathri.Log2p1.F32.CR.Fma.CertRun51.run) Mathri.Log2p1.F32.CR.Fma.CertRun52.run)) _ m

set_option maxRecDepth 100000 in
/-- **`mathri_log2p1f_in` without FMA keeps its promise in every rounding mode.** -/
theorem specNoFma (m : Mathri.IR.Mode) : Log2p1Spec32In (fnNoFma.runM m) :=
  lpfInFn_spec "log2p1f_in_ker" Log2.F32.CR.CellPoly.Gen.tab Log2.F32.CR.CellPoly.Gen.inst
    (Log2.cpAcc_of_ok Log2.F32.CR.CellPoly.Gen.poly) Mathri.Log2p1.F32.CR.CertHash.ok
    Mathri.TMD.log2p1f_cell Mathri.Log2p1.F32.CR.CertExc.excOK
    Mathri.Log2p1.F32.CR.CertExc.nearExc Mathri.Log2p1.F32.CR.CertExc.evalOK
    (fun m => by
      rw [show Mathri.Log2p1.F32.CR.Data.ev = Mathri.Log2p1.F32.CR.Data.ev0 ++
        Mathri.Log2p1.F32.CR.Data.ev1 ++ Mathri.Log2p1.F32.CR.Data.ev2 from rfl]
      cases m with
      | nearest => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.CertRun00.run Mathri.Log2p1.F32.CR.CertRun01.run) Mathri.Log2p1.F32.CR.CertRun02.run)
      | nearestAway => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.CertRun10.run Mathri.Log2p1.F32.CR.CertRun11.run) Mathri.Log2p1.F32.CR.CertRun12.run)
      | down => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.CertRun20.run Mathri.Log2p1.F32.CR.CertRun21.run) Mathri.Log2p1.F32.CR.CertRun22.run)
      | up => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.CertRun30.run Mathri.Log2p1.F32.CR.CertRun31.run) Mathri.Log2p1.F32.CR.CertRun32.run)
      | towardZero => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.CertRun40.run Mathri.Log2p1.F32.CR.CertRun41.run) Mathri.Log2p1.F32.CR.CertRun42.run)
      | away => exact (lpEvalRun_append (lpEvalRun_append Mathri.Log2p1.F32.CR.CertRun50.run Mathri.Log2p1.F32.CR.CertRun51.run) Mathri.Log2p1.F32.CR.CertRun52.run)) _ m

/-- The enclosure with FMA. -/
def certified : CertifiedLog2p1fIn where
  fn := fn
  theorem_ := "Mathri.Log2p1.F32.IN.Inst.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- The enclosure without FMA. -/
def inNoFma : CertifiedLog2p1fIn where
  fn := fnNoFma
  theorem_ := "Mathri.Log2p1.F32.IN.Inst.inNoFma"
  sound := fnNoFma.runM_nearest ▸ specNoFma .nearest

/-- `mathri_log2p1f_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := log2p1fIn
  onRun f := Log2p1Spec32In f
  promise_iff f := by
    show Log2p1Spec32In f.run ↔ Log2p1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log2p1.F32.IN.Inst.certified"
  anyMode := spec
  theorem_ := "Mathri.Log2p1.F32.IN.Inst.spec"

/-- `mathri_log2p1f_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := log2p1fIn
  onRun f := Log2p1Spec32In f
  promise_iff f := by
    show Log2p1Spec32In f.run ↔ Log2p1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnNoFma
  implThm := "Mathri.Log2p1.F32.IN.Inst.inNoFma"
  anyMode := specNoFma
  theorem_ := "Mathri.Log2p1.F32.IN.Inst.specNoFma"

end Mathri.Log2p1.F32.IN.Inst
