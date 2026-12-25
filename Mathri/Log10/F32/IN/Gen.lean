/-
`mathri_log10f_in` with FMA, the strict enclosure of `log10 x` in every rounding mode: in round-to-nearest
the kernel `LK` of `mathri_log10f_cr` with the neighbour test (`Mathri.Log.LK.lkInFn`), and as the slow
path, and in the other modes, `Mathri.Log10.F32.IN.Inst.fn`, which alone needs the axiom
`Mathri.TMD.log10f_cell`. The C runs it without the rounding-mode guard (`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Log.F32.IN.Quick
public import Mathri.Log10.F32.CR.LK.Data
public import Mathri.Log10.F32.IN.Inst

@[expose] public section

namespace Mathri.Log10.F32.IN.Gen

open Mathri.Log.LK Mathri.Log10

/-- `mathri_log10f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := lkInFn false CR.LK.Data.W Inst.fn "log10f_in_full" "mathri_log10f_in"

/-- The program keeps the promise in a mode in which its slow path does. -/
theorem spec_of {m : Mathri.IR.Mode} (h : Log10Spec32In (Inst.fn.runM m)) : Log10Spec32In (fn.runM m) :=
  lkInFn_spec false m CR.LK.Data.ok (fun X => by unfold Real.logb; ring) h _ _

/-- **`mathri_log10f_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Log10Spec32In (fn.runM m) := spec_of (Inst.spec m)

/-- The enclosure with FMA. -/
def certified : CertifiedLog10fIn where
  fn := fn
  theorem_ := "Mathri.Log10.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_log10f_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := log10fIn
  onRun f := Log10Spec32In f
  promise_iff f := by
    show Log10Spec32In f.run ↔ Log10Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log10.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Log10.F32.IN.Gen.spec"

/-! ## Without FMA -/

/-- `mathri_log10f_in` without FMA. -/
def fnN : Mathri.IR.Fn1I := lkInFn true CR.LK.Data.W Inst.fnNoFma "log10f_in_full_nf" "mathri_log10f_in"

/-- The program keeps the promise in a mode in which its slow path does. -/
theorem specN_of {m : Mathri.IR.Mode} (h : Log10Spec32In (Inst.fnNoFma.runM m)) : Log10Spec32In (fnN.runM m) :=
  lkInFn_spec true m CR.LK.Data.ok (fun X => by unfold Real.logb; ring) h _ _

/-- **`mathri_log10f_in` without FMA keeps its promise in every rounding mode.** -/
theorem specN (m : Mathri.IR.Mode) : Log10Spec32In (fnN.runM m) := specN_of (Inst.specNoFma m)

/-- The enclosure without FMA. -/
def noFma : CertifiedLog10fIn where
  fn := fnN
  theorem_ := "Mathri.Log10.F32.IN.Gen.noFma"
  sound := fnN.runM_nearest ▸ specN .nearest

/-- `mathri_log10f_in` without FMA in every rounding mode. -/
def anyNoFma : AnyModeIn where
  F := log10fIn
  onRun f := Log10Spec32In f
  promise_iff f := by
    show Log10Spec32In f.run ↔ Log10Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fnN
  implThm := "Mathri.Log10.F32.IN.Gen.noFma"
  anyMode := specN
  theorem_ := "Mathri.Log10.F32.IN.Gen.specN"

end Mathri.Log10.F32.IN.Gen
