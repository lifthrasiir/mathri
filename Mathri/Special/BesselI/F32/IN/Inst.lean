/-
`mathri_i0f_in` and `mathri_i1f_in` (docs/besseli.md): the strict enclosures in every rounding mode, on the
kernels, the exceptions and the axioms of the `_cr` programs (`Mathri.Special.BesselI.F32.CR.Inst`), with
FMA and without. `_cr` takes its directed modes from them. Their series is four coefficients at a time
(`Mathri.Special.BesselI.polyIR` with `q`), but Horner's scheme in `t` in the SPMD versions on targets with
FMA (`…Spmd`, `Mathri.Registry.Entries.inSpmd`). The C runs them without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Special.BesselI.F32.CR.Inst
public import Mathri.Promise.AnyModeIn
public import Mathri.Special.BesselI.Promise

@[expose] public section

namespace Mathri.Special.BesselI.F32.IN.Inst

open Mathri.Special.BesselI Mathri.Special.BesselI.F32.Data Mathri.Special.BesselI.F32.CR.Data Mathri.Special.BesselI.F32.CR.Inst
  Mathri.Special.BesselI.F32.CR.ExcOK

/-- The program of `mathri_i0f_in`: `q` four coefficients at a time, `fm` with FMA. -/
def i0Fn (q fm : Bool) : IR.Fn1I := ⟨"mathri_i0f_in",
  besInIR q fm false 0x42b7cd32#32 (i0W.headD 0) i0W.tail i0S i0X i0H⟩

/-- The program of `mathri_i1f_in`. -/
def i1Fn (q fm : Bool) : IR.Fn1I := ⟨"mathri_i1f_in",
  besInIR q fm true 0x42b7d002#32 (i1W.headD 0) i1W.tail i1S i1X i1H⟩

theorem i0_spec (q fm : Bool) (m : IR.Mode) : I0Spec32In ((i0Fn q fm).runM m) := by
  rw [i0Fn, besIn_runM i0_hash]
  exact i0In_spec (i0_cell m q fm)

theorem i1_spec (q fm : Bool) (m : IR.Mode) : I1Spec32In ((i1Fn q fm).runM m) := by
  rw [i1Fn, besIn_runM i1_hash]
  exact i1In_spec (i1_cell m q fm)

/-- `mathri_i0f_in` with FMA. -/
def i0f_in : CertifiedI0fIn where
  fn := i0Fn true true
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i0f_in"
  sound := (i0Fn true true).runM_nearest ▸ i0_spec true true .nearest

/-- `mathri_i0f_in` without FMA. -/
def i0f_inNoFma : CertifiedI0fIn where
  fn := i0Fn true false
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i0f_inNoFma"
  sound := (i0Fn true false).runM_nearest ▸ i0_spec true false .nearest

/-- `mathri_i1f_in` with FMA. -/
def i1f_in : CertifiedI1fIn where
  fn := i1Fn true true
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i1f_in"
  sound := (i1Fn true true).runM_nearest ▸ i1_spec true true .nearest

/-- `mathri_i1f_in` without FMA. -/
def i1f_inNoFma : CertifiedI1fIn where
  fn := i1Fn true false
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i1f_inNoFma"
  sound := (i1Fn true false).runM_nearest ▸ i1_spec true false .nearest

/-- `mathri_i0f_in` in the SPMD versions: Horner's scheme in `t`. -/
def i0f_inSpmd : CertifiedI0fIn where
  fn := i0Fn false true
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i0f_inSpmd"
  sound := (i0Fn false true).runM_nearest ▸ i0_spec false true .nearest

/-- `mathri_i1f_in` in the SPMD versions: Horner's scheme in `t`. -/
def i1f_inSpmd : CertifiedI1fIn where
  fn := i1Fn false true
  theorem_ := "Mathri.Special.BesselI.F32.IN.Inst.i1f_inSpmd"
  sound := (i1Fn false true).runM_nearest ▸ i1_spec false true .nearest

/-- An entry for `i0f_in`: the program `i0Fn q fm`, listed in the registry under the theorem `impl`. -/
def anyI0 (q fm : Bool) (impl thm : String) : AnyModeIn where
  F := i0fIn
  onRun f := I0Spec32In f
  promise_iff f := by
    show I0Spec32In f.run ↔ I0Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := i0Fn q fm
  implThm := impl
  anyMode := i0_spec q fm
  theorem_ := thm

/-- As `anyI0`, for `i1f_in`. -/
def anyI1 (q fm : Bool) (impl thm : String) : AnyModeIn where
  F := i1fIn
  onRun f := I1Spec32In f
  promise_iff f := by
    show I1Spec32In f.run ↔ I1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := i1Fn q fm
  implThm := impl
  anyMode := i1_spec q fm
  theorem_ := thm

/-- `mathri_i0f_in` with FMA in every rounding mode. -/
def i0f_inAny : AnyModeIn := anyI0 true true i0f_in.theorem_ "Mathri.Special.BesselI.F32.IN.Inst.i0_spec"

/-- `mathri_i0f_in` without FMA in every rounding mode. -/
def i0f_inNoFmaAny : AnyModeIn :=
  anyI0 true false i0f_inNoFma.theorem_ "Mathri.Special.BesselI.F32.IN.Inst.i0_spec"

/-- The program of the SPMD versions of `mathri_i0f_in` in every rounding mode. -/
def i0f_inSpmdAny : AnyModeIn :=
  anyI0 false true i0f_inSpmd.theorem_ "Mathri.Special.BesselI.F32.IN.Inst.i0_spec"

/-- `mathri_i1f_in` with FMA in every rounding mode. -/
def i1f_inAny : AnyModeIn := anyI1 true true i1f_in.theorem_ "Mathri.Special.BesselI.F32.IN.Inst.i1_spec"

/-- `mathri_i1f_in` without FMA in every rounding mode. -/
def i1f_inNoFmaAny : AnyModeIn :=
  anyI1 true false i1f_inNoFma.theorem_ "Mathri.Special.BesselI.F32.IN.Inst.i1_spec"

/-- The program of the SPMD versions of `mathri_i1f_in` in every rounding mode. -/
def i1f_inSpmdAny : AnyModeIn :=
  anyI1 false true i1f_inSpmd.theorem_ "Mathri.Special.BesselI.F32.IN.Inst.i1_spec"

end Mathri.Special.BesselI.F32.IN.Inst
