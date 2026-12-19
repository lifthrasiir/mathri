/-
`mathri_asinhf_in`, `mathri_acoshf_in` and `mathri_atanhf_in`, the strict enclosures of `arsinh x`,
`arcosh x` and `artanh x` in every rounding mode under the axioms of `mathri_<f>f_cr`
(`Mathri.TMD.asinhf_cell`, `acoshf_cell`, `atanhf_cell`; `Mathri.Asinh.cpAsInFn_spec`,
`cpAcInFn_spec`, `cpAtInFn_spec`): the CellPoly kernels of `mathri_<f>f_cr`
(`Mathri.Asinh.F32.CR.CellPoly.Inst`), with their exceptions, signed, inside the interval shells of
`Mathri.Asinh.F32.IN.CellFn`. The C runs them without the rounding-mode guard
(`Mathri.Registry.anyModesIn`).
-/
module

public import Mathri.Asinh.F32.IN.CellSpec
public import Mathri.Asinh.F32.CR.CellPoly.Inst
public import Mathri.Promise.AnyModeIn
public import Mathri.Asinh.Promise

@[expose] public section

namespace Mathri.Asinh.F32.IN.Inst

open Mathri.Asinh Mathri.Asinh.F32.CR.CellPoly.Inst

/-! ## `asinhf_in` -/

def asinhFn : Mathri.IR.Fn1I := cpAsInFn asinhfW asinhfE asinhfH "mathri_asinhf_in"

theorem asinhf_spec (m : Mathri.IR.Mode) : AsinhSpec32In (asinhFn.runM m) :=
  cpAsInFn_spec asinhf_ok Mathri.TMD.asinhf_cell asinhf_hashOK _ m

/-- The enclosure of `arsinh x`. -/
def asinhf_in : CertifiedAsinhfIn where
  fn := asinhFn
  theorem_ := "Mathri.Asinh.F32.IN.Inst.asinhf_in"
  sound := asinhFn.runM_nearest ▸ asinhf_spec .nearest

/-- `mathri_asinhf_in` in every rounding mode. -/
def asinhAny : AnyModeIn where
  F := asinhfIn
  onRun f := AsinhSpec32In f
  promise_iff f := by
    show AsinhSpec32In f.run ↔ AsinhSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := asinhFn
  implThm := "Mathri.Asinh.F32.IN.Inst.asinhf_in"
  anyMode := asinhf_spec
  theorem_ := "Mathri.Asinh.F32.IN.Inst.asinhf_spec"

/-! ## `acoshf_in` -/

def acoshFn : Mathri.IR.Fn1I := cpAcInFn acoshfW acoshfE acoshfH "mathri_acoshf_in"

theorem acoshf_spec (m : Mathri.IR.Mode) : AcoshSpec32In (acoshFn.runM m) :=
  cpAcInFn_spec acoshf_ok Mathri.TMD.acoshf_cell acoshf_hashOK _ m

/-- The enclosure of `arcosh x`. -/
def acoshf_in : CertifiedAcoshfIn where
  fn := acoshFn
  theorem_ := "Mathri.Asinh.F32.IN.Inst.acoshf_in"
  sound := acoshFn.runM_nearest ▸ acoshf_spec .nearest

/-- `mathri_acoshf_in` in every rounding mode. -/
def acoshAny : AnyModeIn where
  F := acoshfIn
  onRun f := AcoshSpec32In f
  promise_iff f := by
    show AcoshSpec32In f.run ↔ AcoshSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := acoshFn
  implThm := "Mathri.Asinh.F32.IN.Inst.acoshf_in"
  anyMode := acoshf_spec
  theorem_ := "Mathri.Asinh.F32.IN.Inst.acoshf_spec"

/-! ## `atanhf_in` -/

def atanhFn : Mathri.IR.Fn1I := cpAtInFn atanhfW atanhfE atanhfH "mathri_atanhf_in"

theorem atanhf_spec (m : Mathri.IR.Mode) : AtanhSpec32In (atanhFn.runM m) :=
  cpAtInFn_spec atanhf_ok Mathri.TMD.atanhf_cell atanhf_hashOK _ m

/-- The enclosure of `artanh x`. -/
def atanhf_in : CertifiedAtanhfIn where
  fn := atanhFn
  theorem_ := "Mathri.Asinh.F32.IN.Inst.atanhf_in"
  sound := atanhFn.runM_nearest ▸ atanhf_spec .nearest

/-- `mathri_atanhf_in` in every rounding mode. -/
def atanhAny : AnyModeIn where
  F := atanhfIn
  onRun f := AtanhSpec32In f
  promise_iff f := by
    show AtanhSpec32In f.run ↔ AtanhSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := atanhFn
  implThm := "Mathri.Asinh.F32.IN.Inst.atanhf_in"
  anyMode := atanhf_spec
  theorem_ := "Mathri.Asinh.F32.IN.Inst.atanhf_spec"

end Mathri.Asinh.F32.IN.Inst
