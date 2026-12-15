/-
`mathri_sinhf_cr`, `mathri_coshf_cr` and `mathri_tanhf_cr` for every rounding mode (docs/sinhf.md,
"Every rounding mode"): the programs `_cr` of `Mathri.Sinh.F32.Inst` in round-to-nearest-even, the
CellPoly programs (`GenSinh`, `GenCosh`, `GenTanh`) in the other modes, one MathriIR program each
(`Mathri.F32.dualFn`). Each keeps `SinhSpec32RM m` (`CoshSpec32RM m`, `TanhSpec32RM m`) in every
mode `m`, under two axioms: the program `_cr`'s `Mathri.TMD.sinhf_tmd` (`coshf_tmd`, `tanhf_tmd`),
which `MathriTMD` proves, and the CellPoly program's `Mathri.TMD.sinhf_cell` (`coshf_cell`,
`tanhf_cell`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.GenSinh
public import Mathri.Sinh.F32.CR.CellPoly.GenCosh
public import Mathri.Sinh.F32.CR.CellPoly.GenTanh
public import Mathri.Sinh.F32.Inst
public import Mathri.F32.Dual
public import Mathri.Sinh.F32.CR.CellPoly.Dual

@[expose] public section

namespace Mathri.Sinh.F32.CR.CellPoly.Inst

open Mathri Mathri.Sinh

/-- `mathri_sinhf_cr`: the program `_cr` to nearest-even, `GenSinh`'s otherwise. -/
def sinhf_fn : Mathri.IR.Fn1 :=
  F32.dualFn "mathri_sinhf_cr" Mathri.Sinh.F32.Inst.sinhf_cr.fn GenSinh.fn

/-- **`mathri_sinhf_cr` is correctly rounded in every rounding mode.** -/
theorem sinhf_spec (m : Mathri.IR.Mode) : SinhSpec32RM m (sinhf_fn.runM m) :=
  F32.dualFn_spec SinhSpec32RM _ (sinhSpec32RM_of_CR Mathri.Sinh.F32.Inst.sinhf_cr.sound)
    (fun m _ => GenSinh.spec m) m

/-- `mathri_sinhf_cr` in round-to-nearest, as the family promises (`Mathri.Sinh.sinhf`). -/
def sinhf_cr : CertifiedSinhfCR where
  fn := sinhf_fn
  theorem_ := "Mathri.Sinh.F32.CR.CellPoly.Inst.sinhf_spec"
  sound := (funext sinhf_fn.runM_nearest : sinhf_fn.runM .nearest = sinhf_fn.run) ▸
    sinhSpec32CR_of_RM (sinhf_spec .nearest)

/-- `mathri_coshf_cr`: the program `_cr` to nearest-even, `GenCosh`'s otherwise. -/
def coshf_fn : Mathri.IR.Fn1 :=
  F32.dualFn "mathri_coshf_cr" Mathri.Sinh.F32.Inst.coshf_cr.fn GenCosh.fn

/-- **`mathri_coshf_cr` is correctly rounded in every rounding mode.** -/
theorem coshf_spec (m : Mathri.IR.Mode) : CoshSpec32RM m (coshf_fn.runM m) :=
  F32.dualFn_spec CoshSpec32RM _ (coshSpec32RM_of_CR Mathri.Sinh.F32.Inst.coshf_cr.sound)
    (fun m _ => GenCosh.spec m) m

/-- `mathri_coshf_cr` in round-to-nearest, as the family promises (`Mathri.Sinh.coshf`). -/
def coshf_cr : CertifiedCoshfCR where
  fn := coshf_fn
  theorem_ := "Mathri.Sinh.F32.CR.CellPoly.Inst.coshf_spec"
  sound := (funext coshf_fn.runM_nearest : coshf_fn.runM .nearest = coshf_fn.run) ▸
    coshSpec32CR_of_RM (coshf_spec .nearest)

/-- `mathri_tanhf_cr`: the program `_cr` to nearest-even, `GenTanh`'s otherwise. -/
def tanhf_fn : Mathri.IR.Fn1 :=
  F32.dualFn "mathri_tanhf_cr" Mathri.Sinh.F32.Inst.tanhf_cr.fn GenTanh.fn

/-- **`mathri_tanhf_cr` is correctly rounded in every rounding mode.** -/
theorem tanhf_spec (m : Mathri.IR.Mode) : TanhSpec32RM m (tanhf_fn.runM m) :=
  F32.dualFn_spec TanhSpec32RM _ (tanhSpec32RM_of_CR Mathri.Sinh.F32.Inst.tanhf_cr.sound)
    (fun m _ => GenTanh.spec m) m

/-- `mathri_tanhf_cr` in round-to-nearest, as the family promises (`Mathri.Sinh.tanhf`). -/
def tanhf_cr : CertifiedTanhfCR where
  fn := tanhf_fn
  theorem_ := "Mathri.Sinh.F32.CR.CellPoly.Inst.tanhf_spec"
  sound := (funext tanhf_fn.runM_nearest : tanhf_fn.runM .nearest = tanhf_fn.run) ▸
    tanhSpec32CR_of_RM (tanhf_spec .nearest)

end Mathri.Sinh.F32.CR.CellPoly.Inst
