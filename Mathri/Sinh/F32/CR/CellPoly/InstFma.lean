/-
`mathri_coshf_cr` with FMA for every rounding mode (docs/sinhf.md, "Every rounding mode"): the
program `_cr` of `Mathri.Sinh.F32.Inst` in round-to-nearest-even, the CellPoly program with FMA
(`GenCoshFma`) in the other modes, one MathriIR program (`Mathri.F32.dualFn`), as
`Mathri.Sinh.F32.CR.CellPoly.Inst.coshf_fn` is with the CellPoly program without FMA. In
round-to-nearest the table program is the faster one for `coshf`; `sinhf` and `tanhf` with FMA run
their CellPoly programs alone (`GenSinhFma`, `GenTanhFma`).
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.GenCoshFma
public import Mathri.Sinh.F32.Inst
public import Mathri.F32.Dual
public import Mathri.Sinh.F32.CR.CellPoly.Dual

@[expose] public section

namespace Mathri.Sinh.F32.CR.CellPoly.InstFma

open Mathri Mathri.Sinh

/-- `mathri_coshf_cr` with FMA: the program `_cr` to nearest-even, `GenCoshFma`'s otherwise. -/
def coshf_fn : Mathri.IR.Fn1 :=
  F32.dualFn "mathri_coshf_cr" Mathri.Sinh.F32.Inst.coshf_cr.fn GenCoshFma.fn

/-- **`mathri_coshf_cr` with FMA is correctly rounded in every rounding mode.** -/
theorem coshf_spec (m : Mathri.IR.Mode) : CoshSpec32RM m (coshf_fn.runM m) :=
  F32.dualFn_spec CoshSpec32RM _ (coshSpec32RM_of_CR Mathri.Sinh.F32.Inst.coshf_cr.sound)
    (fun m _ => GenCoshFma.spec m) m

/-- `mathri_coshf_cr` with FMA in round-to-nearest, as the family promises (`Mathri.Sinh.coshf`). -/
def coshf_cr : CertifiedCoshfCR where
  fn := coshf_fn
  theorem_ := "Mathri.Sinh.F32.CR.CellPoly.InstFma.coshf_spec"
  sound := (funext coshf_fn.runM_nearest : coshf_fn.runM .nearest = coshf_fn.run) ▸
    coshSpec32CR_of_RM (coshf_spec .nearest)

end Mathri.Sinh.F32.CR.CellPoly.InstFma
