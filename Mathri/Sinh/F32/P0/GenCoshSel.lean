/-
`mathri_coshf_p0_sel`: the faithful `coshf` with no table, no branch and no cold call (`Mathri.Sinh.Sel.coshF`), for
the SPMD versions of `mathri_coshf_p0` on x86. Outside round-to-nearest it runs
`Mathri.Sinh.F32.P0.Inst.coshf_p0`. No axiom.
-/
module

public import Mathri.Sinh.F32.P0.Inst
public import Mathri.Sinh.F32.P0.Sel
public import Mathri.Sinh.F32.P2.Alt

@[expose] public section

namespace Mathri.Sinh.F32.P0.GenCoshSel

open Mathri.Sinh

def certified : CertifiedCoshf where
  fn := Sel.coshFn "mathri_coshf_p0_sel"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.GenCoshSel.certified"
  sound := by rw [funext (Sel.coshFn_run _)]; exact Sel.coshF_spec

/-- The program, `coshf_p0` outside round-to-nearest, is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) :
    CoshSpec32 (certified.fn.runAlt Inst.coshf_p0.fn m) certified.p :=
  coshf_alt _ _ Inst.coshf_p0_any (by decide) m

end Mathri.Sinh.F32.P0.GenCoshSel
