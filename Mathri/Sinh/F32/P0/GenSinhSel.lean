/-
`mathri_sinhf_p0_sel`: the faithful `sinhf` with no table, no branch and no cold call (`Mathri.Sinh.Sel.sinhF`), for
the SPMD versions of `mathri_sinhf_p0` on x86. Outside round-to-nearest it runs
`Mathri.Sinh.F32.P0.Inst.sinhf_p0`. No axiom.
-/
module

public import Mathri.Sinh.F32.P0.Inst
public import Mathri.Sinh.F32.P0.Sel
public import Mathri.Sinh.F32.P2.Alt

@[expose] public section

namespace Mathri.Sinh.F32.P0.GenSinhSel

open Mathri.Sinh

def certified : CertifiedSinhf where
  fn := Sel.sinhFn "mathri_sinhf_p0_sel"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.GenSinhSel.certified"
  sound := by rw [funext (Sel.sinhFn_run _)]; exact Sel.sinhF_spec

/-- The program, `sinhf_p0` outside round-to-nearest, is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) :
    SinhSpec32 (certified.fn.runAlt Inst.sinhf_p0.fn m) certified.p :=
  sinhf_alt _ _ Inst.sinhf_p0_any (by decide) m

end Mathri.Sinh.F32.P0.GenSinhSel
