/-
`mathri_coshf_p0_sel`: the faithful `coshf` with no table, no branch and no cold call (`Mathri.Sinh.Sel.coshF`), for
the SPMD versions of `mathri_coshf_p0` on x86. Outside round-to-nearest it runs
`Mathri.Sinh.F32.P0.DirTab.coshf_p0`. No axiom.
-/
module

public import Mathri.Sinh.F32.P0.Inst
public import Mathri.Sinh.F32.P0.Sel

@[expose] public section

namespace Mathri.Sinh.F32.P0.GenCoshSel

open Mathri.Sinh

def certified : CertifiedCoshf where
  fn := Sel.coshFn "mathri_coshf_p0_sel"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.GenCoshSel.certified"
  sound := by rw [funext (Sel.coshFn_run _)]; exact Sel.coshF_spec

end Mathri.Sinh.F32.P0.GenCoshSel
