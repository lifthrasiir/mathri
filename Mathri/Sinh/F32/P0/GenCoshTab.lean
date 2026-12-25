/-
`mathri_coshf_p0_tab`, the faithful binary32 `cosh` with FMA in round-to-nearest: the short kernel of
`Mathri.Sinh.F32.Quad` on the table of `mathri_coshf_cr`, and `Mathri.Sinh.F32.P0.Inst.coshf_p0` for
the other inputs and the other rounding modes. No axiom.
-/
module

public import Mathri.Sinh.F32.CR.HypData
public import Mathri.Sinh.F32.P0.Inst
public import Mathri.Sinh.F32.P2.Alt
public import Mathri.Sinh.F32.Quad

@[expose] public section

namespace Mathri.Sinh.F32.P0.GenCoshTab

open Mathri.Sinh

def certified : CertifiedCoshf where
  fn := Tab.quadFn Tab.SC true Inst.coshf_p0.fn "mathri_coshf_p0_tab"
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.GenCoshTab.certified"
  sound := Tab.coshQuadFn_spec Tab.SC_ok Inst.coshf_p0.sound _

/-- `coshf_p0_tab`, `coshf_p0` outside round-to-nearest, is faithful in every rounding mode. -/
theorem any (m : Mathri.IR.Mode) :
    CoshSpec32 (certified.fn.runAlt Inst.coshf_p0.fn m) certified.p :=
  coshf_alt _ _ Inst.coshf_p0_any (by decide) m

end Mathri.Sinh.F32.P0.GenCoshTab
