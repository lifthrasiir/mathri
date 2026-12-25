/-
`mathri_cosh_p0`, the faithful binary64 `cosh`: the kernel of `mathri_cosh_cr`'s first stage without its
rounding test (`Mathri.Sinh.coshP0Fn`), and `Mathri.Sinh.F64.Inst.cosh_p0` for the other inputs. No
axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.Inst
public import Mathri.Sinh.F64.P0.Hyp

@[expose] public section

namespace Mathri.Sinh.F64.P0.GenCosh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedCosh where
  fn := coshP0Fn true QuickHData.H512 Inst.cosh_p0.fn "cosh_p0_full" "mathri_cosh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.P0.GenCosh.certified"
  sound := coshP0Fn_spec true QuickHData.tabOK QuickHData.shortOK Inst.cosh_p0.sound _ _

end Mathri.Sinh.F64.P0.GenCosh
