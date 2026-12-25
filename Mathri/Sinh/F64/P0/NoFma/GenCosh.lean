/-
`mathri_cosh_p0` without FMA: the program of `Mathri.Sinh.F64.P0.GenCosh` on the kernel
`Mathri.Sinh.wideKerNIR`, in front of `Mathri.Sinh.F64.NoFma.cosh_p0NoFma`. No axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.NoFma
public import Mathri.Sinh.F64.P0.Hyp

@[expose] public section

namespace Mathri.Sinh.F64.P0.NoFma.GenCosh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedCosh where
  fn := coshP0Fn false QuickHData.H512 F64.NoFma.cosh_p0NoFma.fn "cosh_p0_nf_full" "mathri_cosh_p0"
  p := 0
  theorem_ := "Mathri.Sinh.F64.P0.NoFma.GenCosh.certified"
  sound := coshP0Fn_spec false QuickHData.tabOK QuickHData.shortOK F64.NoFma.cosh_p0NoFma.sound _ _

end Mathri.Sinh.F64.P0.NoFma.GenCosh
