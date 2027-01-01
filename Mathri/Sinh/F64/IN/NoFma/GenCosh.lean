/-
`mathri_cosh_in` without FMA: the program of `Mathri.Sinh.F64.IN.GenCosh` on the kernel
`Mathri.Sinh.wideKerNIR`, in front of `Mathri.Sinh.F64.IN.Inst.cosh_inNoFma`, which alone needs the axiom
`Mathri.TMD.cosh_in_tmd`.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.IN.Hyp
public import Mathri.Sinh.F64.IN.Inst
public import Mathri.Sinh.F64.IN.Outer

@[expose] public section

namespace Mathri.Sinh.F64.IN.NoFma.GenCosh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedCoshIn where
  fn := coshInQFn false QuickHData.H512 Inst.cosh_inNoFma.fn "cosh_in_nf_full"
    (coshOuterFn Inst.cosh_inNoFma.fn "cosh_in_nf_full" "mathri_cosh_in") "mathri_cosh_in"
  theorem_ := "Mathri.Sinh.F64.IN.NoFma.GenCosh.certified"
  sound := coshInQFn_spec false QuickHData.tabOK QuickHData.shortOK Inst.cosh_inNoFma.sound
    (coshOuterFn_spec Inst.cosh_inNoFma.sound _ _) _ _

end Mathri.Sinh.F64.IN.NoFma.GenCosh
