/-
`mathri_cosh_in`, the strict enclosure of the binary64 `cosh`: the kernel of `mathri_cosh_cr`'s first
stage with the neighbour test (`Mathri.Sinh.coshInQFn`), and `Mathri.Sinh.F64.IN.Inst.cosh_in` as the slow
path, which alone needs the axiom `Mathri.TMD.cosh_in_tmd`.
-/
module

public import Mathri.Exp2.F64.CR.QuickHData
public import Mathri.Sinh.F64.IN.Hyp
public import Mathri.Sinh.F64.IN.Inst
public import Mathri.Sinh.F64.IN.Outer

@[expose] public section

namespace Mathri.Sinh.F64.IN.GenCosh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedCoshIn where
  fn := coshInQFn true QuickHData.H512 Inst.cosh_in.fn "cosh_in_full"
    (coshOuterFn Inst.cosh_in.fn "cosh_in_full" "mathri_cosh_in") "mathri_cosh_in"
  theorem_ := "Mathri.Sinh.F64.IN.GenCosh.certified"
  sound := coshInQFn_spec true QuickHData.tabOK QuickHData.shortOK Inst.cosh_in.sound
    (coshOuterFn_spec Inst.cosh_in.sound _ _) _ _

end Mathri.Sinh.F64.IN.GenCosh
