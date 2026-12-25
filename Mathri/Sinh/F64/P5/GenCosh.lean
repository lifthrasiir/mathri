/-
`mathri_cosh_p5`, the binary64 `cosh` within 32 ulp: one table lookup for each exponential and a cubic
(`Mathri.Sinh.coshP5Fn`), and `Mathri.Sinh.F64.P2.Inst.cosh_p2` for the other inputs. No axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Sinh.F64.P2.Inst
public import Mathri.Sinh.F64.P5.Hyp

@[expose] public section

namespace Mathri.Sinh.F64.P5.GenCosh

open Mathri.Sinh Mathri.Exp2.F64.CR

def certified : CertifiedCosh where
  fn := coshP5Fn QuickData.T512 P2.Inst.cosh_p2.fn "cosh_p2_full" "mathri_cosh_p5"
  p := 5
  theorem_ := "Mathri.Sinh.F64.P5.GenCosh.certified"
  sound := coshP5Fn_spec QuickData.tabOK P2.Inst.cosh_p2.sound _ _

end Mathri.Sinh.F64.P5.GenCosh
