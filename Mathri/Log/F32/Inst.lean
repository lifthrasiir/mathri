/-
The binary32 `log` (`Mathri.Log.F32.Fn`): `p0`, the faithful program with FMA and the last rounding
on the words (`Mathri.Log.F32.P0.Fn`), which `mathri_logf_p1` runs off the positive normal numbers
(`Mathri.Log.F32.P1.Gen`; `mathri_logf_p0` is `Mathri.Log.F32.P0.Gen`). Its kernel is the binary32
`log2`'s of the same accuracy, with its checked coefficients and tables (`Mathri.Log2.F32.Inst`).
-/
module

public import Mathri.Log.F32.P0.Fn
public import Mathri.Log.F32.AnyMode.Spec
public import Mathri.Log2.F32.Inst

@[expose] public section

namespace Mathri.Log.F32.Inst

open Mathri.Log Mathri.Log2 Mathri.F64

/-- The words of `log2f`. -/
abbrev W : L2Words := Mathri.Log2.F32.Inst.W

/-- The faithful function with the last rounding on the words: the fallback of `mathri_logf_p1`. -/
def p0 : CertifiedLogf where
  fn := lfqFnW W Mathri.Log2.F32.Inst.q1 Mathri.Log2.F32.Inst.q2 Mathri.Log2.F32.Inst.q3
    "mathri_logf_p0"
  p := 0
  theorem_ := "Mathri.Log.F32.Inst.p0"
  sound := lfqFnW_faithful_rn Mathri.Log2.F32.Inst.inst.tab Mathri.Log2.F32.Inst.qinst _

end Mathri.Log.F32.Inst
