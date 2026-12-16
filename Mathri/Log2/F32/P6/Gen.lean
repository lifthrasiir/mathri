/-
`mathri_log2f_p6`, the binary32 `log2` within 2^6 ulp with no axiom (`Mathri.Log2.lp32Fn_log2`):
the fast path of `Mathri.Log2.F32.PnFn` on positive normal inputs, with the data `P2` checked in
`Mathri.Log2.F32.P6.Data`, and `mathri_log2f_p0` elsewhere.
-/
module

public import Mathri.Log2.F32.PnSpec
public import Mathri.Log2.F32.P6.Data
public import Mathri.Log2.F32.Inst

@[expose] public section

namespace Mathri.Log2.F32.P6.Gen

open Mathri.Log2

/-- Within `2^6` ulp. -/
def p6 : CertifiedLog2f where
  fn := lp32Fn P6.Data.P2 F32.Inst.p0.fn.body "mathri_log2f_p6"
  p := 6
  theorem_ := "Mathri.Log2.F32.P6.Gen.p6"
  sound := lp32Fn_log2 P6.Data.inst2 F32.Inst.p0.sound _

end Mathri.Log2.F32.P6.Gen
