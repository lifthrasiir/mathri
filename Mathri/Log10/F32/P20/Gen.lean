/-
`mathri_log10f_p20`, the binary32 `log10` within 2^20 ulp with no axiom (`Mathri.Log10.lgsFn_spec`):
`mathri_log2f_p19` (`Mathri.Log2.F32.P19.Gen`) times `RN(log10 2)`, in binary32; `p20NoFma`, the same
on the FMA-free `mathri_log2f_p19`.
-/
module

public import Mathri.Log10.F32.PnFn
public import Mathri.Log2.F32.P19.Gen

@[expose] public section

namespace Mathri.Log10.F32.P20.Gen

open Mathri.Log10

/-- The program with FMA. -/
def fn : Mathri.IR.Fn1 := lgsFn Log2.F32.P19.Gen.p19.fn "mathri_log10f_p20"

/-- **Within `2^20` ulp in every rounding mode**: printed without the guard (`Mathri.Registry.anyModes32`). -/
theorem any (m : Mathri.IR.Mode) : Log10Spec32 (fn.runM m) 20 :=
  lgsFn_specM m (N := 19) (by norm_num) (by norm_num) (Log2.F32.P19.Gen.any m) _

/-- Within `2^20` ulp. -/
def p20 : CertifiedLog10f where
  fn := fn
  p := 20
  theorem_ := "Mathri.Log10.F32.P20.Gen.p20"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ any .nearest

/-- The program of the SPMD versions, which do without the test of `x = 1`: in round-to-nearest. -/
def p20V : CertifiedLog10f where
  fn := lgsFn Log2.F32.P19.Gen.p19V.fn "mathri_log10f_p20"
  p := 20
  theorem_ := "Mathri.Log10.F32.P20.Gen.p20V"
  sound := lgsFn_spec (N := 19) (by norm_num) (by norm_num) Log2.F32.P19.Gen.p19V.sound _

/-- Within `2^20` ulp, without FMA. -/
def p20NoFma : CertifiedLog10f where
  fn := lgsFn Log2.F32.P19.Gen.p19NoFma.fn "mathri_log10f_p20"
  p := 20
  theorem_ := "Mathri.Log10.F32.P20.Gen.p20NoFma"
  sound := lgsFn_spec (N := 19) (by norm_num) (by norm_num) Log2.F32.P19.Gen.p19NoFma.sound _

end Mathri.Log10.F32.P20.Gen
