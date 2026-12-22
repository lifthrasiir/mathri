/-
`mathri_log2f_p6`, the binary32 `log2` within 2^6 ulp with no axiom (`Mathri.Log2.lp32Fn_log2`):
the fast path of `Mathri.Log2.F32.PnMagic` (`Mathri.Log2.lp32Fast` with the exponent converted by
the magic number) on positive normal inputs, with the data `P2` checked in
`Mathri.Log2.F32.P6.Data`, and `mathri_log2f_p0` elsewhere; `p6NoFma`, the same without FMA
(`Mathri.Log2.F32.NoFma.PnSpec`).
-/
module

public import Mathri.Log2.F32.PnSpec
public import Mathri.Log2.F32.P6.Data
public import Mathri.Log2.F32.Inst
public import Mathri.Log2.F32.NoFma.PnSpec
public import Mathri.Log2.F32.P6.NoFma.Data
public import Mathri.Log2.F32.P0.Gen
public import Mathri.Log2.F32.PnMagic

@[expose] public section

namespace Mathri.Log2.F32.P6.Gen

open Mathri.Log2

/-- Within `2^6` ulp. -/
def p6 : CertifiedLog2f where
  fn := lm32Fn P6.Data.P2 F32.Inst.p0.fn.body "mathri_log2f_p6"
  p := 6
  theorem_ := "Mathri.Log2.F32.P6.Gen.p6"
  sound := by
    rw [lm32Fn_run_eq]
    exact lp32Fn_log2 P6.Data.inst2 F32.Inst.p0.sound _

/-- Within `2^6` ulp, without FMA. -/
def p6NoFma : CertifiedLog2f where
  fn := lmn32Fn P6.Data.P2 P0.Gen.noFma.fn.body "mathri_log2f_p6"
  p := 6
  theorem_ := "Mathri.Log2.F32.P6.Gen.p6NoFma"
  sound := by
    rw [lmn32Fn_run_eq]
    exact lpn32Fn_log2 P6.NoFma.Data.instN2 P0.Gen.noFma.sound _

end Mathri.Log2.F32.P6.Gen
