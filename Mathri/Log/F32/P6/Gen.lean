/-
`mathri_logf_p6`, the binary32 `log` within 2^6 ulp with no axiom (`Mathri.Log.lp32Fn_log`): the
fast path of `Mathri.Log2.F32.PnMagic` (`Mathri.Log2.lp32Fast` with the exponent converted by the
magic number) in base `e` on positive normal inputs, with the data `PE` checked in
`Mathri.Log2.F32.P6.Data`, and `mathri_logf_p0` elsewhere; `p6NoFma`, the same without FMA
(`Mathri.Log.F32.NoFma.PnSpec`).
-/
module

public import Mathri.Log.F32.PnSpec
public import Mathri.Log2.F32.P6.Data
public import Mathri.Log.F32.Inst
public import Mathri.Log.F32.NoFma.PnSpec
public import Mathri.Log2.F32.P6.NoFma.Data
public import Mathri.Log.F32.P0.Gen
public import Mathri.Log2.F32.PnMagic

@[expose] public section

namespace Mathri.Log.F32.P6.Gen

open Mathri.Log Mathri.Log2

/-- Within `2^6` ulp. -/
def p6 : CertifiedLogf where
  fn := lm32Fn Log2.F32.P6.Data.PE Log.F32.Inst.p0.fn.body "mathri_logf_p6"
  p := 6
  theorem_ := "Mathri.Log.F32.P6.Gen.p6"
  sound := by
    rw [lm32Fn_run_eq]
    exact lp32Fn_log Log2.F32.P6.Data.instE Log.F32.Inst.p0.sound _

/-- Within `2^6` ulp, without FMA. -/
def p6NoFma : CertifiedLogf where
  fn := lmn32Fn Log2.F32.P6.Data.PE Log.F32.P0.Gen.noFma.fn.body "mathri_logf_p6"
  p := 6
  theorem_ := "Mathri.Log.F32.P6.Gen.p6NoFma"
  sound := by
    rw [lmn32Fn_run_eq]
    exact lpn32Fn_log Log2.F32.P6.NoFma.Data.instNE Log.F32.P0.Gen.noFma.sound _

end Mathri.Log.F32.P6.Gen
