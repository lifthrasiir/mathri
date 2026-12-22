/-
`mathri_logf_p19`, the binary32 `log` within 2^19 ulp with no axiom (`Mathri.Log.lp32Fn_log`): the
fast path of `Mathri.Log2.F32.PnMagic` in base `e` on positive normal inputs, with the data `PE`
checked in `Mathri.Log2.F32.P19.Data`, and `mathri_logf_p0` elsewhere; `p19NoFma`, the same without
FMA (`Mathri.Log.F32.NoFma.PnSpec`).
-/
module

public import Mathri.Log.F32.PnSpec
public import Mathri.Log2.F32.P19.Data
public import Mathri.Log2.F32.PnMagic
public import Mathri.Log.F32.Inst
public import Mathri.Log.F32.NoFma.PnSpec
public import Mathri.Log2.F32.P19.NoFma.Data
public import Mathri.Log.F32.P0.Gen

@[expose] public section

namespace Mathri.Log.F32.P19.Gen

open Mathri.Log Mathri.Log2

/-- Within `2^19` ulp. -/
def p19 : CertifiedLogf where
  fn := lm32Fn Log2.F32.P19.Data.PE Log.F32.Inst.p0.fn.body "mathri_logf_p19"
  p := 19
  theorem_ := "Mathri.Log.F32.P19.Gen.p19"
  sound := by
    rw [lm32Fn_run_eq]
    exact lp32Fn_log Log2.F32.P19.Data.instE Log.F32.Inst.p0.sound _

/-- Within `2^19` ulp, without FMA. -/
def p19NoFma : CertifiedLogf where
  fn := lmn32Fn Log2.F32.P19.Data.PE Log.F32.P0.Gen.noFma.fn.body "mathri_logf_p19"
  p := 19
  theorem_ := "Mathri.Log.F32.P19.Gen.p19NoFma"
  sound := by
    rw [lmn32Fn_run_eq]
    exact lpn32Fn_log Log2.F32.P19.NoFma.Data.instNE Log.F32.P0.Gen.noFma.sound _

end Mathri.Log.F32.P19.Gen
