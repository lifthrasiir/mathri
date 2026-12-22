/-
`mathri_log2f_p19`, the binary32 `log2` within 2^19 ulp with no axiom (`Mathri.Log2.lp32Fn_log2`):
the fast path of `Mathri.Log2.F32.PnMagic` (`Mathri.Log2.lp32Fast` with the exponent by the magic
number) on positive normal inputs, a polynomial of degree 1 checked in
`Mathri.Log2.F32.P19.Data`, and `mathri_log2f_p0` elsewhere; `p19NoFma`, the same without FMA
(`Mathri.Log2.F32.NoFma.PnSpec`).
-/
module

public import Mathri.Log2.F32.PnSpec
public import Mathri.Log2.F32.P19.Data
public import Mathri.Log2.F32.PnMagic
public import Mathri.Log2.F32.Inst
public import Mathri.Log2.F32.NoFma.PnSpec
public import Mathri.Log2.F32.P19.NoFma.Data
public import Mathri.Log2.F32.P0.Gen

@[expose] public section

namespace Mathri.Log2.F32.P19.Gen

open Mathri.Log2

/-- Within `2^19` ulp. -/
def p19 : CertifiedLog2f where
  fn := lm32Fn P19.Data.P2 F32.Inst.p0.fn.body "mathri_log2f_p19"
  p := 19
  theorem_ := "Mathri.Log2.F32.P19.Gen.p19"
  sound := by
    rw [lm32Fn_run_eq]
    exact lp32Fn_log2 P19.Data.inst2 F32.Inst.p0.sound _

/-- Within `2^19` ulp, without FMA. -/
def p19NoFma : CertifiedLog2f where
  fn := lmn32Fn P19.Data.P2 P0.Gen.noFma.fn.body "mathri_log2f_p19"
  p := 19
  theorem_ := "Mathri.Log2.F32.P19.Gen.p19NoFma"
  sound := by
    rw [lmn32Fn_run_eq]
    exact lpn32Fn_log2 P19.NoFma.Data.instN2 P0.Gen.noFma.sound _

end Mathri.Log2.F32.P19.Gen
