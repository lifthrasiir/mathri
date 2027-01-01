/-
`mathri_log2f_p16`, the binary32 `log2` within 2^16 ulp with no axiom (`any`, in every rounding mode):
the fast path of `Mathri.Log2.F32.PnMagic` (`Mathri.Log2.lp32Fast` with the exponent converted by
the magic number) on positive normal inputs, with the data `P2` checked in
`Mathri.Log2.F32.P16.Data`, and `mathri_log2f_p0` elsewhere; `p16NoFma`, the same without FMA
(`Mathri.Log2.F32.NoFma.PnSpec`).
-/
module

public import Mathri.Log2.F32.PnSpec
public import Mathri.Log2.F32.P16.Data
public import Mathri.Log2.F32.Inst
public import Mathri.Log2.F32.NoFma.PnSpec
public import Mathri.Log2.F32.P16.NoFma.Data
public import Mathri.Log2.F32.P0.Gen
public import Mathri.Log2.F32.PnMagic
public import Mathri.Log2.F32.AnyMode.Pn

@[expose] public section

namespace Mathri.Log2.F32.P16.Gen

open Mathri.Log2

/-- The program with FMA. -/
def fn : Mathri.IR.Fn1 := lm32AnyFn P16.Data.P2 F32.Inst.p0.fn "mathri_log2f_p16"

/-- **Within `2^16` ulp in every rounding mode**: printed without the guard (`Mathri.Registry.anyModes32`). -/
theorem any (m : Mathri.IR.Mode) : Log2Spec32 (fn.runM m) 16 :=
  lm32AnyFn_log2 m P16.Data.inst2 (by norm_num) (l2qFnW_faithful F32.Inst.inst.tab F32.Inst.qinst _ m) _

/-- Within `2^16` ulp. -/
def p16 : CertifiedLog2f where
  fn := fn
  p := 16
  theorem_ := "Mathri.Log2.F32.P16.Gen.p16"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ any .nearest

/-- The program of the SPMD versions, which do without the test of `x = 1`: in round-to-nearest. -/
def p16V : CertifiedLog2f where
  fn := lm32Fn P16.Data.P2 F32.Inst.p0.fn.body "mathri_log2f_p16"
  p := 16
  theorem_ := "Mathri.Log2.F32.P16.Gen.p16V"
  sound := by
    rw [lm32Fn_run_eq]
    exact lp32Fn_log2 P16.Data.inst2 F32.Inst.p0.sound _

/-- Within `2^16` ulp, without FMA. -/
def p16NoFma : CertifiedLog2f where
  fn := lmn32Fn P16.Data.P2 P0.Gen.noFma.fn.body "mathri_log2f_p16"
  p := 16
  theorem_ := "Mathri.Log2.F32.P16.Gen.p16NoFma"
  sound := by
    rw [lmn32Fn_run_eq]
    exact lpn32Fn_log2 P16.NoFma.Data.instN2 P0.Gen.noFma.sound _

end Mathri.Log2.F32.P16.Gen
