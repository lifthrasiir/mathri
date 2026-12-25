/-
`mathri_exp10m1f_p0_tab`: the faithful binary32 `exp10m1f` on the kernel in binary64 arithmetic
`Mathri.Exp10m1.wide10` with FMA, in round-to-nearest, for `2^-50 ≤ |x|` up to near the overflow.
The
program of `Mathri.Exp10m1.F32.P0.Gen` is the cold path on the other inputs: no axiom.
`noFma` is the same on `Mathri.Exp10m1.wide10N`.
-/
module

public import Mathri.Exp10m1.F32.CR.GenTab
public import Mathri.Exp10m1.F32.P0.DirSpec
public import Mathri.Exp10m1.F32.P0.Gen
public import Mathri.Exp10m1.F32.NoFma.WideKer
public import Mathri.Exp10m1.F32.WideKer
public import Mathri.Exp10m1.Promise
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Expm1.F64.P9.Tail

@[expose] public section

namespace Mathri.Exp10m1.F32.P0.GenTab

open Mathri.Exp10m1

/-- `mathri_exp10m1f_p0_tab`: faithful. -/
def certified : CertifiedExp10m1f where
  fn := Mathri.FastM.fastFn wide10R (wide10IR Mathri.Exp2.F64.CR.QuickData.T512) P0.Gen.certified.fn
    "mathri_exp10m1f_p0_tab"
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.P0.GenTab.certified"
  sound := wide10P0_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512
    P0.Gen.certified.sound _

/-- `mathri_exp10m1f_p0_tab` without FMA: faithful. -/
def noFma : CertifiedExp10m1f where
  fn := Mathri.FastM.fastFn wide10R (wide10NIR Mathri.Exp2.F64.CR.QuickData.T512) P0.Gen.certified.fn "mathri_exp10m1f_p0_tab"
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.P0.GenTab.noFma"
  sound := wide10NP0_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512 P0.Gen.certified.sound _

/-- `mathri_exp10m1f_p0_tab_dir`: `mathri_exp10m1f_cr` with the family's `+∞` past its end, faithful
in every rounding mode, which the `pN` tiers with FMA run outside round-to-nearest
(`Mathri.Registry.altModes32`). -/
def dirFn : Mathri.IR.Fn1 :=
  Mathri.Exp2.e2FnGM 0x42180000 wHiX1 CR.GenTab.fn "exp10m1f_cr_core_tab" "mathri_exp10m1f_p0_tab_dir"

theorem dir_any (m : Mathri.IR.Mode) : Exp10m1Spec32 (dirFn.runM m) 0 :=
  x1FnGM_spec CR.GenTab.spec _ _ m

def dir : CertifiedExp10m1f where
  fn := dirFn
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.P0.GenTab.dir"
  sound := by
    rw [show dirFn.run = dirFn.runM .nearest from (funext (Mathri.IR.Fn1.runM_nearest _)).symm]
    exact dir_any .nearest

end Mathri.Exp10m1.F32.P0.GenTab
