/-
`mathri_exp10m1f_p0_tab`: the faithful binary32 `exp10m1f` on the kernel in binary64 arithmetic
`Mathri.Exp10m1.wide10` with FMA, in round-to-nearest, for `2^-120 ≤ |x|` up to near the overflow.
Next to `0`, past the overflow and on `x` so negative that the result is `-1` a few selects give it
(`Mathri.Expm1.endsIR`); on the few inputs left, next to the overflow, the program of
`Mathri.Exp10m1.F32.P0.Gen` is the cold path: no axiom.
`noFma` is the same on `Mathri.Exp10m1.wide10N`.
-/
module

public import Mathri.Exp10m1.F32.CR.GenTab
public import Mathri.Expm1.F32.DirFast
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
  fn := wide10P0Fn (wide10IR Mathri.Exp2.F64.CR.QuickData.T512) P0.Gen.certified.fn
    "exp10m1f_p0_slow" "mathri_exp10m1f_p0_tab"
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.P0.GenTab.certified"
  sound := wide10P0_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512
    P0.Gen.certified.sound _ _

/-- `mathri_exp10m1f_p0_tab` without FMA: faithful. -/
def noFma : CertifiedExp10m1f where
  fn := wide10P0Fn (wide10NIR Mathri.Exp2.F64.CR.QuickData.T512) P0.Gen.certified.fn
    "exp10m1f_p0_slow" "mathri_exp10m1f_p0_tab"
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.P0.GenTab.noFma"
  sound := wide10NP0_spec Mathri.Exp2.F64.CR.QuickData.tabOK Mathri.Expm1.F64.P9.Tail.tail512 P0.Gen.certified.sound _ _

/-- `mathri_exp10m1f_p0_tab_dir`: `mathri_exp10m1f_cr` with the family's `+∞` past its end (tested only on
its slow path: `Mathri.Expm1.dirFastFn`), faithful in every rounding mode, which the `pN` tiers with FMA
run outside round-to-nearest (`Mathri.Registry.altModes32`). -/
def dirFn : Mathri.IR.Fn1 :=
  Mathri.Expm1.dirFastFn Tab.range Tab.kIR CR.Gen.fn "exp10m1f_dir_rest" "mathri_exp10m1f_p0_tab_dir"

theorem dir_any (m : Mathri.IR.Mode) : Exp10m1Spec32 (dirFn.runM m) 0 := by
  have hR : Tab.range.ok := by unfold Mathri.FastM.Range.ok Tab.range; decide
  rw [show dirFn.runM m = (Mathri.Exp2.e2FnGM CR.GenTab.fn "mathri_exp10m1f_p0_tab_dir").runM m from
    funext fun x => Mathri.Expm1.dirFastFn_runM (Y := Mathri.Exp10m1.e10m1) hR (Tab.kIR_evalM m) (CR.GenTab.spec m).1
      (fun X h => (wide10_up (h.trans (by unfold Tab.range Mathri.F32.wordAbs32; norm_num))).trans (by norm_num)) _ _ x]
  exact x1FnGM_spec CR.GenTab.spec _ m

def dir : CertifiedExp10m1f where
  fn := dirFn
  p := 0
  theorem_ := "Mathri.Exp10m1.F32.P0.GenTab.dir"
  sound := by
    rw [show dirFn.run = dirFn.runM .nearest from (funext (Mathri.IR.Fn1.runM_nearest _)).symm]
    exact dir_any .nearest

end Mathri.Exp10m1.F32.P0.GenTab
