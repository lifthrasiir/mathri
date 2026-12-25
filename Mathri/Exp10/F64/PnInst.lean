/-
`mathri_exp10_p0`, `mathri_exp10_p1` and `mathri_exp10_p4`, the binary64 `exp10` within 1, 2 and 16 ulp,
with FMA, and `p0` and `p4` without (`Mathri.Exp.pnEFn` with `Mathri.Exp10.pnTV`), on the table of `mathri_exp_cr`'s
first stage. The slow path is the faithful program over the whole range
(`Mathri.Exp10.F64.P0.Gen.certified`, `noFma`). No axiom.
-/
module

public import Mathri.Exp10.F64.P0.Gen
public import Mathri.Exp10.F64.PnErr
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.PnTab

@[expose] public section

namespace Mathri.Exp10.F64.PnInst

open Mathri.Exp10 Mathri.Exp2
open Mathri.Exp (pnEFn)

/-- The coefficients of `p4`: `log(10)²·(1/2 + 0.828·h²/24)` for `h = 0.0006769`, and `log(10)³/6`. -/
def W4 : QuickWords := ⟨0x40026bb1bbb55516, 0x40053524d27cab89, 0x4000470591de2ca4, 0x3ff2bd7609fd98c4⟩

theorem inst : PnInst true quickW10 Mathri.Exp2.F64.CR.QuickData.T512 ln10Lo ln10Hi ρpT (203 / 100 / 2 ^ 63) c1T
    (5969406588676713 / 2251799813685248) (2290844483125419 / 1125899906842624)
    (1318716063049265 / 1125899906842624) where
  tab := Mathri.Exp2.F64.CR.QuickData.tabOK
  tab' := Mathri.Exp2.F64.PnTab.tabOK
  coef := ⟨by decide +kernel, by unfold c1T; norm_num [abs_le]⟩
  poly := by decide +kernel

theorem inst4 : PnInst false W4 Mathri.Exp2.F64.CR.QuickData.T512 ln10Lo ln10Hi ρpT (13890 / 2 ^ 63) c1T
    (5969406777404297 / 2251799813685248) (1145422218758953 / 562949953421312)
    (1318716063049265 / 1125899906842624) where
  tab := Mathri.Exp2.F64.CR.QuickData.tabOK
  tab' := Mathri.Exp2.F64.PnTab.tabOK
  coef := ⟨by decide +kernel, by unfold c1T; norm_num [abs_le]⟩
  poly := by decide +kernel

/-- Faithful. -/
def p0 : CertifiedExp10 where
  fn := pnEFn wQuickHi10 true false true true (pnTV true quickW10)
    Mathri.Exp2.F64.CR.QuickData.T512 P0.Gen.certified.fn "exp10_p0_full"
    "mathri_exp10_p0"
  p := 0
  theorem_ := "Mathri.Exp10.F64.PnInst.p0"
  sound := pnT_p0 true inst (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num) P0.Gen.certified.sound _ _

/-- Within 2 ulp. -/
def p1 : CertifiedExp10 where
  fn := pnEFn wQuickHi10 true false false true (pnTV true quickW10)
    Mathri.Exp2.F64.CR.QuickData.T512 P0.Gen.certified.fn "exp10_p0_full"
    "mathri_exp10_p1"
  p := 1
  theorem_ := "Mathri.Exp10.F64.PnInst.p1"
  sound := pnT_p1 true inst (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num) P0.Gen.certified.sound _ _

/-- Within 16 ulp. -/
def p4 : CertifiedExp10 where
  fn := pnEFn wQuickHi10 true false false false (pnTV true W4)
    Mathri.Exp2.F64.CR.QuickData.T512 P0.Gen.certified.fn "exp10_p0_full"
    "mathri_exp10_p4"
  p := 4
  theorem_ := "Mathri.Exp10.F64.PnInst.p4"
  sound := pnT_p4 true inst4 (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num) P0.Gen.certified.sound _ _

/-- Faithful, without FMA. -/
def p0NoFma : CertifiedExp10 where
  fn := pnEFn wQuickHi10 false false true true (pnTV false quickW10)
    Mathri.Exp2.F64.CR.QuickData.T512 P0.Gen.noFma.fn "exp10_p0_nofma_full"
    "mathri_exp10_p0"
  p := 0
  theorem_ := "Mathri.Exp10.F64.PnInst.p0NoFma"
  sound := pnT_p0 false inst (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num) P0.Gen.noFma.sound _ _

/-- Within 16 ulp, without FMA. -/
def p4NoFma : CertifiedExp10 where
  fn := pnEFn wQuickHi10 false false false false (pnTV false W4)
    Mathri.Exp2.F64.CR.QuickData.T512 P0.Gen.noFma.fn "exp10_p0_nofma_full"
    "mathri_exp10_p4"
  p := 4
  theorem_ := "Mathri.Exp10.F64.PnInst.p4NoFma"
  sound := pnT_p4 false inst4 (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num) P0.Gen.noFma.sound _ _


end Mathri.Exp10.F64.PnInst
