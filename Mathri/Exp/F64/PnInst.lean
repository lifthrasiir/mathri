/-
`mathri_exp_p0`, `mathri_exp_p1` and `mathri_exp_p4`, the binary64 `exp` within 1, 2 and 16 ulp, with
FMA, and `p0` and `p4` without (`Mathri.Exp.pnEFn`), on the table of `mathri_exp_cr`'s first stage. The slow path is
the faithful program over the whole range (`Mathri.Exp.F64.Inst.p0`, `p0NoFma`). No axiom.
-/
module

public import Mathri.Exp.F64.Inst
public import Mathri.Exp.F64.PnErr
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.PnTab

@[expose] public section

namespace Mathri.Exp.F64.PnInst

open Mathri.Exp Mathri.Exp2

/-- The coefficients of `p0` and `p1`: `mathri_exp_cr`'s. -/
def W : QuickWords := ⟨0x3ff0000000000000, wQC2, wQC3, wQC4⟩
/-- The coefficients of `p4`: `1/2 + 0.828·h²/24` for `h = 0.00067691`, and `1/6`. -/
def W4 : QuickWords := ⟨0x3ff0000000000000, 0x3fe00000087ca7b6, 0x3fc5555555555555, wQC4⟩

theorem inst : PnInst true W Mathri.Exp2.F64.CR.QuickData.T512 1 1 ρpE (1435 / 1000 / 2 ^ 63) 1 (1 / 2)
    (750599952838479 / 4503599627370496) (6004799503160661 / 144115188075855872) where
  tab := Mathri.Exp2.F64.CR.QuickData.tabOK
  tab' := Mathri.Exp2.F64.PnTab.tabOK
  coef := ⟨by decide +kernel, by norm_num [abs_le]⟩
  poly := by decide +kernel

theorem inst4 : PnInst false W4 Mathri.Exp2.F64.CR.QuickData.T512 1 1 ρpE (13890 / 2 ^ 63) 1
    (2251799884878811 / 4503599627370496) (6004799503160661 / 36028797018963968)
    (6004799503160661 / 144115188075855872) where
  tab := Mathri.Exp2.F64.CR.QuickData.tabOK
  tab' := Mathri.Exp2.F64.PnTab.tabOK
  coef := ⟨by decide +kernel, by norm_num [abs_le]⟩
  poly := by decide +kernel

/-- Faithful. -/
def p0 : CertifiedExp where
  fn := pnEFn wQuickHiE true true true true (pnEV true W) Mathri.Exp2.F64.CR.QuickData.T512 Inst.p0.fn "exp_p0_full"
    "mathri_exp_p0"
  p := 0
  theorem_ := "Mathri.Exp.F64.PnInst.p0"
  sound := pnE_p0 true inst (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num) Inst.p0.sound _ _

/-- Within 2 ulp. -/
def p1 : CertifiedExp where
  fn := pnEFn wQuickHiE true true false true (pnEV true W) Mathri.Exp2.F64.CR.QuickData.T512 Inst.p0.fn "exp_p0_full"
    "mathri_exp_p1"
  p := 1
  theorem_ := "Mathri.Exp.F64.PnInst.p1"
  sound := pnE_p1 true inst (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num) Inst.p0.sound _ _

/-- Within 16 ulp. -/
def p4 : CertifiedExp where
  fn := pnEFn wQuickHiE true true false false (pnEV true W4) Mathri.Exp2.F64.CR.QuickData.T512 Inst.p0.fn "exp_p0_full"
    "mathri_exp_p4"
  p := 4
  theorem_ := "Mathri.Exp.F64.PnInst.p4"
  sound := pnE_p4 true inst4 (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num) Inst.p0.sound _ _

/-- Faithful, without FMA. -/
def p0NoFma : CertifiedExp where
  fn := pnEFn wQuickHiE false true true true (pnEV false W) Mathri.Exp2.F64.CR.QuickData.T512 Inst.p0NoFma.fn "exp_p0_nofma_full"
    "mathri_exp_p0"
  p := 0
  theorem_ := "Mathri.Exp.F64.PnInst.p0NoFma"
  sound := pnE_p0 false inst (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num) Inst.p0NoFma.sound _ _

/-- Within 16 ulp, without FMA. -/
def p4NoFma : CertifiedExp where
  fn := pnEFn wQuickHiE false true false false (pnEV false W4) Mathri.Exp2.F64.CR.QuickData.T512 Inst.p0NoFma.fn "exp_p0_nofma_full"
    "mathri_exp_p4"
  p := 4
  theorem_ := "Mathri.Exp.F64.PnInst.p4NoFma"
  sound := pnE_p4 false inst4 (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num) Inst.p0NoFma.sound _ _


end Mathri.Exp.F64.PnInst
