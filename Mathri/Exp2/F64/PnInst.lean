/-
`mathri_exp2_p1` and `mathri_exp2_p4`, the binary64 `exp2` within 2 and 16 ulp, with FMA, and `p4` without
(`Mathri.Exp2.pn2Fn`), on the table of `mathri_exp2_cr`'s first stage. The slow path is the faithful
`mathri_exp2_p0` (`Mathri.Exp2.F64.Inst.p0`, `p0NoFma`). No axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.PnSpec
public import Mathri.Exp2.F64.PnTab

@[expose] public section

namespace Mathri.Exp2.F64.PnInst

open Mathri.Exp2

/-- The coefficients of `p4`: `log(2)²·(1/2 + 0.828·h²/24)` for `h = log 2/1024`, and `log(2)³/6`. -/
def W4 : QuickWords := ⟨0x3fe62e42fefa39ef, 0x3fcebfbe0fd21a2a, 0x3fac6b08d704a0c0, 0x3f83b2ab6fba4e77⟩

theorem inst : PnInst true CR.QuickData.C CR.QuickData.T512 Mathri.Real.ln2Lo Mathri.Real.ln2Hi (1 / 1024)
    (165 / 100 / 2 ^ 63) (6243314768165359 / 9007199254740992) (8655072057804175 / 36028797018963968)
    (7998985218462123 / 144115188075855872) (5544473941134967 / 576460752303423488) where
  tab := CR.QuickData.tabOK
  tab' := PnTab.tabOK
  coef := ⟨by decide +kernel, by norm_num [abs_le]⟩
  poly := by decide +kernel

theorem inst4 : PnInst false W4 CR.QuickData.T512 Mathri.Real.ln2Lo Mathri.Real.ln2Hi (1 / 1024)
    (13890 / 2 ^ 63) (6243314768165359 / 9007199254740992) (4327536165719317 / 18014398509481984)
    (124984141550211 / 2251799813685248) (5544473941134967 / 576460752303423488) where
  tab := CR.QuickData.tabOK
  tab' := PnTab.tabOK
  coef := ⟨by decide +kernel, by norm_num [abs_le]⟩
  poly := by decide +kernel

/-- Within 2 ulp. -/
def p1 : CertifiedExp2 where
  fn := pn2Fn true false true CR.QuickData.C CR.QuickData.T512 (e64Fn Mathri.Exp2.F64.Data.W "mathri_exp2_p1")
    "mathri_exp2_p1"
  p := 1
  theorem_ := "Mathri.Exp2.F64.PnInst.p1"
  sound := pn2_p1 true inst Mathri.Real.ln2_mem (by unfold Mathri.Real.ln2Hi; norm_num)
    (by norm_num [abs_le]) (by norm_num) (e64Fn_spec Mathri.Exp2.F64.Inst.ker _) _

/-- Within 16 ulp. -/
def p4 : CertifiedExp2 where
  fn := pn2Fn true false false W4 CR.QuickData.T512 (e64Fn Mathri.Exp2.F64.Data.W "mathri_exp2_p4")
    "mathri_exp2_p4"
  p := 4
  theorem_ := "Mathri.Exp2.F64.PnInst.p4"
  sound := pn2_p4 true inst4 Mathri.Real.ln2_mem (by unfold Mathri.Real.ln2Hi; norm_num)
    (by norm_num [abs_le]) (by norm_num) (e64Fn_spec Mathri.Exp2.F64.Inst.ker _) _

/-- Within 16 ulp, without FMA. -/
def p4NoFma : CertifiedExp2 where
  fn := pn2Fn false false false W4 CR.QuickData.T512 Inst.p0NoFma.fn
    "mathri_exp2_p4"
  p := 4
  theorem_ := "Mathri.Exp2.F64.PnInst.p4NoFma"
  sound := pn2_p4 false inst4 Mathri.Real.ln2_mem (by unfold Mathri.Real.ln2Hi; norm_num)
    (by norm_num [abs_le]) (by norm_num) Inst.p0NoFma.sound _


end Mathri.Exp2.F64.PnInst
