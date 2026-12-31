/-
The instances of `Mathri.AltDir64` for binary64 `asinh`, `acosh` and `atanh`: in the directed
modes, NaN or the result rounded in the mode, for `2^-1020 ≤ |x| < 2^1021` (`asinh`),
`1 + 2^-16 ≤ |x| < 2^1021` (`acosh`) and `2^-1020 ≤ |x| < 1` (`atanh`).
-/
module

public import Mathri.Asinh.F64.AnyMode.CrGen
public import Mathri.Asinh.F64.AnyMode.CrFinal
public import Mathri.Promise.AltDir64
public import Mathri.Promise.Tiny64
import Mathri.Asinh.F64.AnyMode.NoFma.Prom
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh.F64.AnyMode.CrInst

open Mathri Mathri.IR Mathri.F64 Mathri.Asinh Mathri.Asinh.CrAny Mathri.Asinh.F64.AnyMode.CrGen

open FloatLib.Floats Mathri.Log.F64.CR

set_option exponentiation.threshold 2000

/-- Keep the first test of the main kernel. Only its small polynomial needs a tiny case. -/
def oddTiny (out : Bool) (C : CraPoly) : Exp [.f64] .f64 :=
  (withTiny wCraTiny out ⟨"", craOddIR C⟩).body

def asinhTiny : Fn1D := ⟨asinhCr.name, asmCrIR FastData.P wCE2 (oddTiny false craAsinhP)⟩
def atanhTiny : Fn1D := ⟨atanhCr.name, atmCrIR FastData.P wCE2 (oddTiny true craAtanhP)⟩

private theorem tiny_bound {x : Binary64} (hx : Fin64 x)
    (hl : ¬ alt64Cond 0x0030000000000000#64 x) (ht : alt64Cond wCraTiny x) :
    2 ^ (-1020 : ℤ) ≤ |val x| ∧ |val x| ≤ 1 / 2 ^ 40 := by
  change ¬ (absW x).toNat < 0x0030000000000000 at hl
  change (absW x).toNat < 0x3d70000000000000 at ht
  rw [sp64_absW] at hl ht
  have lo := (le_abs_of_word hx (T := 3) (by decide) (by omega)).1
  have hi := abs_lt_of_word hx (T := 983) (by decide) (by omega)
  norm_num at lo hi ⊢
  exact ⟨lo, hi.le⟩

theorem asinhTiny_runM (m : Mode) (x : Binary64) :
    asinhTiny.runM m x = if alt64Cond wCraTiny x then subStepM m false x else
      asinhCr.runM m x := by
  have eq := withTiny_runM wCraTiny false ⟨"", craOddIR craAsinhP⟩ m x
  change (oddTiny false craAsinhP).evalM m _ _ = _ at eq
  unfold asinhTiny asinhCr asmCrFn Fn1D.runM asmCrIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, eq]
  by_cases ht : alt64Cond wCraTiny x
  · have hs : alt64Cond wCraSmall x := lt_trans ht (by decide)
    unfold alt64Cond at hs
    rw [ite_eq_left ht, ite_eq_left hs, ite_eq_left ht]
  · rw [ite_eq_right ht, ite_eq_right ht]
    rfl

def asinhAltDir : AltDir64 where
  func := "asinh"
  F := .mk Real.arsinh
  alt := asinhTiny
  lo := 0x0030000000000000#64
  bound := wCraHuge
  anyMode := fun m hm x hx hlo hb => by
    rw [asinhTiny_runM, Erased.out_mk]
    split_ifs with h
    · obtain ⟨lo, hi⟩ := tiny_bound hx hlo h
      have h0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos (-1020)).trans_le lo)
      have b : |val x| ≤ 19 / 16 / 2 ^ 26 := hi.trans (by norm_num)
      obtain ⟨side, c⟩ := NF.asinh_near_x h0 b
      exact .inr (subStepM_isRound hm hx lo (hi.trans (by norm_num)) (by simpa using side) c)
    · rw [asinhCr, asmCrFn_runM]
      exact asm_cr64 m hx h hb
  theorem_ := "In the directed modes mathri_asinh_cr returns the correctly rounded value or NaN \
    for 2^-1020 <= |x| < 2^1021."

def acoshAltDir : AltDir64 where
  func := "acosh"
  F := .mk Real.arcosh
  alt := acoshCr
  lo := wCraOne
  bound := wCraHuge
  anyMode := fun m _ x hx hlo hb => by
    rw [acoshCr, acmCrFn_runM, Erased.out_mk]
    exact acm_cr64 m hx hlo hb
  theorem_ := "In the directed modes mathri_acosh_cr returns the correctly rounded value or NaN \
    for 1 + 2^-16 <= x < 2^1021."

theorem atanhTiny_runM (m : Mode) (x : Binary64) :
    atanhTiny.runM m x = if alt64Cond wCraTiny x then subStepM m true x else
      atanhCr.runM m x := by
  have eq := withTiny_runM wCraTiny true ⟨"", craOddIR craAtanhP⟩ m x
  change (oddTiny true craAtanhP).evalM m _ _ = _ at eq
  unfold atanhTiny atanhCr atmCrFn Fn1D.runM atmCrIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, eq]
  by_cases ht : alt64Cond wCraTiny x
  · have hs : alt64Cond wCraSmall x := lt_trans ht (by decide)
    unfold alt64Cond at hs
    rw [ite_eq_left ht, ite_eq_left hs, ite_eq_left ht]
  · rw [ite_eq_right ht, ite_eq_right ht]
    rfl

def atanhAltDir : AltDir64 where
  func := "atanh"
  F := .mk Real.artanh
  alt := atanhTiny
  lo := 0x0030000000000000#64
  bound := wCraUnit
  anyMode := fun m hm x hx hlo hb => by
    rw [atanhTiny_runM, Erased.out_mk]
    split_ifs with h
    · obtain ⟨lo, hi⟩ := tiny_bound hx hlo h
      have h0 : val x ≠ 0 := abs_pos.1 ((two_zpow_pos (-1020)).trans_le lo)
      have b : |val x| ≤ 3 / 2 / 2 ^ 27 := hi.trans (by norm_num)
      obtain ⟨side, c⟩ := NF.atanh_near_x h0 b
      exact .inr (subStepM_isRound hm hx lo (hi.trans (by norm_num)) (by simpa using side) c)
    · rw [atanhCr, atmCrFn_runM]
      exact atm_cr64 m hm hx h hb
  theorem_ := "In the directed modes mathri_atanh_cr returns the correctly rounded value or NaN \
    for 2^-1020 <= |x| < 1."

end Mathri.Asinh.F64.AnyMode.CrInst
