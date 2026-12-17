/-
**The accurate paths of the correctly rounded binary64 `expm1` keep their promise** (axiom
`Mathri.TMD.expm1_tmd`): on a finite `x`, the series for `2^-54 ≤ |x| < 1/16` (`emAccSPath_spec`),
the difference of `exp` for `1/16 ≤ x ≤ (1024 - 2^-45)·log 2` (`emAccPPath_spec`) and for
`-0x1.2b708872320e2p+5 < x ≤ -1/16` (`emAccNPath_spec`) are finite and hold `RN(e^x - 1)`.

Each lies within `2^-118·|e^x - 1|` of `|e^x - 1|` before the rounding, and the axiom rounds it.
The two differences run on `exp`'s reduction of `x` (`Mathri.Exp.ae64Red_spec_abs`), with
`X = x/log 2`, so `2^X = e^x`.
-/
module

public import Mathri.Expm1.F64.CR.LinAcc
public import Mathri.Expm1.F64.CR.TMD
public import Mathri.Expm1.F64.Shell
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Atan.F64.CR.AccOut
import Mathri.Exp.F64.CR.AccRed
import Mathri.Real.Exp
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Atan (aF arcA arcS arcOut)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The axiom, as the accurate paths use it. -/
private theorem em_tmd {x : Binary64} (hx : Fin64 x) (ha : 1 / 2 ^ 54 ≤ |val x|) (hlo : -emLoT < val x)
    (hhi : val x < 1024 * Real.log 2) :
    Model.roundAt fmt (Real.exp (val x) - 1 - |Real.exp (val x) - 1| / 2 ^ 118) =
      Model.roundAt fmt (Real.exp (val x) - 1 + |Real.exp (val x) - 1| / 2 ^ 118) :=
  Mathri.TMD.expm1_tmd x hx ha (by unfold emLoT at hlo; exact hlo) hhi

/-- `σ·RN(v)` is `RN(E)` when `σE = |E|` and `v` is within the axiom's width of `|E|`. -/
private theorem em_round_sgn {E v : ℝ} (s : Bool) (hs : (if s then -1 else 1) * E = |E|)
    (htmd : Model.roundAt fmt (E - |E| / 2 ^ 118) = Model.roundAt fmt (E + |E| / 2 ^ 118))
    (hv : abs (v - |E|) ≤ |E| / 2 ^ 118) :
    (if s then -1 else 1) * Model.roundAt fmt v = Model.roundAt fmt E := by
  have hB : 0 ≤ |E| / 2 ^ 118 := by positivity
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hs ⊢
    rw [← hs] at htmd hv
    exact round_eq_of_tmd64 (by rw [hs]; positivity) htmd hv
  · simp only [↓reduceIte, neg_one_mul] at hs ⊢
    rw [← Model.roundAt_neg_nearest]
    refine round_eq_of_tmd64 hB htmd ?_
    rw [show -v - E = -(v - -E) by ring, abs_neg, hs]; exact hv

set_option maxRecDepth 100000 in
/-- **The accurate path on `2^-54 ≤ |x| < 1/16`.** -/
theorem emAccSPath_spec {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 54 ≤ |val x|)
    (ha1 : |val x| < 1 / 16) :
    Fin64 (emAccSF (wordOf x)) ∧ val (emAccSF (wordOf x)) = Model.roundAt fmt (Real.exp (val x) - 1) := by
  have hL := Mathri.Real.log2_pos
  obtain ⟨-, -, -, -, hA, hsgn⟩ := Mathri.Atan.arc_word hx (by linarith only [ha0])
  set w := ExecFloat.Binary.toNatBits x with hwd
  obtain ⟨hX, hY, hV1, hV2, herr⟩ := emSV_real hA ha0 ha1
  rw [← hsgn] at herr
  have ha8 : arcA w * 8 ≤ aF := by
    have : (arcA w : ℝ) * 8 ≤ 2 ^ 190 := by rw [hA]; nlinarith only [ha1]
    have : ((arcA w * 8 : ℕ) : ℝ) ≤ ((aF : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; simp only [aF, Nat.cast_pow, Nat.cast_ofNat]; linarith only [this]
    exact_mod_cast this
  have hok : EmSOK w := ⟨toNatBits_lt64 x, ha8, hX, hY, hV1, hV2⟩
  have hev : emAccSF (wordOf x) = ExecFloat.Binary.ofNatBits (emAccSW w) := emAccSF_eval hok
  obtain ⟨fo, vo⟩ := Mathri.Atan.arcOut_spec hV1 hV2 (arcS w)
  rw [hev]
  refine ⟨fo, ?_⟩
  rw [show emAccSW w = arcOut (emSV w) (arcS w) from rfl, vo]
  have hs : (if arcS w then -1 else 1) * (Real.exp (val x) - 1) = |Real.exp (val x) - 1| := by
    have hb := Real.abs_exp_sub_one_sub_id_le (x := val x) (by linarith only [ha1, abs_nonneg (val x)])
    have hb' := abs_le.1 hb
    have hsq : val x ^ 2 ≤ |val x| / 16 := by
      rw [← sq_abs]; nlinarith only [ha1, abs_nonneg (val x)]
    have hp : 0 < |val x| := lt_of_lt_of_le (by norm_num) ha0
    by_cases h : arcS w = true
    · rw [h] at hsgn ⊢
      simp only [↓reduceIte, neg_one_mul] at hsgn ⊢
      rw [abs_of_neg (by linarith only [hb'.2, hsgn, hsq, hp])]
    · rw [Bool.eq_false_iff.2 h] at hsgn ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hsgn ⊢
      rw [abs_of_pos (by linarith only [hb'.1, hsgn, hsq, hp])]
  exact em_round_sgn (arcS w) hs
    (em_tmd hx ha0 (by have : (1 : ℝ) < emLoT := by unfold emLoT; norm_num
                       linarith only [ha1, neg_abs_le (val x), this])
      (by have := Real.log_two_gt_d9; linarith only [ha1, le_abs_self (val x), this])) herr

/-- `|x| < 1075·log 2` and `log 2 < 1`, from the exp path's range. -/
private theorem em_range {x : ℝ} (hlo : -emLoT < x) (hhi : x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2) :
    |x| < 1075 * Real.log 2 := by
  have h1 := Real.log_two_gt_d9
  have h2 : emLoT < 1075 * Real.log 2 := by unfold emLoT; norm_num; linarith only [h1]
  rw [abs_lt]; constructor <;> nlinarith only [hlo, hhi, h1, h2]

set_option maxRecDepth 100000 in
/-- **The accurate path on `[1/16, (1024 - 2^-45)·log 2]`.** -/
theorem emAccPPath_spec {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) {x : Binary64} (hx : Fin64 x) (ha : 1 / 16 ≤ val x)
    (hhi : val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2) :
    Fin64 (emAccPF I D (wordOf x)) ∧
      val (emAccPF I D (wordOf x)) = Model.roundAt fmt (Real.exp (val x) - 1) := by
  have hL0 := Mathri.Real.log2_pos
  have hL1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have hT : (0 : ℝ) < emLoT := by unfold emLoT; norm_num
  have hp : 0 < val x := lt_of_lt_of_le (by norm_num) ha
  have habs : |val x| = val x := abs_of_pos hp
  set W := ExecFloat.Binary.toNatBits x with hWd
  set X := val x / Real.log 2 with hXd
  have hX1 : X ≤ 1024 - 1 / 2 ^ 45 := by rw [hXd, div_le_iff₀ hL0]; exact hhi
  have hX0 : 1 / 2 ^ 26 ≤ X := by
    rw [hXd, le_div_iff₀ hL0]; nlinarith only [ha, hL1, hL0]
  have hEX : Real.exp (val x) = (2 : ℝ) ^ X := Mathri.Real.exp_eq_two_rpow _
  have hX2 : 17 / 16 ≤ (2 : ℝ) ^ X := by
    rw [← hEX]; have := Real.add_one_le_exp (val x); linarith only [this, ha]
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae64Red_spec_abs hI hx (em_range (by linarith only [hp, hT]) hhi)
    (by rw [habs]; linarith only [ha])
  have htmd := em_tmd hx (by rw [habs]; linarith only [ha]) (by linarith only [hp, hT])
    (by nlinarith only [hhi, hL0])
  rw [hEX, abs_of_pos (by linarith only [hX2])] at htmd
  obtain ⟨hip1, -, hY, hD1, hD2, hfin, hval⟩ := emAccP_spec hD hY1 hY2 hX0 hX1 hX2 htmd
  have hok : EmPOK I D W := ⟨toNatBits_lt64 x, hE1, hE2, hY, hip1, hD1, hD2⟩
  have hev : emAccPF I D (wordOf x) = ExecFloat.Binary.ofNatBits (emAccPW D (ae64Red I W)) :=
    emAccPF_eval hI hL hok
  rw [hev, hEX]
  exact ⟨hfin, hval⟩

set_option maxRecDepth 100000 in
/-- **The accurate path on `(-0x1.2b708872320e2p+5, -1/16]`.** -/
theorem emAccNPath_spec {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) {x : Binary64} (hx : Fin64 x) (ha : val x ≤ -(1 / 16))
    (hlo : -emLoT < val x) :
    Fin64 (emAccNF I D (wordOf x)) ∧
      val (emAccNF I D (wordOf x)) = Model.roundAt fmt (Real.exp (val x) - 1) := by
  have hL0 := Mathri.Real.log2_pos
  have hL1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have hL2 : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hT : emLoT < 37.5 := by unfold emLoT; norm_num
  have hn : val x < 0 := lt_of_le_of_lt ha (by norm_num)
  have habs : |val x| = -val x := abs_of_neg hn
  set W := ExecFloat.Binary.toNatBits x with hWd
  set X := val x / Real.log 2 with hXd
  have hX1 : X ≤ -(1 / 16) := by
    rw [hXd, div_le_iff₀ hL0]; nlinarith only [ha, hL1, hL0]
  have hX0 : -54.5 ≤ X := by
    rw [hXd, le_div_iff₀ hL0]; nlinarith only [hlo, hT, hL2]
  have hEX : Real.exp (val x) = (2 : ℝ) ^ X := Mathri.Real.exp_eq_two_rpow _
  have hX2 : (2 : ℝ) ^ X ≤ 16 / 17 := by
    rw [← hEX]
    have h1 := Real.add_one_le_exp (-val x)
    have h2 : Real.exp (val x) * Real.exp (-val x) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (val x)
    nlinarith only [h1, h2, h3, ha]
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae64Red_spec_abs hI hx
    (em_range hlo (by nlinarith only [hn, hL0])) (by rw [habs]; linarith only [ha])
  have htmd := em_tmd hx (by rw [habs]; linarith only [ha]) hlo (by nlinarith only [hn, hL0])
  rw [hEX, abs_of_neg (by linarith only [hX2]), neg_sub] at htmd
  obtain ⟨hip1, hip2, hY, hV1, hV2, hfin, hval⟩ := emAccN_spec hD hY1 hY2 hX0 hX1 hX2 htmd
  have hok : EmNOK I D W := ⟨toNatBits_lt64 x, hE1, hE2, hY, hip1, hip2, hV1, hV2⟩
  have hev : emAccNF I D (wordOf x) = ExecFloat.Binary.ofNatBits (emAccNW D (ae64Red I W)) :=
    emAccNF_eval hI hL hok
  rw [hev, hEX]
  exact ⟨hfin, hval⟩

end Mathri.Expm1
