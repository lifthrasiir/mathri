/-
`pownf` on `|n| ≥ 2^53`, where `(double)n` is inexact: there `|x|^n` is out of binary32's range
unless `|x| = 1`, and the core says so on the rounded exponent (`pwMag_big`).

A positive binary32 other than `1` is at least `1 + 2^-23` or at most `1 - 2^-24` (`near_one`), so
`|log2 |x|| ≥ 2^-24` (`logb_far`) and `|n·log2 |x|| ≥ 2^29`. The rounded exponent `Y = RN(n)` keeps the
sign of `n` and `|Y| ≥ 2^53`: `t ≈ Y·log2 |x|` is then far outside `[-151, 128)`, on the side of
`n·log2 |x|`.
-/
module

public import Mathri.Pow.F32.Kernel
public import Mathri.Pow.F32.Shell

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E2Words)

set_option exponentiation.threshold 2000

set_option maxRecDepth 8000 in
/-- The binary32 neighbours of `1`. -/
private theorem near_one {x : Binary32} (hf : F32.Fin32 x) (h0 : 0 < F32.val x) (h1 : F32.val x ≠ 1) :
    1 + 1 / 2 ^ 23 ≤ F32.val x ∨ F32.val x ≤ 1 - 1 / 2 ^ 24 := by
  have hB := pos_word hf h0
  by_cases he : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · right
    have := F32.abs_val_lt_of_word32 (x := x) (by omega)
    rw [abs_of_pos h0] at this
    have h2 : (2 : ℝ) ^ (-126 : ℤ) ≤ 1 - 1 / 2 ^ 24 := by norm_num
    exact (this.trans_le h2).le
  have hv := F32.val_of_word x hf he
  rw [ite_eq_right (by omega), one_mul] at hv
  set f := ExecFloat.Binary.toNatBits x % 2 ^ 23 with hfd
  set be := ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 with hbe
  have hf23 : f < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  rcases lt_trichotomy be 127 with hl | hq | hg
  · right
    have h2 : (2 : ℝ) ^ ((be : ℤ) - 150) ≤ 2 ^ (-24 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hM : ((2 ^ 23 + f : ℕ) : ℝ) ≤ 2 ^ 24 - 1 := by
      have : 2 ^ 23 + f + 1 ≤ 2 ^ 24 := by omega
      have : ((2 ^ 23 + f : ℕ) : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast this
      linarith
    have := mul_le_mul hM h2 (by positivity) (by norm_num)
    rw [hv]
    refine this.trans (le_of_eq ?_)
    norm_num
  · left
    rw [hv, hq]
    have hf1 : 1 ≤ f := by
      by_contra hc
      have : f = 0 := by omega
      apply h1; rw [hv, hq, this]; norm_num
    have : ((2 ^ 23 + 1 : ℕ) : ℝ) ≤ ((2 ^ 23 + f : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h2 : (2 : ℝ) ^ (((127 : ℕ) : ℤ) - 150) = 1 / 2 ^ 23 := by norm_num
    rw [h2]
    have e : (1 : ℝ) + 1 / 2 ^ 23 = ((2 ^ 23 + 1 : ℕ) : ℝ) * (1 / 2 ^ 23) := by norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right this (by norm_num)
  · left
    have h2 : (2 : ℝ) ^ (-22 : ℤ) ≤ 2 ^ ((be : ℤ) - 150) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hM : (2 : ℝ) ^ 23 ≤ ((2 ^ 23 + f : ℕ) : ℝ) := by
      have : 2 ^ 23 ≤ 2 ^ 23 + f := by omega
      exact_mod_cast this
    have := mul_le_mul hM h2 (by norm_num) (by positivity)
    rw [hv]
    refine le_trans ?_ this
    norm_num

/-- `|log2 x| ≥ 2^-24` on a positive binary32 other than `1`. -/
private theorem logb_far {x : Binary32} (hf : F32.Fin32 x) (h0 : 0 < F32.val x) (h1 : F32.val x ≠ 1) :
    1 / 2 ^ 24 ≤ |Real.logb 2 (F32.val x)| := by
  have hl2 := Mathri.Real.log2_pos
  have hl2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  set X := F32.val x
  rcases near_one hf h0 h1 with h | h
  · have hlog := Real.one_sub_inv_le_log_of_pos h0
    have hX1 : 0 < X - 1 := by linarith
    have hinv : 1 - X⁻¹ ≥ 1 / 2 ^ 24 := by
      rw [ge_iff_le, show 1 - X⁻¹ = (X - 1) / X by field_simp, le_div_iff₀ h0]
      nlinarith only [h]
    have hpos : 0 < Real.log X := by linarith
    rw [Real.logb, abs_of_pos (div_pos hpos hl2), le_div_iff₀ hl2]
    nlinarith only [hl2, hl2', hpos, hinv, hlog]
  · have hlog := Real.log_le_sub_one_of_pos h0
    have hneg : Real.log X < 0 := by linarith
    rw [Real.logb, abs_of_neg (div_neg_of_neg_of_pos hneg hl2), ← neg_div, le_div_iff₀ hl2]
    nlinarith only [hl2, hl2', hneg, hlog, h]

/-- The signs and sizes of `Y·ℓ` and `n·ℓ`. -/
private theorem big_sign {n Y ℓ : ℝ} (hn : 2 ^ 53 ≤ |n|) (hY1 : 2 ^ 53 ≤ n → 2 ^ 53 ≤ Y)
    (hY2 : n ≤ -2 ^ 53 → Y ≤ -2 ^ 53) (hℓ : 1 / 2 ^ 24 ≤ |ℓ|) :
    2 ^ 29 ≤ |Y * ℓ| ∧ (Y * ℓ < 0 → n * ℓ ≤ -2 ^ 29) ∧ (0 < Y * ℓ → 2 ^ 29 ≤ n * ℓ) := by
  rcases le_or_gt 0 n with hn0 | hn0
  · rw [abs_of_nonneg hn0] at hn
    have hY := hY1 hn
    rcases le_or_gt 0 ℓ with hl | hl
    · rw [abs_of_nonneg hl] at hℓ
      have h1 : 2 ^ 53 * (1 / 2 ^ 24) ≤ Y * ℓ := mul_le_mul hY hℓ (by norm_num) (by linarith)
      have h2 : 2 ^ 53 * (1 / 2 ^ 24) ≤ n * ℓ := mul_le_mul hn hℓ (by norm_num) hn0
      refine ⟨by rw [abs_of_nonneg (by linarith)]; linarith, fun h => by linarith, fun _ => by linarith⟩
    · rw [abs_of_neg hl] at hℓ
      have h1 : 2 ^ 53 * (1 / 2 ^ 24) ≤ Y * -ℓ := mul_le_mul hY hℓ (by norm_num) (by linarith)
      have h2 : 2 ^ 53 * (1 / 2 ^ 24) ≤ n * -ℓ := mul_le_mul hn hℓ (by norm_num) hn0
      refine ⟨by rw [abs_of_neg (by linarith)]; linarith, fun _ => by linarith, fun h => by linarith⟩
  · rw [abs_of_neg hn0] at hn
    have hY := hY2 (by linarith)
    rcases le_or_gt 0 ℓ with hl | hl
    · rw [abs_of_nonneg hl] at hℓ
      have h1 : 2 ^ 53 * (1 / 2 ^ 24) ≤ -Y * ℓ := mul_le_mul (by linarith) hℓ (by norm_num) (by linarith)
      have h2 : 2 ^ 53 * (1 / 2 ^ 24) ≤ -n * ℓ := mul_le_mul hn hℓ (by norm_num) (by linarith)
      refine ⟨by rw [abs_of_neg (by linarith)]; linarith, fun _ => by linarith, fun h => by linarith⟩
    · rw [abs_of_neg hl] at hℓ
      have h1 : 2 ^ 53 * (1 / 2 ^ 24) ≤ -Y * -ℓ := mul_le_mul (by linarith) hℓ (by norm_num) (by linarith)
      have h2 : 2 ^ 53 * (1 / 2 ^ 24) ≤ -n * -ℓ := mul_le_mul hn hℓ (by norm_num) (by linarith)
      refine ⟨by rw [abs_of_nonneg (by linarith)]; linarith, fun h => by linarith, fun _ => by linarith⟩

set_option maxRecDepth 8000 in
/-- `RN(n)` keeps `n`'s sign, at least `2^53` in magnitude, and at most `2^63`. -/
theorem cvt_big (n : BitVec 64) :
    (2 ^ 53 ≤ (n.toInt : ℝ) → 2 ^ 53 ≤ val (cvt64F n)) ∧
      ((n.toInt : ℝ) ≤ -2 ^ 53 → val (cvt64F n) ≤ -2 ^ 53) ∧ |val (cvt64F n)| ≤ 2 ^ 63 := by
  obtain ⟨-, hv⟩ := cvt64_spec n
  rw [hv]
  have g1 : Model.roundAt fmt ((2 : ℝ) ^ 53) = 2 ^ 53 := by
    have := roundAt_int_mul 1 53 (by norm_num) (by norm_num)
    simpa using this
  have g2 : Model.roundAt fmt (-(2 : ℝ) ^ 53) = -2 ^ 53 := by
    have := roundAt_int_mul (-1) 53 (by norm_num) (by norm_num)
    simpa using this
  have g3 : Model.roundAt fmt ((2 : ℝ) ^ 63) = 2 ^ 63 := by
    have := roundAt_int_mul 1 63 (by norm_num) (by norm_num)
    simpa using this
  have g4 : Model.roundAt fmt (-(2 : ℝ) ^ 63) = -2 ^ 63 := by
    have := roundAt_int_mul (-1) 63 (by norm_num) (by norm_num)
    simpa using this
  have hlo : (-(2 : ℝ) ^ 63) ≤ n.toInt := by
    have := BitVec.le_toInt n; push_cast at this ⊢; exact_mod_cast this
  have hhi : (n.toInt : ℝ) ≤ 2 ^ 63 := by
    have := BitVec.toInt_lt (x := n); push_cast at this ⊢
    have : (n.toInt : ℝ) < 2 ^ 63 := by exact_mod_cast this
    linarith
  refine ⟨fun h => g1 ▸ Model.roundAt_mono fmt h, fun h => g2 ▸ Model.roundAt_mono fmt h, ?_⟩
  rw [abs_le]
  exact ⟨g4 ▸ Model.roundAt_mono fmt hlo, g3 ▸ Model.roundAt_mono fmt hhi⟩

end Mathri.Pow

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp2 (E2Words)

/-- **The core on `|n| ≥ 2^53`**, for `|x| ≠ 1`, with any tail: `+0` where `|x|^n < 2^-150`, `+∞`
where `|x|^n ≥ 2^128`. -/
theorem pwMag_big {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) (E : E2Words)
    (tl : Binary64 → Binary64 → BitVec 32 → BitVec 32) {ax : BitVec 32}
    (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax)) (hx1 : F32.val (ofW32 ax) ≠ 1)
    {n : BitVec 64} (hn : 2 ^ 53 ≤ |(n.toInt : ℝ)|) :
    (pwMag (Mathri.Log2.l2KerF W) E tl ax (cvt64F n) = 0#32 ∧
        F32.val (ofW32 ax) ^ n.toInt < 2 ^ (-150 : ℤ)) ∨
      (pwMag (Mathri.Log2.l2KerF W) E tl ax (cvt64F n) = 0x7f800000#32 ∧
        2 ^ (128 : ℤ) ≤ F32.val (ofW32 ax) ^ n.toInt) := by
  obtain ⟨hcf, -⟩ := cvt64_spec n
  obtain ⟨hY1, hY2, hY63⟩ := cvt_big n
  have hy : |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) := hY63.trans (by norm_num)
  obtain ⟨htf, hmid, hlo, hhi⟩ := pwT_spec hL hxf hx0 hcf hy
  have hℓ := logb_far hxf hx0 hx1
  obtain ⟨hbig, hneg, hpos⟩ := big_sign hn hY1 hY2 hℓ
  have hXn : F32.val (ofW32 ax) ^ n.toInt = (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (F32.val (ofW32 ax))) := by
    rw [← Real.rpow_intCast, rpow_eq_two_rpow hx0]
  rw [hXn]
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  unfold pwMag
  simp only []
  generalize pwT (Mathri.Log2.l2KerF W) ax (cvt64F n) = t at htf hmid hlo hhi ⊢
  generalize val (cvt64F n) * Real.logb 2 (F32.val (ofW32 ax)) = Yℓ at hmid hlo hhi hbig hneg hpos
  generalize (n.toInt : ℝ) * Real.logb 2 (F32.val (ofW32 ax)) = nℓ at hneg hpos ⊢
  by_cases h1 : t < f64w wM151
  · have h1' : val t < -151 := by rw [lt_iff htf hM151f, hM151] at h1; exact h1
    left
    simp only [decide_eq_true h1, ite_true, true_and]
    have := hneg (by linarith only [hlo h1'])
    calc (2 : ℝ) ^ nℓ < 2 ^ ((-150 : ℤ) : ℝ) := Mathri.Real.two_rpow_lt (by push_cast; linarith only [this])
      _ = 2 ^ (-150 : ℤ) := Mathri.Real.two_rpow_int _
  · have h1' : -151 ≤ val t := by rw [lt_iff htf hM151f, hM151] at h1; exact not_lt.1 h1
    simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
    by_cases h2 : t < f64w w128
    · exfalso
      have h2' : val t < 128 := by rw [lt_iff htf h128f, h128] at h2; exact h2
      have hm := hmid h1' h2'
      have hs := abs_sub_abs_le_abs_sub Yℓ (val t)
      rw [abs_sub_comm] at hs
      have ht : |val t| ≤ 151 := abs_le.2 ⟨by linarith only [h1'], by linarith only [h2']⟩
      linarith only [hm, hs, ht, hbig]
    · have h2' : 128 ≤ val t := by rw [lt_iff htf h128f, h128] at h2; exact not_lt.1 h2
      right
      simp only [decide_eq_false h2, Bool.false_eq_true, ite_false, true_and]
      have := hpos (by linarith only [hhi h2'])
      calc (2 : ℝ) ^ (128 : ℤ) = 2 ^ ((128 : ℤ) : ℝ) := (Mathri.Real.two_rpow_int _).symm
        _ ≤ 2 ^ nℓ := Mathri.Real.two_rpow_le (by push_cast; linarith only [this])

end Mathri.Pow
