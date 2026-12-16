/-
The faithful binary32 powers with FMA: `powf`, `pownf` and `powrf` within an ulp of the exact
power, with no axiom (`powfQ_p0`, `pownfQ_p0`, `powrfQ_p0`). The fast path is the shell's own
branch (`powfQG_eq` and the like); `pownf` on `|n| ≥ 2^53` goes through `pqMag_big`.

`near_one`, `logb_far` and `big_sign` copy the private lemmas of `Mathri.Pow.F32.PownBig`, and the
`close32_…` lemmas those of `Mathri.Pow.F32.P0.Spec`.
-/
module

public import Mathri.Pow.F32.P0.Mag
public import Mathri.Pow.F32.ShellN
public import Mathri.Pow.F32.ShellR
import Mathri.Pow.F32.PownBig
import Mathri.Pow.F32.P0.Spec
import Mathri.Pow.F32.Kernel
import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

private theorem max32_eq'' : max32 = 340282346638528859811704183484516925440 := by
  rw [max32_def]; norm_num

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


/-- **The core on `|n| ≥ 2^53`**, for `|x| ≠ 1`, with any tail: `+0` where `|x|^n < 2^-150`, `+∞`
where `|x|^n ≥ 2^128`. -/
theorem pqMag_big {c1 c2 c3 c4 : ℚ} (hL : PqLInst c1 c2 c3 c4) {ax : BitVec 32}
    (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax)) (hx1 : F32.val (ofW32 ax) ≠ 1)
    {n : BitVec 64} (hn : 2 ^ 53 ≤ |(n.toInt : ℝ)|) :
    (pqMag ax (cvt64F n) = 0#32 ∧
        F32.val (ofW32 ax) ^ n.toInt < 2 ^ (-150 : ℤ)) ∨
      (pqMag ax (cvt64F n) = 0x7f800000#32 ∧
        2 ^ (128 : ℤ) ≤ F32.val (ofW32 ax) ^ n.toInt) := by
  obtain ⟨hcf, -⟩ := cvt64_spec n
  obtain ⟨hY1, hY2, hY63⟩ := cvt_big n
  have hy : |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) := hY63.trans (by norm_num)
  obtain ⟨htf, hmid, hlo, hhi⟩ := pqT_spec hL hxf hx0 hcf hy
  have hℓ := logb_far hxf hx0 hx1
  obtain ⟨hbig, hneg, hpos⟩ := big_sign hn hY1 hY2 hℓ
  have hXn : F32.val (ofW32 ax) ^ n.toInt = (2 : ℝ) ^ ((n.toInt : ℝ) * Real.logb 2 (F32.val (ofW32 ax))) := by
    rw [← Real.rpow_intCast, rpow_eq_two_rpow hx0]
  rw [hXn]
  obtain ⟨hM151f, hM151⟩ := wM151_spec
  obtain ⟨h128f, h128⟩ := w128_spec
  unfold pqMag
  simp only []
  generalize cvt64F n * pqLog (ofW32 ax) = t at htf hmid hlo hhi ⊢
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

/-! ## Signs and the exact `1` -/

private theorem ulp32_neg (v : ℝ) : F32.ulp (-v) = F32.ulp v := by
  unfold F32.ulp Model.ulpAt
  rw [← FloatLib.Floats.Formats.Flocq.ulp_abs, abs_neg, FloatLib.Floats.Formats.Flocq.ulp_abs]

private theorem close32_one : Close32 (ExecFloat.Binary.ofNatBits 0x3f800000) 1 0 := by
  have h := of_toRat32' (v := (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)) (q := 1)
    (by decide +kernel)
  refine Or.inl ⟨h.1, ?_⟩
  rw [h.2, Rat.cast_one, sub_self, abs_zero]
  have := F32.ulp_ge 1
  positivity

private theorem close32_neg {m : BitVec 32} {r : ℝ} {p : ℤ} (hm : m.toNat < 2 ^ 31) (hr0 : r ≠ 0)
    (h : Close32 (ofW32 m) r p) : Close32 (ofW32 (m ||| 0x80000000#32)) (-r) p := by
  rw [ofW32_or_sign hm]
  rcases h with ⟨hf, hb⟩ | ⟨hi, hb⟩
  · refine Or.inl ⟨F32.neg_fin hf, ?_⟩
    rw [F32.val_neg hf, ulp32_neg, show -F32.val (ofW32 m) - -r = -(F32.val (ofW32 m) - r) by ring,
      abs_neg]
    exact hb
  · have hr : 0 < r := by
      rcases lt_or_gt_of_ne hr0 with h | h
      · exfalso
        have := congrArg ExecFloat.Binary.toNatBits hi
        rw [toNatBits_ofW32] at this
        unfold infOf32 at this
        rw [ite_eq_left h] at this
        have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xff800000 : Binary32) = 0xff800000 :=
          by decide
        omega
      · exact h
    refine Or.inr ⟨?_, by rw [abs_neg, ulp32_neg]; exact hb⟩
    rw [hi]
    unfold infOf32
    rw [ite_eq_right (not_lt.2 hr.le), ite_eq_left (by linarith)]
    decide

set_option maxRecDepth 8000 in
private theorem close32_zero {R : ℝ} (h0 : 0 < R) (h : R < 2 ^ (-150 : ℤ)) : Close32 (ofW32 0#32) R 0 := by
  refine Or.inl ⟨zero_w32.1, ?_⟩
  obtain ⟨c, hc, huc, -, -⟩ := F32.ulp_spec R
  rw [zero_w32.2, zero_sub, abs_neg, abs_of_pos h0, zpow_zero, one_mul, huc]
  calc R ≤ 2 ^ (-150 : ℤ) := h.le
    _ ≤ 2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc

set_option maxRecDepth 8000 in
private theorem close32_inf {R : ℝ} (h : 2 ^ (128 : ℤ) ≤ R) : Close32 (ofW32 0x7f800000#32) R 0 := by
  have h0 : 0 < R := lt_of_lt_of_le (by positivity) h
  refine Or.inr ⟨by unfold infOf32; rw [ite_eq_right (not_lt.2 h0.le)]; rfl, ?_⟩
  have hu := F32.ulp_ge R
  rw [abs_of_pos h0, max32_eq'', zpow_zero, one_mul]
  have : (0 : ℝ) ≤ F32.ulp R := le_trans (by positivity) hu
  have h2 : (2 : ℝ) ^ (128 : ℤ) = 340282366920938463463374607431768211456 := by norm_num
  rw [h2] at h
  linarith

set_option maxRecDepth 8000 in
/-- The faithful core on the exponent `(double)n`, against `|x|^n`. -/
private theorem pqnMag_p0 {c1 c2 c3 c4 e1 e2 e3 : ℚ} (hL : PqLInst c1 c2 c3 c4)
    (hE : PqEInst e1 e2 e3) {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax))
    (hx0 : 0 < F32.val (ofW32 ax)) (n : BitVec 64) :
    (pqMag ax (cvt64F n)).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (pqMag ax (cvt64F n)))
        (F32.val (ofW32 ax) ^ n.toInt) 0 := by
  obtain ⟨hcf, hcv⟩ := cvt64_spec n
  obtain ⟨-, -, hY63⟩ := cvt_big n
  have hy : |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) := hY63.trans (by norm_num)
  by_cases hs : |n.toInt| < 2 ^ 53
  · have hY : val (cvt64F n) = (n.toInt : ℝ) := by rw [hcv]; exact roundAt_of_onGrid (onGrid_int _ hs)
    have := pqMag_p0 hL hE hxf hx0 hcf hy
    rwa [hY, Real.rpow_intCast] at this
  · by_cases hx1 : F32.val (ofW32 ax) = 1
    · have := pqMag_p0 hL hE hxf hx0 hcf hy
      rwa [hx1, Real.one_rpow, ← one_zpow (α := ℝ) n.toInt, ← hx1] at this
    · have hn : 2 ^ 53 ≤ |(n.toInt : ℝ)| := by
        have : (2 : ℤ) ^ 53 ≤ |n.toInt| := not_lt.1 hs
        exact_mod_cast this
      rcases pqMag_big hL hxf hx0 hx1 hn with ⟨hm, hr⟩ | ⟨hm, hr⟩
      · rw [hm]
        exact ⟨by norm_num, close32_zero (zpow_pos hx0 _) hr⟩
      · rw [hm]
        exact ⟨by norm_num, close32_inf hr⟩

/-- **`powf` within an ulp**, with no axiom. -/
theorem powfQ_p0 {c1 c2 c3 c4 e1 e2 e3 : ℚ} (hL : PqLInst c1 c2 c3 c4) (hE : PqEInst e1 e2 e3) :
    PowSpec32 (powfQG pqMag) 0 := by
  rw [powfQG_eq]
  refine ⟨fun x y hd => ?_, powfG_ends _⟩
  refine (powfG_dom _ (fun z r => r ≠ 0 ∧ Close32 z r 0) ⟨one_ne_zero, close32_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close32_neg hm h.1 h.2⟩)
    (fun ax y h1 h2 h3 _ => ?_) hd).2
  obtain ⟨hyd, hydv⟩ := ext_spec h3
  obtain ⟨hm, hc⟩ := pqMag_p0 hL hE h1 h2 hyd (by rw [hydv]; exact abs_le_128 h3)
  rw [hydv] at hc
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

/-- **`pownf` within an ulp**, with no axiom. -/
theorem pownfQ_p0 {c1 c2 c3 c4 e1 e2 e3 : ℚ} (hL : PqLInst c1 c2 c3 c4) (hE : PqEInst e1 e2 e3) :
    PownSpec32 (pownfQG pqMag) 0 := by
  rw [pownfQG_eq]
  refine ⟨fun x n hxf hx0 => ?_, pownfG_ends _⟩
  refine (pownfG_dom _ (fun z r => r ≠ 0 ∧ Close32 z r 0) ⟨one_ne_zero, close32_one⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close32_neg hm h.1 h.2⟩)
    (fun _ ax h1 h2 => ?_) hxf hx0).2
  obtain ⟨hm, hc⟩ := pqnMag_p0 hL hE h1 h2 n
  exact ⟨hm, (zpow_pos h2 _).ne', hc⟩

/-- **`powrf` within an ulp**, with no axiom. -/
theorem powrfQ_p0 {c1 c2 c3 c4 e1 e2 e3 : ℚ} (hL : PqLInst c1 c2 c3 c4) (hE : PqEInst e1 e2 e3) :
    PowrSpec32 (powrfQG pqMag) 0 := by
  rw [powrfQG_eq]
  exact ⟨fun _ _ hd => powrfG_dom _ (fun z r => Close32 z r 0) close32_one
    (fun _ y h1 h2 h3 _ => by
      obtain ⟨hyd, hydv⟩ := ext_spec h3
      have := (pqMag_p0 hL hE h1 h2 hyd (by rw [hydv]; exact abs_le_128 h3)).2
      rwa [hydv] at this) hd, powrfG_ends _⟩

end Mathri.Pow
