/-
The logarithm of Stirling's series in binary64 (`Mathri.Tgamma.stL`): for `8 ≤ y < 256`, the
binade `y = 2^e·m`, `m ∈ [1, 2)`, by comparisons (`stEP_spec`), then log2's kernel on `m`
(`Mathri.Log2.l64KerN_main`) and `Lh + Ll ≈ e + log2 m` within `38·2^-69` (`stL_spec`).
-/
module

public import Mathri.Tgamma.F64.StirFn
public import Mathri.Log2.F64.Spec
import Mathri.Tgamma.F64.DD
import Mathri.Log2.F64.Red
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst l64KerN l64KerN_main l64Pre w1024 wMinN l64_word)

set_option exponentiation.threshold 2000

private theorem ltd {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    decide (a < b) = true ↔ val a < val b := by
  rw [decide_eq_true_iff]; exact lt_iff ha hb

private theorem dec (w : Nat) (q : ℚ) (h : decodes w q = true) : Fin64 (f64w w) ∧ val (f64w w) = q :=
  of_decodes h

/-- The binade of `y ∈ [8, 256)`: `stE y = e`, `stP y = 2^-e`. -/
theorem stEP_spec {y : Binary64} (fy : Fin64 y) (h1 : 8 ≤ val y) (h2 : val y < 256) :
    ∃ k : ℕ, 3 ≤ k ∧ k ≤ 7 ∧ (2 : ℝ) ^ k ≤ val y ∧ val y < 2 ^ (k + 1) ∧
      Fin64 (stE y) ∧ val (stE y) = k ∧ Fin64 (stP y) ∧ val (stP y) = 1 / 2 ^ k := by
  obtain ⟨f16, v16⟩ := dec w16 16 (by decide +kernel)
  obtain ⟨f32, v32⟩ := dec w32' 32 (by decide +kernel)
  obtain ⟨f64, v64⟩ := dec w64 64 (by decide +kernel)
  obtain ⟨f128, v128⟩ := dec w128 128 (by decide +kernel)
  obtain ⟨f3, v3⟩ := dec w3 3 (by decide +kernel)
  obtain ⟨f4, v4⟩ := dec w4 4 (by decide +kernel)
  obtain ⟨f5, v5⟩ := dec w5 5 (by decide +kernel)
  obtain ⟨f6, v6⟩ := dec w6 6 (by decide +kernel)
  obtain ⟨f7, v7⟩ := dec w7 7 (by decide +kernel)
  obtain ⟨g3, u3⟩ := dec wR3 (1 / 8) (by decide +kernel)
  obtain ⟨g4, u4⟩ := dec wR4 (1 / 16) (by decide +kernel)
  obtain ⟨g5, u5⟩ := dec wR5 (1 / 32) (by decide +kernel)
  obtain ⟨g6, u6⟩ := dec wR6 (1 / 64) (by decide +kernel)
  obtain ⟨g7, u7⟩ := dec wR7 (1 / 128) (by decide +kernel)
  push_cast at v16 v32 v64 v128 v3 v4 v5 v6 v7 u3 u4 u5 u6 u7
  unfold stE stP
  by_cases a16 : val y < 16
  · have c := (ltd fy f16).2 (by rw [v16]; exact a16)
    simp only [c, ↓reduceIte]
    exact ⟨3, le_rfl, by norm_num, by norm_num; linarith only [h1], by norm_num; linarith only [a16],
      f3, by rw [v3]; norm_num, g3, by rw [u3]; norm_num⟩
  have c16 : decide (y < f64w w16) = false := by
    rw [Bool.eq_false_iff]; intro h; exact a16 (by rw [← v16]; exact (ltd fy f16).1 h)
  by_cases a32 : val y < 32
  · have c := (ltd fy f32).2 (by rw [v32]; exact a32)
    simp only [c16, c, ↓reduceIte, Bool.false_eq_true]
    exact ⟨4, by norm_num, by norm_num, by norm_num; linarith only [a16], by norm_num; linarith only [a32],
      f4, by rw [v4]; norm_num, g4, by rw [u4]; norm_num⟩
  have c32 : decide (y < f64w w32') = false := by
    rw [Bool.eq_false_iff]; intro h; exact a32 (by rw [← v32]; exact (ltd fy f32).1 h)
  by_cases a64 : val y < 64
  · have c := (ltd fy f64).2 (by rw [v64]; exact a64)
    simp only [c16, c32, c, ↓reduceIte, Bool.false_eq_true]
    exact ⟨5, by norm_num, by norm_num, by norm_num; linarith only [a32], by norm_num; linarith only [a64],
      f5, by rw [v5]; norm_num, g5, by rw [u5]; norm_num⟩
  have c64 : decide (y < f64w w64) = false := by
    rw [Bool.eq_false_iff]; intro h; exact a64 (by rw [← v64]; exact (ltd fy f64).1 h)
  by_cases a128 : val y < 128
  · have c := (ltd fy f128).2 (by rw [v128]; exact a128)
    simp only [c16, c32, c64, c, ↓reduceIte, Bool.false_eq_true]
    exact ⟨6, by norm_num, by norm_num, by norm_num; linarith only [a64],
      by norm_num; linarith only [a128], f6, by rw [v6]; norm_num, g6, by rw [u6]; norm_num⟩
  have c128 : decide (y < f64w w128) = false := by
    rw [Bool.eq_false_iff]; intro h; exact a128 (by rw [← v128]; exact (ltd fy f128).1 h)
  simp only [c16, c32, c64, c128, ↓reduceIte, Bool.false_eq_true]
  exact ⟨7, by norm_num, le_rfl, by norm_num; linarith only [a128], by norm_num; linarith only [h2],
    f7, by rw [v7]; norm_num, g7, by rw [u7]; norm_num⟩

/-- `m = y·2^-e`, exact. -/
private theorem stM_spec {y P : Binary64} {k : ℕ} (fy : Fin64 y) (fP : Fin64 P)
    (h1 : (2 : ℝ) ^ k ≤ val y) (h2 : val y < 2 ^ (k + 1)) (hP : val P = 1 / 2 ^ k) :
    Fin64 (y * P) ∧ val (y * P) = val y / 2 ^ k := by
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hm1 : 1 ≤ val y / 2 ^ k := by rw [le_div_iff₀ hk0]; linarith only [h1]
  have hm2 : val y / 2 ^ k < 2 := by
    rw [div_lt_iff₀ hk0]; rw [pow_succ] at h2; linarith only [h2]
  have e : val y * val P = val y / 2 ^ k := by rw [hP]; ring
  have hf : Fin64 (y * P) := mul_fin fy fP (by
    rw [e, abs_of_pos (by linarith only [hm1])]
    exact hm2.le.trans (by norm_num))
  refine ⟨hf, ?_⟩
  rw [mul_exact hf ?_, e]
  rw [e]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fy) (k : ℤ) (by
    rw [abs_of_pos (lt_of_lt_of_le hk0 h1), zpow_natCast]; exact h1)
  have hv : val y / 2 ^ k = n * 2 ^ (-52 : ℤ) := by
    rw [hn, ← zpow_natCast, mul_div_assoc, ← zpow_sub₀ (by norm_num)]
    rw [show ((k : ℤ) - 52 - k) = -52 by ring]
  rw [hv]
  refine onGrid_of_int n (-52) ?_ (by norm_num)
  have : |(n : ℝ) * 2 ^ (-52 : ℤ)| < 2 := by
    rw [← hv, abs_of_pos (by linarith only [hm1])]; exact hm2
  rw [abs_mul, abs_of_pos (two_zpow_pos _)] at this
  have h' : |(n : ℝ)| < 2 ^ 53 := by
    have e3 : |(n : ℝ)| = |(n : ℝ)| * 2 ^ (-52 : ℤ) * 2 ^ 52 := by
      rw [mul_assoc]; norm_num
    rw [e3]
    have := mul_lt_mul_of_pos_right this (by norm_num : (0 : ℝ) < 2 ^ 52)
    linarith only [this]
  rw [← Int.cast_abs] at h'
  exact_mod_cast h'

/-- `l64Pre` leaves a normal positive input alone. -/
theorem l64Pre_normal {x : Binary64} (hx : Fin64 x) (h : 2 ^ (-1022 : ℤ) ≤ val x) :
    (l64Pre x).1 = x ∧ (l64Pre x).2.1 = d64 w1024 := by
  have hb := (l64_word hx h).1
  have hw := toNatBits_lt64 x
  unfold l64Pre
  have hs : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, show wMinN.toNat = 2 ^ 52 from rfl]; omega
  simp only [hs, ↓reduceIte, and_self]

/-- **The logarithm**: `Lh + Ll` within `38·2^-69` of `log2 y`, `1/2 ≤ Lh ≤ 10`, `|Ll| ≤ 12·2^-53`. -/
theorem stL_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {y : Binary64} (fy : Fin64 y)
    (h1 : 8 ≤ val y) (h2 : val y < 256) :
    Fin64 (stL nf L y).1 ∧ Fin64 (stL nf L y).2 ∧
      |val (stL nf L y).1 + val (stL nf L y).2 - Real.logb 2 (val y)| ≤ 38 / 2 ^ 69 ∧
      1 / 2 ≤ val (stL nf L y).1 ∧ val (stL nf L y).1 ≤ 10 ∧ |val (stL nf L y).2| ≤ 12 / 2 ^ 53 := by
  obtain ⟨k, k3, k7, hy1, hy2, fE, vE, fP, vP⟩ := stEP_spec fy h1 h2
  obtain ⟨fm, vm⟩ := stM_spec fy fP hy1 hy2 vP
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hm1 : 1 ≤ val (y * stP y) := by rw [vm, le_div_iff₀ hk0]; linarith only [hy1]
  have hm2 : val (y * stP y) < 2 := by
    rw [vm, div_lt_iff₀ hk0]; rw [pow_succ] at hy2; linarith only [hy2]
  have hpre := l64Pre_normal fm (le_trans (by norm_num) hm1)
  obtain ⟨fr1, fr2, er, er2, -⟩ := l64KerN_main nf hL fm (by linarith only [hm1])
  rw [hpre.1, hpre.2] at fr1 fr2 er er2
  set Λ := Real.logb 2 (val (y * stP y)) with hΛ
  have hΛ0 : 0 ≤ Λ := Real.logb_nonneg (by norm_num) hm1
  have hΛ1 : Λ < 1 := by
    rw [hΛ, Real.logb_lt_iff_lt_rpow (by norm_num) (by linarith only [hm1])]; norm_num; exact hm2
  rw [abs_of_nonneg hΛ0] at er er2
  have hlogy : Real.logb 2 (val y) = k + Λ := by
    have : val y = (2 : ℝ) ^ (k : ℤ) * val (y * stP y) := by
      rw [vm, zpow_natCast]; field_simp
    rw [this, Mathri.Real.logb2_mul_zpow (by linarith only [hm1])]; push_cast; ring
  unfold stL
  dsimp only
  set r := l64KerN nf L (y * stP y) (d64 w1024) with hr
  -- hn + ln = r1 + r2 exactly, |ln| ≤ 2^-52, |hn| ≤ 2
  have hsum : Fin64 (r.1 + r.2) ∧ Fin64 ((r.1 - (r.1 + r.2)) + r.2) ∧
      val (r.1 + r.2) + val ((r.1 - (r.1 + r.2)) + r.2) = val r.1 + val r.2 ∧
      |val ((r.1 - (r.1 + r.2)) + r.2)| ≤ 1 / 2 ^ 52 ∧ |val (r.1 + r.2)| ≤ 2 := by
    have hz : |val r.1 + val r.2| ≤ 3 / 2 := by
      have := abs_le_of_sub er; rw [abs_of_nonneg hΛ0] at this; linarith only [this, hΛ1, hΛ0]
    rcases eq_or_lt_of_le hΛ0 with h0 | h0
    · -- `m = 1`: both words are zero
      rw [← h0] at er er2
      have z2 : val r.2 = 0 := by simpa using er2
      have z1 : val r.1 = 0 := by simp only [mul_zero, sub_zero, z2, add_zero] at er; simpa using er
      have fs : Fin64 (r.1 + r.2) := add_fin fr1 fr2 (by rw [z1, z2]; norm_num)
      have vs : val (r.1 + r.2) = 0 := by
        rw [add_val fs, z1, z2, add_zero]; exact roundAt_of_onGrid onGrid_zero
      have fd : Fin64 (r.1 - (r.1 + r.2)) := sub_fin fr1 fs (by rw [z1, vs]; norm_num)
      have vd : val (r.1 - (r.1 + r.2)) = 0 := by
        rw [sub_val fd, z1, vs, sub_zero]; exact roundAt_of_onGrid onGrid_zero
      have fe : Fin64 ((r.1 - (r.1 + r.2)) + r.2) := add_fin fd fr2 (by rw [vd, z2]; norm_num)
      have ve : val ((r.1 - (r.1 + r.2)) + r.2) = 0 := by
        rw [add_val fe, vd, z2, add_zero]; exact roundAt_of_onGrid onGrid_zero
      refine ⟨fs, fe, by rw [vs, ve, z1, z2], by rw [ve]; norm_num, by rw [vs]; norm_num⟩
    · have hΛs : 1 / 2 ^ 54 ≤ Λ := by
        rcases (l64KerN_main nf hL fm (by linarith only [hm1])).2.2.2.2 with h | h
        · exact absurd h (by rw [← hΛ] at *; exact h0.ne')
        · rw [abs_of_nonneg hΛ0] at h; exact h
      have hr1 : |val r.2| ≤ |val r.1| := by
        have a := abs_le.1 er
        have b := abs_le.1 er2
        rw [abs_le, abs_of_pos (by nlinarith only [a.1, b.2, h0])]
        constructor <;> nlinarith only [a.1, b.1, b.2, h0]
      obtain ⟨fs, vs, fe, ve⟩ := tg_f2s fr1 fr2 (by
        have a := abs_le.1 er; have b := abs_le.1 er2
        rw [abs_le]; constructor <;> nlinarith only [a.1, a.2, b.1, b.2, hΛ1, hΛ0])
        hr1 (by
        have a := abs_le.1 er; have b := abs_le.1 er2
        rw [abs_of_pos (by nlinarith only [a.1, b.2, h0])]
        nlinarith only [a.1, b.2, hΛs])
      have he := rerr (val r.1 + val r.2)
      rw [← vs] at he
      refine ⟨fs, fe, by rw [ve]; ring, ?_, ?_⟩
      · rw [ve, abs_sub_comm]
        have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
        linarith only [he, this]
      · have := abs_le_of_sub he
        have h3 := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
        linarith only [this, hz, h3]
  obtain ⟨fhn, fln, vhl, hln, hhn⟩ := hsum
  set hn := r.1 + r.2 with hhnd
  set ln := (r.1 - hn) + r.2 with hlnd
  -- Lh + (E - Lh) + hn = E + hn exactly
  have hE3 : 3 ≤ val (stE y) := by rw [vE]; exact_mod_cast k3
  have hE7 : val (stE y) ≤ 7 := by rw [vE]; exact_mod_cast k7
  have hEa : |val (stE y)| = val (stE y) := abs_of_pos (by linarith only [hE3])
  have q1 : |val (stE y)| ≤ 2 ^ 60 := by rw [hEa]; linarith only [hE7]
  have q2 : |val hn| ≤ |val (stE y)| := by rw [hEa]; linarith only [hhn, hE3]
  have q3 : 1 / 2 ^ 1000 ≤ |val (stE y)| := by rw [hEa]; linarith only [hE3]
  obtain ⟨fLh, vLh, fe1, ve1⟩ := tg_f2s fE fhn q1 q2 q3
  have hhn' := abs_le.1 hhn
  have hη := η_le
  have hz9 : |val (stE y) + val hn| ≤ 9 := by
    rw [abs_le]; constructor <;> linarith only [hhn', hE3, hE7]
  have hrLh := rerr (val (stE y) + val hn)
  rw [← vLh] at hrLh
  have hrLh' := abs_le.1 hrLh
  have he1 : |val ((stE y - (stE y + hn)) + hn)| ≤ 9 / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [ve1, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left hz9 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [hrLh, this, hη]
  obtain ⟨fLl, eLl, -⟩ := rn_add fe1 fln he1 hln (by norm_num)
  rw [u_val] at eLl
  have hsl : |val ((stE y - (stE y + hn)) + hn) + val ln| ≤ 11 / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := abs_add_le (val ((stE y - (stE y + hn)) + hn)) (val ln)
    linarith only [this, he1, hln]
  refine ⟨fLh, fLl, ?_, ?_, ?_, ?_⟩
  · rw [hlogy]
    have h3 := mul_le_mul_of_nonneg_left hsl (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    have hk : val (stE y) = k := vE
    have e : val (stE y + hn) + val ((stE y - (stE y + hn)) + hn + ln) - (k + Λ) =
        (val r.1 + val r.2 - Λ) + (val ((stE y - (stE y + hn)) + hn + ln) -
          (val ((stE y - (stE y + hn)) + hn) + val ln)) := by
      rw [ve1, hk]; linear_combination vhl
    rw [e]
    have := abs_add_le (val r.1 + val r.2 - Λ) (val ((stE y - (stE y + hn)) + hn + ln) -
      (val ((stE y - (stE y + hn)) + hn) + val ln))
    have h4 : 37 / 2 ^ 69 * Λ ≤ 37 / 2 ^ 69 := by nlinarith only [hΛ1, hΛ0]
    linarith only [this, er, h4, eLl, h3, hη]
  · linarith only [hrLh'.1, hhn', hE3, hz9]
  · linarith only [hrLh'.2, hhn', hE7, hz9]
  · have := abs_le_of_sub eLl
    have h3 := mul_le_mul_of_nonneg_left hsl (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [this, hsl, h3, hη]

end Mathri.Tgamma
