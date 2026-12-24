/-
The inputs that `tgamma_cr` and `lgamma_cr` decide without the accurate path:

* `gamma_overflow`: `2^1024 ≤ Γ(x)` from `tgammaTop` on;
* `gamma_underflow`: `|Γ(x)| < 2^-1075 = g54 1` for the non-integer binary64 `x ≤ -184`;
* `lgamma_overflow`: `2^1024 ≤ log Γ(x)` for the binary64 `x > lgammaTop`.
-/
module

public import Mathri.Tgamma.F64.CR.TMD
public import Mathri.Lgamma.F64.CR.TMD
public import Mathri.F64.Cell
import Mathri.F64.EFT
import Mathri.Log2.F64.CR.AccKernel
import Mathri.Real.GammaBounds
import Mathri.Real.Stirling
import FloatLib.Numerics.Enclosure.Special.Gamma
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.TMD FloatLib.Numerics

set_option maxRecDepth 20000
set_option exponentiation.threshold 2500

private theorem lgamma_top : (1024 : ℚ) * Mathri.Log2.ln2H3 ≤
    (Enclosure.lgamma (6038495938344520 / 2 ^ 45) 60).lo := by
  decide +kernel

/-- **Overflow of `tgamma`**: `2^1024 ≤ Γ(x)` from `tgammaTop` on. -/
theorem gamma_overflow {x : ℝ} (h : tgammaTop ≤ x) : (2 : ℝ) ^ 1024 ≤ _root_.Real.Gamma x := by
  set q : ℚ := 6038495938344520 / 2 ^ 45 with hq
  have hqr : (q : ℝ) = tgammaTop := by
    rw [hq]; unfold tgammaTop; push_cast; ring
  have hq2 : (2 : ℝ) ≤ q := by rw [hq]; push_cast; norm_num
  have hpos : ∀ m : ℕ, q ≠ -(m : ℚ) := by
    intro m hm
    have h1 : (0 : ℚ) < q := by rw [hq]; norm_num
    have h2 : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    linarith only [hm, h1, h2]
  have hc := (Enclosure.lgamma_spec hpos 60).1.1
  have hG0 : 0 < _root_.Real.Gamma q := _root_.Real.Gamma_pos_of_pos (by linarith only [hq2])
  have h1 : (1024 : ℝ) * Real.log 2 ≤ Real.log (_root_.Real.Gamma q) := by
    have a := (Rat.cast_le (K := ℝ)).2 lgamma_top
    rw [Rat.cast_mul, show ((1024 : ℚ) : ℝ) = 1024 by norm_num] at a
    have b := mul_le_mul_of_nonneg_left Mathri.Log2.ln2_mem3.2 (show (0 : ℝ) ≤ 1024 by norm_num)
    exact le_trans b (le_trans a hc)
  have h2 : (2 : ℝ) ^ 1024 ≤ _root_.Real.Gamma q := by
    have h3 := Real.exp_le_exp.2 h1
    rw [Real.exp_log hG0, show (1024 : ℝ) * Real.log 2 = ((1024 : ℕ) : ℝ) * Real.log 2 by
      norm_num, Real.exp_nat_mul, Real.exp_log two_pos] at h3
    exact h3
  rw [← hqr] at h
  rcases h.lt_or_eq with h | h
  · exact h2.trans (_root_.Real.Gamma_strictMonoOn_Ici (by simpa using hq2)
      (by simpa using hq2.trans h.le) h).le
  · rw [← h]; exact h2

/-! ## Far left -/

private theorem fact_184 : (2 : ℝ) ^ 1123 ≤ _root_.Real.Gamma 185 := by
  have e : _root_.Real.Gamma 185 = (Nat.factorial 184 : ℝ) := by
    rw [show (185 : ℝ) = ((184 : ℕ) : ℝ) + 1 by norm_num, _root_.Real.Gamma_nat_eq_factorial]
  rw [e]
  exact_mod_cast (by decide +kernel : 2 ^ 1123 ≤ Nat.factorial 184)

/-- **Underflow of `tgamma`**: `|Γ(v)| < 2^-1075` for a non-integer binary64 `v ≤ -184`. -/
theorem gamma_underflow {v : ℝ} (hg : OnGrid v) (hv : v ≤ -184) (hni : ∀ j : ℤ, v ≠ j) :
    |_root_.Real.Gamma v| < 2 ^ (-1075 : ℤ) := by
  obtain ⟨k, hk⟩ := exists_int_of_le hg 7 (by
    rw [abs_of_neg (by linarith only [hv])]; norm_num; linarith only [hv])
  rw [show (7 : ℤ) - 52 = -45 by norm_num] at hk
  have hd : (2 : ℝ) ^ (-45 : ℤ) = 1 / 2 ^ 45 := by norm_num
  rw [hd, mul_one_div] at hk
  set m := ⌊v⌋ with hmd
  have hm1 : (m : ℝ) ≤ v := Int.floor_le v
  have hm2 : v < m + 1 := Int.lt_floor_add_one v
  have hmv : (m : ℝ) ≠ v := fun h => hni m h.symm
  have hv45 : v * 2 ^ 45 = k := by rw [hk]; field_simp
  -- the distances to `m` and `m + 1` are positive multiples of `2^-45`
  have d1 : 1 / 2 ^ 45 ≤ v - m := by
    have h0 : (m : ℝ) * 2 ^ 45 < k := by
      rw [← hv45]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_ne hm1 hmv) (by positivity)
    have h1 : m * 2 ^ 45 + 1 ≤ k := by
      have : m * 2 ^ 45 < k := by exact_mod_cast h0
      omega
    have h2 : (m : ℝ) * 2 ^ 45 + 1 ≤ k := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity), sub_mul, hv45]
    linarith only [h2]
  have d2 : 1 / 2 ^ 45 ≤ (m + 1) - v := by
    have h0 : (k : ℝ) < (m + 1) * 2 ^ 45 := by
      rw [← hv45]; exact mul_lt_mul_of_pos_right hm2 (by positivity)
    have h1 : k + 1 ≤ (m + 1) * 2 ^ 45 := by
      have : k < (m + 1) * 2 ^ 45 := by exact_mod_cast h0
      omega
    have h2 : (k : ℝ) + 1 ≤ (m + 1) * 2 ^ 45 := by exact_mod_cast h1
    rw [div_le_iff₀ (by positivity), sub_mul, hv45]
    linarith only [h2]
  have hm0 : m ≤ -1 := by
    have h1 : (m : ℝ) < 0 := by linarith only [hm1, hv]
    have : m < 0 := by exact_mod_cast h1
    omega
  have hn : (((-m - 1).toNat : ℕ) : ℝ) = -m - 1 := by
    have : ((-m - 1).toNat : ℤ) = -m - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have hb := Mathri.Real.abs_gamma_le_refl (x := v) (d := 1 / 2 ^ 45) (n := (-m - 1).toNat)
    (by positivity) (by norm_num) (by rw [hn]; linarith only [d1]) (by rw [hn]; linarith only [d2])
  have hG : (2 : ℝ) ^ 1123 ≤ _root_.Real.Gamma (1 - v) := by
    refine fact_184.trans ?_
    rcases (show (185 : ℝ) ≤ 1 - v by linarith only [hv]).lt_or_eq with h | h
    · exact (_root_.Real.Gamma_strictMonoOn_Ici (by norm_num)
        (by simp; linarith only [h]) h).le
    · rw [← h]
  have hG0 : (0 : ℝ) < 2 * (1 / 2 ^ 45) * _root_.Real.Gamma (1 - v) :=
    mul_pos (by positivity) (lt_of_lt_of_le (by positivity) hG)
  refine lt_of_le_of_lt hb ?_
  rw [div_lt_iff₀ hG0]
  have h3 : (4 : ℝ) < 2 ^ (-1075 : ℤ) * (2 * (1 / 2 ^ 45) * 2 ^ 1123) := by
    rw [show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
      show (2 : ℝ) ^ 1123 = 2 ^ 1075 * 2 ^ 48 by rw [← pow_add]]
    have h4 : (0 : ℝ) < 2 ^ 1075 := by positivity
    generalize (2 : ℝ) ^ 1075 = P at h4 ⊢
    field_simp
    norm_num
  have h4 := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hG (show (0 : ℝ) ≤ 2 * (1 / 2 ^ 45) by positivity))
    (zpow_pos two_pos (-1075 : ℤ)).le
  exact (_root_.Real.pi_lt_four.trans h3).trans_le h4

/-! ## Overflow of `lgamma` -/

/-- `log 2`'s lower bound and `log (m/2^52)`'s: `1 + 2^1024/x₀ + 2^-200 ≤ log x₀`,
`x₀ = m·2^962`. -/
private theorem lg_top : (1 : ℚ) + 2 ^ 62 / 6567216112423336 + 1 / 2 ^ 90 ≤
    1014 * Mathri.Log2.ln2L3 +
      (Enclosure.logInterval (RationalInterval.point (6567216112423336 / 2 ^ 52)) 100).lo := by
  decide +kernel

private theorem stir_low {y : ℝ} (hy : 1 ≤ y) :
    (y - 1 / 2) * Real.log y - y - 2 ≤ Real.log (_root_.Real.Gamma y) := by
  have hy0 : 0 < y := lt_of_lt_of_le one_pos hy
  have hE := Mathri.Real.abs_stirE_le hy0
  have hD : Mathri.Real.stirD ≤ 1 := by
    unfold Mathri.Real.stirD
    have h1 : (6 : ℝ) ≤ 2 * Real.pi := by
      have := Real.pi_gt_three; linarith only [this]
    have h2 : (6 : ℝ) ^ 8 ≤ (2 * Real.pi) ^ 8 := pow_le_pow_left₀ (by norm_num) h1 8
    rw [div_le_one (by positivity)]
    have n : (4 : ℝ) * 5040 ≤ 6 ^ 8 := by norm_num
    exact n.trans h2
  have hE1 : Mathri.Real.stirD / (7 * y ^ 7) ≤ 1 := by
    have h7 : (1 : ℝ) ≤ y ^ 7 := one_le_pow₀ hy
    rw [div_le_one (by positivity)]
    linarith only [hD, h7]
  have hc : -1 ≤ Mathri.Real.stirCorr y := by
    unfold Mathri.Real.stirCorr
    have h3 : (1 : ℝ) ≤ y ^ 3 := one_le_pow₀ hy
    have h7 : (1 : ℝ) ≤ y ^ 7 := one_le_pow₀ hy
    have a : 1 / (360 * y ^ 3) ≤ 1 / 360 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h3])
    have b : 1 / (1680 * y ^ 7) ≤ 1 / 1680 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith only [h7])
    have c : 0 ≤ 1 / (12 * y) := by positivity
    have d : 0 ≤ 1 / (1260 * y ^ 5) := by positivity
    linarith only [a, b, c, d]
  have hl : 0 ≤ Real.log (2 * Real.pi) := by
    refine Real.log_nonneg ?_
    have := Real.pi_gt_three; linarith only [this]
  have hstir := (abs_le.1 (hE.trans hE1)).1
  unfold Mathri.Real.stirE Mathri.Real.stirMain at hstir
  linarith only [hstir, hc, hl]

/-- **Overflow of `lgamma`**: `2^1024 ≤ log Γ(x)` for a binary64 `x > lgammaTop`. -/
theorem lgamma_overflow {x : ℝ} (hg : OnGrid x) (h : lgammaTop < x) :
    (2 : ℝ) ^ 1024 ≤ Real.log (_root_.Real.Gamma x) := by
  set x₀ : ℝ := 6567216112423336 * 2 ^ 962 with hx0
  have htop : lgammaTop = 6567216112423335 * 2 ^ 962 := rfl
  have h962 : (0 : ℝ) < 2 ^ 962 := by positivity
  have hbig : (2 : ℝ) ^ (1014 : ℤ) ≤ x := by
    refine le_trans ?_ h.le
    rw [htop, show (1014 : ℤ) = ((1014 : ℕ) : ℤ) by norm_num, zpow_natCast,
      show (2 : ℝ) ^ 1014 = 2 ^ 52 * 2 ^ 962 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (by norm_num) h962.le
  have hx0x : x₀ ≤ x := by
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hbig
    obtain ⟨n, hn⟩ := exists_int_of_le hg 1014 (by rwa [abs_of_pos hxpos])
    rw [show (1014 : ℤ) - 52 = ((962 : ℕ) : ℤ) by norm_num, zpow_natCast] at hn
    rw [htop, hn] at h
    have h1 : (6567216112423335 : ℝ) < n := lt_of_mul_lt_mul_right h h962.le
    have h2 : (6567216112423335 : ℤ) < n := by exact_mod_cast h1
    have h3 : (6567216112423336 : ℝ) ≤ n := by exact_mod_cast (show (6567216112423336 : ℤ) ≤ n by
      omega)
    rw [hn, hx0]
    exact mul_le_mul_of_nonneg_right h3 h962.le
  have hx02 : (2 : ℝ) ^ 1014 ≤ x₀ := by
    rw [hx0, show (2 : ℝ) ^ 1014 = 2 ^ 52 * 2 ^ 962 by rw [← pow_add]]
    exact mul_le_mul_of_nonneg_right (by norm_num) h962.le
  have hx01 : (1 : ℝ) ≤ x₀ := le_trans (one_le_pow₀ one_le_two) hx02
  have h2x : (2 : ℝ) ≤ x₀ := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ 1014 := pow_le_pow_right₀ one_le_two (by norm_num)
    linarith only [this, hx02, pow_one (2 : ℝ)]
  have hmono : Real.log (_root_.Real.Gamma x₀) ≤ Real.log (_root_.Real.Gamma x) := by
    refine Real.log_le_log (_root_.Real.Gamma_pos_of_pos (lt_of_lt_of_le one_pos hx01)) ?_
    rcases hx0x.lt_or_eq with h | h
    · exact (_root_.Real.Gamma_strictMonoOn_Ici h2x (h2x.trans h.le) h).le
    · rw [h]
  refine le_trans ?_ hmono
  refine le_trans ?_ (stir_low hx01)
  -- `log x₀`
  set r : ℚ := 6567216112423336 / 2 ^ 52 with hr
  have hr0 : 0 < (RationalInterval.point r).lo := by
    show 0 < r
    rw [hr]; positivity
  have hlog := (Enclosure.contains_logInterval hr0 (RationalInterval.contains_point r) 100).1
  have hlx : Real.log x₀ = 1014 * Real.log 2 + Real.log (r : ℝ) := by
    have e : x₀ = (r : ℝ) * 2 ^ 1014 := by
      rw [hx0, hr, show (2 : ℝ) ^ 1014 = 2 ^ 52 * 2 ^ 962 by rw [← pow_add]]
      push_cast; ring
    have hrr : (r : ℝ) ≠ 0 := by
      have : (0 : ℚ) < r := by rw [hr]; positivity
      exact_mod_cast this.ne'
    rw [e, Real.log_mul hrr (pow_ne_zero _ two_ne_zero), Real.log_pow]
    push_cast; ring
  have hL : (1 : ℝ) + 2 ^ 62 / 6567216112423336 + 1 / 2 ^ 90 ≤ Real.log x₀ := by
    have a := (Rat.cast_le (K := ℝ)).2 lg_top
    push_cast at a
    have b := mul_le_mul_of_nonneg_left Mathri.Log2.ln2_mem3.1 (show (0 : ℝ) ≤ 1014 by norm_num)
    rw [hlx]
    exact le_trans a (add_le_add b hlog)
  have hLu : Real.log x₀ ≤ 2 ^ 10 := by
    have h1 : Real.log x₀ ≤ Real.log (2 ^ 1015) := by
      refine Real.log_le_log (lt_of_lt_of_le one_pos hx01) ?_
      rw [hx0, show (2 : ℝ) ^ 1015 = 2 ^ 53 * 2 ^ 962 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_right (by norm_num) h962.le
    have h2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
    rw [Real.log_pow] at h1
    have h3 := mul_le_mul_of_nonneg_left h2.le (show (0 : ℝ) ≤ ((1015 : ℕ) : ℝ) from
      Nat.cast_nonneg _)
    have n : ((1015 : ℕ) : ℝ) * 1 ≤ 2 ^ 10 := by norm_num
    linarith only [h1, h3, n]
  -- `x₀·(log x₀ - 1) ≥ 2^1024 + x₀·2^-90`
  have hx0P : x₀ * (2 ^ 62 / 6567216112423336) = 2 ^ 1024 := by
    rw [hx0, show (2 : ℝ) ^ 1024 = 2 ^ 62 * 2 ^ 962 by rw [← pow_add]]
    field_simp
  have hx00 : (0 : ℝ) ≤ x₀ := le_trans zero_le_one hx01
  have m := mul_le_mul_of_nonneg_left hL hx00
  rw [mul_add, mul_add, mul_one, hx0P] at m
  have hsmall : (2 : ℝ) ^ 11 ≤ x₀ * (1 / 2 ^ 90) := by
    rw [mul_one_div, le_div_iff₀ (by positivity), ← pow_add]
    exact le_trans (pow_le_pow_right₀ one_le_two (by norm_num)) hx02
  have n : (2 : ℝ) ^ 10 + 2 ≤ 2 ^ 11 := by norm_num
  have e : (x₀ - 1 / 2) * Real.log x₀ = x₀ * Real.log x₀ - Real.log x₀ / 2 := by ring
  have hLp : 0 ≤ Real.log x₀ := Real.log_nonneg hx01
  linarith only [m, hsmall, n, e, hLu, hLp]

end Mathri.Tgamma
