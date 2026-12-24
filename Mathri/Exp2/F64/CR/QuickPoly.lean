/-
The polynomial of the first stage of the correctly rounded binary64 exponentials: Taylor's of degree
4 with `r³/6` raised to `r³·(1/6 + κ)`, which cancels most of the missing `r⁵/120` on `|r| ≤ h`:

* `quickTaylor`: for `|t| ≤ h ≤ 1` and `κ = 0.869·h²/120`, the polynomial is within
  `0.1311·h⁵/120 + h⁶·7/4320` of `e^t - 1`;
* `quickApprox`: for coefficients checked by `quickPolyOK`, `r·(c1 + c2·r + c3·r² + c4·r³)` against
  `e^(r·L) - 1` on `|r| ≤ ρ`: `L` is `log 2` for `exp2`, `log 10` for `exp10`, and `1` for the others.
-/
module

public import Mathri.Real.Exp2
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64

set_option exponentiation.threshold 2000

private theorem quintic_pos {a h : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) :
    0 ≤ a ^ 5 - 869 / 1000 * a ^ 3 * h ^ 2 + 1311 / 10000 * h ^ 5 := by
  have e : a ^ 5 - 869 / 1000 * a ^ 3 * h ^ 2 + 1311 / 10000 * h ^ 5 =
      (a - 7221 / 10000 * h) ^ 2 * (a ^ 3 + 7221 / 5000 * a ^ 2 * h +
        69528523 / 100000000 * a * h ^ 2 + 62771004861 / 250000000000 * h ^ 3) +
      ((2 * (7221 / 10000) * (62771004861 / 250000000000) -
          (7221 / 10000) ^ 2 * (69528523 / 100000000)) * a * h ^ 4 +
        (1311 / 10000 - (7221 / 10000) ^ 2 * (62771004861 / 250000000000)) * h ^ 5) := by ring
  rw [e]
  have h1 : (0 : ℝ) ≤ 2 * (7221 / 10000) * (62771004861 / 250000000000) -
    (7221 / 10000) ^ 2 * (69528523 / 100000000) := by norm_num
  have h2 : (0 : ℝ) ≤ 1311 / 10000 - (7221 / 10000) ^ 2 * (62771004861 / 250000000000) := by norm_num
  positivity

/-- `|t|³·|0.869·h² - t²| ≤ 0.1311·h⁵` on `|t| ≤ h`. -/
private theorem quintic {t h : ℝ} (hh : 0 ≤ h) (ht : |t| ≤ h) :
    |t ^ 3 * (869 / 1000 * h ^ 2) - t ^ 5| ≤ 1311 / 10000 * h ^ 5 := by
  have ha := abs_nonneg t
  rw [show t ^ 3 * (869 / 1000 * h ^ 2) - t ^ 5 = t ^ 3 * (869 / 1000 * h ^ 2 - t ^ 2) by ring,
    abs_mul, abs_pow, ← sq_abs t]
  set a := |t|
  have h3 : 0 ≤ a ^ 3 := by positivity
  rcases le_total (a ^ 2) (869 / 1000 * h ^ 2) with hc | hc
  · rw [abs_of_nonneg (sub_nonneg.2 hc)]
    have := quintic_pos ha hh
    linarith only [this]
  · rw [abs_of_nonpos (sub_nonpos.2 hc)]
    have h1 : a ^ 3 ≤ h ^ 3 := pow_le_pow_left₀ ha ht 3
    have h2 : a ^ 2 ≤ h ^ 2 := pow_le_pow_left₀ ha ht 2
    have := mul_le_mul h1 (sub_le_sub_right h2 (869 / 1000 * h ^ 2)) (sub_nonneg.2 hc)
      (by positivity)
    have h5 : 0 ≤ h ^ 5 := by positivity
    linarith only [this, h5]

/-- **The degree-4 polynomial against `e^t - 1`.** -/
theorem quickTaylor {t h : ℝ} (hh : 0 ≤ h) (h1 : h ≤ 1) (ht : |t| ≤ h) :
    |t + t ^ 2 / 2 + t ^ 3 * (1 / 6 + 869 / 1000 * h ^ 2 / 120) + t ^ 4 / 24 - (Real.exp t - 1)| ≤
      1311 / 1200000 * h ^ 5 + h ^ 6 * (7 / 4320) := by
  have hT := Mathri.Real.exp_taylor5 (t := t) (ht.trans h1)
  have h6 : |t| ^ 6 ≤ h ^ 6 := pow_le_pow_left₀ (abs_nonneg _) ht 6
  have hq := quintic hh ht
  have e : t + t ^ 2 / 2 + t ^ 3 * (1 / 6 + 869 / 1000 * h ^ 2 / 120) + t ^ 4 / 24 -
      (Real.exp t - 1) = (t ^ 3 * (869 / 1000 * h ^ 2) - t ^ 5) / 120 -
        (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
  linarith only [hT, h6, hq]

/-- The largest distance of `c` to `L^i/k` for `L` in `[lo, hi]`. -/
def coefD (lo hi c : ℚ) (i k : ℕ) : ℚ := max |c - lo ^ i / k| |c - hi ^ i / k|

private theorem coefD_spec {lo hi : ℚ} (c : ℚ) (i k : ℕ) (hk : 0 < k) (h0 : 0 ≤ lo) {L : ℝ}
    (hL : L ∈ Set.Icc (lo : ℝ) hi) : |(c : ℝ) - L ^ i / k| ≤ (coefD lo hi c i k : ℝ) := by
  have h0' : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have a1 : (lo : ℝ) ^ i / k ≤ L ^ i / k :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ h0' hL.1 i) hk'.le
  have a2 : L ^ i / k ≤ (hi : ℝ) ^ i / k :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (h0'.trans hL.1) hL.2 i) hk'.le
  unfold coefD
  push_cast
  have b1 := neg_abs_le ((c : ℝ) - (hi : ℝ) ^ i / k)
  have b2 := le_abs_self ((c : ℝ) - (lo : ℝ) ^ i / k)
  have m1 := le_max_left |(c : ℝ) - (lo : ℝ) ^ i / k| |(c : ℝ) - (hi : ℝ) ^ i / k|
  have m2 := le_max_right |(c : ℝ) - (lo : ℝ) ^ i / k| |(c : ℝ) - (hi : ℝ) ^ i / k|
  rw [abs_le]; constructor
  · linarith only [b1, m2, a2]
  · linarith only [b2, m1, a1]

/-- What the cubic coefficient of `e^t` has above `1/6`, for `|t| ≤ h`. -/
def quickKap (h : ℚ) : ℚ := 869 / 1000 * h ^ 2 / 120

/-- The coefficients of `(e^(r·L) - 1)/r` against `quickTaylor`'s polynomial, for `L` in `[lo, hi]`
and `|r| ≤ ρ`, with its error, to `B`. -/
def quickPolyOK (lo hi ρ B c1 c2 c3 c4 : ℚ) : Bool :=
  decide (0 ≤ lo) && decide (0 ≤ ρ) && decide (hi * ρ ≤ 1) &&
  decide (ρ * coefD lo hi c1 1 1 + ρ ^ 2 * coefD lo hi c2 2 2 +
    ρ ^ 3 * (coefD lo hi (c3 - quickKap (hi * ρ) * lo ^ 3) 3 6 +
      quickKap (hi * ρ) * (hi ^ 3 - lo ^ 3)) +
    ρ ^ 4 * coefD lo hi c4 4 24 + 1311 / 1200000 * (hi * ρ) ^ 5 + (hi * ρ) ^ 6 * (7 / 4320) ≤ B)

private theorem quickTerm {z ρ : ℝ} (hz : |z| ≤ ρ) {i : ℕ} {a b : ℝ} (h : |a| ≤ b) :
    |z ^ i * a| ≤ ρ ^ i * b := by
  rw [abs_mul, abs_pow]
  have h0 := (abs_nonneg z).trans hz
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hz i) h (abs_nonneg _) (by positivity)

/-- **The approximation** of `e^(r·L) - 1`. -/
theorem quickApprox {lo hi ρ B c1 c2 c3 c4 : ℚ} (h : quickPolyOK lo hi ρ B c1 c2 c3 c4 = true)
    {L : ℝ} (hL : L ∈ Set.Icc (lo : ℝ) hi) {z : ℝ} (hz : |z| ≤ ρ) :
    |z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp (z * L) - 1)| ≤ (B : ℝ) := by
  unfold quickPolyOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, hρ⟩, hh1⟩, hB⟩ := h
  have h' := (Rat.cast_le (K := ℝ)).2 hB
  push_cast at h'
  have h0' : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hL0 : 0 ≤ L := h0'.trans hL.1
  have hta : |z * L| ≤ (hi : ℝ) * ρ := by
    rw [abs_mul, abs_of_nonneg hL0, mul_comm]
    exact mul_le_mul hL.2 hz (abs_nonneg _) (hL0.trans hL.2)
  have hT := quickTaylor ((abs_nonneg _).trans hta) (by exact_mod_cast hh1) hta
  have hκ : (quickKap (hi * ρ) : ℝ) = 869 / 1000 * ((hi : ℝ) * ρ) ^ 2 / 120 := by
    unfold quickKap; push_cast; ring
  have hκ0 : (0 : ℝ) ≤ quickKap (hi * ρ) := by rw [hκ]; positivity
  rw [← hκ] at hT
  set κ : ℝ := (quickKap (hi * ρ) : ℝ)
  -- the cubic coefficient
  have d3 := coefD_spec (c3 - quickKap (hi * ρ) * lo ^ 3) 3 6 (by norm_num) h0 hL
  push_cast at d3
  have c3' : |(c3 : ℝ) - L ^ 3 * (1 / 6 + κ)| ≤
      (coefD lo hi (c3 - quickKap (hi * ρ) * lo ^ 3) 3 6 : ℝ) + κ * ((hi : ℝ) ^ 3 - (lo : ℝ) ^ 3) := by
    have m1 := pow_le_pow_left₀ h0' hL.1 3
    have m2 := pow_le_pow_left₀ hL0 hL.2 3
    have m3 : |κ * (L ^ 3 - (lo : ℝ) ^ 3)| ≤ κ * ((hi : ℝ) ^ 3 - (lo : ℝ) ^ 3) := by
      rw [abs_of_nonneg (mul_nonneg hκ0 (sub_nonneg.2 m1))]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right m2 _) hκ0
    rw [show (c3 : ℝ) - L ^ 3 * (1 / 6 + κ) =
      ((c3 : ℝ) - κ * (lo : ℝ) ^ 3 - L ^ 3 / 6) - κ * (L ^ 3 - (lo : ℝ) ^ 3) by ring]
    exact (abs_sub _ _).trans (add_le_add d3 m3)
  have d1 := coefD_spec c1 1 1 (by norm_num) h0 hL
  have d2 := coefD_spec c2 2 2 (by norm_num) h0 hL
  have d4 := coefD_spec c4 4 24 (by norm_num) h0 hL
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at d1 d2 d4
  have t1 := quickTerm hz (i := 1) d1
  have t2 := quickTerm hz (i := 2) d2
  have t3 := quickTerm hz (i := 3) c3'
  have t4 := quickTerm hz (i := 4) d4
  simp only [pow_one] at t1
  set P := z * L + (z * L) ^ 2 / 2 + (z * L) ^ 3 * (1 / 6 + κ) + (z * L) ^ 4 / 24 with hP
  have e : z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp (z * L) - 1) =
      z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
        z ^ 3 * ((c3 : ℝ) - L ^ 3 * (1 / 6 + κ)) + z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24) +
      (P - (Real.exp (z * L) - 1)) := by rw [hP]; ring
  rw [e]
  have a1 := abs_add_le (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((c3 : ℝ) - L ^ 3 * (1 / 6 + κ)) + z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24))
    (P - (Real.exp (z * L) - 1))
  have a2 := abs_add4 (z * ((c1 : ℝ) - L)) (z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
    (z ^ 3 * ((c3 : ℝ) - L ^ 3 * (1 / 6 + κ))) (z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24))
  linarith only [a1, a2, t1, t2, t3, t4, hT, h']

end Mathri.Exp2
