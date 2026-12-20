/-
Bounds of `Γ` for the binary32 `tgamma`'s special paths:

* `Γ ≤ 1` on `[1, 2]`, `Γ(x) ≤ 1/x` on `(0, 1]`, `Γ ≥ 1/2` from `1` on;
* near `0` (`gamma_small_pos`, `gamma_small_neg`), from the convexity of `Γ` on `(0, ∞)`,
  `Γ(1) = Γ(2) = 1` and `Γ(3/2) = √π/2 < 1`: `1/x - 2 ≤ Γ(x) < 1/x` for `0 < x ≤ 1/4`, and
  `1/|x| < |Γ(x)| ≤ 1/|x| + 2`, `Γ(x) < 0`, for `-1/4 ≤ x < 0`;
* the reflection `Γ(x)Γ(1 - x) = π/sin(πx)` for `x < 0` away from the poles: the sign of `Γ(x)`
  (`gamma_neg_iff`: negative exactly when `⌊-x⌋` is even), and `|Γ(x)| ≤ π/(2d·Γ(1 - x))` for the
  distance `d` of `x` to the integers (`abs_gamma_le_refl`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Real

open _root_.Real

private theorem gamma_three_halves_lt : Gamma (3 / 2) < 1 := by
  have h := _root_.Real.Gamma_add_one (s := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, _root_.Real.Gamma_one_half_eq] at h
  rw [h]
  have : √π < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, _root_.Real.sqrt_sq (by norm_num)]]
    exact _root_.Real.sqrt_lt_sqrt pi_pos.le pi_lt_four
  linarith

private theorem gamma_three_halves_pos : 0 < Gamma (3 / 2) := _root_.Real.Gamma_pos_of_pos (by norm_num)

private theorem mem_Ioi {a : ℝ} (h : 0 < a) : a ∈ Set.Ioi (0 : ℝ) := h

/-- `1 - 2h ≤ Γ(1 + h) ≤ 1 - h/4` for `0 < h ≤ 1/4`. -/
theorem gamma_one_add_pos {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 4) :
    1 - 2 * h ≤ Gamma (1 + h) ∧ Gamma (1 + h) < 1 := by
  have hc := _root_.Real.convexOn_Gamma
  have g32 := gamma_three_halves_lt
  have g1 := _root_.Real.Gamma_one
  constructor
  · -- slopes on 1/2 < 1 < 1 + h
    have s := hc.slope_mono_adjacent (x := 1 / 2) (y := 1) (z := 1 + h) (mem_Ioi (by norm_num))
      (mem_Ioi (by linarith)) (by norm_num) (by linarith)
    rw [g1, _root_.Real.Gamma_one_half_eq, show (1 : ℝ) + h - 1 = h by ring] at s
    have hs : √π ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, _root_.Real.sqrt_sq (by norm_num)]]
      exact _root_.Real.sqrt_le_sqrt pi_lt_four.le
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, le_div_iff₀ h0] at s
    nlinarith
  · -- slopes on 1 < 1 + h < 3/2
    have s := hc.slope_mono_adjacent (x := 1) (y := 1 + h) (z := 3 / 2) (mem_Ioi (by norm_num))
      (mem_Ioi (by norm_num)) (by linarith) (by linarith)
    rw [g1, show (1 : ℝ) + h - 1 = h by ring, div_le_div_iff₀ h0 (by linarith)] at s
    nlinarith

/-- `1 < Γ(1 + h) ≤ 1 + 2|h|` for `-1/4 ≤ h < 0`. -/
theorem gamma_one_add_neg {h : ℝ} (h0 : h < 0) (h1 : -1 / 4 ≤ h) :
    1 < Gamma (1 + h) ∧ Gamma (1 + h) ≤ 1 - 2 * h := by
  have hc := _root_.Real.convexOn_Gamma
  have g32 := gamma_three_halves_lt
  have g1 := _root_.Real.Gamma_one
  constructor
  · -- slopes on 1 + h < 1 < 3/2
    have s := hc.slope_mono_adjacent (x := 1 + h) (y := 1) (z := 3 / 2) (mem_Ioi (by linarith))
      (mem_Ioi (by norm_num)) (by linarith) (by norm_num)
    rw [g1, show (1 : ℝ) - (1 + h) = -h by ring, div_le_div_iff₀ (by linarith) (by norm_num)] at s
    nlinarith
  · -- slopes on 1/2 < 1 + h < 1
    have s := hc.slope_mono_adjacent (x := 1 / 2) (y := 1 + h) (z := 1) (mem_Ioi (by norm_num))
      (mem_Ioi (by norm_num)) (by linarith) (by linarith)
    rw [g1, _root_.Real.Gamma_one_half_eq, show (1 : ℝ) - (1 + h) = -h by ring,
      div_le_div_iff₀ (by linarith) (by linarith)] at s
    have hs : √π ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, _root_.Real.sqrt_sq (by norm_num)]]
      exact _root_.Real.sqrt_le_sqrt pi_lt_four.le
    have hs0 : 0 ≤ √π := _root_.Real.sqrt_nonneg _
    nlinarith

/-- **Near `0`, positive**: `1/x - 2 ≤ Γ(x) < 1/x` for `0 < x ≤ 1/4`. -/
theorem gamma_small_pos {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 4) :
    1 / x - 2 ≤ Gamma x ∧ Gamma x < 1 / x := by
  have hx0 : x ≠ 0 := h0.ne'
  have e : Gamma x = Gamma (1 + x) / x :=
    (eq_div_iff hx0).2 (by rw [add_comm, _root_.Real.Gamma_add_one hx0]; ring)
  obtain ⟨a, b⟩ := gamma_one_add_pos h0 h1
  rw [e]
  constructor
  · rw [show 1 / x - 2 = (1 - 2 * x) / x by field_simp]
    exact div_le_div_of_nonneg_right a h0.le
  · exact div_lt_div_of_pos_right b h0

/-- **Near `0`, negative**: `-(1/|x| + 2) ≤ Γ(x) < -1/|x|` for `-1/4 ≤ x < 0`. -/
theorem gamma_small_neg {x : ℝ} (h0 : x < 0) (h1 : -1 / 4 ≤ x) :
    -(1 / -x + 2) ≤ Gamma x ∧ Gamma x < -(1 / -x) := by
  have hx0 : x ≠ 0 := h0.ne
  have e : Gamma x = -(Gamma (1 + x) / -x) := by
    rw [div_neg, neg_neg, eq_div_iff hx0, add_comm, _root_.Real.Gamma_add_one hx0]; ring
  obtain ⟨a, b⟩ := gamma_one_add_neg h0 h1
  have hx : 0 < -x := by linarith
  rw [e]
  constructor
  · rw [neg_le_neg_iff, show 1 / -x + 2 = (1 - 2 * x) / -x by field_simp; ring]
    exact div_le_div_of_nonneg_right b hx.le
  · rw [neg_lt_neg_iff]
    exact div_lt_div_of_pos_right a hx

/-! ## Between `1` and `2`, and on `(0, 1]` -/

/-- `Γ(y) ≤ 1` on `[1, 2]`, by convexity from `Γ(1) = Γ(2) = 1`. -/
theorem gamma_le_one {y : ℝ} (h1 : 1 ≤ y) (h2 : y ≤ 2) : Gamma y ≤ 1 := by
  have hc := _root_.Real.convexOn_Gamma.2 (mem_Ioi (show (0 : ℝ) < 1 by norm_num))
    (mem_Ioi (show (0 : ℝ) < 2 by norm_num)) (show 0 ≤ 2 - y by linarith only [h2])
    (show 0 ≤ y - 1 by linarith only [h1]) (by ring)
  simp only [smul_eq_mul, _root_.Real.Gamma_one, _root_.Real.Gamma_two] at hc
  have e : (2 - y) * 1 + (y - 1) * 2 = y := by ring
  rw [e] at hc
  linarith only [hc]

/-- `Γ(x) ≤ 1/x` on `(0, 1]`. -/
theorem gamma_le_inv {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : Gamma x ≤ 1 / x := by
  have e : Gamma x = Gamma (x + 1) / x :=
    (eq_div_iff h0.ne').2 (by rw [_root_.Real.Gamma_add_one h0.ne']; ring)
  rw [e]
  exact div_le_div_of_nonneg_right (gamma_le_one (by linarith only [h0]) (by linarith only [h1]))
    h0.le

/-- `Γ(y) ≥ 1/2` from `1` on. -/
theorem gamma_ge_half {y : ℝ} (h1 : 1 ≤ y) : 1 / 2 ≤ Gamma y := by
  have hmono := _root_.Real.Gamma_strictMonoOn_Ici.monotoneOn
  rcases le_or_gt 2 y with h2 | h2
  · have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h2) h2
    rw [_root_.Real.Gamma_two] at this
    linarith only [this]
  · have hy0 : 0 < y := by linarith only [h1]
    have e : Gamma y = Gamma (y + 1) / y :=
      (eq_div_iff hy0.ne').2 (by rw [_root_.Real.Gamma_add_one hy0.ne']; ring)
    have g : 1 ≤ Gamma (y + 1) := by
      have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith only [h1]))
        (show (2 : ℝ) ≤ y + 1 by linarith only [h1])
      rwa [_root_.Real.Gamma_two] at this
    rw [e, le_div_iff₀ hy0]
    linarith only [g, h2]

/-! ## Reflection -/

/-- `sin(π·x)` for `x` strictly between `-n-1` and `-n`: of the sign `(-1)^(n+1)`, and at least
twice the distance `d ≤ |x - j|` to the integers in magnitude. -/
private theorem sin_pi_cases {x : ℝ} {n : ℕ} (h1 : -(n : ℝ) - 1 < x) (h2 : x < -n) :
    (0 < sin (π * x) ↔ n % 2 = 1) ∧ sin (π * x) ≠ 0 := by
  set y := x + n + 1 with hy
  have hy0 : 0 < y := by linarith
  have hy1 : y < 1 := by linarith
  have hs : 0 < sin (π * y) := _root_.Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [pi_pos])
  have e : sin (π * x) = (-1) ^ ((n : ℤ) + 1) * sin (π * y) := by
    rw [← _root_.Real.sin_sub_int_mul_pi]
    congr 1; rw [hy]; push_cast; ring
  rw [e]
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have : (-1 : ℝ) ^ ((n : ℤ) + 1) = -1 := by
      rw [hk, zpow_add₀ (by norm_num), zpow_one]; push_cast
      rw [show ((k : ℤ) + k) = 2 * k by ring, zpow_mul]; norm_num
    rw [this]
    constructor
    · constructor
      · intro h; nlinarith
      · intro h; omega
    · intro h; linarith
  · have : (-1 : ℝ) ^ ((n : ℤ) + 1) = 1 := by
      rw [hk]; push_cast
      rw [show 2 * (k : ℤ) + 1 + 1 = 2 * (k + 1) by ring, zpow_mul]; norm_num
    rw [this, one_mul]
    exact ⟨⟨fun _ => by omega, fun _ => hs⟩, hs.ne'⟩

/-- **The sign of `Γ` on the negative reals**: for `-n - 1 < x < -n`, `Γ(x) < 0` iff `n` is
even. -/
theorem gamma_neg_iff {x : ℝ} {n : ℕ} (h1 : -(n : ℝ) - 1 < x) (h2 : x < -n) :
    Gamma x < 0 ↔ n % 2 = 0 := by
  have hr := _root_.Real.Gamma_mul_Gamma_one_sub x
  have hg : 0 < Gamma (1 - x) := _root_.Real.Gamma_pos_of_pos (by linarith)
  obtain ⟨hs, hs0⟩ := sin_pi_cases h1 h2
  have hpi := pi_pos
  constructor
  · intro h
    by_contra hn
    have hp : 0 < sin (π * x) := hs.2 (by omega)
    have : 0 < π / sin (π * x) := div_pos hpi hp
    rw [← hr] at this
    nlinarith
  · intro hn
    have hp : sin (π * x) < 0 := by
      rcases lt_or_gt_of_ne hs0 with h | h
      · exact h
      · exact absurd (hs.1 h) (by omega)
    have : π / sin (π * x) < 0 := div_neg_of_pos_of_neg hpi hp
    rw [← hr] at this
    by_contra hc; push Not at hc
    nlinarith

/-- **The magnitude on the negative reals**: `|Γ(x)| ≤ π/(2d·Γ(1 - x))` for `-n - 1 < x < -n` at
distance at least `d ≤ 1/2` from `-n` and `-n - 1`. -/
theorem abs_gamma_le_refl {x d : ℝ} {n : ℕ} (hd : 0 < d) (hd2 : d ≤ 1 / 2)
    (h1 : -(n : ℝ) - 1 + d ≤ x) (h2 : x ≤ -n - d) :
    |Gamma x| ≤ π / (2 * d * Gamma (1 - x)) := by
  have hr := _root_.Real.Gamma_mul_Gamma_one_sub x
  have hg : 0 < Gamma (1 - x) := _root_.Real.Gamma_pos_of_pos (by linarith)
  -- |sin(π x)| ≥ 2d: with y = x + n + 1 ∈ [d, 1 - d], sin(πy) ≥ 2·min(y, 1 - y)
  set y := x + n + 1 with hy
  have e : |sin (π * x)| = sin (π * y) := by
    have : sin (π * x) = (-1) ^ ((n : ℤ) + 1) * sin (π * y) := by
      rw [← _root_.Real.sin_sub_int_mul_pi]
      congr 1; rw [hy]; push_cast; ring
    rw [this, abs_mul, show |((-1 : ℝ)) ^ ((n : ℤ) + 1)| = 1 by simp, one_mul,
      abs_of_pos (_root_.Real.sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos]))]
  have hsd : 2 * d ≤ sin (π * y) := by
    rcases le_or_gt y (1 / 2) with hy2 | hy2
    · have := _root_.Real.mul_le_sin (x := π * y) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      have : 2 / π * (π * y) = 2 * y := by field_simp
      nlinarith
    · have hsym : sin (π * y) = sin (π * (1 - y)) := by
        rw [show π * (1 - y) = π - π * y by ring, _root_.Real.sin_pi_sub]
      have := _root_.Real.mul_le_sin (x := π * (1 - y)) (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
      have : 2 / π * (π * (1 - y)) = 2 * (1 - y) := by field_simp
      nlinarith
  have hs0 : 0 < |sin (π * x)| := by rw [e]; linarith
  have hG : |Gamma x| = π / (|sin (π * x)| * Gamma (1 - x)) := by
    have h3 : Gamma x = π / sin (π * x) / Gamma (1 - x) := by
      rw [← hr]; field_simp
    rw [h3, abs_div, abs_div, abs_of_pos pi_pos, abs_of_pos hg, div_div]
  rw [hG, e]
  apply div_le_div_of_nonneg_left pi_pos.le (by positivity)
  exact mul_le_mul_of_nonneg_right hsd hg.le

end Mathri.Real
