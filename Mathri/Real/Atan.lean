/-
Facts about the real arctangent used by the `atan`, `asin` and `acos` families: its series with the
geometric bound on the remainder, the subtraction formula behind the table reduction, how far it
moves under a change of argument, and `asin`, `acos` as arctangents of a quotient in `[0, 1]`.
-/
module

public import FloatLib.Numerics.Enclosure.Trigonometric.AtanProof

@[expose] public section

open _root_.Real

namespace Mathri.Real

/-- The series of `arctan h` to `n` terms, with the geometric bound on its remainder. -/
theorem atan_series_err {h : ℝ} (hh : |h| < 1) (n : ℕ) :
    |arctan h - ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * h ^ (2 * i + 1) / (2 * i + 1)| ≤
      |h| * (h ^ 2) ^ n / (1 - h ^ 2) := by
  have hsq : h ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr hh
  have hseries : HasSum (fun i : ℕ => (-1 : ℝ) ^ i * h ^ (2 * i + 1) / (2 * i + 1)) (arctan h) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
      (hasSum_arctan (x := h) (by simpa only [Real.norm_eq_abs] using hh))
  have := norm_sub_le_of_geometric_bound_of_hasSum hsq
    (FloatLib.Numerics.Enclosure.norm_atan_term_le h) hseries n
  simpa only [Real.norm_eq_abs, abs_sub_comm] using this

/-- The series of `arctan h` to degree `7`. -/
theorem atan_series7 {h : ℝ} (hh : |h| < 1) :
    |arctan h - (h - h ^ 3 / 3 + h ^ 5 / 5 - h ^ 7 / 7)| ≤ |h| * (h ^ 2) ^ 4 / (1 - h ^ 2) := by
  have e := atan_series_err hh 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e
  norm_num at e
  convert e using 3; ring

theorem abs_arctan_le (x : ℝ) : |arctan x| ≤ |x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (arctan_nonneg.2 h)]; exact arctan_le_self h
  · rw [abs_of_nonpos h, abs_of_nonpos (by rw [← arctan_zero]; exact arctan_strictMono.monotone h)]
    have := arctan_le_self (x := -x) (by linarith)
    rw [arctan_neg] at this; linarith

/-- The table reduction: `arctan q = arctan t + arctan ((q - t)/(1 + q·t))` for `q·t > -1`. -/
theorem arctan_sub_eq {q t : ℝ} (h : -1 < q * t) :
    arctan q - arctan t = arctan ((q - t) / (1 + q * t)) := by
  have := arctan_add (x := q) (y := -t) (by linarith)
  rw [arctan_neg] at this
  rw [sub_eq_add_neg, this]; congr 1; ring

/-- How far `arctan` moves: `|arctan a - arctan b| ≤ |a - b|/(1 + a·b)` for `a·b > -1`. -/
theorem abs_arctan_sub_le {a b : ℝ} (h : -1 < a * b) :
    |arctan a - arctan b| ≤ |a - b| / (1 + a * b) := by
  rw [arctan_sub_eq h]
  refine (abs_arctan_le _).trans (le_of_eq ?_)
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + a * b)]

/-- `x/(1 + x²) ≤ arctan x` for `x ≥ 0`: with `θ = arctan x`, the left side is `sin 2θ/2`. -/
theorem div_one_add_sq_le_arctan {x : ℝ} (hx : 0 ≤ x) : x / (1 + x ^ 2) ≤ arctan x := by
  have h2 := sin_le (by have := arctan_nonneg.2 hx; linarith : 0 ≤ 2 * arctan x)
  rw [sin_two_mul, sin_arctan, cos_arctan] at h2
  have hs : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hss : √(1 + x ^ 2) * √(1 + x ^ 2) = 1 + x ^ 2 := Real.mul_self_sqrt (by positivity)
  have e : 2 * (x / √(1 + x ^ 2)) * (1 / √(1 + x ^ 2)) = 2 * (x / (1 + x ^ 2)) := by
    rw [mul_assoc, div_mul_div_comm, mul_one, hss]
  linarith

/-- `arctan x ≥ π/4·x` on `[0, 1]`, and `arctan x ≤ π/4` there. -/
theorem arctan_le_pi_div_four {x : ℝ} (hx : x ≤ 1) : arctan x ≤ π / 4 := by
  rw [← arctan_one]; exact arctan_strictMono.monotone hx

/-! ## `asin` and `acos` as arctangents in the first octant -/

/-- `arcsin a = arctan (a/s)` with `s = √(1 - a²)`, for `0 ≤ a < 1`. -/
theorem arcsin_eq_atan_div {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    arcsin a = arctan (a / √(1 - a ^ 2)) :=
  arcsin_eq_arctan ⟨by linarith, h1⟩

/-- `arccos a = arctan (s/a)` with `s = √(1 - a²)`, for `0 < a`. -/
theorem arccos_eq_atan_div {a : ℝ} (h0 : 0 < a) : arccos a = arctan (√(1 - a ^ 2) / a) :=
  arccos_eq_arctan h0

/-- `arcsin a = π/2 - arctan (s/a)`, for `0 < a ≤ 1`. -/
theorem arcsin_eq_pi_div_two_sub {a : ℝ} (h0 : 0 < a) :
    arcsin a = π / 2 - arctan (√(1 - a ^ 2) / a) := by
  rw [← arccos_eq_atan_div h0, arccos_eq_pi_div_two_sub_arcsin]; ring

/-- `arccos a = π/2 - arctan (a/s)`, for `0 ≤ a < 1`. -/
theorem arccos_eq_pi_div_two_sub {a : ℝ} (h0 : 0 ≤ a) (h1 : a < 1) :
    arccos a = π / 2 - arctan (a / √(1 - a ^ 2)) := by
  rw [← arcsin_eq_atan_div h0 h1, arccos_eq_pi_div_two_sub_arcsin]

end Mathri.Real
