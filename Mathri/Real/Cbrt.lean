/-
The real cube root `cbrt v` (`v^(1/3)`, odd on the negatives): the unique real whose cube is `v`
(`cbrt_pow3`, `cbrt_eq_of_pow3`), so every fact about it is one about cubes: it is odd, strictly
monotone, multiplicative, and takes `y·2^k` to the cube root of `y` times `2^(k/3)` when `3 ∣ k`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Real

/-- The real cube root: `v^(1/3)` for `v ≥ 0`, and `-(-v)^(1/3)` below. -/
noncomputable def cbrt (v : ℝ) : ℝ :=
  if 0 ≤ v then v ^ (1 / 3 : ℝ) else -((-v) ^ (1 / 3 : ℝ))

private theorem rpow_third_pow3 {v : ℝ} (hv : 0 ≤ v) : (v ^ (1 / 3 : ℝ)) ^ 3 = v := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hv]; norm_num

/-- **The cube of the cube root.** -/
theorem cbrt_pow3 (v : ℝ) : cbrt v ^ 3 = v := by
  unfold cbrt
  split_ifs with h
  · exact rpow_third_pow3 h
  · rw [neg_pow, rpow_third_pow3 (by linarith)]; ring

/-- Cubing is strictly monotone. -/
theorem pow3_strictMono : StrictMono fun a : ℝ => a ^ 3 := Odd.strictMono_pow (by decide)

/-- **The cube root is the only real of its cube.** -/
theorem cbrt_eq_of_pow3 {v y : ℝ} (h : y ^ 3 = v) : cbrt v = y :=
  pow3_strictMono.injective (by simp only [cbrt_pow3, h])

theorem cbrt_lt_cbrt {a b : ℝ} (h : a < b) : cbrt a < cbrt b := by
  rw [← pow3_strictMono.lt_iff_lt]; simp only [cbrt_pow3]; exact h

theorem cbrt_le_cbrt {a b : ℝ} (h : a ≤ b) : cbrt a ≤ cbrt b := by
  rw [← pow3_strictMono.le_iff_le]; simp only [cbrt_pow3]; exact h

/-- Comparing with a cube root through cubes. -/
theorem lt_cbrt_iff {a v : ℝ} : a < cbrt v ↔ a ^ 3 < v := by
  rw [← pow3_strictMono.lt_iff_lt]; simp only [cbrt_pow3]

theorem cbrt_lt_iff {a v : ℝ} : cbrt v < a ↔ v < a ^ 3 := by
  rw [← pow3_strictMono.lt_iff_lt]; simp only [cbrt_pow3]

theorem cbrt_neg (v : ℝ) : cbrt (-v) = -cbrt v :=
  cbrt_eq_of_pow3 (by rw [neg_pow, cbrt_pow3]; ring)

theorem cbrt_zero : cbrt 0 = 0 := cbrt_eq_of_pow3 (by norm_num)

theorem cbrt_pos {v : ℝ} (h : 0 < v) : 0 < cbrt v := by
  rw [← cbrt_zero]; exact cbrt_lt_cbrt h

theorem cbrt_neg_of_neg {v : ℝ} (h : v < 0) : cbrt v < 0 := by
  rw [← cbrt_zero]; exact cbrt_lt_cbrt h

theorem cbrt_mul (a b : ℝ) : cbrt (a * b) = cbrt a * cbrt b :=
  cbrt_eq_of_pow3 (by rw [mul_pow, cbrt_pow3, cbrt_pow3])

theorem cbrt_abs (v : ℝ) : cbrt |v| = |cbrt v| := by
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (by rw [← cbrt_zero]; exact cbrt_le_cbrt h)]
  · rw [abs_of_neg h, abs_of_neg (cbrt_neg_of_neg h), cbrt_neg]

/-- `cbrt (2^(3k)) = 2^k`. -/
theorem cbrt_two_zpow_three (k : ℤ) : cbrt ((2 : ℝ) ^ (3 * k)) = 2 ^ k :=
  cbrt_eq_of_pow3 (by rw [← zpow_natCast, ← zpow_mul]; ring_nf)

/-- `|a - b|` from the cubes: `|a³ - b³| = |a - b|·(a² + ab + b²)`. -/
theorem abs_sub_le_of_cubes {a b c : ℝ} (hc : 0 < c) (hab : c ≤ a ^ 2 + a * b + b ^ 2) :
    |a - b| ≤ |a ^ 3 - b ^ 3| / c := by
  rw [le_div_iff₀ hc,
    show a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) by ring, abs_mul,
    abs_of_nonneg (hc.le.trans hab)]
  exact mul_le_mul_of_nonneg_left hab (abs_nonneg _)

end Mathri.Real
