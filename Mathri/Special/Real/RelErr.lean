/-
A product and a quotient of two approximate reals: relative errors `α`, up to an absolute `β`.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

@[expose] public section

namespace Mathri.Real

/-- A product of `A ≈ a` and `B ≈ b`, `|a|, |b| ≤ 2`. -/
theorem prod_err {A B a b α β : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1 / 4) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    (ha : |a| ≤ 2) (hb : |b| ≤ 2) (hA : |A - a| ≤ α * |a| + β) (hB : |B - b| ≤ α * |b| + β) :
    |A * B - a * b| ≤ 3 * α * |a * b| + 7 * β := by
  have a0 := abs_nonneg a
  have b0 := abs_nonneg b
  have e : A * B - a * b = (A - a) * (B - b) + a * (B - b) + b * (A - a) := by ring
  have h1 : |(A - a) * (B - b)| ≤ (α * |a| + β) * (α * |b| + β) := by
    rw [abs_mul]; gcongr
  have h2 : |a * (B - b)| ≤ |a| * (α * |b| + β) := by rw [abs_mul]; gcongr
  have h3 : |b * (A - a)| ≤ |b| * (α * |a| + β) := by rw [abs_mul]; gcongr
  have h4 := abs_add_le ((A - a) * (B - b) + a * (B - b)) (b * (A - a))
  have h5 := abs_add_le ((A - a) * (B - b)) (a * (B - b))
  rw [e, abs_mul a b]
  have k1 : α * α * (|a| * |b|) ≤ 1 / 4 * α * (|a| * |b|) := by gcongr
  have k0 : 0 ≤ α * (|a| * |b|) := by positivity
  have k2 : α * |a| * β ≤ 1 / 4 * 2 * β := by gcongr
  have k3 : α * |b| * β ≤ 1 / 4 * 2 * β := by gcongr
  have k4 : β * β ≤ 1 * β := by gcongr
  have k5 : |a| * β ≤ 2 * β := by gcongr
  have k6 : |b| * β ≤ 2 * β := by gcongr
  have x1 : (α * |a| + β) * (α * |b| + β) =
      α * α * (|a| * |b|) + α * |a| * β + α * |b| * β + β * β := by ring
  have x2 : |a| * (α * |b| + β) = α * (|a| * |b|) + |a| * β := by ring
  have x3 : |b| * (α * |a| + β) = α * (|a| * |b|) + |b| * β := by ring
  rw [x1] at h1; rw [x2] at h2; rw [x3] at h3
  linarith only [h1, h2, h3, h4, h5, k1, k0, k2, k3, k4, k5, k6, hβ]

/-- A quotient of `N ≈ n` by `D ≈ d`, `|d| ≥ δ`. -/
theorem quot_err {N D n d α β δ : ℝ} (hα : 0 ≤ α) (hα1 : α ≤ 1 / 4) (hβ : 0 ≤ β) (hδ : 0 < δ)
    (hd : δ ≤ |d|) (hN : |N - n| ≤ α * |n| + β) (hD : |D - d| ≤ α * |d|) :
    D ≠ 0 ∧ |N / D - n / d| ≤ 3 * α * |n / d| + 2 * β / δ := by
  have hd0 : 0 < |d| := hδ.trans_le hd
  have hd' : d ≠ 0 := abs_pos.1 hd0
  have hDl : 3 / 4 * |d| ≤ |D| := by
    have h1 := abs_sub_abs_le_abs_sub d D
    rw [abs_sub_comm] at h1
    have h2 : α * |d| ≤ 1 / 4 * |d| := by gcongr
    linarith only [h1, h2, hD]
  have hD0 : 0 < |D| := lt_of_lt_of_le (by positivity) hDl
  have hD' : D ≠ 0 := abs_pos.1 hD0
  refine ⟨hD', ?_⟩
  have e : N / D - n / d = ((N - n) - n / d * (D - d)) / D := by field_simp; ring
  have h1 : |(N - n) - n / d * (D - d)| ≤ 2 * α * |n| + β := by
    refine (abs_sub _ _).trans ?_
    have : |n / d * (D - d)| ≤ α * |n| := by
      rw [abs_mul, abs_div]
      calc |n| / |d| * |D - d| ≤ |n| / |d| * (α * |d|) := by gcongr
        _ = α * |n| := by field_simp
    linarith only [this, hN]
  rw [e, abs_div, div_le_iff₀ hD0]
  refine h1.trans ?_
  have h2 : (3 * α * |n / d| + 2 * β / δ) * (3 / 4 * |d|) ≤
      (3 * α * |n / d| + 2 * β / δ) * |D| := by gcongr
  refine le_trans ?_ h2
  have h3 : |n / d| * |d| = |n| := by rw [abs_div]; field_simp
  have h4 : β ≤ β / δ * |d| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]; gcongr
  have e2 : (3 * α * |n / d| + 2 * β / δ) * (3 / 4 * |d|) =
      9 / 4 * α * (|n / d| * |d|) + 3 / 2 * (β / δ * |d|) := by ring
  rw [e2, h3]
  have h5 : 0 ≤ α * |n| := by positivity
  linarith only [h4, h5, hβ]

end Mathri.Real
