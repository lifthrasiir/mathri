/-
`atan2(y, x)/π` next to its exact values `±1/2` (`x` small against `y`) and `±1` (`y` small against
`x < 0`): no binary32 lies within `2^-25` of them but themselves, so that a strict enclosure for one
quotient is one for every smaller quotient of the same signs (`near_enclX`). The interval program runs
its kernel on a quotient of `2^-25` in their place.
-/
module

public import Mathri.F32.Directed
public import Mathri.Real.Atan2
import Mathri.F32.Grid
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi.F32.IN

open Mathri.F32 FloatLib.Floats
open Mathri.Real (atan2R)

/-- `F` and `F'` on the same side of `C`, nearer than `2^-25`. -/
def SameSide (C F F' : ℝ) : Prop :=
  (C < F ∧ C < F' ∧ F < C + 1 / 2 ^ 25 ∧ F' < C + 1 / 2 ^ 25) ∨
    (F < C ∧ F' < C ∧ C - 1 / 2 ^ 25 < F ∧ C - 1 / 2 ^ 25 < F')

private theorem grid_near {C : ℝ} {n : ℤ} (hC : C = n / 2 ^ 25) (h1 : 1 / 2 ≤ |C|) {z : ℝ} (hz : OnGrid z) :
    z ≤ C - 1 / 2 ^ 25 ∨ z = C ∨ C + 1 / 2 ^ 25 ≤ z := by
  by_cases h : |z - C| < 1 / 2 ^ 25
  · have h2 : (2 : ℝ) ^ (-2 : ℤ) ≤ |z| := by
      have := abs_sub_abs_le_abs_sub C z
      rw [abs_sub_comm C z] at this
      have e : (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 := by norm_num
      have e2 : (1 : ℝ) / 2 ^ 25 ≤ 1 / 4 := by norm_num
      rw [e]; linarith only [this, h, h1, e2]
    obtain ⟨m, hm⟩ := exists_int_of_le hz (-2) h2
    have hm' : z = m / 2 ^ 25 := by
      rw [hm, show (-2 : ℤ) - 23 = -25 by norm_num, zpow_neg, div_eq_mul_inv]; norm_num
    refine .inr (.inl ?_)
    rw [hm', hC, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 25)] at h
    have h3 : |(m : ℝ) - n| < 1 := by
      have := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 25)).1 h
      exact this
    have h4 : |m - n| < 1 := by exact_mod_cast h3
    have h5 : m = n := by have := Int.abs_lt_one_iff.1 h4; omega
    rw [hm', hC, h5]
  · rcases le_abs.1 (not_lt.1 h) with h | h
    · exact .inr (.inr (by linarith only [h]))
    · exact .inl (by linarith only [h])

/-- No grid point lies between `F` and `F'`, and they have one sign. -/
theorem sameSide_gap {C F F' : ℝ} {n : ℤ} (hC : C = n / 2 ^ 25) (h1 : 1 / 2 ≤ |C|) (h : SameSide C F F') :
    (∀ g, OnGrid g → min F F' ≤ g → g ≤ max F F' → False) ∧ (F' < 0 ↔ F < 0) := by
  have e : (1 : ℝ) / 2 ^ 25 ≤ 1 / 4 := by norm_num
  constructor
  · intro g hg l u
    rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> rcases grid_near hC h1 hg with k | k | k <;>
      rcases min_le_iff.1 l with l | l <;> rcases le_max_iff.1 u with u | u <;>
      linarith only [a, b, c, d, k, l, u]
  · rcases le_abs.1 h1 with k | k <;> rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      constructor <;> intro g <;> linarith only [a, b, c, d, k, e, g]

/-- **An enclosure of `F'` encloses `F`.** -/
theorem near_enclX {C F F' : ℝ} {n : ℤ} (hC : C = n / 2 ^ 25) (h1 : 1 / 2 ≤ |C|) (h : SameSide C F F')
    {lo hi : Binary32} (he : EnclX lo hi F') : EnclX lo hi F := by
  have key : ∀ z : Binary32, Fin32 z → (val z ≤ F' → val z ≤ F) ∧ (F' ≤ val z → F ≤ val z) ∧ val z ≠ F := by
    intro z fz
    rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> rcases grid_near hC h1 (onGrid_val fz) with g | g | g <;>
      refine ⟨fun k => ?_, fun k => ?_, fun k => ?_⟩ <;> linarith only [a, b, c, d, g, k]
  have hs : (0 < F → 0 < F') ∧ (F < 0 → F' < 0) := by
    have e : (1 : ℝ) / 2 ^ 25 ≤ 1 / 4 := by norm_num
    rcases le_abs.1 h1 with k | k <;> rcases h with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      refine ⟨fun g => ?_, fun g => ?_⟩ <;> linarith only [a, b, c, d, k, e, g]
  obtain ⟨⟨l, u, m⟩, -, s1, s2⟩ := he
  exact ⟨⟨l.imp_right fun l => ⟨l.1, (key lo l.1).1 l.2⟩, u.imp_right fun u => ⟨u.1, (key hi u.1).2.1 u.2⟩, m⟩,
    fun _ z fz => (key z fz).2.2, fun k => s1 (hs.1 k), fun k => s2 (hs.2 k)⟩

private theorem arctan_small {q : ℝ} (h0 : 0 < q) (h : q < 1 / 2 ^ 24) :
    0 < 1 / Real.pi * Real.arctan q ∧ 1 / Real.pi * Real.arctan q < 1 / 2 ^ 25 := by
  have hp := Real.pi_gt_three
  have h1 := Real.arctan_pos.2 h0
  have h2 := (le_abs_self _).trans (Mathri.Real.abs_arctan_le q)
  rw [abs_of_pos h0] at h2
  have hp0 : 0 < 1 / Real.pi := by positivity
  refine ⟨mul_pos hp0 h1, ?_⟩
  rw [one_div_mul_eq_div, div_lt_iff₀ (by linarith only [hp])]
  have : (1 : ℝ) / 2 ^ 25 * 3 ≤ 1 / 2 ^ 25 * Real.pi := mul_le_mul_of_nonneg_left hp.le (by positivity)
  have e : (1 : ℝ) / 2 ^ 24 ≤ 1 / 2 ^ 25 * 3 := by norm_num
  linarith only [h, h2, this, e]

/-- `x` small against `y`: next to `±1/2`. -/
theorem near_half {y x x' : ℝ} (hy : y ≠ 0) (hx : x ≠ 0) (hx' : x' ≠ 0) (hs : 0 < x' ↔ 0 < x)
    (h : |x| < 1 / 2 ^ 24 * |y|) (h' : |x'| < 1 / 2 ^ 24 * |y|) :
    ∃ (C : ℝ) (n : ℤ), C = n / 2 ^ 25 ∧ 1 / 2 ≤ |C| ∧
      SameSide C (1 / Real.pi * atan2R y x) (1 / Real.pi * atan2R y x') := by
  have hy0 := abs_pos.2 hy
  have e : ∀ z : ℝ, z ≠ 0 → |z| < 1 / 2 ^ 24 * |y| → 1 / Real.pi * atan2R y z = (if 0 < y then 1 else -1) *
      (1 / 2 + (if 0 < z then -1 else 1) * (1 / Real.pi * Real.arctan (|z| / |y|))) := by
    intro z hz _
    have hz0 := abs_pos.2 hz
    have hp := Real.pi_pos.ne'
    rw [Mathri.Real.atan2R_abs hy hz, Mathri.Real.arctan_eq_pi_div_two_sub_inv (div_pos hy0 hz0), one_div_div]
    split_ifs <;> field_simp <;> ring
  have a := arctan_small (div_pos (abs_pos.2 hx) hy0) ((div_lt_iff₀ hy0).2 h)
  have a' := arctan_small (div_pos (abs_pos.2 hx') hy0) ((div_lt_iff₀ hy0).2 h')
  rw [e x hx h, e x' hx' h']
  simp only [hs]
  generalize 1 / Real.pi * Real.arctan (|x| / |y|) = t at *
  generalize 1 / Real.pi * Real.arctan (|x'| / |y|) = t' at *
  by_cases g : 0 < y
  · refine ⟨1 / 2, 2 ^ 24, by norm_num, by norm_num, ?_⟩
    simp only [g, ite_true]
    by_cases k : 0 < x
    · simp only [k, ite_true]
      exact .inr ⟨by linarith only [a.1], by linarith only [a'.1], by linarith only [a.2], by linarith only [a'.2]⟩
    · simp only [k, ite_false]
      exact .inl ⟨by linarith only [a.1], by linarith only [a'.1], by linarith only [a.2], by linarith only [a'.2]⟩
  · refine ⟨-(1 / 2), -2 ^ 24, by norm_num, by norm_num, ?_⟩
    simp only [g, ite_false]
    by_cases k : 0 < x
    · simp only [k, ite_true]
      exact .inl ⟨by linarith only [a.1], by linarith only [a'.1], by linarith only [a.2], by linarith only [a'.2]⟩
    · simp only [k, ite_false]
      exact .inr ⟨by linarith only [a.1], by linarith only [a'.1], by linarith only [a.2], by linarith only [a'.2]⟩

/-- `y` small against `x < 0`: next to `±1`. -/
theorem near_one {y y' x : ℝ} (hy : y ≠ 0) (hy' : y' ≠ 0) (hx : x < 0) (hs : 0 < y' ↔ 0 < y)
    (h : |y| < 1 / 2 ^ 24 * |x|) (h' : |y'| < 1 / 2 ^ 24 * |x|) :
    ∃ (C : ℝ) (n : ℤ), C = n / 2 ^ 25 ∧ 1 / 2 ≤ |C| ∧
      SameSide C (1 / Real.pi * atan2R y x) (1 / Real.pi * atan2R y' x) := by
  have hx0 := abs_pos.2 hx.ne
  have e : ∀ z : ℝ, z ≠ 0 → 1 / Real.pi * atan2R z x = (if 0 < z then 1 else -1) *
      (1 - 1 / Real.pi * Real.arctan (|z| / |x|)) := by
    intro z hz
    have hp := Real.pi_pos.ne'
    rw [Mathri.Real.atan2R_abs hz hx.ne, ite_eq_right (not_lt.2 hx.le)]
    split_ifs <;> field_simp
  have a := arctan_small (div_pos (abs_pos.2 hy) hx0) ((div_lt_iff₀ hx0).2 h)
  have a' := arctan_small (div_pos (abs_pos.2 hy') hx0) ((div_lt_iff₀ hx0).2 h')
  rw [e y hy, e y' hy']
  simp only [hs]
  generalize 1 / Real.pi * Real.arctan (|y| / |x|) = t at *
  generalize 1 / Real.pi * Real.arctan (|y'| / |x|) = t' at *
  by_cases g : 0 < y
  · refine ⟨1, 2 ^ 25, by norm_num, by norm_num, ?_⟩
    simp only [g, ite_true]
    exact .inr ⟨by linarith only [a.1], by linarith only [a'.1], by linarith only [a.2], by linarith only [a'.2]⟩
  · refine ⟨-1, -2 ^ 25, by norm_num, by norm_num, ?_⟩
    simp only [g, ite_false]
    exact .inl ⟨by linarith only [a.1], by linarith only [a'.1], by linarith only [a.2], by linarith only [a'.2]⟩

end Mathri.Atanpi.F32.IN
