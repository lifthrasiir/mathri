/-
The double-double quotient of the binary64 `tgamma` kernel on real numbers: the remainder steps
(`div_rem`) and the quotient (`div_alg`), each rounding given by its error bound.
-/
module

public import Mathlib.Basic.Real.Basic
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64

set_option exponentiation.threshold 2000

theorem habs_mul_le {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- The remainder steps on real numbers, relative to `|A|`. -/
theorem div_rem {A B a b Q1 P E T1 R U W S : ℝ} (hA0 : 1 / 2 ^ 60 ≤ |A|)
    (h1 : |Q1 * B - A| ≤ 1 / 2 ^ 53 * |A| + 1 / 2 ^ 900)
    (hE : E = Q1 * B - P) (hP : |P - Q1 * B| ≤ 1 / 2 ^ 53 * |Q1 * B| + 1 / 2 ^ 1000)
    (hT1 : |T1 - (A - P)| ≤ 1 / 2 ^ 53 * |A - P| + 1 / 2 ^ 1000)
    (hR : |R - (T1 - E)| ≤ 1 / 2 ^ 53 * |T1 - E| + 1 / 2 ^ 1000)
    (hU : |U - (R + a)| ≤ 1 / 2 ^ 53 * |R + a| + 1 / 2 ^ 1000)
    (hW : |W - Q1 * b| ≤ 1 / 2 ^ 53 * |Q1 * b| + 1 / 2 ^ 1000)
    (hS : |S - (U - W)| ≤ 1 / 2 ^ 53 * |U - W| + 1 / 2 ^ 1000)
    (ha : |a| ≤ 1 / 2 ^ 45 * |A|) (hb : |Q1 * b| ≤ 1 / 2 ^ 45 * |Q1 * B|) :
    |S - (A - Q1 * B + a - Q1 * b)| ≤ 1 / 2 ^ 92 * |A| ∧ |S| ≤ 1 / 2 ^ 42 * |A| := by
  have hA : (0 : ℝ) ≤ |A| := abs_nonneg A
  have tiny : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 800 * |A| := by
    have := mul_le_mul_of_nonneg_left hA0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 800)
    linarith only [this]
  have hQB : |Q1 * B| ≤ 2 * |A| := by
    have := abs_le_of_sub h1; linarith only [this, tiny, hA]
  have hAP : |A - P| ≤ 1 / 2 ^ 51 * |A| := by
    have e : A - P = (P - Q1 * B) * (-1) + (A - Q1 * B) := by ring
    rw [e]
    have := abs_add_le ((P - Q1 * B) * (-1)) (A - Q1 * B)
    rw [abs_mul, abs_neg, abs_one, mul_one, abs_sub_comm A] at this
    linarith only [this, hP, h1, hQB, tiny, hA]
  have hTE : T1 - E - (A - Q1 * B) = T1 - (A - P) := by rw [hE]; ring
  have hR' : |R - (A - Q1 * B)| ≤ 1 / 2 ^ 102 * |A| := by
    have e : R - (A - Q1 * B) = (R - (T1 - E)) + (T1 - E - (A - Q1 * B)) := by ring
    rw [e, hTE]
    have h2 := abs_add_le (R - (T1 - E)) (T1 - (A - P))
    have h3 : |T1 - E| ≤ |A - Q1 * B| + |T1 - (A - P)| := by
      have := abs_add_le (A - Q1 * B) (T1 - E - (A - Q1 * B))
      rw [hTE] at this; rwa [show A - Q1 * B + (T1 - (A - P)) = T1 - E by rw [hE]; ring] at this
    rw [abs_sub_comm A] at h3
    have h4 : 1 / 2 ^ 53 * |T1 - E| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 53 * |A| + 1 / 2 ^ 900 +
        (1 / 2 ^ 53 * (1 / 2 ^ 51 * |A|) + 1 / 2 ^ 1000)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have := mul_le_mul_of_nonneg_left hAP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [h3, h1, hT1, this]
    have h5 := mul_le_mul_of_nonneg_left hAP (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [h2, hR, hT1, h4, h5, tiny, hA]
  have hRb : |R| ≤ 1 / 2 ^ 51 * |A| := by
    have := abs_le_of_sub hR'
    rw [abs_sub_comm] at h1
    linarith only [this, h1, tiny, hA]
  have hRa : |R + a| ≤ 1 / 2 ^ 44 * |A| := (abs_add_le _ _).trans (by linarith only [hRb, ha, hA])
  have hQb : |Q1 * b| ≤ 1 / 2 ^ 44 * |A| := by
    have := mul_le_mul_of_nonneg_left hQB (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 45)
    linarith only [hb, this]
  have hU' := abs_le_of_sub hU
  have hW' := abs_le_of_sub hW
  have hUW : |U - W| ≤ 1 / 2 ^ 42 * |A| + 1 / 2 ^ 990 := by
    have := abs_sub U W; linarith only [this, hU', hW', hRa, hQb, hA]
  have e : S - (A - Q1 * B + a - Q1 * b) =
      (S - (U - W)) + (U - (R + a)) - (W - Q1 * b) + (R - (A - Q1 * B)) := by ring
  rw [e]
  have g1 := abs_add_le ((S - (U - W)) + (U - (R + a)) - (W - Q1 * b)) (R - (A - Q1 * B))
  have g2 := abs_sub ((S - (U - W)) + (U - (R + a))) (W - Q1 * b)
  have g3 := abs_add_le (S - (U - W)) (U - (R + a))
  have k1 := mul_le_mul_of_nonneg_left hUW (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have k2 := mul_le_mul_of_nonneg_left hRa (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have k3 := mul_le_mul_of_nonneg_left hQb (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have hS1 : |S - (A - Q1 * B + a - Q1 * b)| ≤ 1 / 2 ^ 92 * |A| := by
    rw [e]; linarith only [g1, g2, g3, hS, hU, hW, hR', k1, k2, k3, tiny, hA]
  refine ⟨by rw [← e]; exact hS1, ?_⟩
  have := abs_le_of_sub hS1
  have h6 : |A - Q1 * B + a - Q1 * b| ≤ |A - Q1 * B| + |a| + |Q1 * b| := by
    have := abs_sub (A - Q1 * B + a) (Q1 * b)
    have := abs_add_le (A - Q1 * B) a
    linarith
  rw [abs_sub_comm] at h1
  linarith only [this, h6, h1, ha, hQb, tiny, hA]

/-- The quotient on real numbers. -/
theorem div_alg {A B a b Q1 S Q2 : ℝ} (hB0 : 0 < |B|) (hAB0 : 1 / 2 ^ 59 ≤ |A / B|)
    (hb : |b| ≤ 1 / 2 ^ 45 * |B|) (ha : |a| ≤ 1 / 2 ^ 45 * |A|)
    (hS : |S - (A - Q1 * B + a - Q1 * b)| ≤ 1 / 2 ^ 92 * |A|) (hSb : |S| ≤ 1 / 2 ^ 42 * |A|)
    (hQ2 : |Q2 - S / B| ≤ 1 / 2 ^ 53 * |S / B| + 1 / 2 ^ 1000) :
    |Q1 + Q2 - (A + a) / (B + b)| ≤ 1 / 2 ^ 84 * |(A + a) / (B + b)| := by
  have hB : B ≠ 0 := abs_pos.1 hB0
  have hD : (1 - 1 / 2 ^ 45) * |B| ≤ |B + b| := by
    have := abs_sub_abs_le_abs_sub B (-b)
    rw [sub_neg_eq_add, abs_neg] at this; linarith only [this, hb]
  have hD0 : 0 < |B + b| := lt_of_lt_of_le (by positivity) hD
  have hDne : B + b ≠ 0 := abs_pos.1 hD0
  have hN : (1 - 1 / 2 ^ 45) * |A| ≤ |A + a| := by
    have := abs_sub_abs_le_abs_sub A (-a)
    rw [sub_neg_eq_add, abs_neg] at this; linarith only [this, ha]
  have hAB : |A / B| = |A| / |B| := abs_div A B
  set ρ := A - Q1 * B + a - Q1 * b with hρ
  have hρb : |ρ| ≤ 1 / 2 ^ 41 * |A| := by
    have h' : |ρ - S| ≤ 1 / 2 ^ 92 * |A| := by rw [abs_sub_comm]; exact hS
    have := abs_le_of_sub h'; linarith only [this, hSb, abs_nonneg A]
  -- `Q1 + ρ/D = N/D`
  have key : Q1 + Q2 - (A + a) / (B + b) =
      (Q2 - S / B) + (S - ρ) / B + ρ * b / (B * (B + b)) := by
    field_simp
    rw [hρ]; ring
  rw [key]
  have t1 : |S / B| ≤ 1 / 2 ^ 42 * |A / B| := by
    rw [abs_div, hAB, mul_div_assoc']; exact div_le_div_of_nonneg_right hSb hB0.le
  have t2 : |(S - ρ) / B| ≤ 1 / 2 ^ 92 * |A / B| := by
    rw [abs_div, hAB, mul_div_assoc']; exact div_le_div_of_nonneg_right hS hB0.le
  have t3 : |ρ * b / (B * (B + b))| ≤ 1 / 2 ^ 85 * |A / B| := by
    rw [abs_div, abs_mul, abs_mul]
    rw [div_le_iff₀ (mul_pos hB0 hD0)]
    have g1 : |ρ| * |b| ≤ 1 / 2 ^ 41 * |A| * (1 / 2 ^ 45 * |B|) :=
      mul_le_mul hρb hb (abs_nonneg _) (by positivity)
    have g2 : 1 / 2 ^ 85 * |A / B| * (|B| * |B + b|) = 1 / 2 ^ 85 * |A| * |B + b| := by
      rw [hAB]; field_simp
    rw [g2]
    have g3 : 1 / 2 ^ 85 * |A| * ((1 - 1 / 2 ^ 45) * |B|) ≤ 1 / 2 ^ 85 * |A| * |B + b| :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    nlinarith [g1, g3, abs_nonneg A, abs_nonneg B]
  have hND : (1 - 1 / 2 ^ 44) * |A / B| ≤ |(A + a) / (B + b)| := by
    rw [abs_div (A + a), hAB, le_div_iff₀ hD0]
    have g1 : |B + b| ≤ (1 + 1 / 2 ^ 45) * |B| := by
      have := abs_add_le B b; linarith only [this, hb]
    have g2 : (1 - 1 / 2 ^ 44) * (|A| / |B|) * |B + b| ≤
        (1 - 1 / 2 ^ 44) * (|A| / |B|) * ((1 + 1 / 2 ^ 45) * |B|) :=
      mul_le_mul_of_nonneg_left g1 (by positivity)
    have g3 : (1 - 1 / 2 ^ 44) * (|A| / |B|) * ((1 + 1 / 2 ^ 45) * |B|) =
        (1 - 1 / 2 ^ 44) * (1 + 1 / 2 ^ 45) * |A| := by field_simp
    nlinarith [g2, g3, hN, abs_nonneg A]
  have g := abs_add_le ((Q2 - S / B) + (S - ρ) / B) (ρ * b / (B * (B + b)))
  have g' := abs_add_le (Q2 - S / B) ((S - ρ) / B)
  have k1 := mul_le_mul_of_nonneg_left t1 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have k2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * |A / B| := by
    have := mul_le_mul_of_nonneg_left hAB0 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 900)
    linarith only [this]
  have k3 := mul_le_mul_of_nonneg_left hND (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 84)
  have hS2 : |(S - ρ) / B| = |(S - (A - Q1 * B + a - Q1 * b)) / B| := by rw [hρ]
  linarith only [g, g', hQ2, k1, t2, t3, k2, k3, abs_nonneg (A / B)]

end Mathri.Tgamma
