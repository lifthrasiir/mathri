/-
Error bounds that add up through sums and products, for the polynomials of the kernels of `erf⁻¹`:
`Rel a A M γ`: `a` is within `γ·M` of the real `A`, `M ≥ |A|` a bound that the operations carry along (of a
polynomial, the sum of its terms' magnitudes). An operation adds `2.1·u`, with FMA or without.
-/
module

public import Mathri.F64.FmaN
import Mathri.F64.Near
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Erfinv

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `a` is within `γ·M` of `A`, `|A| ≤ M`. -/
def Rel (a : Binary64) (A M γ : ℝ) : Prop := Fin64 a ∧ |A| ≤ M ∧ |val a - A| ≤ γ * M

private theorem eta_le {M : ℝ} (h : 1 / 2 ^ 900 ≤ M) : η ≤ u * M / 16 := by
  have h1 : η * 16 ≤ u * (1 / 2 ^ 900) := by
    have : η = 1 / 2 ^ 1075 := by norm_num
    rw [this, u_eq]; norm_num
  have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ u)
  linarith only [h1, this]

private theorem prod_le {x y A B Ma Mb ga gb : ℝ} (hA : |A| ≤ Ma) (hB : |B| ≤ Mb)
    (ha : |x - A| ≤ ga * Ma) (hb : |y - B| ≤ gb * Mb) (ga8 : ga ≤ 1 / 2 ^ 30) (gb8 : gb ≤ 1 / 2 ^ 30) :
    |x * y - A * B| ≤ (ga + gb + ga * gb) * (Ma * Mb) ∧ |x * y| ≤ 65 / 64 * (Ma * Mb) := by
  have a0 : 0 ≤ Ma := (abs_nonneg _).trans hA
  have b0 : 0 ≤ Mb := (abs_nonneg _).trans hB
  have h1 : |(x - A) * (y - B)| ≤ ga * Ma * (gb * Mb) := pm ha hb
  have h2 : |(x - A) * B| ≤ ga * Ma * Mb := pm ha hB
  have h3 : |A * (y - B)| ≤ Ma * (gb * Mb) := pm hA hb
  have hx : |x| ≤ 257 / 256 * Ma := by
    have h4 := abs_le_of_sub ha; have := mul_le_mul_of_nonneg_right ga8 a0
    linarith only [h4, this, hA, a0]
  have hy : |y| ≤ 257 / 256 * Mb := by
    have h4 := abs_le_of_sub hb; have := mul_le_mul_of_nonneg_right gb8 b0
    linarith only [h4, this, hB, b0]
  refine ⟨?_, (pm hx hy).trans (by linarith only [mul_nonneg a0 b0])⟩
  rw [show x * y - A * B = (x - A) * (y - B) + (x - A) * B + A * (y - B) by ring]
  have h4 := abs_add_le ((x - A) * (y - B) + (x - A) * B) (A * (y - B))
  have h5 := abs_add_le ((x - A) * (y - B)) ((x - A) * B)
  linarith only [h1, h2, h3, h4, h5]

/-- A rounded product. -/
theorem Rel.mul {a b : Binary64} {A B Ma Mb ga gb g : ℝ} (ha : Rel a A Ma ga) (hb : Rel b B Mb gb)
    (ga8 : ga ≤ 1 / 2 ^ 30) (gb8 : gb ≤ 1 / 2 ^ 30) (h0 : 1 / 2 ^ 900 ≤ Ma * Mb) (h1 : Ma * Mb ≤ 2 ^ 900)
    (hg : ga + gb + ga * gb + 21 / 10 * u ≤ g) : Rel (a * b) (A * B) (Ma * Mb) g := by
  obtain ⟨fa, hA, ea⟩ := ha
  obtain ⟨fb, hB, eb⟩ := hb
  obtain ⟨p1, p2⟩ := prod_le hA hB ea eb ga8 gb8
  have hf : Fin64 (a * b) := mul_fin fa fb (p2.trans (by
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 123 * 2 ^ 900 := by norm_num
    rw [this]; linarith only [h1, h0, (by norm_num : (65 : ℝ) / 64 * 2 ^ 900 ≤ 2 ^ 123 * 2 ^ 900)]))
  refine ⟨hf, pm hA hB, ?_⟩
  have hr := roundAt_err (val a * val b)
  rw [← mul_val hf] at hr
  have h2 := eta_le h0
  have h3 := mul_le_mul_of_nonneg_left p2 (by positivity : (0 : ℝ) ≤ u)
  have h4 := abs_sub_le (val (a * b)) (val a * val b) (A * B)
  have h5 := mul_le_mul_of_nonneg_right hg (le_trans (by positivity) h0)
  have h6 : 0 ≤ u * (Ma * Mb) := mul_nonneg (by positivity) (le_trans (by positivity) h0)
  generalize u = U at *
  generalize η = E at *
  linarith only [hr, h2, h3, h4, h5, h6, p1]

/-- `ab + c`, with FMA or without. -/
theorem Rel.fmaN (nf : Bool) {a b c : Binary64} {A B C Ma Mb Mc ga gb gc g : ℝ} (ha : Rel a A Ma ga)
    (hb : Rel b B Mb gb) (hc : Rel c C Mc gc) (ga8 : ga ≤ 1 / 2 ^ 30) (gb8 : gb ≤ 1 / 2 ^ 30) (gc8 : gc ≤ 1 / 2 ^ 30)
    (h0 : 1 / 2 ^ 900 ≤ Mc) (h1 : Ma * Mb ≤ 2 ^ 900) (h2 : Mc ≤ 2 ^ 900)
    (hg : ga + gb + ga * gb + 21 / 10 * u ≤ g) (hg' : gc + 21 / 10 * u ≤ g) :
    Rel (F64.fmaN nf a b c) (A * B + C) (Ma * Mb + Mc) g := by
  obtain ⟨fa, hA, ea⟩ := ha
  obtain ⟨fb, hB, eb⟩ := hb
  obtain ⟨fc, hC, ec⟩ := hc
  obtain ⟨p1, p2⟩ := prod_le hA hB ea eb ga8 gb8
  have c0 : 0 ≤ Mc := le_trans (by positivity) h0
  have ab0 : 0 ≤ Ma * Mb := mul_nonneg ((abs_nonneg _).trans hA) ((abs_nonneg _).trans hB)
  have hcv : |val c| ≤ 257 / 256 * Mc := by
    have h4 := abs_le_of_sub ec; have := mul_le_mul_of_nonneg_right gc8 c0
    linarith only [h4, this, hC, c0]
  have big : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 100 * 2 ^ 900 := by norm_num
  have b2 : (2 : ℝ) * 2 ^ 900 ≤ 2 ^ 100 * 2 ^ 900 := by norm_num
  obtain ⟨hf, δ, hδ, -, hv⟩ := fmaN_round nf fa fb fc (by rw [big]; linarith only [p2, h1, b2, ab0])
    (by rw [big]; linarith only [hcv, h2, b2, c0])
  have he := eta_le h0
  have u0 : (0 : ℝ) ≤ u := by positivity
  have u1 : (u : ℝ) ≤ 1 / 2 ^ 20 := by rw [u_eq]; norm_num
  have q1 := mul_le_mul_of_nonneg_left p2 u0
  have q2 := mul_nonneg u0 ab0
  have q3 := mul_nonneg u0 c0
  have q4 := mul_le_mul_of_nonneg_right u1 ab0
  have q5 := mul_le_mul_of_nonneg_right u1 c0
  have hs : |val a * val b + δ + val c| ≤ 33 / 32 * (Ma * Mb) + 33 / 32 * Mc := by
    have a1 := abs_add_le (val a * val b + δ) (val c)
    have a2 := abs_add_le (val a * val b) δ
    generalize u = U at *
    generalize η = E at *
    linarith only [a1, a2, p2, hδ, he, q1, q4, q5, hcv, ab0, c0]
  have hr := roundAt_err (val a * val b + δ + val c)
  rw [← hv] at hr
  have hs' := mul_le_mul_of_nonneg_left hs u0
  refine ⟨hf, (abs_add_le _ _).trans (add_le_add (pm hA hB) hC), ?_⟩
  have e : val (F64.fmaN nf a b c) - (A * B + C) =
      (val (F64.fmaN nf a b c) - (val a * val b + δ + val c)) + (val a * val b - A * B) + δ +
        (val c - C) := by ring
  rw [e]
  have a1 := abs_add_le ((val (F64.fmaN nf a b c) - (val a * val b + δ + val c)) +
    (val a * val b - A * B) + δ) (val c - C)
  have a2 := abs_add_le ((val (F64.fmaN nf a b c) - (val a * val b + δ + val c)) +
    (val a * val b - A * B)) δ
  have a3 := abs_add_le (val (F64.fmaN nf a b c) - (val a * val b + δ + val c)) (val a * val b - A * B)
  have g1 := mul_le_mul_of_nonneg_right hg ab0
  have g2 := mul_le_mul_of_nonneg_right hg' c0
  generalize u = U at *
  generalize η = E at *
  linarith only [a1, a2, a3, g1, g2, hr, hs', hδ, he, q1, q2, q3, ec, p1]

/-- A coefficient, its magnitude bounded away from zero. -/
theorem Rel.coef {c : Binary64} {q : ℝ} (fc : Fin64 c) (h : val c = q) :
    Rel c q (|q| + 1 / 2 ^ 300) 0 :=
  ⟨fc, by linarith only [(by positivity : (0 : ℝ) ≤ 1 / 2 ^ 300)], by rw [h, sub_self, abs_zero, zero_mul]⟩

end Mathri.Special.Erfinv
