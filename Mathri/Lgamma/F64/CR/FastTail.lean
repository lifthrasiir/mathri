/-
Estrin's scheme in binary64 on the upper coefficients of a cell of the fast paths
(`Mathri.Lgamma.tailD`), within `2^-51·Σ_j (j+1)·Bs_j·Z^j + 2^-800` (`tailD_spec`).
-/
module

public import Mathri.Lgamma.F64.CR.FastHornD

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Estrin's scheme on the upper coefficients -/

/-- One `pdMA` of the scheme, `a·w + b`, against `A·W + B`: the inputs are within `Ea`, `Eb`
(plus the underflow term `τ`) of `A`, `B`, and `w` within `k` rounding units of `W`. -/
private theorem tail_node (nf : Bool) {a w b : Binary64} {A W B Ma Mw Mb Ea Eb τ k : ℝ}
    (fa : Fin64 a) (fw' : Fin64 w) (fb : Fin64 b) (hA : |A| ≤ Ma) (ha : |val a - A| ≤ Ea + τ)
    (hW : |W| ≤ Mw) (hw : |val w - W| ≤ k / 2 ^ 53 * Mw + 1 / 2 ^ 990) (hMw : Mw ≤ 1 / 2)
    (hB : |B| ≤ Mb) (hb : |val b - B| ≤ Eb + τ) (Ea0 : 0 ≤ Ea) (_Eb0 : 0 ≤ Eb)
    (hEa : Ea ≤ Ma / 2 ^ 40) (hEb : Eb ≤ Mb / 2 ^ 40) (Ma1 : Ma ≤ 2 ^ 61) (Mb1 : Mb ≤ 2 ^ 61)
    (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1 / 2 ^ 700) (_k0 : 0 ≤ k) (k4 : k ≤ 4) :
    Fin64 (pdMA nf a w b) ∧ |val (pdMA nf a w b) - (A * W + B)| ≤
      (Ea * Mw + Eb + (k + 3) / 2 ^ 53 * (Ma * Mw) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * Mb) +
        (3 * τ + 1 / 2 ^ 900) ∧ |A * W + B| ≤ Ma * Mw + Mb := by
  have Ma0 : 0 ≤ Ma := (abs_nonneg _).trans hA
  have Mw0 : 0 ≤ Mw := (abs_nonneg _).trans hW
  have Mb0 : 0 ≤ Mb := (abs_nonneg _).trans hB
  have MM : 0 ≤ Ma * Mw := mul_nonneg Ma0 Mw0
  have av : |val a| ≤ Ma + Ea + τ := by
    have := abs_le_of_sub ha; linarith only [this, hA]
  have wv : |val w| ≤ Mw * (1 + 4 / 2 ^ 53) + 1 / 2 ^ 990 := by
    have h1 := abs_le_of_sub hw
    have h2 := mul_le_mul_of_nonneg_right
      (show k / 2 ^ 53 ≤ 4 / 2 ^ 53 from div_le_div_of_nonneg_right k4 (by positivity)) Mw0
    linarith only [h1, h2, hW]
  have bv : |val b| ≤ Mb + Eb + τ := by
    have := abs_le_of_sub hb; linarith only [this, hB]
  have ab : |val a * val w| ≤ (Ma + Ea + τ) * (Mw * (1 + 4 / 2 ^ 53) + 1 / 2 ^ 990) := by
    rw [abs_mul]
    exact mul_le_mul av wv (abs_nonneg _) (by linarith only [Ma0, Ea0, τ0])
  have t700 : τ ≤ 1 := τ1.trans (by norm_num)
  have av1 : |val a| ≤ 2 ^ 62 := by
    have h : (2 : ℝ) ^ 61 + 2 ^ 61 / 2 ^ 40 + 1 ≤ 2 ^ 62 := by norm_num
    linarith only [av, hEa, Ma1, t700, h]
  have wv1 : |val w| ≤ 1 := by
    have h : (1 : ℝ) / 2 * (1 + 4 / 2 ^ 53) + 1 / 2 ^ 990 ≤ 1 := by norm_num
    linarith only [wv, hMw, h]
  have big : (2 : ℝ) ^ 62 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h1 : |val a * val w| ≤ 2 ^ 900 := by
    rw [abs_mul]
    refine le_trans ?_ big
    exact (mul_le_mul av1 wv1 (abs_nonneg _) (by positivity)).trans (le_of_eq (mul_one _))
  have h2 : |val b| ≤ 2 ^ 900 := by
    refine le_trans ?_ big
    have h : (2 : ℝ) ^ 61 + 2 ^ 61 / 2 ^ 40 + 1 ≤ 2 ^ 62 := by norm_num
    linarith only [bv, hEb, Mb1, t700, h]
  obtain ⟨f, e⟩ := op_ma' nf fa fw' fb h1 h2
  have AW : |A * W + B| ≤ Ma * Mw + Mb := by
    refine (abs_add_le _ _).trans (add_le_add ?_ hB)
    rw [abs_mul]; exact mul_le_mul hA hW (abs_nonneg _) Ma0
  refine ⟨f, ?_, AW⟩
  -- the products, with the underflow terms
  have c1 := mul_le_mul_of_nonneg_right Ma1 (show (0 : ℝ) ≤ 1 / 2 ^ 990 by positivity)
  have c2 := mul_le_mul_of_nonneg_left hMw τ0
  have c3 := mul_le_mul_of_nonneg_right hEa Mw0
  have c4 := mul_le_mul_of_nonneg_right (hEa.trans
    (div_le_div_of_nonneg_right Ma1 (by positivity)))
    (show (0 : ℝ) ≤ 1 / 2 ^ 990 by positivity)
  have c5 := mul_le_mul_of_nonneg_right τ1 (show (0 : ℝ) ≤ 1 / 2 ^ 990 by positivity)
  have c6 : |val a * val w| ≤ Ma * Mw * (1 + 1 / 2 ^ 39) + τ + 1 / 2 ^ 920 := by
    have n : (2 : ℝ) ^ 61 * (1 / 2 ^ 990) + 2 ^ 61 / 2 ^ 40 * (1 / 2 ^ 990) +
        1 / 2 ^ 700 * (1 / 2 ^ 990) ≤ 1 / 2 ^ 920 := by norm_num
    have e1 : (Ma + Ea + τ) * (Mw * (1 + 4 / 2 ^ 53) + 1 / 2 ^ 990) =
        Ma * Mw * (1 + 4 / 2 ^ 53) + (Ea * Mw) * (1 + 4 / 2 ^ 53) + (τ * Mw) * (1 + 4 / 2 ^ 53) +
          (Ma * (1 / 2 ^ 990) + Ea * (1 / 2 ^ 990) + τ * (1 / 2 ^ 990)) := by ring
    have d : (Ea * Mw) * (1 + 4 / 2 ^ 53) ≤ Ma * Mw / 2 ^ 40 * (1 + 4 / 2 ^ 53) := by
      refine mul_le_mul_of_nonneg_right (c3.trans (le_of_eq (by ring))) (by positivity)
    have g : (τ * Mw) * (1 + 4 / 2 ^ 53) ≤ τ := by
      have := mul_le_mul_of_nonneg_right c2 (show (0 : ℝ) ≤ 1 + 4 / 2 ^ 53 by positivity)
      have n2 : (1 : ℝ) / 2 * (1 + 4 / 2 ^ 53) ≤ 1 := by norm_num
      have := mul_le_mul_of_nonneg_left n2 τ0
      linarith only [this, ‹τ * Mw * (1 + 4 / 2 ^ 53) ≤ τ * (1 / 2) * (1 + 4 / 2 ^ 53)›]
    have n3 : (4 : ℝ) / 2 ^ 53 + (1 + 4 / 2 ^ 53) / 2 ^ 40 ≤ 1 / 2 ^ 39 := by norm_num
    have m := mul_le_mul_of_nonneg_left n3 MM
    linarith only [ab, e1, d, g, c1, c4, c5, n, m]
  have diff : val a * val w - A * W = (val a - A) * val w + A * (val w - W) := by ring
  have d1 : |(val a - A) * val w| ≤ (Ea + τ) * (Mw * (1 + 4 / 2 ^ 53) + 1 / 2 ^ 990) := by
    rw [abs_mul]
    exact mul_le_mul ha wv (abs_nonneg _) (by linarith only [Ea0, τ0])
  have d2 : |A * (val w - W)| ≤ Ma * (k / 2 ^ 53 * Mw + 1 / 2 ^ 990) := by
    rw [abs_mul]; exact mul_le_mul hA hw (abs_nonneg _) Ma0
  have d3 : |val a * val w - A * W| ≤ Ea * Mw + k / 2 ^ 53 * (Ma * Mw) +
      4 / 2 ^ 93 * (Ma * Mw) + τ + 1 / 2 ^ 920 := by
    rw [diff]
    refine (abs_add_le _ _).trans ((add_le_add d1 d2).trans ?_)
    have e1 : (Ea + τ) * (Mw * (1 + 4 / 2 ^ 53) + 1 / 2 ^ 990) =
        Ea * Mw + 4 / 2 ^ 53 * (Ea * Mw) + (τ * Mw) * (1 + 4 / 2 ^ 53) +
          (Ea * (1 / 2 ^ 990) + τ * (1 / 2 ^ 990)) := by ring
    have d : 4 / 2 ^ 53 * (Ea * Mw) ≤ 4 / 2 ^ 93 * (Ma * Mw) := by
      have h := mul_le_mul_of_nonneg_left c3 (show (0 : ℝ) ≤ 4 / 2 ^ 53 by positivity)
      exact h.trans (le_of_eq (by ring))
    have g : (τ * Mw) * (1 + 4 / 2 ^ 53) ≤ τ := by
      have := mul_le_mul_of_nonneg_right c2 (show (0 : ℝ) ≤ 1 + 4 / 2 ^ 53 by positivity)
      have n2 : (1 : ℝ) / 2 * (1 + 4 / 2 ^ 53) ≤ 1 := by norm_num
      have h2 := mul_le_mul_of_nonneg_left n2 τ0
      linarith only [this, h2]
    have n : (2 : ℝ) ^ 61 * (1 / 2 ^ 990) + 2 ^ 61 / 2 ^ 40 * (1 / 2 ^ 990) +
        1 / 2 ^ 700 * (1 / 2 ^ 990) ≤ 1 / 2 ^ 920 := by norm_num
    linarith only [e1, d, g, c1, c4, c5, n]
  have s1 : |val a * val w + val b| ≤ |val a * val w| + |val b| := abs_add_le _ _
  have e2 : |val (pdMA nf a w b) - (A * W + B)| ≤
      |val (pdMA nf a w b) - (val a * val w + val b)| + |val a * val w - A * W| + |val b - B| := by
    have e3 : val (pdMA nf a w b) - (A * W + B) =
        (val (pdMA nf a w b) - (val a * val w + val b)) + (val a * val w - A * W) +
          (val b - B) := by ring
    rw [e3]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have r1 : |val (pdMA nf a w b) - (val a * val w + val b)| ≤
      (2 + 1 / 2 ^ 49) / 2 ^ 53 * |val a * val w| + 1 / 2 ^ 53 * |val b| + 1 / 2 ^ 998 := by
    have h := mul_le_mul_of_nonneg_left s1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have n : (0 : ℝ) ≤ (1 / 2 ^ 49 - 1 / 2 ^ 50) / 2 ^ 53 * |val a * val w| :=
      mul_nonneg (by norm_num) (abs_nonneg _)
    linarith only [e, h, n]
  have r2 := mul_le_mul_of_nonneg_left c6
    (show (0 : ℝ) ≤ (2 + 1 / 2 ^ 49) / 2 ^ 53 by positivity)
  have r3 : 1 / 2 ^ 53 * |val b| ≤ 1 / 2 ^ 53 * Mb + 1 / 2 ^ 93 * Mb + τ / 2 ^ 53 := by
    have h := mul_le_mul_of_nonneg_left bv (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hEb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    linarith only [h, h2]
  have n4 : (2 + 1 / 2 ^ 49) / 2 ^ 53 * (1 + 1 / 2 ^ 39) + 4 / 2 ^ 93 ≤ (3 : ℝ) / 2 ^ 53 := by
    norm_num
  have m4 := mul_le_mul_of_nonneg_left n4 MM
  have n5 : (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 93 ≤ (1 + 1 / 2 ^ 30) / 2 ^ 53 := by norm_num
  have m5 := mul_le_mul_of_nonneg_left n5 Mb0
  have n6 : (2 + 1 / 2 ^ 49) / 2 ^ 53 * τ + τ / 2 ^ 53 ≤ τ := by
    have h : (2 + 1 / 2 ^ 49) / 2 ^ 53 + 1 / 2 ^ 53 ≤ (1 : ℝ) := by norm_num
    have := mul_le_mul_of_nonneg_left h τ0
    linarith only [this]
  have n7 : (2 + 1 / 2 ^ 49) / 2 ^ 53 * (1 / 2 ^ 920) + 1 / 2 ^ 920 + 1 / 2 ^ 998 ≤
      (1 : ℝ) / 2 ^ 900 := by norm_num
  have split : (k + 3) / 2 ^ 53 * (Ma * Mw) =
      k / 2 ^ 53 * (Ma * Mw) + 3 / 2 ^ 53 * (Ma * Mw) := by ring
  rw [split]
  linarith only [e2, r1, r2, r3, d3, hb, m4, m5, n6, n7]

/-- The powers `z²`, `z⁴` of the scheme. -/
private theorem tail_pow {z : Binary64} (fz : Fin64 z) {Z : ℝ} (hz : |val z| ≤ Z)
    (hZ : Z ≤ 1 / 2) :
    Fin64 (z * z) ∧ Fin64 (z * z * (z * z)) ∧ |val z ^ 2| ≤ Z ^ 2 ∧ |val z ^ 4| ≤ Z ^ 4 ∧
      |val (z * z) - val z ^ 2| ≤ 1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 990 ∧
      |val (z * z * (z * z)) - val z ^ 4| ≤ 4 / 2 ^ 53 * Z ^ 4 + 1 / 2 ^ 990 := by
  set X := val z with hX
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have Z1 : Z ≤ 1 := hZ.trans (by norm_num)
  have Z2 : Z ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ Z0 hZ 2).trans (by norm_num)
  have Z20 : 0 ≤ Z ^ 2 := pow_nonneg Z0 2
  -- the powers of `z`
  have big : ∀ x : ℝ, x ≤ 1 → x ≤ 2 ^ 1000 := fun x h => h.trans (one_le_pow₀ (by norm_num))
  have XX : |X * X| ≤ Z ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hz hz (abs_nonneg _) Z0
  obtain ⟨f2, -, e2⟩ := op_mul fz fz (XX.trans (big _ (Z2.trans (by norm_num))))
  rw [← hX] at e2
  have e2' : |val (z * z) - X ^ 2| ≤ 1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 1000 := by
    rw [sq X]
    exact e2.trans (add_le_add (mul_le_mul_of_nonneg_left XX (by norm_num)) le_rfl)
  have w2 : |X ^ 2| ≤ Z ^ 2 := by rwa [sq X]
  have v2 : |val (z * z)| ≤ Z ^ 2 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000 := by
    have := abs_le_of_sub e2'
    linarith only [this, w2]
  have v2' : |val (z * z)| ≤ 1 / 2 := by
    have n : (1 : ℝ) / 4 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000 ≤ 1 / 2 := by norm_num
    linarith only [v2, Z2, n]
  have hsq : |val (z * z) * val (z * z)| ≤ (Z ^ 2 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul v2 v2 (abs_nonneg _) ((abs_nonneg _).trans v2)
  have hsq1 : |val (z * z) * val (z * z)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul v2' v2' (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨f4, -, e4⟩ := op_mul f2 f2 (big _ hsq1)
  have w4 : |X ^ 4| ≤ Z ^ 4 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 4
  have e4' : |val (z * z * (z * z)) - X ^ 4| ≤ 4 / 2 ^ 53 * Z ^ 4 + 1 / 2 ^ 990 := by
    have d : |val (z * z) * val (z * z) - X ^ 4| ≤ (1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 1000) *
        (Z ^ 2 * (2 + 1 / 2 ^ 53) + 1 / 2 ^ 1000) := by
      rw [show val (z * z) * val (z * z) - X ^ 4 =
        (val (z * z) - X ^ 2) * (val (z * z) + X ^ 2) by ring, abs_mul]
      refine mul_le_mul e2' ?_ (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      linarith only [v2, w2]
    have h := abs_sub_le (val (z * z * (z * z))) (val (z * z) * val (z * z)) (X ^ 4)
    have h2 := e4.trans (add_le_add (mul_le_mul_of_nonneg_left hsq (by norm_num)) le_rfl)
    have ez : Z ^ 4 = (Z ^ 2) ^ 2 := by ring
    rw [ez]
    have key : ∀ y : ℝ, 0 ≤ y → y ≤ 1 / 4 →
        1 / 2 ^ 53 * (y * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000) ^ 2 + 1 / 2 ^ 1000 +
          (1 / 2 ^ 53 * y + 1 / 2 ^ 1000) * (y * (2 + 1 / 2 ^ 53) + 1 / 2 ^ 1000) ≤
          4 / 2 ^ 53 * y ^ 2 + 1 / 2 ^ 990 := by
      intro y y0 y1
      have yy : 0 ≤ y ^ 2 := sq_nonneg y
      have expand : 1 / 2 ^ 53 * (y * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 1000) ^ 2 + 1 / 2 ^ 1000 +
          (1 / 2 ^ 53 * y + 1 / 2 ^ 1000) * (y * (2 + 1 / 2 ^ 53) + 1 / 2 ^ 1000) =
          (1 / 2 ^ 53 * (1 + 1 / 2 ^ 53) ^ 2 + 1 / 2 ^ 53 * (2 + 1 / 2 ^ 53)) * y ^ 2 +
          (1 / 2 ^ 53 * (2 * (1 + 1 / 2 ^ 53) * (1 / 2 ^ 1000)) + 1 / 2 ^ 53 * (1 / 2 ^ 1000) +
            1 / 2 ^ 1000 * (2 + 1 / 2 ^ 53)) * y +
          (1 / 2 ^ 53 * (1 / 2 ^ 1000) ^ 2 + 1 / 2 ^ 1000 + 1 / 2 ^ 1000 * (1 / 2 ^ 1000)) := by
        ring
      rw [expand]
      have a1 := mul_le_mul_of_nonneg_right (show 1 / 2 ^ 53 * (1 + 1 / 2 ^ 53) ^ 2 +
        1 / 2 ^ 53 * (2 + 1 / 2 ^ 53) ≤ (4 : ℝ) / 2 ^ 53 by norm_num) yy
      have a2 := mul_le_mul_of_nonneg_left y1 (show (0 : ℝ) ≤
        1 / 2 ^ 53 * (2 * (1 + 1 / 2 ^ 53) * (1 / 2 ^ 1000)) + 1 / 2 ^ 53 * (1 / 2 ^ 1000) +
          1 / 2 ^ 1000 * (2 + 1 / 2 ^ 53) by positivity)
      have a3 : (1 / 2 ^ 53 * (2 * (1 + 1 / 2 ^ 53) * (1 / 2 ^ 1000)) +
          1 / 2 ^ 53 * (1 / 2 ^ 1000) + 1 / 2 ^ 1000 * (2 + 1 / 2 ^ 53)) * (1 / 4) +
          (1 / 2 ^ 53 * (1 / 2 ^ 1000) ^ 2 + 1 / 2 ^ 1000 + 1 / 2 ^ 1000 * (1 / 2 ^ 1000)) ≤
          (1 : ℝ) / 2 ^ 990 := by norm_num
      linarith only [a1, a2, a3]
    have k := key (Z ^ 2) Z20 Z2
    linarith only [h, h2, d, k]
  have e2'' : |val (z * z) - X ^ 2| ≤ 1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 990 :=
    e2'.trans (add_le_add le_rfl (by norm_num))
  exact ⟨f2, f4, w2, w4, e2'', e4'⟩

/-- A pair `a·z + b` of the scheme. -/
private theorem tail_pair (nf : Bool) {z a b : Binary64} (fz : Fin64 z) {Z ba bb : ℝ}
    (hz : |val z| ≤ Z) (hZ : Z ≤ 1 / 2) (ha : Fin64 a ∧ |val a| ≤ ba)
    (hb : Fin64 b ∧ |val b| ≤ bb) (la : ba ≤ 2 ^ 61) (lb : bb ≤ 2 ^ 61) :
    Fin64 (pdMA nf a z b) ∧ |val (pdMA nf a z b) - (val a * val z + val b)| ≤
      (3 / 2 ^ 53 * (ba * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * bb) + 1 / 2 ^ 900 ∧
      |val a * val z + val b| ≤ ba * Z + bb := by
  have ba0 : 0 ≤ ba := (abs_nonneg _).trans ha.2
  have bb0 : 0 ≤ bb := (abs_nonneg _).trans hb.2
  have X0 : |val z - val z| ≤ 0 / 2 ^ 53 * Z + 1 / 2 ^ 990 := by
    rw [sub_self, abs_zero]; have := (abs_nonneg _).trans hz; positivity
  have exact0 : ∀ x : ℝ, |x - x| ≤ 0 + 0 := fun x => by rw [sub_self, abs_zero, add_zero]
  obtain ⟨f, e, m⟩ := tail_node nf (W := val z) (Mw := Z) (Ea := 0) (Eb := 0) (τ := 0) (k := 0)
    ha.1 fz hb.1 ha.2 (exact0 _) hz X0 hZ hb.2 (exact0 _) le_rfl le_rfl
    (div_nonneg ba0 (by positivity)) (div_nonneg bb0 (by positivity)) la lb le_rfl
    (by positivity) le_rfl (by norm_num)
  exact ⟨f, e.trans (le_of_eq (by ring)), m⟩

/-- Two pairs combined by `z²`: `a·z² + b`. -/
private theorem tail_quad (nf : Bool) {a b w : Binary64} {A B W Z x0 x1 x2 x3 : ℝ}
    (fa : Fin64 a) (fw' : Fin64 w) (fb : Fin64 b) (hW : |W| ≤ Z ^ 2)
    (hw : |val w - W| ≤ 1 / 2 ^ 53 * Z ^ 2 + 1 / 2 ^ 990) (Z0 : 0 ≤ Z) (hZ : Z ≤ 1 / 2)
    (y0 : 0 ≤ x0) (y1 : 0 ≤ x1) (y2 : 0 ≤ x2) (y3 : 0 ≤ x3) (hs : x0 + x1 + x2 + x3 ≤ 2 ^ 60)
    (ea : |val a - A| ≤
      (3 / 2 ^ 53 * (x3 * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * x2) + 1 / 2 ^ 900)
    (ha : |A| ≤ x3 * Z + x2)
    (eb : |val b - B| ≤
      (3 / 2 ^ 53 * (x1 * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * x0) + 1 / 2 ^ 900)
    (hb : |B| ≤ x1 * Z + x0) :
    Fin64 (pdMA nf a w b) ∧ |val (pdMA nf a w b) - (A * W + B)| ≤
      ((3 / 2 ^ 53 * (x3 * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * x2) * Z ^ 2 +
        (3 / 2 ^ 53 * (x1 * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * x0) +
        4 / 2 ^ 53 * ((x3 * Z + x2) * Z ^ 2) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * (x1 * Z + x0)) +
        4 / 2 ^ 900 ∧ |A * W + B| ≤ (x3 * Z + x2) * Z ^ 2 + (x1 * Z + x0) := by
  have Z1 : Z ≤ 1 := hZ.trans (by norm_num)
  have Z2 : Z ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ Z0 hZ 2).trans (by norm_num)
  have s61 : ∀ x : ℝ, x ≤ 2 ^ 60 → x ≤ 2 ^ 61 := fun x h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have z1 : ∀ y : ℝ, 0 ≤ y → 0 ≤ y * Z ∧ y * Z ≤ y := fun y hy =>
    ⟨mul_nonneg hy Z0, mul_le_of_le_one_right hy Z1⟩
  have k3 := z1 x3 y3
  have k1 := z1 x1 y1
  have m : ∀ (u v : ℝ), 0 ≤ u → 0 ≤ v →
      3 / 2 ^ 53 * u + (1 + 1 / 2 ^ 30) / 2 ^ 53 * v ≤ (u + v) / 2 ^ 40 := by
    intro u v hu hv
    have a1 := mul_le_mul_of_nonneg_right (show (3 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 40 by norm_num) hu
    have a2 := mul_le_mul_of_nonneg_right
      (show (1 + 1 / 2 ^ 30) / 2 ^ 53 ≤ (1 : ℝ) / 2 ^ 40 by norm_num) hv
    linarith only [a1, a2]
  obtain ⟨f, e, mm⟩ := tail_node nf (W := W) (Mw := Z ^ 2) (τ := 1 / 2 ^ 900) (k := 1)
    (Ea := 3 / 2 ^ 53 * (x3 * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * x2)
    (Eb := 3 / 2 ^ 53 * (x1 * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * x0)
    fa fw' fb ha ea hW hw (Z2.trans (by norm_num)) hb eb
    (add_nonneg (mul_nonneg (by positivity) k3.1) (mul_nonneg (by positivity) y2))
    (add_nonneg (mul_nonneg (by positivity) k1.1) (mul_nonneg (by positivity) y0))
    (m _ _ k3.1 y2) (m _ _ k1.1 y0)
    (s61 _ (by linarith only [hs, k3.2, y0, y1])) (s61 _ (by linarith only [hs, k1.2, y2, y3]))
    (by positivity) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨f, e.trans (le_of_eq (by ring)), mm⟩

private theorem tailD_horner (nf : Bool) (z : Binary64) {cs : List Binary64}
    (h : cs.length ≠ 9) : tailD nf z cs = hornD nf z cs := by
  unfold tailD
  split
  · exact absurd rfl h
  · rfl

/-- **Estrin's scheme** on the nine coefficients. -/
private theorem estrin_spec (nf : Bool) {z c0 c1 c2 c3 c4 c5 c6 c7 c8 : Binary64} (fz : Fin64 z)
    {Z b0 b1 b2 b3 b4 b5 b6 b7 b8 : ℝ} (hz : |val z| ≤ Z) (hZ : Z ≤ 1 / 2)
    (h0 : Fin64 c0 ∧ |val c0| ≤ b0) (h1 : Fin64 c1 ∧ |val c1| ≤ b1)
    (h2 : Fin64 c2 ∧ |val c2| ≤ b2) (h3 : Fin64 c3 ∧ |val c3| ≤ b3)
    (h4 : Fin64 c4 ∧ |val c4| ≤ b4) (h5 : Fin64 c5 ∧ |val c5| ≤ b5)
    (h6 : Fin64 c6 ∧ |val c6| ≤ b6) (h7 : Fin64 c7 ∧ |val c7| ≤ b7)
    (h8 : Fin64 c8 ∧ |val c8| ≤ b8)
    (hS : b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 ≤ 2 ^ 60) :
    Fin64 (tailD nf z [c0, c1, c2, c3, c4, c5, c6, c7, c8]) ∧
      |val (tailD nf z [c0, c1, c2, c3, c4, c5, c6, c7, c8]) - rv (val z)
        [val c0, val c1, val c2, val c3, val c4, val c5, val c6, val c7, val c8]| ≤
        1 / 2 ^ 51 * (b0 + 2 * (b1 * Z) + 3 * (b2 * Z ^ 2) + 4 * (b3 * Z ^ 3) +
          5 * (b4 * Z ^ 4) + 6 * (b5 * Z ^ 5) + 7 * (b6 * Z ^ 6) + 8 * (b7 * Z ^ 7) +
          9 * (b8 * Z ^ 8)) + 1 / 2 ^ 800 := by
  have Z0 : 0 ≤ Z := (abs_nonneg _).trans hz
  have n0 : 0 ≤ b0 := (abs_nonneg _).trans h0.2
  have n1 : 0 ≤ b1 := (abs_nonneg _).trans h1.2
  have n2 : 0 ≤ b2 := (abs_nonneg _).trans h2.2
  have n3 : 0 ≤ b3 := (abs_nonneg _).trans h3.2
  have n4 : 0 ≤ b4 := (abs_nonneg _).trans h4.2
  have n5 : 0 ≤ b5 := (abs_nonneg _).trans h5.2
  have n6 : 0 ≤ b6 := (abs_nonneg _).trans h6.2
  have n7 : 0 ≤ b7 := (abs_nonneg _).trans h7.2
  have n8 : 0 ≤ b8 := (abs_nonneg _).trans h8.2
  have Z1 : Z ≤ 1 := hZ.trans (by norm_num)
  have Z2 : Z ^ 2 ≤ 1 / 4 := (pow_le_pow_left₀ Z0 hZ 2).trans (by norm_num)
  have Z4 : Z ^ 4 ≤ 1 / 16 := (pow_le_pow_left₀ Z0 hZ 4).trans (by norm_num)
  have Z20 : 0 ≤ Z ^ 2 := pow_nonneg Z0 2
  have mn : ∀ (b : ℝ) (j : ℕ), 0 ≤ b → 0 ≤ b * Z ^ j ∧ b * Z ^ j ≤ b := fun b j h =>
    ⟨mul_nonneg h (pow_nonneg Z0 j), mul_le_of_le_one_right h (pow_le_one₀ Z0 Z1)⟩
  have m1 := mn b1 1 n1
  have m2 := mn b2 2 n2
  have m3 := mn b3 3 n3
  have m4 := mn b4 4 n4
  have m5 := mn b5 5 n5
  have m6 := mn b6 6 n6
  have m7 := mn b7 7 n7
  have m8 := mn b8 8 n8
  rw [pow_one] at m1
  obtain ⟨f2, f4, w2, w4, e2'', e4'⟩ := tail_pow fz hz hZ
  set X := val z with hX
  have exact0 : ∀ x : ℝ, |x - x| ≤ 0 + 0 := fun x => by rw [sub_self, abs_zero, add_zero]
  have s61 : ∀ x : ℝ, x ≤ 2 ^ 60 → x ≤ 2 ^ 61 := fun x h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fp4, ep4, mp4⟩ := tail_pair nf fz hz hZ h1 h0 (s61 _ (by
    linarith only [hS, n0, n2, n3, n4, n5, n6, n7, n8]))
    (s61 _ (by linarith only [hS, n1, n2, n3, n4, n5, n6, n7, n8]))
  obtain ⟨fp6, ep6, mp6⟩ := tail_pair nf fz hz hZ h3 h2 (s61 _ (by
    linarith only [hS, n0, n1, n2, n4, n5, n6, n7, n8]))
    (s61 _ (by linarith only [hS, n0, n1, n3, n4, n5, n6, n7, n8]))
  obtain ⟨fp8, ep8, mp8⟩ := tail_pair nf fz hz hZ h5 h4 (s61 _ (by
    linarith only [hS, n0, n1, n2, n3, n4, n6, n7, n8]))
    (s61 _ (by linarith only [hS, n0, n1, n2, n3, n5, n6, n7, n8]))
  obtain ⟨fp10, ep10, mp10⟩ := tail_pair nf fz hz hZ h7 h6
    (s61 _ (by linarith only [hS, n0, n1, n2, n3, n4, n5, n6, n8]))
    (s61 _ (by linarith only [hS, n0, n1, n2, n3, n4, n5, n7, n8]))
  -- `q4`, `q8`
  obtain ⟨fq4, eq4, mq4⟩ := tail_quad nf fp6 f2 fp4 w2 e2'' Z0 hZ n0 n1 n2 n3
    (by linarith only [hS, n4, n5, n6, n7, n8]) ep6 mp6 ep4 mp4
  obtain ⟨fq8, eq8, mq8⟩ := tail_quad nf fp10 f2 fp8 w2 e2'' Z0 hZ n4 n5 n6 n7
    (by linarith only [hS, n0, n1, n2, n3, n8]) ep10 mp10 ep8 mp8
  -- `r` and the result
  set M4 := (b3 * Z + b2) * Z ^ 2 + (b1 * Z + b0) with hM4
  set M8 := (b7 * Z + b6) * Z ^ 2 + (b5 * Z + b4) with hM8
  set E4 := (3 / 2 ^ 53 * (b3 * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * b2) * Z ^ 2 +
    (3 / 2 ^ 53 * (b1 * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * b0) +
    4 / 2 ^ 53 * ((b3 * Z + b2) * Z ^ 2) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * (b1 * Z + b0) with hE4
  set E8 := (3 / 2 ^ 53 * (b7 * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * b6) * Z ^ 2 +
    (3 / 2 ^ 53 * (b5 * Z) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * b4) +
    4 / 2 ^ 53 * ((b7 * Z + b6) * Z ^ 2) + (1 + 1 / 2 ^ 30) / 2 ^ 53 * (b5 * Z + b4) with hE8
  have e1p : ∀ y : ℝ, y * Z * Z ^ 2 = y * Z ^ 3 := fun y => by ring
  have M4e : M4 = b0 + b1 * Z + b2 * Z ^ 2 + b3 * Z ^ 3 := by rw [hM4]; ring
  have M8e : M8 = b4 + b5 * Z + b6 * Z ^ 2 + b7 * Z ^ 3 := by rw [hM8]; ring
  have E4e : E4 = (2 + 1 / 2 ^ 30 * 2) / 2 ^ 53 * b0 + (4 + 1 / 2 ^ 30) / 2 ^ 53 * (b1 * Z) +
      (5 + 1 / 2 ^ 30) / 2 ^ 53 * (b2 * Z ^ 2) + 7 / 2 ^ 53 * (b3 * Z ^ 3) -
      (1 + 1 / 2 ^ 30 * 0) / 2 ^ 53 * 0 := by rw [hE4]; ring
  have E8e : E8 = (2 + 1 / 2 ^ 30 * 2) / 2 ^ 53 * b4 + (4 + 1 / 2 ^ 30) / 2 ^ 53 * (b5 * Z) +
      (5 + 1 / 2 ^ 30) / 2 ^ 53 * (b6 * Z ^ 2) + 7 / 2 ^ 53 * (b7 * Z ^ 3) := by rw [hE8]; ring
  have b3' := mn b3 3 n3
  have E4M : 0 ≤ E4 ∧ E4 ≤ M4 / 2 ^ 40 := by
    constructor
    · rw [hE4]; have := mn b1 1 n1; rw [pow_one] at this
      have h3 : 0 ≤ b3 * Z := mul_nonneg n3 Z0
      positivity
    · have c : ∀ (q x : ℝ), q ≤ 1 / 2 ^ 40 → 0 ≤ x → q * x ≤ x / 2 ^ 40 := fun q x h hx =>
        (mul_le_mul_of_nonneg_right h hx).trans (le_of_eq (by ring))
      have c1 := c ((2 + 1 / 2 ^ 30 * 2) / 2 ^ 53) b0 (by norm_num) n0
      have c2 := c ((4 + 1 / 2 ^ 30) / 2 ^ 53) _ (by norm_num) m1.1
      have c3 := c ((5 + 1 / 2 ^ 30) / 2 ^ 53) _ (by norm_num) m2.1
      have c4 := c (7 / 2 ^ 53) _ (by norm_num) m3.1
      rw [E4e, M4e]; linarith only [c1, c2, c3, c4]
  have E8M : 0 ≤ E8 ∧ E8 ≤ M8 / 2 ^ 40 := by
    have h5 : 0 ≤ b5 * Z := mul_nonneg n5 Z0
    have h7 : 0 ≤ b7 * Z := mul_nonneg n7 Z0
    constructor
    · rw [hE8]; positivity
    · have c : ∀ (q x : ℝ), q ≤ 1 / 2 ^ 40 → 0 ≤ x → q * x ≤ x / 2 ^ 40 := fun q x h hx =>
        (mul_le_mul_of_nonneg_right h hx).trans (le_of_eq (by ring))
      have c1 := c ((2 + 1 / 2 ^ 30 * 2) / 2 ^ 53) b4 (by norm_num) n4
      have c2 := c ((4 + 1 / 2 ^ 30) / 2 ^ 53) _ (by norm_num) h5
      have c3 := c ((5 + 1 / 2 ^ 30) / 2 ^ 53) _ (by norm_num) (mn b6 2 n6).1
      have c4 := c (7 / 2 ^ 53) _ (by norm_num) (mn b7 3 n7).1
      rw [E8e, M8e]; linarith only [c1, c2, c3, c4]
  have M461 : M4 ≤ 2 ^ 61 := s61 _ (by
    rw [M4e]; linarith only [hS, m1.2, m2.2, m3.2, n4, n5, n6, n7, n8])
  have M861 : M8 ≤ 2 ^ 61 := s61 _ (by
    have a5 := mul_le_of_le_one_right n5 Z1
    have a6 := (mn b6 2 n6).2
    have a7 := (mn b7 3 n7).2
    rw [M8e]; linarith only [hS, a5, a6, a7, n0, n1, n2, n3, n8])
  obtain ⟨fr, er, mr⟩ := tail_node nf (w := z * z * (z * z)) (W := X ^ 4) (Mw := Z ^ 4)
    (Ea := 0) (Eb := E8) (τ := 4 / 2 ^ 900) (k := 4) (a := c8) (Ma := b8) (Mb := M8)
    h8.1 f4 fq8 h8.2 ((exact0 _).trans (add_le_add le_rfl (by positivity))) w4 e4'
    (Z4.trans (by norm_num)) mq8 eq8 le_rfl E8M.1 (div_nonneg n8 (by positivity)) E8M.2
    (s61 _ (by linarith only [hS, n0, n1, n2, n3, n4, n5, n6, n7])) M861
    (by positivity) (by norm_num) (by norm_num) le_rfl
  set Er := 0 * Z ^ 4 + E8 + (4 + 3) / 2 ^ 53 * (b8 * Z ^ 4) +
    (1 + 1 / 2 ^ 30) / 2 ^ 53 * M8 with hEr
  set Mr := b8 * Z ^ 4 + M8 with hMr
  have Er0 : 0 ≤ Er := by
    have h1 : 0 ≤ M8 := (abs_nonneg _).trans mq8
    have h2 := E8M.1
    have h3 := (mn b8 4 n8).1
    positivity
  have ErM : Er ≤ Mr / 2 ^ 40 := by
    have h1 : 0 ≤ M8 := (abs_nonneg _).trans mq8
    have h2 : E8 ≤ 12 / 2 ^ 53 * M8 := by
      have c : ∀ (q x : ℝ), q ≤ 8 / 2 ^ 53 → 0 ≤ x → q * x ≤ 8 / 2 ^ 53 * x := fun q x h hx =>
        mul_le_mul_of_nonneg_right h hx
      have c1 := c ((2 + 1 / 2 ^ 30 * 2) / 2 ^ 53) b4 (by norm_num) n4
      have c2 := c ((4 + 1 / 2 ^ 30) / 2 ^ 53) _ (by norm_num) (mul_nonneg n5 Z0)
      have c3 := c ((5 + 1 / 2 ^ 30) / 2 ^ 53) _ (by norm_num) (mn b6 2 n6).1
      have c4 := c (7 / 2 ^ 53) _ (by norm_num) (mn b7 3 n7).1
      have n : (8 : ℝ) / 2 ^ 53 * M8 ≤ 12 / 2 ^ 53 * M8 :=
        mul_le_mul_of_nonneg_right (by norm_num) h1
      refine le_trans ?_ n
      rw [E8e, M8e]; linarith only [c1, c2, c3, c4]
    have h3 := (mn b8 4 n8).1
    have a1 := mul_le_mul_of_nonneg_right
      (show 12 / 2 ^ 53 + (1 + 1 / 2 ^ 30) / 2 ^ 53 ≤ (1 : ℝ) / 2 ^ 40 by norm_num) h1
    have a2 := mul_le_mul_of_nonneg_right (show (4 + 3) / 2 ^ 53 ≤ (1 : ℝ) / 2 ^ 40 by norm_num)
      h3
    rw [hEr, hMr]; linarith only [h2, a1, a2]
  have Mr61 : Mr ≤ 2 ^ 61 := s61 _ (by
    have a5 := mul_le_of_le_one_right n5 Z1
    have a6 := (mn b6 2 n6).2
    have a7 := (mn b7 3 n7).2
    have a8 := (mn b8 4 n8).2
    rw [hMr, M8e]; linarith only [hS, a5, a6, a7, a8, n0, n1, n2, n3])
  have τh : 3 * (4 / 2 ^ 900) + 1 / 2 ^ 900 = (13 : ℝ) / 2 ^ 900 := by ring
  rw [τh] at er
  obtain ⟨fh, eh, -⟩ := tail_node nf (w := z * z * (z * z)) (W := X ^ 4) (Mw := Z ^ 4)
    (Ea := Er) (Eb := E4) (τ := 13 / 2 ^ 900) (k := 4) (Ma := Mr) (Mb := M4)
    fr f4 fq4 mr er w4 e4' (Z4.trans (by norm_num)) mq4
    (eq4.trans (add_le_add le_rfl (by norm_num))) Er0 E4M.1 ErM E4M.2 Mr61 M461
    (by positivity) (by norm_num) (by norm_num) le_rfl
  have ev : (val c8 * X ^ 4 + ((val c7 * X + val c6) * X ^ 2 + (val c5 * X + val c4))) * X ^ 4 +
      ((val c3 * X + val c2) * X ^ 2 + (val c1 * X + val c0)) = rv X
      [val c0, val c1, val c2, val c3, val c4, val c5, val c6, val c7, val c8] := by
    simp only [rv]; ring
  rw [ev] at eh
  refine ⟨fh, eh.trans ?_⟩
  -- the weights
  have tt : 3 * (13 / 2 ^ 900) + 1 / 2 ^ 900 ≤ (1 : ℝ) / 2 ^ 800 := by norm_num
  rw [hEr, hMr, M4e, E4e, E8e, M8e]
  ring_nf
  ring_nf at tt
  linarith only [n0, m1.1, m2.1, m3.1, m4.1, m5.1, m6.1, m7.1, m8.1, tt]

/-- **The upper coefficients** of a cell in binary64. -/
theorem tailD_spec (nf : Bool) {z : Binary64} (fz : Fin64 z) {Z : ℝ} (hz : |val z| ≤ Z)
    (hZ : Z ≤ 1 / 2) {ws : List Nat} {Bs : List ℝ} (hB : WordsLe ws Bs) (hS : Bs.sum ≤ 2 ^ 60)
    (hlen : ws.length ≤ 1000) :
    Fin64 (tailD nf z (ws.map fw)) ∧
      |val (tailD nf z (ws.map fw)) - rv (val z) (ws.map fun w => val (fw w))| ≤
        1 / 2 ^ 51 * hornW Z Bs + 1 / 2 ^ 800 := by
  by_cases h9 : ws.length = 9
  swap
  · rw [tailD_horner nf z (by rwa [List.length_map])]
    obtain ⟨f, e⟩ := hornD_spec nf fz hz hZ hB hS hlen
    refine ⟨f, e.trans (add_le_add le_rfl ?_)⟩
    have h1 : (ws.length : ℝ) ≤ 1000 := by exact_mod_cast hlen
    exact (div_le_div_of_nonneg_right h1 (by positivity)).trans (by norm_num)
  match ws, h9, hB with
  | [w0, w1, w2, w3, w4, w5, w6, w7, w8], _, hB =>
    unfold WordsLe at hB
    simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hB
    obtain ⟨b0, _, h0, ⟨b1, _, h1, ⟨b2, _, h2, ⟨b3, _, h3, ⟨b4, _, h4, ⟨b5, _, h5,
      ⟨b6, _, h6, ⟨b7, _, h7, ⟨b8, _, h8, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩ := hB
    simp only [List.sum_cons, List.sum_nil, add_zero, ← add_assoc] at hS
    obtain ⟨f, e⟩ := estrin_spec nf fz hz hZ h0 h1 h2 h3 h4 h5 h6 h7 h8 hS
    refine ⟨f, e.trans (le_of_eq ?_)⟩
    simp only [hornW, hornSum]; ring

end Mathri.Lgamma
