/-
`Mathri.Special.Erfinv.Rel` in every rounding mode: a product or an FMA adds `2.1·u`; and `c₀ + t·Q(t)`, the last step
of a polynomial (`lastM`).
-/
module

public import Mathri.Special.Erfinv.Rel
public import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Near
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.F64

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Special.Erfinv FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem eta_le {M : ℝ} (h : 1 / 2 ^ 900 ≤ M) : η ≤ u * M / 64 := by
  have h1 : η * 64 ≤ u * (1 / 2 ^ 900) := by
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

/-- A product in the mode `m`. -/
theorem relM_mul (m : Mode) {a b : Binary64} {A B Ma Mb ga gb g : ℝ} (ha : Rel a A Ma ga) (hb : Rel b B Mb gb)
    (ga8 : ga ≤ 1 / 2 ^ 30) (gb8 : gb ≤ 1 / 2 ^ 30) (h0 : 1 / 2 ^ 900 ≤ Ma * Mb) (h1 : Ma * Mb ≤ 2 ^ 900)
    (hg : ga + gb + ga * gb + 21 / 10 * u ≤ g) : Rel (mul64M m a b) (A * B) (Ma * Mb) g := by
  obtain ⟨fa, hA, ea⟩ := ha
  obtain ⟨fb, hB, eb⟩ := hb
  obtain ⟨p1, p2⟩ := prod_le hA hB ea eb ga8 gb8
  obtain ⟨hf, hr⟩ := mulM_err m fa fb (p2.trans (by
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 123 * 2 ^ 900 := by norm_num
    rw [this]; linarith only [h1, h0, (by norm_num : (65 : ℝ) / 64 * 2 ^ 900 ≤ 2 ^ 123 * 2 ^ 900)]))
  refine ⟨hf, pm hA hB, ?_⟩
  have h2 := eta_le h0
  have h3 := mul_le_mul_of_nonneg_left p2 (by positivity : (0 : ℝ) ≤ u)
  have h4 := abs_sub_le (val (mul64M m a b)) (val a * val b) (A * B)
  have h5 := mul_le_mul_of_nonneg_right hg (le_trans (by positivity) h0)
  have h6 : 0 ≤ u * (Ma * Mb) := mul_nonneg (by positivity) (le_trans (by positivity) h0)
  generalize u = U at *
  generalize η = E at *
  linarith only [hr, h2, h3, h4, h5, h6, p1]

/-- `ab + c` in the mode `m`. -/
theorem relM_fma (m : Mode) {a b c : Binary64} {A B C Ma Mb Mc ga gb gc g : ℝ} (ha : Rel a A Ma ga)
    (hb : Rel b B Mb gb) (hc : Rel c C Mc gc) (ga8 : ga ≤ 1 / 2 ^ 30) (gb8 : gb ≤ 1 / 2 ^ 30) (gc8 : gc ≤ 1 / 2 ^ 30)
    (h0 : 1 / 2 ^ 900 ≤ Mc) (h1 : Ma * Mb ≤ 2 ^ 900) (h2 : Mc ≤ 2 ^ 900)
    (hg : ga + gb + ga * gb + 21 / 10 * u ≤ g) (hg' : gc + 21 / 10 * u ≤ g) :
    Rel (fma64M m a b c) (A * B + C) (Ma * Mb + Mc) g := by
  obtain ⟨fa, hA, ea⟩ := ha
  obtain ⟨fb, hB, eb⟩ := hb
  obtain ⟨fc, hC, ec⟩ := hc
  obtain ⟨p1, p2⟩ := prod_le hA hB ea eb ga8 gb8
  have c0 : 0 ≤ Mc := le_trans (by positivity) h0
  have ab0 : 0 ≤ Ma * Mb := mul_nonneg ((abs_nonneg _).trans hA) ((abs_nonneg _).trans hB)
  have hcv : |val c| ≤ 65 / 64 * Mc := by
    have h4 := abs_le_of_sub ec; have := mul_le_mul_of_nonneg_right gc8 c0
    linarith only [h4, this, hC, c0]
  have hs : |val a * val b + val c| ≤ 65 / 64 * (Ma * Mb) + 65 / 64 * Mc := by
    have a1 := abs_add_le (val a * val b) (val c)
    linarith only [a1, p2, hcv]
  obtain ⟨hf, hv⟩ := fmaM_val m fa fb fc (hs.trans (by
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 123 * 2 ^ 900 := by norm_num
    rw [this]; linarith only [h1, h2, (by norm_num : (65 : ℝ) / 32 * 2 ^ 900 ≤ 2 ^ 123 * 2 ^ 900)]))
  have hr := roundAtM_err m (val a * val b + val c)
  rw [← hv] at hr
  have he := eta_le h0
  have u0 : (0 : ℝ) ≤ u := by positivity
  have hs' := mul_le_mul_of_nonneg_left hs u0
  have q2 := mul_nonneg u0 ab0
  have q3 := mul_nonneg u0 c0
  refine ⟨hf, (abs_add_le _ _).trans (add_le_add (pm hA hB) hC), ?_⟩
  have e : val (fma64M m a b c) - (A * B + C) =
      (val (fma64M m a b c) - (val a * val b + val c)) + (val a * val b - A * B) + (val c - C) := by ring
  rw [e]
  have a1 := abs_add_le ((val (fma64M m a b c) - (val a * val b + val c)) + (val a * val b - A * B)) (val c - C)
  have a3 := abs_add_le (val (fma64M m a b c) - (val a * val b + val c)) (val a * val b - A * B)
  have g1 := mul_le_mul_of_nonneg_right hg ab0
  have g2 := mul_le_mul_of_nonneg_right hg' c0
  generalize u = U at *
  generalize η = E at *
  linarith only [a1, a3, g1, g2, hr, hs', he, q2, q3, ec, p1]

/-- **`c₀ + t·Q`** in the mode `m`: `B` is the error of the exact value of the polynomial against `y`. -/
theorem lastM (m : Mode) {t c0 q : Binary64} {r Q M q0 γ : ℝ} (ft : Fin64 t) (ht : |val t| ≤ r) (hr1 : r ≤ 64)
    (hq : Rel q Q M γ) (hγ : γ ≤ 1) (hM : M ≤ 2 ^ 400) (f0 : Fin64 c0) (v0 : val c0 = q0)
    (h0 : |q0| ≤ 2 ^ 300) {y B : ℝ} (hy : |q0 + val t * Q - y| ≤ B) :
    Fin64 (fma64M m t q c0) ∧ |val (fma64M m t q c0) - y| ≤
      2 * u * |y| + (B + r * (γ * M) + 1 / 2 ^ 200) * (1 + 2 * u) := by
  obtain ⟨fq, hQ, eq⟩ := hq
  have M0 : 0 ≤ M := (abs_nonneg _).trans hQ
  have hqv : |val q| ≤ 2 * M := by
    have := abs_le_of_sub eq
    have := mul_le_mul_of_nonneg_right hγ M0
    linarith only [‹|val q| ≤ |Q| + γ * M›, this, hQ]
  have p1 : |val t * val q| ≤ r * (2 * M) := pm ht hqv
  have p2 : r * M ≤ 64 * 2 ^ 400 := mul_le_mul hr1 hM M0 (by norm_num)
  have a0 := abs_add_le (val t * val q) (val c0)
  obtain ⟨hf, hv⟩ := fmaM_val m ft fq f0 (by
    have : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 613 * 2 ^ 410 := by norm_num
    rw [this]; rw [v0] at a0 ⊢
    linarith only [a0, h0, p1, p2, (by norm_num : (2 : ℝ) * (64 * 2 ^ 400) + 2 ^ 300 ≤ 2 ^ 613 * 2 ^ 410)])
  refine ⟨hf, ?_⟩
  have hr := roundAtM_err m (val t * val q + val c0)
  rw [← hv, v0] at hr
  have hη : η ≤ 1 / 2 ^ 210 := by
    rw [show (1 : ℝ) / 2 ^ 210 = 2 ^ (-210 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1 : |val t * (val q - Q)| ≤ r * (γ * M) := pm ht eq
  obtain ⟨W, hW⟩ : ∃ W, W = B + r * (γ * M) + 1 / 2 ^ 200 := ⟨_, rfl⟩
  have hd : |val t * val q + q0 - y| ≤ W - 1 / 2 ^ 205 := by
    rw [show val t * val q + q0 - y = (q0 + val t * Q - y) + val t * (val q - Q) by ring, hW]
    have a2 := abs_add_le (q0 + val t * Q - y) (val t * (val q - Q))
    have a3 : (1 : ℝ) / 2 ^ 205 ≤ 1 / 2 ^ 200 := by norm_num
    linarith only [a2, a3, hy, h1]
  rw [← hW]
  have hz : |val t * val q + q0| ≤ |y| + W := by
    have := abs_le_of_sub hd; linarith only [this, (by positivity : (0 : ℝ) < 1 / 2 ^ 205)]
  have h5 := mul_le_mul_of_nonneg_left hz (by positivity : (0 : ℝ) ≤ 2 * u)
  have h6 := abs_sub_le (val (fma64M m t q c0)) (val t * val q + q0) y
  have a3 : (2 : ℝ) * (1 / 2 ^ 210) ≤ 1 / 2 ^ 205 := by norm_num
  clear hv
  generalize u = U at *
  generalize η = E at *
  linarith only [hr, h5, h6, hd, hη, a3]

end Mathri.Special.F64
