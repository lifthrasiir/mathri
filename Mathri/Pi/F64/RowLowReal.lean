/-
The error of the short kernels of `Mathri.Pi.F64.RowLow` over real numbers: `sh + l` against
`sin(a + πt)`, for any polynomials `c`, `d` whose own errors are `γ` and `δ`, and any first-order part
`m ≈ P·t + S'` (`rowLow_real`); then relatively (`rowLow_rel`).
-/
module

public import Mathri.Pi.F64.RowKerReal
import Mathri.F64.Err
import Mathri.Sin.F64.CR.QuickKernel

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real

/-- `sh + l` as twelve terms, each of one operation or one constant. -/
private theorem rowLow_split {S P C ρ t X s c d sh sl ph pl u f m l : ℝ} (hP : P = Real.pi * C)
    (hρ : ρ = t * Real.pi) (cρ sρ : ℝ) :
    sh + l - (S * cρ + C * sρ) =
      (sh + sl - S) + (ph + pl - P) * t + (l - (s * f + m)) + (m - (ph * t + sl)) + -(pl * t) +
      s * (f - (u * d + sh * c)) + (s - X) * (sh * c) + X * (sh - S) * c + S * (X * c - (cρ - 1)) +
      (s - X) * (u * d) + X * (u - ρ * C) * d + C * (ρ * X * d - (sρ - ρ)) := by
  rw [hP, hρ]; ring

private theorem abs_sum12 (a b c d e f g h i j k l : ℝ) :
    |a + b + c + d + e + f + g + h + i + j + k + l| ≤
      |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| + |i| + |j| + |k| + |l| := by
  repeat refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact le_rfl

/-- **The error over real numbers**, in the units of the parts: `|S|`, `|ρ|` and their products with
`X = t²`. -/
theorem rowLow_real {S P C ρ t X s c d sh sl ph pl u g f m l γ δ A B : ℝ} (hP : P = Real.pi * C)
    (hρ : ρ = t * Real.pi) (hX : X = t * t) (ht : |t| ≤ 1 / 256) (hS : |S| ≤ 1) (hC : |C| ≤ 1)
    (hsl : |sl| ≤ 1 / 2 ^ 52 * |sh|) (tS : |sh + sl - S| ≤ 1 / 2 ^ 100 * |S|)
    (hpl : |pl| ≤ 1 / 2 ^ 52) (tP : |ph + pl - P| ≤ 1 / 2 ^ 97)
    (es : |s - t * t| ≤ 1 / 9007199254740992 * |t * t| + 1 / 2 ^ 200)
    (kc : |X * c - (Real.cos ρ - 1)| ≤ γ * X)
    (kd : |ρ * X * d - (Real.sin ρ - ρ)| ≤ δ * (|ρ| * X))
    (bc : |c| ≤ 494 / 100) (bd : |d| ≤ 16462 / 10000)
    (eu : |u - ph * t| ≤ 1 / 9007199254740992 * |ph * t| + 1 / 2 ^ 200)
    (eg : |g - sh * c| ≤ 1 / 9007199254740992 * |sh * c| + 1 / 2 ^ 200)
    (ef : |f - (u * d + g)| ≤ 1 / 9007199254740992 * |u * d + g| + 1 / 2 ^ 200)
    (hA : A ≤ 1 / 2 ^ 51) (hB : B ≤ 1 / 2 ^ 51)
    (em : |m - (ph * t + sl)| ≤ A * |ρ| + B * |S| + 1 / 2 ^ 199)
    (el : |l - (s * f + m)| ≤ 1 / 9007199254740992 * |s * f + m| + 1 / 2 ^ 200) :
    |sh + l - (S * Real.cos ρ + C * Real.sin ρ)| ≤
      (A + 164 / 100 * (1 / 9007199254740992)) * |ρ| + B * |S| + γ * (|S| * X) + δ * (|ρ| * X) +
        1 / 2 ^ 62 * (|S| + |ρ|) + 1 / 2 ^ 180 := by
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg t
  have hX1 : X ≤ 1 / 65536 := by
    rw [hX, ← abs_mul_abs_self]
    exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hpi := Real.pi_gt_d6
  have hS0 := abs_nonneg S
  have hR0 := abs_nonneg ρ
  have hTR : |t| ≤ 318311 / 1000000 * |ρ| := by
    rw [hρ, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hpi.le (abs_nonneg t); linarith only [this, abs_nonneg t]
  have hA0 : 0 ≤ |S| * X := mul_nonneg hS0 hX0
  have hB0 : 0 ≤ |ρ| * X := mul_nonneg hR0 hX0
  have hA1 : |S| * X ≤ 1 / 65536 * |S| := by have := mul_le_mul_of_nonneg_left hX1 hS0; linarith only [this]
  have hB1 : |ρ| * X ≤ 1 / 65536 * |ρ| := by have := mul_le_mul_of_nonneg_left hX1 hR0; linarith only [this]
  obtain ⟨bsh, dsh, -, -, dPt, -, bg0, bud, df, ds, bs, bsf⟩ :=
    rowKer_parts hP hρ hX ht hS hC hsl tS (hpl.trans (by norm_num)) tP es bc bd eu
      (rfl : ph * t - u = _) (h := sh + u) (by rw [sub_self, abs_zero]; positivity) rfl eg ef
  have bplt : |-(pl * t)| ≤ 637 / 1000 * (1 / 9007199254740992) * |ρ| := by
    rw [abs_neg]; have := pm hpl hTR; linarith only [this, hR0]
  have hAρ := mul_le_mul_of_nonneg_right hA hR0
  have hBS := mul_le_mul_of_nonneg_right hB hS0
  -- `m` itself, against `ρC + (S - sh)`
  have bm : |m| ≤ (1 + 1 / 2 ^ 40) * |ρ| + 1 / 2 ^ 40 * |S| + 1 / 2 ^ 190 := by
    have h1 := abs_le_of_sub em
    have h2 := abs_add_le (ph * t) sl
    have h3 : |ph * t| ≤ |u - ph * t| + |u - ρ * C| + |ρ * C| := by
      have a := abs_add_le (-(u - ph * t)) (u - ρ * C + ρ * C)
      have b := abs_add_le (u - ρ * C) (ρ * C)
      rw [abs_neg, show -(u - ph * t) + (u - ρ * C + ρ * C) = ph * t by ring] at a
      linarith only [a, b]
    have h4 : |ρ * C| ≤ |ρ| := by have := pm (le_refl |ρ|) hC; rwa [mul_one] at this
    have h5 := abs_nonneg (ph * t)
    linarith only [h1, h2, h3, h4, h5, eu, dPt, hsl, bsh, hAρ, hBS, hS0, hR0]
  have bl0 : |s * f + m| ≤ (1 + 26 / 1000000) * |ρ| + 1 / 10000 * |S| + 1 / 2 ^ 188 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bsf, bm, hA1, hB1, hS0, hR0]
  have hsf := pm bs df
  have hs1 := pm ds bg0
  have hs2 := pm (pm (le_of_eq (abs_of_nonneg hX0)) dsh) bc
  have hs3 := pm (le_refl |S|) kc
  have hp1 := pm ds bud
  have hp2 := pm (pm (le_of_eq (abs_of_nonneg hX0)) dPt) bd
  have hp3 := pm hC kd
  have hplt := pm tP hTR
  rw [rowLow_split (X := X) (s := s) (c := c) (d := d) (sl := sl) (pl := pl) (f := f) (m := m) (u := u) (ph := ph) hP hρ
    (Real.cos ρ) (Real.sin ρ)]
  refine (abs_sum12 _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith only [hsf, hs1, hs2, hs3, hp1, hp2, hp3, hplt, tS, el, bl0, em, bplt, hA0, hB0, hA1, hB1,
    hS0, hR0, hS, hX0, hX1]

/-- **The error, relative**: with the final sum, within `E·2^-53` of `v = sin(Kπ/128 + r)`. -/
theorem rowLow_rel {K : ℤ} {r X v sh l y γ δ A B E : ℝ} (hX : X = (r / Real.pi) * (r / Real.pi))
    (hr : |r| ≤ Real.pi / 256) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hv : v = Real.sin (K * Real.pi / 128 + r)) (hlow : 1 / 2 ^ 61 ≤ |v|)
    (he : |sh + l - (Real.sin (K * Real.pi / 128) * Real.cos r + Real.cos (K * Real.pi / 128) * Real.sin r)| ≤
      (A + 164 / 100 * (1 / 9007199254740992)) * |r| + B * |Real.sin (K * Real.pi / 128)| +
        γ * (|Real.sin (K * Real.pi / 128)| * X) + δ * (|r| * X) +
        1 / 2 ^ 62 * (|Real.sin (K * Real.pi / 128)| + |r|) + 1 / 2 ^ 180)
    (hE : (A + 164 / 100 * (1 / 9007199254740992)) * (102 / 100) + B * (203 / 100) +
      γ * (203 / 100 / 65536) + δ * (102 / 100 / 65536) + 1 / 2 ^ 60 ≤ E) (hE1 : E ≤ 1 / 2 ^ 10)
    (ey : |y - (sh + l)| ≤ 1 / 9007199254740992 * |sh + l| + 1 / 2 ^ 200) :
    |y - v| ≤ (E + 1002 / 1000 * (1 / 9007199254740992)) * |v| ∧ |sh + l| ≤ 2 := by
  have hπ := Real.pi_pos
  have hge := qk_sin_ge K (hr.trans (by linarith only [hπ]))
  rw [← hv] at hge
  have hv0 := abs_nonneg v
  have hv1 : |v| ≤ 1 := by rw [hv]; exact Real.abs_sin_le_one _
  rw [← Real.sin_add, ← hv] at he
  have hS : |Real.sin (K * Real.pi / 128)| ≤ 203 / 100 * |v| := by
    have h1 := Real.abs_sin_sub_sin_le (K * Real.pi / 128) (K * Real.pi / 128 + r)
    rw [show K * Real.pi / 128 - (K * Real.pi / 128 + r) = -r by ring, abs_neg, ← hv] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin (K * Real.pi / 128)) v
    linarith only [h1, h2, hge, hv0]
  have hρ : |r| ≤ 102 / 100 * |v| := by linarith only [hge, hv0]
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg _
  have hX1 : X ≤ 1 / 65536 := by
    have h : |r / Real.pi| ≤ 1 / 256 := by
      rw [abs_div, abs_of_pos hπ, div_le_iff₀ hπ]; linarith only [hr]
    rw [hX, ← abs_mul_abs_self]
    exact (mul_le_mul h h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  generalize |Real.sin (K * Real.pi / 128)| = S at *
  have q1 : S * X ≤ 203 / 100 * |v| * (1 / 65536) := mul_le_mul hS hX1 hX0 (by positivity)
  have q2 : |r| * X ≤ 102 / 100 * |v| * (1 / 65536) := mul_le_mul hρ hX1 hX0 (by positivity)
  have k1 := mul_le_mul_of_nonneg_left hρ (add_nonneg hA (by norm_num : (0 : ℝ) ≤ 164 / 100 * (1 / 9007199254740992)))
  have k2 := mul_le_mul_of_nonneg_left hS hB
  have k3 := mul_le_mul_of_nonneg_left q1 hγ
  have k4 := mul_le_mul_of_nonneg_left q2 hδ
  have k5 := mul_le_mul_of_nonneg_right hE hv0
  have he' : |sh + l - v| ≤ E * |v| := by linarith only [he, k1, k2, k3, k4, k5, hS, hρ, hlow, hv0]
  have k6 := mul_le_mul_of_nonneg_right hE1 hv0
  have hs := abs_le_of_sub he'
  refine ⟨?_, by linarith only [hs, k6, hv1]⟩
  refine (abs_sub_le _ (sh + l) _).trans ?_
  linarith only [ey, hs, he', k6, hlow, hv0]

end Mathri.Pi
