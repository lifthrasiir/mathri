/-
The row kernel of `tanf` and `tanpif` on real numbers. For `φ = πr`, `tan φ ≈ r(π + b·r²)/(1 + d·r²)`, so

    N = S + π·C·r + d·S·r² + b·C·r³ ≈ λ·sin(θ + φ),    λ = (1 + d·r²)/cos φ,

for `S = sin θ`, `C = cos θ`, and the quotient of two such cubics, for `θ` and `θ + π/2`, is
`tan(θ + φ)`. Here: the approximation (`fit_ok`, by `interval`), and the four roundings of one cubic
(`cub_err`), `7·2^-53` relative together. The quotient: `quot_err`.
-/
module

public import Mathri.Sin.F32.CR.RowKernel
public import Mathri.Tan.F32.CR.RowData
import Mathri.Real.PiBounds
import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor
import FloatLib.Tactic.Interval
import FloatLib.Tactic.Interval.Constraints

@[expose] public section

namespace Mathri.Tan.Row

open Mathri.Sin.Row (εc)

/-- The coefficient `b` of the numerator. -/
noncomputable def bR : ℝ := -((bN : ℝ) / 2 ^ 100)

/-- The coefficient `d` of the denominator. -/
noncomputable def dR : ℝ := -((dN : ℝ) / 2 ^ 100)

theorem bR_abs : |bR| ≤ 2.0671 := by unfold bR bN; rw [abs_neg]; norm_num [abs_le]
theorem dR_abs : |dR| ≤ 3.9479 := by unfold dR dN; rw [abs_neg]; norm_num [abs_le]

/-- The scale of the cubics at `r`. -/
noncomputable def lam (r : ℝ) : ℝ := (1 + dR * r ^ 2) / Real.cos (Real.pi * r)

/-- The coefficient `i` of the cubic at `θ`, `S = sin θ`, `C = cos θ`. -/
noncomputable def coef (S C : ℝ) : ℕ → ℝ
  | 0 => S
  | 1 => Real.pi * C
  | 2 => dR * S
  | _ => bR * C

private theorem phi_half {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) : |Real.pi * r| ≤ 0.012321 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  calc Real.pi * |r| ≤ 3.141593 * (1 / 2 ^ 8 + 1 / 2 ^ 16) :=
        mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

/-- The polynomial left of `cos φ·(π + b·y) - (sin φ/r)·(1 + d·y)`, `y = s·2^-16 = r²`. -/
private theorem fit_ok : ∀ s ∈ Set.Icc (0 : ℝ) (1.0079 : ℝ),
    |s * (1 / 2 ^ 16 * (bR - Real.pi ^ 3 / 3 - Real.pi * dR) +
      s * (1 / 2 ^ 32 * (Real.pi ^ 5 / 30 - bR * Real.pi ^ 2 / 2 + Real.pi ^ 3 * dR / 6) +
      s * (1 / 2 ^ 48 * (-(Real.pi ^ 7) / 840 + bR * Real.pi ^ 4 / 24 - Real.pi ^ 5 * dR / 120))))| ≤
      13 / 2 ^ 55 := by
  unfold bR dR bN dN
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  push_cast
  generalize Real.pi = p at h1 h2 ⊢
  interval (precision := 100) (depth := 12)

private theorem pow8_le {φ : ℝ} (hφ : |φ| ≤ 0.012321) : |φ| ^ 8 ≤ 5.4e-16 :=
  (pow_le_pow_left₀ (abs_nonneg _) hφ 8).trans (by norm_num)

/-- **The approximation** of `tan`, cleared of denominators. -/
private theorem fit_err {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) :
    |r * (Real.pi + bR * r ^ 2) * Real.cos (Real.pi * r) -
      Real.sin (Real.pi * r) * (1 + dR * r ^ 2)| ≤ 3.3 / 2 ^ 53 * |r| := by
  have hφ := phi_half hr
  have h8 := pow8_le hφ
  have hr0 := abs_nonneg r
  have hy : r ^ 2 ≤ 1.5379e-5 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ hr0 hr 2).trans (by norm_num)
  have hy0 := sq_nonneg r
  have hP := fit_ok (r ^ 2 * 2 ^ 16) ⟨by positivity, by linarith only [hy]⟩
  have hc := Mathri.Real.abs_cos_sub_taylor_le (Real.pi * r) 7
  have hs := Mathri.Real.abs_sin_sub_taylor_le (Real.pi * r) 8
  simp only [← FloatLib.Numerics.Enclosure.cast_cosCoefficient] at hc
  simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient] at hs
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.cosCoefficient, Nat.factorial,
    -abs_mul] at hc
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial,
    -abs_mul] at hs
  have hp0 := Real.pi_pos
  have hp6 : Real.pi ^ 6 ≤ 962 :=
    (pow_le_pow_left₀ hp0.le Real.pi_lt_d6.le 6).trans (by norm_num)
  have hp7 : Real.pi ^ 7 ≤ 3021 :=
    (pow_le_pow_left₀ hp0.le Real.pi_lt_d6.le 7).trans (by norm_num)
  have hK : |-(bR * Real.pi ^ 6 / 720) + Real.pi ^ 7 * dR / 5040| ≤ 6 := by
    have a := abs_add_le (-(bR * Real.pi ^ 6 / 720)) (Real.pi ^ 7 * dR / 5040)
    rw [abs_neg, abs_div, abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < Real.pi ^ 6),
      abs_of_pos (by positivity : 0 < Real.pi ^ 7), abs_of_pos (by norm_num : (0 : ℝ) < 720),
      abs_of_pos (by norm_num : (0 : ℝ) < 5040)] at a
    have b := mul_le_mul bR_abs hp6 (by positivity) (by norm_num)
    have c := mul_le_mul hp7 dR_abs (abs_nonneg _) (by norm_num)
    linarith only [a, b, c]
  have hy4 : (r ^ 2) ^ 4 ≤ 5.6e-20 := (pow_le_pow_left₀ hy0 hy 4).trans (by norm_num)
  have hby : |Real.pi + bR * r ^ 2| ≤ 3.2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos hp0, abs_mul, abs_of_nonneg hy0]
    linarith only [mul_le_mul bR_abs hy hy0 (by norm_num), Real.pi_lt_d6]
  have hdy : |1 + dR * r ^ 2| ≤ 1.1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_one, abs_mul, abs_of_nonneg hy0]
    linarith only [mul_le_mul dR_abs hy hy0 (by norm_num)]
  generalize Real.cos (Real.pi * r) = k at *
  generalize Real.sin (Real.pi * r) = σ at *
  have e : r * (Real.pi + bR * r ^ 2) * k - σ * (1 + dR * r ^ 2) =
      r * ((Real.pi + bR * r ^ 2) * (k - (1 + -(Real.pi * r) ^ 2 / 2 + (Real.pi * r) ^ 4 / 24 +
        (-1) ^ 3 * (Real.pi * r) ^ 6 / 720))) -
      (σ - (Real.pi * r + -(Real.pi * r) ^ 3 / 6 + (Real.pi * r) ^ 5 / 120 +
        (-1) ^ 3 * (Real.pi * r) ^ 7 / 5040)) * (1 + dR * r ^ 2) +
      r * (r ^ 2 * 2 ^ 16 * (1 / 2 ^ 16 * (bR - Real.pi ^ 3 / 3 - Real.pi * dR) +
        r ^ 2 * 2 ^ 16 * (1 / 2 ^ 32 * (Real.pi ^ 5 / 30 - bR * Real.pi ^ 2 / 2 +
          Real.pi ^ 3 * dR / 6) + r ^ 2 * 2 ^ 16 * (1 / 2 ^ 48 * (-Real.pi ^ 7 / 840 +
            bR * Real.pi ^ 4 / 24 - Real.pi ^ 5 * dR / 120))))) +
      r * ((r ^ 2) ^ 4 * (-(bR * Real.pi ^ 6 / 720) + Real.pi ^ 7 * dR / 5040)) := by ring
  have b1 := mul_le_mul hby hc (abs_nonneg _) (by norm_num)
  have b2 := mul_le_mul hs hdy (abs_nonneg _) (by positivity)
  have b4 := mul_le_mul hy4 hK (abs_nonneg _) (by norm_num)
  have s9 : |Real.pi * r| ^ 9 ≤ 1.8e-15 * |r| := by
    rw [pow_succ]
    have a : |Real.pi * r| ≤ 3.15 * |r| := by
      rw [abs_mul, abs_of_pos hp0]
      exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_lt_d6]) hr0
    exact (mul_le_mul h8 a (abs_nonneg _) (by norm_num)).trans (by linarith only [hr0])
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add
    (abs_sub _ _) le_rfl)) le_rfl).trans ?_)
  rw [abs_mul r, abs_mul r, abs_mul r, abs_mul (Real.pi + bR * r ^ 2),
    abs_mul _ (1 + dR * r ^ 2), abs_mul ((r ^ 2) ^ 4), abs_of_nonneg (by positivity : 0 ≤ (r ^ 2) ^ 4)]
  have c1 := mul_le_mul_of_nonneg_left (b1.trans (by linarith only [h8] : _ ≤ (5e-20 : ℝ))) hr0
  have c3 := mul_le_mul_of_nonneg_left hP hr0
  have c4 := mul_le_mul_of_nonneg_left b4 hr0
  linarith only [c1, c3, c4, b2, s9, hr0]

/-- The scale is near 1. -/
theorem lam_mem {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) : 0.999 ≤ lam r ∧ lam r ≤ 1.001 := by
  have hφ := phi_half hr
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi * r)
  have hc1 := Real.cos_le_one (Real.pi * r)
  have hq : (Real.pi * r) ^ 2 ≤ 0.000152 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hφ 2).trans (by norm_num)
  have hy : r ^ 2 ≤ 1.5379e-5 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hr 2).trans (by norm_num)
  have hd : |dR * r ^ 2| ≤ 0.00007 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact (mul_le_mul dR_abs hy (sq_nonneg r) (by norm_num)).trans (by norm_num)
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hc0 : 0 < Real.cos (Real.pi * r) := by linarith only [hc, hq]
  unfold lam
  constructor
  · rw [le_div_iff₀ hc0]; linarith only [hc1, d1]
  · rw [div_le_iff₀ hc0]; linarith only [hc, hq, d2]

/-- The cubic with exact coefficients against the scaled sine. -/
private theorem cub_fit {S C r : ℝ} (hr : |r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) {f : ℝ}
    (hCf : |C * (Real.pi * r)| ≤ 1.02 * f) :
    |(bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S) -
      lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))| ≤ 1.08 / 2 ^ 53 * f := by
  have hφ := phi_half hr
  have hc := Real.one_sub_sq_div_two_le_cos (x := Real.pi * r)
  have hq : (Real.pi * r) ^ 2 ≤ 0.000152 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hφ 2).trans (by norm_num)
  have hc0 : 0.9999 ≤ Real.cos (Real.pi * r) := by linarith only [hc, hq]
  have hc1 : 0 < Real.cos (Real.pi * r) := by linarith only [hc0]
  have h := fit_err hr
  have e : (bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S) -
      lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)) =
      C * (r * (Real.pi + bR * r ^ 2) * Real.cos (Real.pi * r) -
        Real.sin (Real.pi * r) * (1 + dR * r ^ 2)) / Real.cos (Real.pi * r) := by
    unfold lam
    generalize Real.cos (Real.pi * r) = k at hc1
    generalize Real.sin (Real.pi * r) = σ
    have := hc1.ne'
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hc1, div_le_iff₀ hc1, abs_mul]
  have h1 := mul_le_mul_of_nonneg_left h (abs_nonneg C)
  have h2 : 3.1415 * (|C| * |r|) ≤ 1.02 * f := by
    refine le_trans ?_ hCf
    rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right Real.pi_gt_d6.le (mul_nonneg (abs_nonneg C) (abs_nonneg r))
    linarith only [this, mul_nonneg (abs_nonneg C) (abs_nonneg r)]
  have hf0 : 0 ≤ f := by linarith only [hCf, abs_nonneg (C * (Real.pi * r))]
  have h3 := mul_le_mul_of_nonneg_left hc0 hf0
  refine h1.trans ?_
  linarith only [h2, h3, hf0]

/-- **The error of one cubic**: `c i` within `εc` of the coefficients, each operation rounded with
error `2^-53` relative and `η` absolute. -/
theorem cub_err {S C r η : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (hS : S = 0 ∨ 0.02453 ≤ |S|)
    (hr : |r| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {c : ℕ → ℝ}
    (hc : ∀ i < 4, |c i - coef S C i| ≤ εc * |coef S C i|) {r2 p q y : ℝ}
    (k2 : |r2 - r * r| ≤ 1 / 2 ^ 53 * |r * r| + η)
    (kp : |p - (c 1 * r + c 0)| ≤ 1 / 2 ^ 53 * |c 1 * r + c 0| + η)
    (kq : |q - (c 3 * r + c 2)| ≤ 1 / 2 ^ 53 * |c 3 * r + c 2| + η)
    (ky : |y - (q * r2 + p)| ≤ 1 / 2 ^ 53 * |q * r2 + p| + η) :
    |y - lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))| ≤
      7 / 2 ^ 53 * |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| + 100 * η := by
  have hφ := phi_half hr
  obtain ⟨hSf, hCf⟩ := Mathri.Sin.Row.parts_le' h1
    (hS.imp_right fun h => by linarith only [h, hφ]) (hφ.trans (by norm_num))
  have hf1 : |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| ≤ 1 := by
    rw [abs_le_one_iff_mul_self_le_one]
    nlinarith only [h1, Real.sin_sq_add_cos_sq (Real.pi * r),
      sq_nonneg (S * Real.sin (Real.pi * r) - C * Real.cos (Real.pi * r))]
  have hF := cub_fit (S := S) hr hCf
  obtain ⟨-, hL⟩ := lam_mem hr
  obtain ⟨hL0, -⟩ := lam_mem hr
  have hf0 := abs_nonneg (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))
  have hLF : |lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))| ≤
      1.001 * |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| := by
    rw [abs_mul, abs_of_pos (by linarith only [hL0] : 0 < lam r)]
    exact mul_le_mul_of_nonneg_right hL hf0
  generalize lam r * (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)) = L at *
  generalize |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| = f at *
  have hC3 : 3.1415 * |C * r| ≤ 1.02 * f := by
    refine le_trans ?_ hCf
    rw [show C * (Real.pi * r) = Real.pi * (C * r) by ring, abs_mul Real.pi, abs_of_pos Real.pi_pos]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d6]) (abs_nonneg _)
  have m01 : |coef S C 0| + |coef S C 1 * r| ≤ 3.04 * f := by
    simp only [coef]; rw [show Real.pi * C * r = C * (Real.pi * r) by ring]
    linarith only [hSf, hCf]
  have m23 : |coef S C 2| + |coef S C 3 * r| ≤ 8.7 * f := by
    simp only [coef]
    rw [abs_mul dR, show bR * C * r = bR * (C * r) by ring, abs_mul bR]
    have a := mul_le_mul dR_abs hSf (abs_nonneg _) (by norm_num)
    have b := mul_le_mul_of_nonneg_right bR_abs (abs_nonneg (C * r))
    linarith only [a, b, hC3, hf0]
  have R2 : |r * r| ≤ 1.5379e-5 := by
    rw [abs_mul]
    exact (mul_le_mul hr hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have e2 : |r2 - r * r| ≤ 1 / 2 ^ 68 + 1 * η := by linarith only [k2, R2]
  have g01 := Mathri.Sin.Row.pair (hc 0 (by norm_num)) (hc 1 (by norm_num)) m01 kp
  obtain ⟨M23, g23⟩ := Mathri.Sin.Row.pair' (hc 2 (by norm_num)) (hc 3 (by norm_num)) m23 kq
  simp only [coef] at g01 g23 M23
  have MN : |(bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S)| ≤ 1.0011 * f := by
    have a := abs_sub_abs_le_abs_sub ((bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S)) L
    linarith only [a, hF, hLF, hf0]
  have M01 : |Real.pi * C * r + S| ≤ 1.0013 * f := by
    have a := abs_sub ((bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S))
      ((bR * C * r + dR * S) * (r * r))
    rw [add_sub_cancel_left] at a
    have b := mul_le_mul M23 R2 (abs_nonneg _) (by positivity)
    rw [← abs_mul] at b
    linarith only [a, b, MN, hf0]
  have g01' : |p - (Real.pi * C * r + S)| ≤ 4.05 / 2 ^ 53 * f + 1 * η := by
    linarith only [g01, M01, hf0]
  have g := Mathri.Sin.Row.step (mx := 8.7) (ex := 2.0011 / 2 ^ 53 * 8.7) (hx := 1) (my := 1.5379e-5)
    (ey := 1 / 2 ^ 68) (hy := 1) (ez := 4.05 / 2 ^ 53) (hz := 1) (M := 1.0011)
    hf0 hf1 hη0 hη1 (by norm_num) M23 g23 R2 e2 g01' MN ky
  have t := abs_sub_le y ((bR * C * r + dR * S) * (r * r) + (Real.pi * C * r + S)) L
  linarith only [t, g, hF, hf0, hη0]

/-- **The quotient** of two cubics within `10·2^-53` relative and `δ` absolute. -/
theorem quot_err {n m s c l δ : ℝ} (hl0 : 0.999 ≤ l) (hc : c ≠ 0) (hδ0 : 0 ≤ δ)
    (hδ : 1000 * δ ≤ |c|) (hn : |n - l * s| ≤ 10 / 2 ^ 53 * |s| + δ)
    (hm : |m - l * c| ≤ 10 / 2 ^ 53 * |c| + δ) :
    0.99 * |c| ≤ |m| ∧
      |n / m - s / c| ≤ 21 / 2 ^ 53 * |s / c| + 1.1 * (δ * (1 + |s / c|) / |c|) := by
  have hc0 : 0 < |c| := abs_pos.2 hc
  have hm1 : 0.99 * |c| ≤ |m| := by
    have a := abs_sub_abs_le_abs_sub (l * c) m
    rw [abs_sub_comm, abs_mul, abs_of_pos (by linarith only [hl0] : 0 < l)] at a
    have b := mul_le_mul_of_nonneg_right hl0 hc0.le
    linarith only [a, b, hm, hδ, hc0]
  have hm0 : 0 < |m| := by linarith only [hm1, hc0]
  refine ⟨hm1, ?_⟩
  have hs : s = s / c * c := by field_simp
  generalize hT : s / c = T at *
  have e : n / m - T = ((n - l * s) - T * (m - l * c)) / m := by
    have : m ≠ 0 := abs_pos.1 hm0
    field_simp; rw [hs]; ring
  rw [e, abs_div, div_le_iff₀ hm0]
  have hsa : |s| = |T| * |c| := by rw [← abs_mul, ← hs]
  have a := abs_sub (n - l * s) (T * (m - l * c))
  rw [abs_mul] at a
  have hT0 := abs_nonneg T
  have b := mul_le_mul_of_nonneg_left hm hT0
  have hW : 0 ≤ 21 / 2 ^ 53 * |T| + 1.1 * (δ * (1 + |T|) / |c|) := by positivity
  have g := mul_le_mul_of_nonneg_left hm1 hW
  have e2 : (21 / 2 ^ 53 * |T| + 1.1 * (δ * (1 + |T|) / |c|)) * (0.99 * |c|) =
      20.79 / 2 ^ 53 * (|T| * |c|) + 1.089 * (δ * (1 + |T|)) := by field_simp; ring
  rw [e2] at g
  rw [hsa] at hn
  linarith only [a, b, g, hn, mul_nonneg hT0 hc0.le, mul_nonneg hδ0 hT0, hδ0]

end Mathri.Tan.Row
