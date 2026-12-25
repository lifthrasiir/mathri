/-
The low-accuracy row kernels of `sinpif`, `cospif` and `tanpif` (`Mathri.Pi.F32.RowLow`), on real
numbers: with `S = sin θ`, `C = cos θ` at a row and `φ = πr`, the first columns of the tables of `cr`
are the Taylor coefficients of `sin(θ + φ)`,

    cubic:      S + C·φ - S·φ²/2 - C·φ³/6
    quadratic:  S + C·φ - S·φ²/2
    quotient:   (S + C·w)/(C - S·w) = tan(θ + atan w), w = φ or w ≈ tan φ
-/
module

public import Mathri.Sin.F32.CR.RowKernel
public import Mathri.Tan.F32.CR.RowKernel
import Mathri.Real.PiBounds
import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor
import Mathri.F64.Err
import Mathri.Pi.F64.TauReal

@[expose] public section

namespace Mathri.Pi.RowLow

open Mathri.F64

/-! ## Taylor -/

theorem cos3 (φ : ℝ) : |Real.cos φ - (1 - φ ^ 2 / 2)| ≤ |φ| ^ 4 / 24 := by
  have h := Mathri.Real.abs_cos_sub_taylor_le φ 3
  simp only [← FloatLib.Numerics.Enclosure.cast_cosCoefficient] at h
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.cosCoefficient, Nat.factorial] at h
  convert h using 2; ring

theorem sin4 (φ : ℝ) : |Real.sin φ - (φ - φ ^ 3 / 6)| ≤ |φ| ^ 5 / 120 := by
  have h := Mathri.Real.abs_sin_sub_taylor_le φ 4
  simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient] at h
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial] at h
  convert h using 2; ring

/-- The cubic against `sin(θ + φ)`. -/
theorem trunc3 (S C φ : ℝ) : |(S + C * φ + (-(S * φ ^ 2 / 2) - C * φ * φ ^ 2 / 6)) -
    (S * Real.cos φ + C * Real.sin φ)| ≤ |S| * (|φ| ^ 4 / 24) + |C * φ| * (|φ| ^ 4 / 120) := by
  have e1 := mul_le_mul_of_nonneg_left (cos3 φ) (abs_nonneg S)
  have e2 := mul_le_mul_of_nonneg_left (sin4 φ) (abs_nonneg C)
  rw [← abs_mul] at e1 e2
  rw [show (S + C * φ + (-(S * φ ^ 2 / 2) - C * φ * φ ^ 2 / 6)) - (S * Real.cos φ + C * Real.sin φ) =
    -(S * (Real.cos φ - (1 - φ ^ 2 / 2))) - C * (Real.sin φ - (φ - φ ^ 3 / 6)) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul C φ]
  have : |C| * (|φ| ^ 5 / 120) = |C| * |φ| * (|φ| ^ 4 / 120) := by ring
  linarith only [e1, e2, this]

/-- The quadratic against `sin(θ + φ)`. -/
theorem trunc2 (S C φ : ℝ) : |(S + C * φ - S * φ ^ 2 / 2) - (S * Real.cos φ + C * Real.sin φ)| ≤
    |S| * (|φ| ^ 4 / 24) + |C * φ| * (|φ| ^ 2 / 6) := by
  have e1 := mul_le_mul_of_nonneg_left (cos3 φ) (abs_nonneg S)
  have e2 := mul_le_mul_of_nonneg_left (Mathri.Real.abs_sin_sub_self_le φ) (abs_nonneg C)
  rw [← abs_mul] at e1 e2
  rw [show (S + C * φ - S * φ ^ 2 / 2) - (S * Real.cos φ + C * Real.sin φ) =
    -(S * (Real.cos φ - (1 - φ ^ 2 / 2))) - C * (Real.sin φ - φ) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_mul C φ]
  have : |C| * (|φ| ^ 3 / 6) = |C| * |φ| * (|φ| ^ 2 / 6) := by ring
  linarith only [e1, e2, this]

/-! ## The roundings -/

private theorem facts {S C r : ℝ} (hr : |r| ≤ 1 / 2 ^ 7) :
    |S * r| ≤ 1 / 128 * |S| ∧ r * r ≤ 1 / 16384 ∧ |C * r| ≤ 319 / 1000 * |C * (Real.pi * r)| := by
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_mul]; have := mul_le_mul_of_nonneg_left hr (abs_nonneg S); linarith only [this]
  · rw [← abs_mul_abs_self]
    exact (mul_le_mul hr hr (abs_nonneg _) (by norm_num)).trans (by norm_num)
  · rw [show C * (Real.pi * r) = Real.pi * (C * r) by ring, abs_mul Real.pi, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (abs_nonneg (C * r))
    linarith only [this, abs_nonneg (C * r)]

private theorem pi3 : Real.pi ^ 3 ≤ 32 := by
  have h := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d2.le 3
  exact h.trans (by norm_num)

private theorem coef_c {S C r c0 c1 c2 c3 : ℝ} (hr : |r| ≤ 1 / 2 ^ 7)
    (_h0 : |c0 - S| ≤ 1 / 2 ^ 52 * |S|) (h1 : |c1 - Real.pi * C| ≤ 1 / 2 ^ 52 * |Real.pi * C|)
    (h2 : |c2 - -(Real.pi ^ 2 / 2 * S)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 2 / 2 * S)|)
    (h3 : |c3 - -(Real.pi ^ 3 / 6 * C)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 3 / 6 * C)|) :
    |c1 * r - C * (Real.pi * r)| ≤ 1 / 2 ^ 52 * |C * (Real.pi * r)| ∧
      |c2 - -(Real.pi ^ 2 / 2 * S)| ≤ 5 / 2 ^ 52 * |S| ∧ |c2| ≤ 51 / 10 * |S| ∧
      |c3 * r - -(Real.pi ^ 3 / 6 * C * r)| ≤ 2 / 2 ^ 52 * |C * (Real.pi * r)| ∧
      |c3 * r| ≤ 2 * |C * (Real.pi * r)| := by
  obtain ⟨-, -, k3⟩ := facts (S := S) (C := C) hr
  have hp2 := Mathri.Sin.Row.pi_sq_le
  have hS0 := abs_nonneg S
  have hB0 := abs_nonneg (C * (Real.pi * r))
  have m2 : |-(Real.pi ^ 2 / 2 * S)| ≤ 494 / 100 * |S| := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (by linarith only [hp2]) hS0
  have g3 : |-(Real.pi ^ 3 / 6 * C * r)| ≤ 171 / 100 * |C * (Real.pi * r)| := by
    rw [abs_neg, show Real.pi ^ 3 / 6 * C * r = Real.pi ^ 3 / 6 * (C * r) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.pi ^ 3 / 6)]
    have := mul_le_mul (show Real.pi ^ 3 / 6 ≤ 534 / 100 by linarith only [pi3]) k3 (abs_nonneg _) (by norm_num)
    linarith only [this, hB0]
  have d3 : |c3 * r - -(Real.pi ^ 3 / 6 * C * r)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 3 / 6 * C * r)| := by
    rw [show c3 * r - -(Real.pi ^ 3 / 6 * C * r) = (c3 - -(Real.pi ^ 3 / 6 * C)) * r by ring,
      show -(Real.pi ^ 3 / 6 * C * r) = -(Real.pi ^ 3 / 6 * C) * r by ring, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 (abs_nonneg r)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [show c1 * r - C * (Real.pi * r) = (c1 - Real.pi * C) * r by ring,
      show C * (Real.pi * r) = Real.pi * C * r by ring, abs_mul, abs_mul (Real.pi * C), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg r)
  · linarith only [h2, m2, hS0]
  · have := abs_le_of_sub h2; linarith only [this, m2, hS0]
  · linarith only [d3, g3, hB0]
  · have := abs_le_of_sub d3; linarith only [this, g3, hB0]

/-- **The cubic's roundings.** -/
theorem round3 {S C r c0 c1 c2 c3 r2 p01 p23 y : ℝ} (hr : |r| ≤ 1 / 2 ^ 7)
    (h0 : |c0 - S| ≤ 1 / 2 ^ 52 * |S|) (h1 : |c1 - Real.pi * C| ≤ 1 / 2 ^ 52 * |Real.pi * C|)
    (h2 : |c2 - -(Real.pi ^ 2 / 2 * S)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 2 / 2 * S)|)
    (h3 : |c3 - -(Real.pi ^ 3 / 6 * C)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 3 / 6 * C)|)
    (er : |r2 - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (e01 : |p01 - (c1 * r + c0)| ≤ 1 / 9007199254740992 * |c1 * r + c0| + 1 / 2 ^ 200)
    (e23 : |p23 - (c3 * r + c2)| ≤ 1 / 9007199254740992 * |c3 * r + c2| + 1 / 2 ^ 200)
    (ey : |y - (p23 * r2 + p01)| ≤ 1 / 9007199254740992 * |p23 * r2 + p01| + 1 / 2 ^ 200) (_hS : |S| ≤ 1)
    (_hB1 : |C * (Real.pi * r)| ≤ 1) :
    |y - (S + C * (Real.pi * r) + (-(S * (Real.pi * r) ^ 2 / 2) - C * (Real.pi * r) * (Real.pi * r) ^ 2 / 6))| ≤
      1 / 2 ^ 50 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 190 := by
  obtain ⟨k1, k2, k3⟩ := facts (S := S) (C := C) hr
  obtain ⟨d1, d2, m2, d3, m3⟩ := coef_c hr h0 h1 h2 h3
  have hS0 := abs_nonneg S
  have hB0 := abs_nonneg (C * (Real.pi * r))
  have hrr := mul_self_nonneg r
  have m0 : |c0| ≤ 101 / 100 * |S| := by have := abs_le_of_sub h0; linarith only [this, hS0]
  have m1 : |c1 * r| ≤ 101 / 100 * |C * (Real.pi * r)| := by have := abs_le_of_sub d1; linarith only [this, hB0]
  have n01 := abs_add_le (c1 * r) c0
  have n23 := abs_add_le (c3 * r) c2
  have dr2 : |r2| ≤ 1 / 16000 := by
    have := abs_le_of_sub er; rw [abs_of_nonneg hrr] at this; linarith only [this, k2]
  have g01 : |p01| ≤ 102 / 100 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 199 := by
    have := abs_le_of_sub e01; linarith only [this, n01, m0, m1, hS0, hB0]
  have g23 : |p23| ≤ 52 / 10 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 199 := by
    have := abs_le_of_sub e23; linarith only [this, n23, m2, m3, hS0, hB0]
  have gp := pm g23 dr2
  have gp' := abs_add_le (p23 * r2) p01
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = -(Real.pi ^ 2 / 2 * S) + -(Real.pi ^ 3 / 6 * C * r) := ⟨_, rfl⟩
  have dQ : |p23 - Q| ≤ 8 / 2 ^ 52 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 200 := by
    rw [show p23 - Q = (p23 - (c3 * r + c2)) + ((c3 * r - -(Real.pi ^ 3 / 6 * C * r)) + (c2 - -(Real.pi ^ 2 / 2 * S))) by
      rw [hQ]; ring]
    have a := abs_add_le (c3 * r - -(Real.pi ^ 3 / 6 * C * r)) (c2 - -(Real.pi ^ 2 / 2 * S))
    refine (abs_add_le _ _).trans ?_
    linarith only [a, e23, n23, m2, m3, d2, d3, hS0, hB0]
  have t1 := pm dQ dr2
  have mQ : |Q| ≤ 53 / 10 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 198 := by
    have a := abs_sub_abs_le_abs_sub Q p23
    rw [abs_sub_comm] at a
    linarith only [a, dQ, g23, hS0, hB0]
  have er' : |r2 - r * r| ≤ 1 / 2 ^ 66 := by
    rw [abs_of_nonneg hrr] at er; linarith only [er, k2]
  have t2 := pm mQ er'
  rw [show y - (S + C * (Real.pi * r) + (-(S * (Real.pi * r) ^ 2 / 2) - C * (Real.pi * r) * (Real.pi * r) ^ 2 / 6)) =
    (y - (p23 * r2 + p01)) + (p01 - (c1 * r + c0)) + (c1 * r - C * (Real.pi * r)) + (c0 - S) + (p23 - Q) * r2 +
      Q * (r2 - r * r) by rw [hQ]; ring]
  have a1 := abs_add_le (y - (p23 * r2 + p01)) (p01 - (c1 * r + c0))
  have a2 := abs_add_le (y - (p23 * r2 + p01) + (p01 - (c1 * r + c0))) (c1 * r - C * (Real.pi * r))
  have a3 := abs_add_le (y - (p23 * r2 + p01) + (p01 - (c1 * r + c0)) + (c1 * r - C * (Real.pi * r))) (c0 - S)
  have a4 := abs_add_le (y - (p23 * r2 + p01) + (p01 - (c1 * r + c0)) + (c1 * r - C * (Real.pi * r)) + (c0 - S))
    ((p23 - Q) * r2)
  refine (abs_add_le _ _).trans ?_
  linarith only [a1, a2, a3, a4, t1, t2, ey, gp, gp', g01, e01, n01, m0, m1, d1, h0, hS0, hB0]

/-- **The quadratic's roundings.** -/
theorem round2 {S C r c0 c1 c2 p12 y : ℝ} (hr : |r| ≤ 1 / 2 ^ 7)
    (h0 : |c0 - S| ≤ 1 / 2 ^ 52 * |S|) (h1 : |c1 - Real.pi * C| ≤ 1 / 2 ^ 52 * |Real.pi * C|)
    (h2 : |c2 - -(Real.pi ^ 2 / 2 * S)| ≤ 1 / 2 ^ 52 * |-(Real.pi ^ 2 / 2 * S)|)
    (e12 : |p12 - (c2 * r + c1)| ≤ 1 / 9007199254740992 * |c2 * r + c1| + 1 / 2 ^ 200)
    (ey : |y - (p12 * r + c0)| ≤ 1 / 9007199254740992 * |p12 * r + c0| + 1 / 2 ^ 200) :
    |y - (S + C * (Real.pi * r) - S * (Real.pi * r) ^ 2 / 2)| ≤
      1 / 2 ^ 50 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 190 := by
  obtain ⟨k1, k2, k3⟩ := facts (S := S) (C := C) hr
  obtain ⟨d1, d2, m2, -, -⟩ := coef_c (c3 := -(Real.pi ^ 3 / 6 * C)) hr h0 h1 h2 (by rw [sub_self, abs_zero]; positivity)
  have hS0 := abs_nonneg S
  have hB0 := abs_nonneg (C * (Real.pi * r))
  have hrr := mul_self_nonneg r
  have hra : |r * r| ≤ 1 / 16384 := by rwa [abs_of_nonneg hrr]
  have m0 : |c0| ≤ 101 / 100 * |S| := by have := abs_le_of_sub h0; linarith only [this, hS0]
  have m1 : |c1 * r| ≤ 101 / 100 * |C * (Real.pi * r)| := by have := abs_le_of_sub d1; linarith only [this, hB0]
  have m2' := pm m2 hra
  have d2' := pm d2 hra
  -- the inner step, multiplied by `r`
  have e12' : |p12 * r - (c2 * (r * r) + c1 * r)| ≤
      1 / 9007199254740992 * (|c2 * (r * r)| + |c1 * r|) + 1 / 2 ^ 200 := by
    rw [show p12 * r - (c2 * (r * r) + c1 * r) = (p12 - (c2 * r + c1)) * r by ring, abs_mul]
    have a := mul_le_mul_of_nonneg_right e12 (abs_nonneg r)
    have b : |c2 * r + c1| * |r| ≤ |c2 * (r * r)| + |c1 * r| := by
      rw [← abs_mul, show (c2 * r + c1) * r = c2 * (r * r) + c1 * r by ring]; exact abs_add_le _ _
    linarith only [a, b, hr]
  have g : |p12 * r + c0| ≤ 102 / 100 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 199 := by
    have a := abs_le_of_sub e12'
    have b := abs_add_le (c2 * (r * r)) (c1 * r)
    refine (abs_add_le _ _).trans ?_
    linarith only [a, b, m0, m1, m2', hS0, hB0]
  rw [show y - (S + C * (Real.pi * r) - S * (Real.pi * r) ^ 2 / 2) =
    (y - (p12 * r + c0)) + (p12 * r - (c2 * (r * r) + c1 * r)) + (c1 * r - C * (Real.pi * r)) + (c0 - S) +
      (c2 - -(Real.pi ^ 2 / 2 * S)) * (r * r) by ring]
  have a1 := abs_add_le (y - (p12 * r + c0)) (p12 * r - (c2 * (r * r) + c1 * r))
  have a2 := abs_add_le (y - (p12 * r + c0) + (p12 * r - (c2 * (r * r) + c1 * r))) (c1 * r - C * (Real.pi * r))
  have a3 := abs_add_le (y - (p12 * r + c0) + (p12 * r - (c2 * (r * r) + c1 * r)) + (c1 * r - C * (Real.pi * r)))
    (c0 - S)
  refine (abs_add_le _ _).trans ?_
  linarith only [a1, a2, a3, ey, g, e12', m1, m2', d1, h0, d2', hS0, hB0]

/-- **One linear form.** -/
theorem round1 {S C r c0 c1 y : ℝ}
    (h0 : |c0 - S| ≤ 1 / 2 ^ 52 * |S|) (h1 : |c1 - Real.pi * C| ≤ 1 / 2 ^ 52 * |Real.pi * C|)
    (ey : |y - (c1 * r + c0)| ≤ 1 / 9007199254740992 * |c1 * r + c0| + 1 / 2 ^ 200) :
    |y - (S + C * (Real.pi * r))| ≤ 1 / 2 ^ 51 * (|S| + |C * (Real.pi * r)|) + 1 / 2 ^ 200 := by
  have hS0 := abs_nonneg S
  have hB0 := abs_nonneg (C * (Real.pi * r))
  have d1 : |c1 * r - C * (Real.pi * r)| ≤ 1 / 2 ^ 52 * |C * (Real.pi * r)| := by
    rw [show c1 * r - C * (Real.pi * r) = (c1 - Real.pi * C) * r by ring,
      show C * (Real.pi * r) = Real.pi * C * r by ring, abs_mul, abs_mul (Real.pi * C), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg r)
  have m0 := abs_le_of_sub h0
  have m1 := abs_le_of_sub d1
  have n := abs_add_le (c1 * r) c0
  rw [show y - (S + C * (Real.pi * r)) = (y - (c1 * r + c0)) + ((c1 * r - C * (Real.pi * r)) + (c0 - S)) by ring]
  have a := abs_add_le (c1 * r - C * (Real.pi * r)) (c0 - S)
  refine (abs_add_le _ _).trans ?_
  linarith only [a, n, ey, d1, h0, m0, m1, hS0, hB0]

/-- **A quotient of the two sides** at an approximate `w` for `tan φ`: relatively, its error is that of
`w`, `W = w·cos φ - sin φ`, over `s·c`. -/
theorem quotW {S C φ w s c n d β : ℝ} (h1 : S ^ 2 + C ^ 2 = 1)
    (hs : s = S * Real.cos φ + C * Real.sin φ) (hc : c = C * Real.cos φ - S * Real.sin φ)
    (hβ : β ≤ 1 / 10000 - 1 / 2 ^ 40) (hW : |w * Real.cos φ - Real.sin φ| ≤ β * (|s| * |c|)) (hs1 : |s| ≤ 1) (hc0 : 0 < |c|)
    (hn : |n - (S + C * w)| ≤ 1 / 2 ^ 48 * |s|) (hd : |d - (C - S * w)| ≤ 1 / 2 ^ 48 * |c|) :
    d ≠ 0 ∧ |n / d - s / c| ≤ 10002 / 10000 * (β + 1 / 2 ^ 47) * |s / c| := by
  have hs0 := abs_nonneg s
  have hsc : 0 ≤ |s| * |c| := mul_nonneg hs0 hc0.le
  obtain ⟨W, hWd⟩ : ∃ W, W = w * Real.cos φ - Real.sin φ := ⟨_, rfl⟩
  rw [← hWd] at hW
  have hcross : (S + C * w) * c - (C - S * w) * s = W := by
    rw [hs, hc, hWd]; linear_combination (w * Real.cos φ - Real.sin φ) * h1
  have hS1 : |S| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith only [h1, sq_nonneg C])
  have hWc : |W| ≤ (1 / 10000 - 1 / 2 ^ 40) * |c| := by
    refine (hW.trans (mul_le_mul_of_nonneg_right hβ hsc)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    exact mul_le_of_le_one_left hc0.le hs1
  have hD : (1 - 1 / 10000) * |c| ≤ |d| := by
    have e : (C - S * w) * Real.cos φ = c - S * W := by rw [hc, hWd]; ring
    have b1 : |S * W| ≤ |W| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg W) hS1
    have b2 : |(C - S * w) * Real.cos φ| ≤ |C - S * w| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)
    rw [e] at b2
    have b3 := abs_sub_abs_le_abs_sub c (S * W)
    have b4 := abs_sub_abs_le_abs_sub (C - S * w) d
    rw [abs_sub_comm (C - S * w) d] at b4
    linarith only [b1, b2, b3, b4, hd, hWc, hc0]
  have hdp : 0 < |d| := by linarith only [hD, hc0]
  have hd0 : d ≠ 0 := abs_pos.1 hdp
  have hcne : c ≠ 0 := abs_pos.1 hc0
  refine ⟨hd0, ?_⟩
  have hN : |n * c - d * s| ≤ (β + 1 / 2 ^ 47) * (|s| * |c|) := by
    have e : n * c - d * s = W + (n - (S + C * w)) * c - (d - (C - S * w)) * s := by rw [← hcross]; ring
    have a1 := mul_le_mul_of_nonneg_right hn hc0.le
    have a2 := mul_le_mul_of_nonneg_right hd hs0
    rw [← abs_mul] at a1 a2
    have a3 := abs_add_le W ((n - (S + C * w)) * c)
    rw [e]
    refine (abs_sub _ _).trans ?_
    linarith only [a1, a2, a3, hW, hsc]
  have hB : 0 ≤ (β + 1 / 2 ^ 47) * (|s| * |c|) := (abs_nonneg _).trans hN
  have e : n / d - s / c = (n * c - d * s) / (d * c) := by field_simp
  have e2 : |n / d - s / c| = |n * c - d * s| / (|d| * |c|) := by rw [e, abs_div, abs_mul d c]
  have h9 : 0 < (1 - 1 / 10000) * |c| * |c| := mul_pos (mul_pos (by norm_num) hc0) hc0
  rw [e2]
  refine (div_le_div₀ hB hN h9 (mul_le_mul_of_nonneg_right hD hc0.le)).trans ?_
  have e3 : (β + 1 / 2 ^ 47) * (|s| * |c|) / ((1 - 1 / 10000) * |c| * |c|) =
      10000 / 9999 * ((β + 1 / 2 ^ 47) * (|s| / |c|)) := by field_simp; ring
  have h10 : 0 ≤ (β + 1 / 2 ^ 47) * (|s| / |c|) := by
    have := div_nonneg hB (mul_nonneg hc0.le hc0.le)
    rwa [show (β + 1 / 2 ^ 47) * (|s| * |c|) / (|c| * |c|) = (β + 1 / 2 ^ 47) * (|s| / |c|) by field_simp] at this
  rw [e3, abs_div]
  linarith only [h10]

/-- **The quotient of the linear forms** is `tan(θ + atan φ)`, within `φ²/3` of `tan(θ + φ)`, relatively:
`|θ|` is at least `φ` away from the multiples of `π/2`, or 0. -/
theorem quot1 {S C φ s c n d : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (hφ : |φ| ≤ 122719 / 10000000)
    (hs : s = S * Real.cos φ + C * Real.sin φ) (hc : c = C * Real.cos φ - S * Real.sin φ)
    (hm : 99 / 100 * |φ| ≤ |s| * |c|) (hs1 : |s| ≤ 1) (hc0 : 0 < |c|)
    (hn : |n - (S + C * φ)| ≤ 1 / 2 ^ 48 * |s|) (hd : |d - (C - S * φ)| ≤ 1 / 2 ^ 48 * |c|) :
    d ≠ 0 ∧ |n / d - s / c| ≤ 508 / 10000000 * |s / c| := by
  have hφ0 := abs_nonneg φ
  have hq : |φ| ^ 2 ≤ 1506 / 10000000 := by
    have := pow_le_pow_left₀ hφ0 hφ 2; exact this.trans (by norm_num)
  -- `W = φ·cos φ - sin φ`
  obtain ⟨W, hW⟩ : ∃ W, W = φ * Real.cos φ - Real.sin φ := ⟨_, rfl⟩
  have bW : |W| ≤ 50205 / 10 ^ 9 * |φ| := by
    have a := cos3 φ
    have b := sin4 φ
    have e : W = φ * (Real.cos φ - (1 - φ ^ 2 / 2)) - (Real.sin φ - (φ - φ ^ 3 / 6)) - φ ^ 3 / 3 := by rw [hW]; ring
    have a' := mul_le_mul_of_nonneg_left a hφ0
    rw [← abs_mul] at a'
    have c3 : |φ ^ 3 / 3| = |φ| * (|φ| ^ 2 / 3) := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; ring
    have q1 := mul_le_mul_of_nonneg_left hq hφ0
    have q2 : |φ| * |φ| ^ 4 ≤ |φ| * (1 / 10 ^ 7) := by
      refine mul_le_mul_of_nonneg_left ?_ hφ0
      have := pow_le_pow_left₀ (by positivity : 0 ≤ |φ| ^ 2) hq 2
      rw [show |φ| ^ 4 = (|φ| ^ 2) ^ 2 by ring]; exact this.trans (by norm_num)
    rw [e]
    have x1 := abs_sub (φ * (Real.cos φ - (1 - φ ^ 2 / 2))) (Real.sin φ - (φ - φ ^ 3 / 6))
    refine (abs_sub _ _).trans ?_
    rw [c3]
    have y1 : |φ| * (|φ| ^ 4 / 24) = |φ| * |φ| ^ 4 / 24 := by ring
    have y2 : |φ| ^ 5 / 120 = |φ| * |φ| ^ 4 / 120 := by ring
    linarith only [x1, a', b, q1, q2, y1, y2, hφ0]
  obtain ⟨hd0, h⟩ := quotW (β := 50714 / 10 ^ 9) h1 hs hc (by norm_num)
    (by rw [← hW]; linarith only [bW, hm, mul_nonneg (abs_nonneg s) hc0.le]) hs1 hc0 hn hd
  refine ⟨hd0, h.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩

/-- The argument of `p0`, `ρ = r + r³·π²/3`: `πρ` is `tan(πr)` to `4·10^-9`. -/
theorem rho_real {r K k r2 y φ : ℝ} (hr : |r| ≤ 1 / 256) (hφ : φ = Real.pi * r) (hK : |K - Real.pi ^ 2 / 3| ≤ 1 / 10 ^ 13)
    (ek : |k - r * K| ≤ 1 / 9007199254740992 * |r * K| + 1 / 2 ^ 200)
    (e2 : |r2 - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (ey : |y - (k * r2 + r)| ≤ 1 / 9007199254740992 * |k * r2 + r| + 1 / 2 ^ 200) :
    |Real.pi * y * Real.cos φ - Real.sin φ| ≤ 4 / 10 ^ 9 * |φ| + 1 / 2 ^ 190 ∧
      |y| ≤ 1001 / 1000 * |r| + 1 / 2 ^ 195 := by
  have hr0 := abs_nonneg r
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpp : Real.pi ^ 2 ≤ 98697 / 10000 := (pow_le_pow_left₀ Real.pi_pos.le hp2.le 2).trans (by norm_num)
  have hK1 : |K| ≤ 33 / 10 := by
    have := abs_le_of_sub hK; rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi ^ 2 / 3)] at this
    linarith only [this, hpp]
  have hrr : |r * r| ≤ 1 / 65536 := (pm hr hr).trans (by norm_num)
  have hrK := pm (le_refl |r|) hK1
  have hk1 : |k| ≤ 34 / 10 * |r| + 1 / 2 ^ 199 := by have := abs_le_of_sub ek; linarith only [this, hrK, hr0]
  have h21 : |r2| ≤ 1 / 65000 := by have := abs_le_of_sub e2; linarith only [this, hrr]
  have hkr := pm hk1 h21
  have hs1 := abs_add_le (k * r2) r
  -- against `r + r³·π²/3`
  have d1 : |k * r2 - r * (Real.pi ^ 2 / 3) * (r * r)| ≤ 1 / 2 ^ 58 * |r| + 1 / 2 ^ 197 := by
    rw [show k * r2 - r * (Real.pi ^ 2 / 3) * (r * r) =
      (k - r * K) * r2 + r * K * (r2 - r * r) + r * (K - Real.pi ^ 2 / 3) * (r * r) by ring]
    have a1 := pm (show |k - r * K| ≤ 1 / 9007199254740992 * (|r| * (33 / 10)) + 1 / 2 ^ 200 by linarith only [ek, hrK]) h21
    have a2 := pm hrK (show |r2 - r * r| ≤ 1 / 9007199254740992 * (1 / 65536) + 1 / 2 ^ 200 by linarith only [e2, hrr])
    have a3 := pm (pm (le_refl |r|) hK) hrr
    have b1 := abs_add_le ((k - r * K) * r2) (r * K * (r2 - r * r))
    refine (abs_add_le _ _).trans ?_
    linarith only [a1, a2, a3, b1, hr0]
  have hy : |y - (r + r * (Real.pi ^ 2 / 3) * (r * r))| ≤ 1 / 2 ^ 52 * |r| + 1 / 2 ^ 196 := by
    rw [show y - (r + r * (Real.pi ^ 2 / 3) * (r * r)) =
      (y - (k * r2 + r)) + (k * r2 - r * (Real.pi ^ 2 / 3) * (r * r)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ey, d1, hs1, hkr, hr0]
  refine ⟨?_, by have := abs_le_of_sub ey; linarith only [this, hs1, hkr, hr0]⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = φ * φ := ⟨_, rfl⟩
  have hφa : |φ| = Real.pi * |r| := by rw [hφ, abs_mul, abs_of_pos Real.pi_pos]
  have hφ1 : |φ| ≤ 122719 / 10000000 := by
    rw [hφa]; exact (mul_le_mul hp2.le hr hr0 (by norm_num)).trans (by norm_num)
  have hφ0 := abs_nonneg φ
  have hY0 : 0 ≤ Y := hY ▸ mul_self_nonneg φ
  have hY1 : Y ≤ 1506 / 10000000 := by
    rw [hY, ← abs_mul_abs_self]; exact (mul_le_mul hφ1 hφ1 hφ0 (by norm_num)).trans (by norm_num)
  have ht := Mathri.Pi.tau_series hY (hφ1.trans (by norm_num))
  have hq : |φ * Y * tauP Y - φ * Y / 3| ≤ 31 / 10 ^ 10 * |φ| := by
    have g1 : Y * (62 / 2835) ≤ 1 / 1000 := by linarith only [hY1]
    have g2 : 2 / 15 + Y * (17 / 315 + Y * (62 / 2835)) ≤ 1335 / 10000 := by
      have := mul_le_mul hY1 (show 17 / 315 + Y * (62 / 2835) ≤ 1 by linarith only [g1]) (by positivity) (by norm_num)
      linarith only [this]
    have g3 := mul_le_mul (mul_le_mul hY1 hY1 hY0 (by norm_num)) g2 (by positivity) (by norm_num)
    rw [show φ * Y * tauP Y - φ * Y / 3 = φ * (Y * Y * (2 / 15 + Y * (17 / 315 + Y * (62 / 2835)))) by
      unfold tauP; ring, abs_mul, abs_of_nonneg (by positivity : 0 ≤ Y * Y * (2 / 15 + Y * (17 / 315 + Y * (62 / 2835))))]
    have := mul_le_mul_of_nonneg_left g3 hφ0
    linarith only [this, hφ0]
  have hw : |Real.pi * y - Real.tan φ| ≤ 4 / 10 ^ 9 * |φ| + 1 / 2 ^ 190 := by
    rw [show Real.pi * y - Real.tan φ = Real.pi * (y - (r + r * (Real.pi ^ 2 / 3) * (r * r))) -
      (φ * Y * tauP Y - φ * Y / 3) - (Real.tan φ - (φ + φ * Y * tauP Y)) by rw [hY, hφ]; ring]
    have a1 := mul_le_mul_of_nonneg_left hy Real.pi_pos.le
    have a2 : |Real.pi * (y - (r + r * (Real.pi ^ 2 / 3) * (r * r)))| ≤ 1 / 2 ^ 52 * |φ| + 4 / 2 ^ 196 := by
      rw [abs_mul, abs_of_pos Real.pi_pos, hφa]; linarith only [a1, hp2]
    have a3 := mul_le_mul_of_nonneg_left hY1 hφ0
    have b1 := abs_sub (Real.pi * (y - (r + r * (Real.pi ^ 2 / 3) * (r * r)))) (φ * Y * tauP Y - φ * Y / 3)
    refine (abs_sub _ _).trans ?_
    linarith only [a2, a3, b1, hq, ht, hφ0]
  have hcp : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (by
    have := abs_le.1 hφ1; constructor <;> linarith only [this.1, this.2, hp1])
  rw [show Real.pi * y * Real.cos φ - Real.sin φ = (Real.pi * y - Real.tan φ) * Real.cos φ by
    rw [sub_mul, Real.tan_mul_cos hcp.ne'], abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ)).trans hw

end Mathri.Pi.RowLow
