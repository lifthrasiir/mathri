/-
The error of the kernel of `Mathri.Sin.F64.AnyMode.Head` in any rounding mode, on real numbers: that of
`Mathri.Sin.F64.AnyMode.Real` with the polynomials at the head `H` of the reduced argument `H + L` alone.

They are then polynomials of a binary64, and the kernel's value is close to `S·cos H + C·(sin H + L)`
(`ahM_real`), which differs from `sin(a + H + L)` by about `|S·L·H|` (`ah_turn`). Nothing waits for `L`
but the last steps.
-/
module

public import Mathri.Sin.F64.CR.QuickReal
import Mathri.Sin.F32.CR.Poly

@[expose] public section

namespace Mathri.Sin

open Mathri.F64

/-- `z = RM(r²)`. -/
private theorem ahM_z {X r z : ℝ} (hX : X = r * r)
    (ez : |z - r * r| ≤ 1 / 4503599627370496 * |r * r| + 1 / 2 ^ 200) :
    |z - X| ≤ 1 / 4503599627370496 * X + 1 / 2 ^ 200 ∧
      |z| ≤ X + 1 / 2 ^ 49 * X + 1 / 2 ^ 188 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg r
  rw [← hX, abs_of_nonneg h0] at ez
  refine ⟨ez, ?_⟩
  have := abs_le_of_sub ez; rw [abs_of_nonneg h0] at this; linarith only [this, h0]

/-- **The cosine part**: `c ≈ cos ρ - 1` within `2.1·U·X`. -/
theorem ahM_c {ρ X z z4 q1 q c : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (ez : |z - ρ * ρ| ≤ 1 / 4503599627370496 * |ρ * ρ| + 1 / 2 ^ 200)
    (e4 : |z4 - z * z| ≤ 1 / 4503599627370496 * |z * z| + 1 / 2 ^ 200)
    (eq1 : |q1 - (z * qkC4 + -1 / 2)| ≤ 1 / 4503599627370496 * |z * qkC4 + -1 / 2| +
      1001 / 1000 * (1 / 4503599627370496) * |z * qkC4| + 1 / 2 ^ 200)
    (eq : |q - (z4 * qkC6 + q1)| ≤ 1 / 4503599627370496 * |z4 * qkC6 + q1| +
      1001 / 1000 * (1 / 4503599627370496) * |z4 * qkC6| + 1 / 2 ^ 200)
    (ec : |c - z * q| ≤ 1 / 4503599627370496 * |z * q| + 1 / 2 ^ 200) :
    |c - (Real.cos ρ - 1)| ≤ 21 / 10 * (1 / 4503599627370496) * X + 1 / 2 ^ 180 ∧
      |c| ≤ 5001 / 10000 * X + 1 / 2 ^ 180 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hXa : |X| ≤ X := (abs_of_nonneg h0).le
  obtain ⟨hz, hzb⟩ := ahM_z hX ez
  have hzb' : |z| ≤ 1 / 6560 := by linarith only [hzb, h1]
  have c4 : |(qkC4 : ℝ)| ≤ 1 / 23 := by unfold qkC4; push_cast; norm_num [abs_le]
  have c6 : |(qkC6 : ℝ)| ≤ 1 / 700 := by unfold qkC6; push_cast; norm_num [abs_le]
  have hP := qk_polyc hX h1
  generalize (qkC4 : ℝ) = C4 at *
  generalize (qkC6 : ℝ) = C6 at *
  -- `z4 ≈ X²`
  have hzz := pm hzb' hzb'
  have f4 : |z4| ≤ 1 / 40000000 := by have := abs_le_of_sub e4; linarith only [this, hzz]
  have hzX : |z - X| ≤ 1 / 2 ^ 61 := by linarith only [hz, h1]
  have d4 : |z4 - X * X| ≤ 1 / 2 ^ 71 := by
    have a := err_mul (Y := 1 / 6560) (X := 1 / 6561) hzX hzX (hXa.trans h1) hzb'
    have e : z4 - X * X = (z4 - z * z) + (z * z - X * X) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [e4, hzz, a]
  -- `q1`
  have g1 := pm hzb' c4
  have m1 : |z * C4 + -1 / 2| ≤ 1 / 2 + 1 / 100000 := by
    refine (abs_add_le _ _).trans ?_
    rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith only [g1]
  have b1 : |q1| ≤ 1 / 2 + 1 / 90000 := by have := abs_le_of_sub eq1; linarith only [this, m1, g1]
  have g2 := pm f4 c6
  have m2 : |z4 * C6 + q1| ≤ 1 / 2 + 1 / 80000 := by
    refine (abs_add_le _ _).trans ?_; linarith only [g2, b1]
  have b2 : |q| ≤ 1 / 2 + 1 / 70000 := by have := abs_le_of_sub eq; linarith only [this, m2, g2]
  -- `q` against the polynomial's factor
  have k1 := pm hzX c4
  have k2 := pm d4 c6
  have dq : |q - (-1 / 2 + X * C4 + X * X * C6)| ≤ 102 / 100 * (1 / 4503599627370496) := by
    have e : q - (-1 / 2 + X * C4 + X * X * C6) = (q - (z4 * C6 + q1)) + (q1 - (z * C4 + -1 / 2)) +
        (z - X) * C4 + (z4 - X * X) * C6 := by ring
    rw [e]; refine (abs_add4 _ _ _ _).trans ?_
    linarith only [eq, eq1, m1, m2, k1, k2, g1, g2]
  -- `c`
  have hzq := pm hzb b2
  have dc : |z * q - X * (-1 / 2 + X * C4 + X * X * C6)| ≤
      1523 / 1000 * (1 / 4503599627370496) * X + 1 / 2 ^ 187 := by
    have := err_mul hz dq hXa b2
    refine this.trans ?_
    linarith only [h0]
  have key : |c - (Real.cos ρ - 1)| ≤ 21 / 10 * (1 / 4503599627370496) * X + 1 / 2 ^ 180 := by
    have e : c - (Real.cos ρ - 1) = (c - z * q) + (z * q - X * (-1 / 2 + X * C4 + X * X * C6)) -
        (Real.cos ρ - 1 - X * (-1 / 2 + X * C4 + X * X * C6)) := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [ec, hzq, dc, hP, h0]
  refine ⟨key, ?_⟩
  have := abs_le_of_sub ec
  linarith only [this, hzq, h0]

/-- **The sine part**: `v ≈ sin ρ - ρ + L` within `U·(1.2·X·|ρ| + |L|)`. -/
theorem ahM_v {ρ X L z r3 p1 p2 v : ℝ} (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (ez : |z - ρ * ρ| ≤ 1 / 4503599627370496 * |ρ * ρ| + 1 / 2 ^ 200)
    (e3 : |r3 - ρ * z| ≤ 1 / 4503599627370496 * |ρ * z| + 1 / 2 ^ 200)
    (ep1 : |p1 - (z * qkS7 + qkS5)| ≤ 1 / 4503599627370496 * |z * qkS7 + qkS5| +
      1001 / 1000 * (1 / 4503599627370496) * |z * qkS7| + 1 / 2 ^ 200)
    (ep2 : |p2 - (z * p1 + qkS3)| ≤ 1 / 4503599627370496 * |z * p1 + qkS3| +
      1001 / 1000 * (1 / 4503599627370496) * |z * p1| + 1 / 2 ^ 200)
    (ev : |v - (r3 * p2 + L)| ≤ 1 / 4503599627370496 * |r3 * p2 + L| +
      1001 / 1000 * (1 / 4503599627370496) * |r3 * p2| + 1 / 2 ^ 200) :
    |v - (Real.sin ρ - ρ + L)| ≤
        1 / 4503599627370496 * (12 / 10 * (|ρ| * X) + |L|) + 1 / 2 ^ 180 ∧
      |v| ≤ 1669 / 10000 * (|ρ| * X) + (1 + 1 / 2 ^ 49) * |L| + 1 / 2 ^ 180 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hρ0 := abs_nonneg ρ
  have hL0 := abs_nonneg L
  have hXa : |X| ≤ X := (abs_of_nonneg h0).le
  have hP0 : 0 ≤ |ρ| * X := mul_nonneg hρ0 h0
  have hρ1 : |ρ| ≤ 1 / 81 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num) |>.trans le_rfl
    rw [sq, ← hX]; exact h1.trans (by norm_num)
  obtain ⟨hz, hzb⟩ := ahM_z hX ez
  have hzb' : |z| ≤ 1 / 6560 := by linarith only [hzb, h1]
  have s3 : |(qkS3 : ℝ)| ≤ 1 / 6 := by unfold qkS3; push_cast; norm_num [abs_le]
  have s5 : |(qkS5 : ℝ)| ≤ 1 / 119 := by unfold qkS5; push_cast; norm_num [abs_le]
  have s7 : |(qkS7 : ℝ)| ≤ 1 / 5000 := by unfold qkS7; push_cast; norm_num [abs_le]
  have hP := qk_polys hX h1
  generalize (qkS3 : ℝ) = S3 at *
  generalize (qkS5 : ℝ) = S5 at *
  generalize (qkS7 : ℝ) = S7 at *
  have hzX : |z - X| ≤ 1 / 2 ^ 61 := by linarith only [hz, h1]
  -- the polynomial
  have g1 := pm hzb' s7
  have m1 : |z * S7 + S5| ≤ 1 / 118 := (abs_add_le _ _).trans (by linarith only [g1, s5])
  have b1 : |p1| ≤ 1 / 117 := by have := abs_le_of_sub ep1; linarith only [this, m1, g1]
  have g2 := pm hzb' b1
  have m2 : |z * p1 + S3| ≤ 1 / 6 + 1 / 700000 := (abs_add_le _ _).trans (by linarith only [g2, s3])
  have b2 : |p2| ≤ 1 / 6 + 1 / 600000 := by have := abs_le_of_sub ep2; linarith only [this, m2, g2]
  have d1 : |p1 - (S5 + X * S7)| ≤ 1 / 2 ^ 58 := by
    have k := pm hzX s7
    have e : p1 - (S5 + X * S7) = (p1 - (z * S7 + S5)) + (z - X) * S7 := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [ep1, m1, k, g1]
  have d2 : |p2 - (S3 + X * (S5 + X * S7))| ≤ 1 / 4503599627370496 * (17 / 100) := by
    have k := err_mul hzX d1 (hXa.trans h1) b1
    have e : p2 - (S3 + X * (S5 + X * S7)) =
        (p2 - (z * p1 + S3)) + (z * p1 - X * (S5 + X * S7)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [ep2, m2, k, g2]
  -- `r3 ≈ ρ·X`
  have hrz : |ρ * z - ρ * X| ≤ (1 / 4503599627370496) * (|ρ| * X) + 1 / 2 ^ 187 := by
    rw [← mul_sub]
    refine (pm (le_refl |ρ|) hz).trans ?_
    linarith only [hP0, hρ0, hρ1]
  have hrzb : |ρ * z| ≤ (1 + 1 / 2 ^ 49) * (|ρ| * X) + 1 / 2 ^ 187 := by
    have := abs_le_of_sub hrz
    rw [abs_mul ρ X, abs_of_nonneg h0] at this; linarith only [this, hP0]
  have hr3 : |r3 - ρ * X| ≤ 201 / 100 * (1 / 4503599627370496) * (|ρ| * X) + 1 / 2 ^ 186 := by
    have e : r3 - ρ * X = (r3 - ρ * z) + (ρ * z - ρ * X) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [e3, hrzb, hrz, hP0]
  have hρX : |ρ * X| ≤ |ρ| * X := by rw [abs_mul, abs_of_nonneg h0]
  have hr3b : |r3| ≤ (1 + 1 / 2 ^ 49) * (|ρ| * X) + 1 / 2 ^ 186 := by
    have := abs_le_of_sub hr3; linarith only [this, hρX, hP0]
  -- `v`
  have k := err_mul hr3 d2 hρX b2
  have m3 := pm hr3b b2
  have m4 : |r3 * p2 + L| ≤ 16669 / 100000 * (|ρ| * X) + |L| + 1 / 2 ^ 187 :=
    (abs_add_le _ _).trans (by linarith only [m3, hP0])
  constructor
  · have e : v - (Real.sin ρ - ρ + L) = (v - (r3 * p2 + L)) +
        (r3 * p2 - ρ * X * (S3 + X * (S5 + X * S7))) -
        (Real.sin ρ - ρ - ρ * X * (S3 + X * (S5 + X * S7))) := by ring
    rw [e]; refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [ev, m4, m3, k, hP, hP0]
  · have := abs_le_of_sub ev; linarith only [this, m4, m3, hP0, hL0]

/-! ## The whole kernel -/

/-- **The first stage's kernel on real numbers.** `(SH, SL)`, `(CH, CL)` the table entry for
`S = sin a`, `C = cos a`; `c`, `v` as in `ahM_c`, `ahM_v` at `H`; `p + pe = CH·H` and `h + he = SH + p`
exactly; the rest is one rounding each. -/
theorem ahM_real {S C SH SL CH CL H L ρ X c v p pe h he a1 a2 lo m l : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hCH : |CH| ≤ 1) (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|)
    (hCL : |CL| ≤ 1 / 2 ^ 52) (htS : |SH + SL - S| ≤ 1 / 2 ^ 100 * |S|)
    (htC : |CH + CL - C| ≤ 1 / 2 ^ 100) (hρ : ρ = H) (hX : X = ρ * ρ) (h1 : X ≤ 1 / 6561)
    (hc : |c - (Real.cos ρ - 1)| ≤ 21 / 10 * (1 / 4503599627370496) * X + 1 / 2 ^ 180)
    (hcb : |c| ≤ 5001 / 10000 * X + 1 / 2 ^ 180)
    (hv : |v - (Real.sin ρ - ρ + L)| ≤
      1 / 4503599627370496 * (12 / 10 * (|ρ| * X) + |L|) + 1 / 2 ^ 180)
    (hvb : |v| ≤ 1669 / 10000 * (|ρ| * X) + (1 + 1 / 2 ^ 49) * |L| + 1 / 2 ^ 180)
    (ep : |p - CH * H| ≤ 1 / 4503599627370496 * |CH * H| + 1 / 2 ^ 200) (hpe : pe = CH * H - p)
    (eh : |h - (SH + p)| ≤ 1 / 4503599627370496 * |SH + p| + 1 / 2 ^ 200)
    (ehe : |he - (SH + p - h)| ≤ 1 / 4503599627370496 * |SH + p - h| + 1 / 2 ^ 200)
    (ea1 : |a1 - (he + SL)| ≤ 1 / 4503599627370496 * |he + SL| + 1 / 2 ^ 200)
    (ea2 : |a2 - (CL * H + pe)| ≤ 1 / 4503599627370496 * |CL * H + pe| +
      1001 / 1000 * (1 / 4503599627370496) * |CL * H| + 1 / 2 ^ 200)
    (elo : |lo - (a1 + a2)| ≤ 1 / 4503599627370496 * |a1 + a2| + 1 / 2 ^ 200)
    (em : |m - (SH * c + lo)| ≤ 1 / 4503599627370496 * |SH * c + lo| +
      1001 / 1000 * (1 / 4503599627370496) * |SH * c| + 1 / 2 ^ 200)
    (el : |l - (CH * v + m)| ≤ 1 / 4503599627370496 * |CH * v + m| +
      1001 / 1000 * (1 / 4503599627370496) * |CH * v| + 1 / 2 ^ 200) :
    |h + l - (S * Real.cos ρ + C * (Real.sin ρ + L))| ≤
        1 / 4503599627370496 * (465 / 100 * (|S| * X) + 189 / 100 * (|ρ| * X) + 511 / 100 * |L|) +
          1 / 2 ^ 94 * (|S| + |ρ|) + 1 / 2 ^ 170 ∧
      |l| ≤ 502 / 1000 * (|S| * X) + 168 / 1000 * (|ρ| * X) + 101 / 100 * |L| +
        1 / 2 ^ 45 * (|S| + |ρ|) + 1 / 2 ^ 170 := by
  have h0 : 0 ≤ X := hX ▸ mul_self_nonneg ρ
  have hρ0 := abs_nonneg ρ
  have hL0 := abs_nonneg L
  have hS0 := abs_nonneg S
  have hQ0 : 0 ≤ |S| * X := mul_nonneg hS0 h0
  have hP0 : 0 ≤ |ρ| * X := mul_nonneg hρ0 h0
  have hQ1 : |S| * X ≤ 1 / 6561 * |S| := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hS0
  have hP1 : |ρ| * X ≤ 1 / 6561 * |ρ| := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right h1 hρ0
  have hH : |H| ≤ |ρ| + |L| := by rw [← hρ]; linarith only [hL0]
  -- the table against `S`, `C`
  have hSHb : |SH| ≤ (1 + 1 / 2 ^ 51) * |S| := by
    have a := abs_le_of_sub htS
    have b : |SH| ≤ |SH + SL| + |SL| := by have := abs_sub (SH + SL) SL; rwa [add_sub_cancel_right] at this
    have := abs_nonneg SH
    linarith only [a, b, hSL, hS0, this]
  have hSd : |SH - S| ≤ (1 / 2 ^ 52 + 1 / 2 ^ 99) * |S| := by
    rw [show SH - S = (SH + SL - S) - SL by ring]
    refine (abs_sub _ _).trans ?_; linarith only [htS, hSL, hSHb, hS0]
  have hCd : |CH - C| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 100 := by
    rw [show CH - C = (CH + CL - C) - CL by ring]
    exact (abs_sub _ _).trans (add_le_add htC hCL |>.trans (by norm_num))
  -- the exact parts
  have hCHH : |CH * H| ≤ |H| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
  have hpb : |p| ≤ 2 * |H| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ep; linarith only [this, hCHH, abs_nonneg H]
  have hpeb : |pe| ≤ 1 / 4503599627370496 * |H| + 1 / 2 ^ 200 := by
    rw [hpe, abs_sub_comm]; linarith only [ep, hCHH]
  have hhd : |SH + p - h| ≤ 1 / 2 ^ 50 * (|S| + |H|) + 1 / 2 ^ 199 := by
    rw [abs_sub_comm]
    have := abs_add_le SH p
    linarith only [eh, this, hSHb, hpb, hS0, abs_nonneg H]
  have hheb : |he| ≤ 1 / 2 ^ 49 * (|S| + |H|) + 1 / 2 ^ 198 := by
    have := abs_le_of_sub ehe
    linarith only [this, hhd, hS0, abs_nonneg H]
  -- the low part
  have ma1 : |he + SL| ≤ 1 / 2 ^ 48 * (|S| + |H|) + 1 / 2 ^ 197 :=
    (abs_add_le _ _).trans (by linarith only [hheb, hSL, hSHb, hS0, abs_nonneg H])
  have ba1 : |a1| ≤ 1 / 2 ^ 47 * (|S| + |H|) + 1 / 2 ^ 196 := by
    have := abs_le_of_sub ea1; linarith only [this, ma1, hS0, abs_nonneg H]
  have hCLH : |CL * H| ≤ 1 / 2 ^ 52 * |H| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hCL (abs_nonneg _)
  have ma2 : |CL * H + pe| ≤ 1 / 2 ^ 50 * |H| + 1 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [hCLH, hpeb, abs_nonneg H])
  have ba2 : |a2| ≤ 1 / 2 ^ 49 * |H| + 1 / 2 ^ 198 := by
    have := abs_le_of_sub ea2; linarith only [this, ma2, hCLH, abs_nonneg H]
  have mlo : |a1 + a2| ≤ 1 / 2 ^ 46 * (|S| + |H|) + 1 / 2 ^ 195 :=
    (abs_add_le _ _).trans (by linarith only [ba1, ba2, hS0, abs_nonneg H])
  have blo : |lo| ≤ 101 / 100 * (1 / 2 ^ 46) * (|S| + |H|) + 1 / 2 ^ 194 := by
    have := abs_le_of_sub elo; linarith only [this, mlo, hS0, abs_nonneg H]
  have dlo : |lo - (SH + p - h + SL + (CL * H + pe))| ≤ 1 / 2 ^ 97 * (|S| + |H|) + 1 / 2 ^ 194 := by
    rw [show lo - (SH + p - h + SL + (CL * H + pe)) = (lo - (a1 + a2)) + (a1 - (he + SL)) +
      (a2 - (CL * H + pe)) + (he - (SH + p - h)) by ring]
    refine (abs_add4 _ _ _ _).trans ?_
    linarith only [elo, ea1, ea2, ehe, hhd, ma1, ma2, mlo, hCLH, hS0, abs_nonneg H]
  -- the two products of size `X`
  have hSHc : |SH * c| ≤ 50011 / 100000 * (|S| * X) + 1 / 2 ^ 179 := by
    refine (pm hSHb hcb).trans ?_
    linarith only [hQ0, hS]
  have hCHv : |CH * v| ≤ |v| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
  have mm : |SH * c + lo| ≤ 50011 / 100000 * (|S| * X) + 101 / 100 * (1 / 2 ^ 46) * (|S| + |H|) +
      1 / 2 ^ 178 := (abs_add_le _ _).trans (by linarith only [hSHc, blo])
  have bm : |m| ≤ 50012 / 100000 * (|S| * X) + 102 / 100 * (1 / 2 ^ 46) * (|S| + |H|) + 1 / 2 ^ 177 := by
    have := abs_le_of_sub em; linarith only [this, mm, hSHc, hQ0, hS0, abs_nonneg H]
  have ml : |CH * v + m| ≤ 50012 / 100000 * (|S| * X) + 1669 / 10000 * (|ρ| * X) +
      (1 + 1 / 2 ^ 49) * |L| + 102 / 100 * (1 / 2 ^ 46) * (|S| + |H|) + 1 / 2 ^ 176 :=
    (abs_add_le _ _).trans (by linarith only [hCHv, hvb, bm])
  constructor
  · -- the approximation errors
    have t1 : |(CH + CL - C) * H| ≤ 1 / 2 ^ 100 * |H| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right htC (abs_nonneg _)
    have t2 : |(SH - S) * c| ≤ 1 / 4503599627370496 * (1001 / 1000 * (|S| * X)) + 1 / 2 ^ 179 := by
      refine (pm hSd hcb).trans ?_; linarith only [hQ0, hS]
    have t3 : |S * (c - (Real.cos ρ - 1))| ≤ 21 / 10 * (1 / 4503599627370496) * (|S| * X) + 1 / 2 ^ 180 := by
      refine (pm (le_refl |S|) hc).trans ?_; linarith only [hS]
    have t4 : |(CH - C) * v| ≤
        1 / 4503599627370496 * (334 / 1000 * (|ρ| * X) + 201 / 100 * |L|) + 1 / 2 ^ 180 := by
      refine (pm hCd hvb).trans ?_; linarith only [hP0, hL0]
    have t5 : |C * (v - (Real.sin ρ - ρ + L))| ≤
        1 / 4503599627370496 * (12 / 10 * (|ρ| * X) + |L|) + 1 / 2 ^ 180 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans hv
    have e : h + l - (S * Real.cos ρ + C * (Real.sin ρ + L)) =
        (l - (CH * v + m)) + (m - (SH * c + lo)) + (lo - (SH + p - h + SL + (CL * H + pe))) +
          (SH + SL - S) + (CH + CL - C) * H + (SH - S) * c + S * (c - (Real.cos ρ - 1)) +
          (CH - C) * v + C * (v - (Real.sin ρ - ρ + L)) := by
      rw [hpe, hρ]; ring
    rw [e]
    have hsum : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℝ, |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9| ≤
        |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9| := fun x1 x2 x3 x4 x5 x6 x7 x8 x9 => by
      have a1 := abs_add4 x1 x2 x3 x4
      have a2 := abs_add4 (x1 + x2 + x3 + x4) x5 x6 x7
      have a3 := abs_add_three (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8 x9
      linarith only [a1, a2, a3]
    refine (hsum _ _ _ _ _ _ _ _ _).trans ?_
    linarith only [el, ml, em, mm, hSHc, hCHv, hvb, dlo, htS, t1, t2, t3, t4, t5, hQ0, hP0, hL0, hS0, hρ0, hH]
  · have := abs_le_of_sub el
    linarith only [this, ml, hCHv, hvb, hQ0, hP0, hL0, hS0, hρ0, hH]

/-- From `S·cos H + C·(sin H + L)` to `S·cos(H + L) + C·sin(H + L)`. -/
theorem ah_turn {S C H L : ℝ} (hC : |C| ≤ 1) :
    |S * Real.cos H + C * (Real.sin H + L) - (S * Real.cos (H + L) + C * Real.sin (H + L))| ≤
      |S| * (|L| * |H + L / 2|) + |L| * ((H + L / 2) * (H + L / 2) / 2 + |L / 2| ^ 2) := by
  have e1 : Real.cos H - Real.cos (H + L) = 2 * Real.sin (H + L / 2) * Real.sin (L / 2) := by
    rw [Real.cos_sub_cos, show (H + (H + L)) / 2 = H + L / 2 by ring,
      show (H - (H + L)) / 2 = -(L / 2) by ring, Real.sin_neg]; ring
  have e2 : Real.sin (H + L) - Real.sin H = 2 * Real.sin (L / 2) * Real.cos (H + L / 2) := by
    rw [Real.sin_sub_sin, show (H + L - H) / 2 = L / 2 by ring,
      show (H + L + H) / 2 = H + L / 2 by ring]
  have s1 : |Real.sin (L / 2)| ≤ |L / 2| := Real.abs_sin_le_abs
  have s2 : |Real.sin (H + L / 2)| ≤ |H + L / 2| := Real.abs_sin_le_abs
  have hL2 : |L / 2| = |L| / 2 := by rw [abs_div, abs_two]
  have t1 : |Real.cos H - Real.cos (H + L)| ≤ |L| * |H + L / 2| := by
    rw [e1, abs_mul, abs_mul, abs_two]
    have := mul_le_mul s2 s1 (abs_nonneg _) (abs_nonneg _)
    rw [hL2] at this; linarith only [this]
  have c1 : |1 - Real.cos (H + L / 2)| ≤ (H + L / 2) * (H + L / 2) / 2 := by
    have a := Real.one_sub_sq_div_two_le_cos (x := H + L / 2)
    rw [abs_of_nonneg (by linarith only [Real.cos_le_one (H + L / 2)])]
    linarith only [a, sq (H + L / 2)]
  have s3 : |L / 2 - Real.sin (L / 2)| ≤ |L / 2| ^ 3 := by
    have key : ∀ y : ℝ, 0 ≤ y → |y - Real.sin y| ≤ y ^ 3 := fun y h0 => by
      rw [abs_of_nonneg (by linarith only [Real.sin_le h0])]
      linarith only [Real.sin_ge_sub_cube h0, pow_nonneg h0 3]
    rcases le_total 0 (L / 2) with h | h
    · rw [abs_of_nonneg h]; rw [← abs_of_nonneg h]; rw [abs_of_nonneg h]; exact key _ h
    · have := key (-(L / 2)) (by linarith only [h])
      rw [Real.sin_neg, show -(L / 2) - -Real.sin (L / 2) = -(L / 2 - Real.sin (L / 2)) by ring, abs_neg] at this
      rwa [abs_of_nonpos h]
  have t2 : |Real.sin H + L - Real.sin (H + L)| ≤
      |L| * ((H + L / 2) * (H + L / 2) / 2 + |L / 2| ^ 2) := by
    have e : Real.sin H + L - Real.sin (H + L) =
        2 * (L / 2 - Real.sin (L / 2)) + 2 * (Real.sin (L / 2) * (1 - Real.cos (H + L / 2))) := by
      linear_combination -e2
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul 2, abs_two, abs_mul]
    have a := mul_le_mul s1 c1 (abs_nonneg _) (abs_nonneg _)
    have b : |L / 2| ^ 3 = |L| / 2 * |L / 2| ^ 2 := by rw [pow_succ', hL2]
    rw [b] at s3
    rw [hL2] at a
    linarith only [a, s3]
  have e : S * Real.cos H + C * (Real.sin H + L) - (S * Real.cos (H + L) + C * Real.sin (H + L)) =
      S * (Real.cos H - Real.cos (H + L)) + C * (Real.sin H + L - Real.sin (H + L)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left t1 (abs_nonneg _)
  · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans t2

end Mathri.Sin
