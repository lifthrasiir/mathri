/-
The kernel of the faithful binary64 `sin` without FMA (`Mathri.Sin.F64.Kernel` with FMA):

    z = rh·rh
    ps = (rh·z)·((z·(z·S3 + S2)) + S1)                 ≈ sin rh - rh
    pc = z·(z·(z·C3 + C2) + (-1/2))                    ≈ cos rh - 1
    chh = ch with 27 bits cleared (26 bits); rhh = rh with 26 bits cleared (27 bits)
    p = chh·rhh                                        exact
    pe = chh·(rh - rhh) + (ch - chh)·rh                ≈ ch·rh - p, to 2^-75·|rh|
    s0 = sh + p;  se = (sh - s0) + p                   s0 + se = sh + p exactly
    t = ch·(rl + ps) + (sh·pc + ((sl + se) + (cl·rh + pe)))

and the result is `s0 + t`. A multiply-add is two roundings here: the Horner steps keep their error
(`two_step`, `nf_cos_poly`, `nf_sin_poly`) and the tail its `2^-64` bound (`nf_tail_round`), so the
kernel meets the bound of `d1K_real` as the FMA kernel does.
-/
module

public import Mathri.Sin.F64.Core
public import Mathri.F64.Split
public import Mathri.Sin.F64.PHF
public import Mathri.Sin.F32.CR.Fast

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 Mathri.Real FloatLib.Floats

/-! ## The polynomials, on real numbers -/

/-- A multiply-add in two roundings: `m = RN(a)`, `c = RN(m + C)` is within the error of one
rounding of `a + C` and `2^-52·|a|` more. -/
private theorem two_step {m c a C : ℝ} (em : |m - a| ≤ u * |a| + η) (ec : |c - (m + C)| ≤ u * |m + C| + η) :
    |c - (a + C)| ≤ 1 / 9007199254740992 * |a + C| + 1 / 2 ^ 52 * |a| + 3 * (1 / 2 ^ 200) := by
  replace em := weaken_η em; replace ec := weaken_η ec
  have h1 : |m + C| ≤ |a + C| + |m - a| := by
    have := abs_add_le (a + C) (m - a); rwa [show a + C + (m - a) = m + C by ring] at this
  have h2 : |c - (a + C)| ≤ |c - (m + C)| + |m - a| := by
    have := abs_add_le (c - (m + C)) (m - a); rwa [show c - (m + C) + (m - a) = c - (a + C) by ring] at this
  have ha := abs_nonneg a
  have hm := abs_nonneg (m - a)
  nlinarith only [h1, h2, em, ec, ha, hm, abs_nonneg (a + C)]

/-- `cos h - 1` from `z ≈ h²` and a Horner scheme in `z` of two roundings a step. -/
private theorem nf_cos_poly {h z c2 c1 pc C2 C3 εc : ℝ} (hh : |h| ≤ 1 / 80) (hC2 : |C2| ≤ 1 / 16)
    (hC3 : |C3| ≤ 1 / 256) (hεc : 0 ≤ εc)
    (ez : |z - h * h| ≤ u * |h * h| + η)
    (ec2 : |c2 - (z * C3 + C2)| ≤
      1 / 9007199254740992 * |z * C3 + C2| + 1 / 2 ^ 52 * |z * C3| + 3 * (1 / 2 ^ 200))
    (ec1 : |c1 - (z * c2 + -1 / 2)| ≤
      1 / 9007199254740992 * |z * c2 + -1 / 2| + 1 / 2 ^ 52 * |z * c2| + 3 * (1 / 2 ^ 200))
    (epc : |pc - z * c1| ≤ u * |z * c1| + η)
    (hpoly : |Real.cos h - 1 - h * h * (-1 / 2 + h * h * (C2 + h * h * C3))| ≤ εc * (h * h)) :
    |pc - (Real.cos h - 1)| ≤ εc * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190 ∧
      |pc| ≤ εc * (h * h) + 51 / 100 * (h * h) + 1 / 2 ^ 190 := by
  replace ez := weaken_η ez
  replace epc := weaken_η epc
  have hX1 : h * h ≤ 1 / 6400 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hh hh (abs_nonneg h) (by norm_num)).trans (by norm_num)
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hpoly' : |Real.cos h - 1 - h * h * (h * h * (h * h * C3 + C2) + -1 / 2)| ≤ εc * (h * h) := by
    convert hpoly using 3; ring
  have hεX : 0 ≤ εc * (h * h) := mul_nonneg hεc hX0
  obtain ⟨X, hX⟩ : ∃ X, X = h * h := ⟨_, rfl⟩
  rw [← hX] at ez hpoly' hX1 hX0 hεX ⊢
  have hXa : |X| = X := abs_of_nonneg hX0
  rw [hXa] at ez
  clear hpoly hh hX
  obtain ⟨E, hE⟩ : ∃ E, E = εc * X := ⟨_, rfl⟩
  rw [← hE] at hpoly' hεX ⊢
  generalize hηd : (1 : ℝ) / 2 ^ 200 = η' at *
  have hη0 : 0 < η' := by rw [← hηd]; positivity
  have hηs : η' ≤ 1 / 2 ^ 200 := hηd ▸ le_refl _
  have h190 : (1 : ℝ) / 2 ^ 190 = 1024 * η' := by rw [← hηd]; norm_num
  rw [h190]
  -- z
  have hz : |z| ≤ X + 1 / 9007199254740992 * X + η' := by
    have := abs_le_of_sub ez; linarith only [this, hXa]
  have hz1 : |z| ≤ 1 / 6000 := by linarith only [hz, hX1, hX0, hη0, hηs]
  -- c2 ≈ X·C3 + C2
  have hc2 : |c2 - (X * C3 + C2)| ≤ 1 / 2 ^ 56 := by
    have h1 : |z * C3 + C2| ≤ 1 / 6000 * (1 / 256) + 1 / 16 :=
      (abs_add_le _ _).trans (add_le_add (pm hz1 hC3) hC2)
    have h2 : |z * C3 - X * C3| ≤ (1 / 9007199254740992 * X + η') * (1 / 256) := by
      rw [← sub_mul]; exact pm ez hC3
    have e : c2 - (X * C3 + C2) = (c2 - (z * C3 + C2)) + (z * C3 - X * C3) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have h3 := pm hz1 hC3
    linarith only [ec2, h1, h2, h3, hX1, hX0, hη0, hηs]
  have hQ2 : |X * C3 + C2| ≤ 1 / 15 := by
    have := pm (show |X| ≤ 1 / 6400 by rw [hXa]; exact hX1) hC3
    exact (abs_add_le _ _).trans (by linarith only [this, hC2])
  have hc2b : |c2| ≤ 1 / 14 := by have := abs_le_of_sub hc2; linarith only [this, hQ2]
  -- c1 ≈ X·(X·C3 + C2) - 1/2
  have hc1 : |c1 - (X * (X * C3 + C2) + -1 / 2)| ≤ 1 / 2 ^ 53 * (51 / 100) := by
    have h1 : |z * c2 + -1 / 2| ≤ 1 / 6000 * (1 / 14) + 1 / 2 :=
      (abs_add_le _ _).trans (add_le_add (pm hz1 hc2b) (by norm_num))
    have h2 : |z * c2 - X * (X * C3 + C2)| ≤
        (1 / 9007199254740992 * X + η') * (1 / 14) + 1 / 6400 * (1 / 2 ^ 56) :=
      err_mul ez hc2 (by rw [hXa]; exact hX1) hc2b
    have e : c1 - (X * (X * C3 + C2) + -1 / 2) =
        (c1 - (z * c2 + -1 / 2)) + (z * c2 - X * (X * C3 + C2)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have h3 := pm hz1 hc2b
    linarith only [ec1, h1, h2, h3, hX1, hX0, hη0, hηs]
  have hQ1 : |X * (X * C3 + C2) + -1 / 2| ≤ 1 / 2 + 1 / 90000 := by
    have := pm (show |X| ≤ 1 / 6400 by rw [hXa]; exact hX1) hQ2
    exact (abs_add_le _ _).trans (by norm_num at this ⊢; linarith only [this])
  have hc1b : |c1| ≤ 51 / 100 := by have := abs_le_of_sub hc1; linarith only [this, hc1, hQ1]
  -- pc ≈ X·Q1
  have hpq : |pc - X * (X * (X * C3 + C2) + -1 / 2)| ≤ 1 / 2 ^ 51 * X + 4 * η' := by
    have h1 : |z * c1| ≤ (X + 1 / 9007199254740992 * X + η') * (51 / 100) := pm hz hc1b
    have h2 : |z * c1 - X * (X * (X * C3 + C2) + -1 / 2)| ≤
        (1 / 9007199254740992 * X + η') * (51 / 100) + X * (1 / 2 ^ 53 * (51 / 100)) :=
      err_mul ez hc1 (le_of_eq hXa) hc1b
    have e : pc - X * (X * (X * C3 + C2) + -1 / 2) =
        (pc - z * c1) + (z * c1 - X * (X * (X * C3 + C2) + -1 / 2)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [epc, h1, h2, hX1, hX0, hη0, hηs]
  constructor
  · have e : pc - (Real.cos h - 1) = (pc - X * (X * (X * C3 + C2) + -1 / 2)) -
        (Real.cos h - 1 - X * (X * (X * C3 + C2) + -1 / 2)) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [hpq, hpoly', hη0]
  · have := pm (le_of_eq hXa) hQ1
    have h1 := abs_le_of_sub hpq
    linarith only [h1, this, hX0, hη0, hεX]


/-- `sin h - h` from `z ≈ h²`, `rz ≈ h·z` and a Horner scheme in `z` of two roundings a step. -/
private theorem nf_sin_poly {h z rz q2 q1 ps S1 S2 S3 εs : ℝ} (hh : |h| ≤ 1 / 80) (hS1 : |S1| ≤ 1 / 5)
    (hS2 : |S2| ≤ 1 / 64) (hS3 : |S3| ≤ 1 / 1024) (hεs : 0 ≤ εs)
    (ez : |z - h * h| ≤ u * |h * h| + η) (erz : |rz - h * z| ≤ u * |h * z| + η)
    (eq2 : |q2 - (z * S3 + S2)| ≤
      1 / 9007199254740992 * |z * S3 + S2| + 1 / 2 ^ 52 * |z * S3| + 3 * (1 / 2 ^ 200))
    (eq1 : |q1 - (z * q2 + S1)| ≤
      1 / 9007199254740992 * |z * q2 + S1| + 1 / 2 ^ 52 * |z * q2| + 3 * (1 / 2 ^ 200))
    (eps : |ps - rz * q1| ≤ u * |rz * q1| + η)
    (hpoly : |Real.sin h - h - h * (h * h) * (S1 + h * h * (S2 + h * h * S3))| ≤
      εs * (|h| * (h * h))) :
    |ps - (Real.sin h - h)| ≤ εs * (|h| * (h * h)) + 1 / 2 ^ 52 * (|h| * (h * h)) + 1 / 2 ^ 190 ∧
      |ps| ≤ εs * (|h| * (h * h)) + 21 / 100 * (|h| * (h * h)) + 1 / 2 ^ 190 := by
  replace ez := weaken_η ez; replace erz := weaken_η erz; replace eps := weaken_η eps
  have hX1 : h * h ≤ 1 / 6400 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hh hh (abs_nonneg h) (by norm_num)).trans (by norm_num)
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hpoly' : |Real.sin h - h - h * (h * h) * (h * h * (h * h * S3 + S2) + S1)| ≤
      εs * (|h| * (h * h)) := by
    convert hpoly using 3; ring
  have hεP : 0 ≤ εs * (|h| * (h * h)) := mul_nonneg hεs (mul_nonneg hH0 hX0)
  have hPX : 0 ≤ |h| * (h * h) := mul_nonneg hH0 hX0
  -- `|h·z| ≤ (1 + u)·|h|·X + η`
  have hhz0 : |h * z| ≤ |h| * (h * h) + 1 / 9007199254740992 * (|h| * (h * h)) + 1 / 2 ^ 200 := by
    have hz : |z| ≤ h * h + 1 / 9007199254740992 * (h * h) + 1 / 2 ^ 200 := by
      have := abs_le_of_sub ez; rw [abs_of_nonneg hX0] at this; linarith only [this]
    rw [abs_mul]
    calc |h| * |z| ≤ |h| * (h * h + 1 / 9007199254740992 * (h * h) + 1 / 2 ^ 200) :=
          mul_le_mul_of_nonneg_left hz hH0
      _ ≤ _ := by
          have h1 : |h| ≤ 1 := hh.trans (by norm_num)
          have := mul_le_of_le_one_left (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 200) h1
          linarith only [this]
  have hhzX : |h * z - h * (h * h)| ≤ 1 / 9007199254740992 * (|h| * (h * h)) + 1 / 2 ^ 200 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left ez hH0
    rw [abs_of_nonneg hX0] at this
    have h1 : |h| ≤ 1 := hh.trans (by norm_num)
    have h2 := mul_le_of_le_one_left (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 200) h1
    linarith only [this, h2]
  have hhX : |h * (h * h)| = |h| * (h * h) := by rw [abs_mul, abs_of_nonneg hX0]
  obtain ⟨X, hX⟩ : ∃ X, X = h * h := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = |h| * X := ⟨_, rfl⟩
  obtain ⟨hX', hP'⟩ := And.intro hX hP
  rw [← hX] at ez hpoly' hX1 hX0 hεP hPX hhz0 hhzX hhX ⊢
  rw [← hP] at hεP hPX hhz0 hhzX hhX hpoly' ⊢
  have hXa : |X| = X := abs_of_nonneg hX0
  rw [hXa] at ez
  obtain ⟨E, hE⟩ : ∃ E, E = εs * P := ⟨_, rfl⟩
  rw [← hE] at hpoly' hεP ⊢
  generalize hηd : (1 : ℝ) / 2 ^ 200 = η' at *
  have hη0 : 0 < η' := by rw [← hηd]; positivity
  have hηs : η' ≤ 1 / 2 ^ 200 := hηd ▸ le_refl _
  have h190 : (1 : ℝ) / 2 ^ 190 = 1024 * η' := by rw [← hηd]; norm_num
  rw [h190]
  have hz : |z| ≤ X + 1 / 9007199254740992 * X + η' := by
    have := abs_le_of_sub ez; linarith only [this, hXa]
  have hz1 : |z| ≤ 1 / 6000 := by linarith only [hz, hX1, hX0, hη0, hηs]
  -- rz ≈ h·X
  have hrz : |rz - h * X| ≤ 1 / 2 ^ 51 * P + 3 * η' := by
    have hP1 : P ≤ 1 := by
      rw [hP]; have : |h| ≤ 1 := hh.trans (by norm_num)
      exact (mul_le_mul this hX1 hX0 zero_le_one).trans (by norm_num)
    have e : rz - h * X = (rz - h * z) + (h * z - h * X) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [erz, hhz0, hhzX, hPX, hη0]
  have hrzb : |rz| ≤ P + 1 / 2 ^ 51 * P + 3 * η' := by
    have := abs_le_of_sub hrz; rw [hhX] at this; linarith only [this, hrz]
  -- q2 ≈ X·S3 + S2
  have hq2 : |q2 - (X * S3 + S2)| ≤ 1 / 2 ^ 58 := by
    have h1 : |z * S3 + S2| ≤ 1 / 6000 * (1 / 1024) + 1 / 64 :=
      (abs_add_le _ _).trans (add_le_add (pm hz1 hS3) hS2)
    have h2 : |z * S3 - X * S3| ≤ (1 / 9007199254740992 * X + η') * (1 / 1024) := by
      rw [← sub_mul]; exact pm ez hS3
    have e : q2 - (X * S3 + S2) = (q2 - (z * S3 + S2)) + (z * S3 - X * S3) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have h3 := pm hz1 hS3
    linarith only [eq2, h1, h2, h3, hX1, hX0, hη0, hηs]
  have hQ2 : |X * S3 + S2| ≤ 1 / 60 := by
    have := pm (show |X| ≤ 1 / 6400 by rw [hXa]; exact hX1) hS3
    exact (abs_add_le _ _).trans (by linarith only [this, hS2])
  have hq2b : |q2| ≤ 1 / 50 := by have := abs_le_of_sub hq2; linarith only [this, hQ2]
  -- q1 ≈ X·(X·S3 + S2) + S1
  have hq1 : |q1 - (X * (X * S3 + S2) + S1)| ≤ 1 / 2 ^ 53 * (21 / 100) := by
    have h1 : |z * q2 + S1| ≤ 1 / 6000 * (1 / 50) + 1 / 5 :=
      (abs_add_le _ _).trans (add_le_add (pm hz1 hq2b) hS1)
    have h2 : |z * q2 - X * (X * S3 + S2)| ≤
        (1 / 9007199254740992 * X + η') * (1 / 50) + 1 / 6400 * (1 / 2 ^ 58) :=
      err_mul ez hq2 (by rw [hXa]; exact hX1) hq2b
    have e : q1 - (X * (X * S3 + S2) + S1) = (q1 - (z * q2 + S1)) + (z * q2 - X * (X * S3 + S2)) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have h3 := pm hz1 hq2b
    linarith only [eq1, h1, h2, h3, hX1, hX0, hη0, hηs]
  have hQ1 : |X * (X * S3 + S2) + S1| ≤ 1 / 5 + 1 / 300000 := by
    have := pm (show |X| ≤ 1 / 6400 by rw [hXa]; exact hX1) hQ2
    exact (abs_add_le _ _).trans (by norm_num at this ⊢; linarith only [this, hS1])
  have hq1b : |q1| ≤ 21 / 100 := by have := abs_le_of_sub hq1; linarith only [this, hQ1]
  -- ps ≈ h·X·Q1
  have hpq : |ps - h * X * (X * (X * S3 + S2) + S1)| ≤ 1 / 2 ^ 52 * P + 8 * η' := by
    have h1 : |rz * q1| ≤ (P + 1 / 2 ^ 51 * P + 3 * η') * (21 / 100) := pm hrzb hq1b
    have h2 : |rz * q1 - h * X * (X * (X * S3 + S2) + S1)| ≤
        (1 / 2 ^ 51 * P + 3 * η') * (21 / 100) + P * (1 / 2 ^ 53 * (21 / 100)) :=
      err_mul hrz hq1 (le_of_eq hhX) hq1b
    have e : ps - h * X * (X * (X * S3 + S2) + S1) =
        (ps - rz * q1) + (rz * q1 - h * X * (X * (X * S3 + S2) + S1)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [eps, h1, h2, hPX, hη0]
  constructor
  · have e : ps - (Real.sin h - h) = (ps - h * X * (X * (X * S3 + S2) + S1)) -
        (Real.sin h - h - h * X * (X * (X * S3 + S2) + S1)) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [hpq, hpoly', hPX, hη0]
  · have h1 := abs_le_of_sub hpq
    have h2 : |h * X * (X * (X * S3 + S2) + S1)| ≤ P * (1 / 5 + 1 / 300000) := by
      rw [abs_mul, hhX]; exact mul_le_mul_of_nonneg_left hQ1 hPX
    linarith only [h1, h2, hPX, hη0, hεP]


/-! ## The tail, on real numbers -/

/-- The rounding of the tail `t` without FMA: within `2^-64·(|SH| + |h|) + 2^-160 + 2^-119` of the
exact tail `SL + se + (CL·h + pt) + SH·pc + CH·(l + ps)`, `pt = CH·h - p` the error of the
leading product, of which `pe` is an approximation. -/
private theorem nf_tail_round {SH SL CH CL h l pc ps p pt pe s0 se a1 m2 a2 a3 m4 a4 a5 m6 t lam : ℝ}
    (hCH : |CH| ≤ 1) (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52) (hlam : 0 ≤ lam)
    (hl : |l| ≤ 1 / 2 ^ 50 * |h| + lam) (hpc1 : |pc| ≤ 1 / 12000)
    (hps1 : |ps| ≤ 1 / 30000 * |h| + 1 / 2 ^ 190)
    (hp : |p| ≤ |h|) (hpt1 : |pt| ≤ 1 / 2 ^ 23 * |h|) (hpe : |pe - pt| ≤ 1 / 2 ^ 74 * |h| + 1 / 2 ^ 190)
    (es0 : |s0 - (SH + p)| ≤ u * |SH + p| + η) (hse : se = SH + p - s0)
    (ea1 : |a1 - (SL + se)| ≤ u * |SL + se| + η) (em2 : |m2 - CL * h| ≤ u * |CL * h| + η)
    (ea2 : |a2 - (m2 + pe)| ≤ u * |m2 + pe| + η)
    (ea3 : |a3 - (a1 + a2)| ≤ u * |a1 + a2| + η) (em4 : |m4 - SH * pc| ≤ u * |SH * pc| + η)
    (ea4 : |a4 - (m4 + a3)| ≤ u * |m4 + a3| + η)
    (ea5 : |a5 - (l + ps)| ≤ u * |l + ps| + η) (em6 : |m6 - CH * a5| ≤ u * |CH * a5| + η)
    (et : |t - (m6 + a4)| ≤ u * |m6 + a4| + η) :
    |t - (SL + se + (CL * h + pt) + SH * pc + CH * (l + ps))| ≤
      1 / 2 ^ 64 * |SH| + 1 / 2 ^ 64 * |h| + 1 / 2 ^ 160 + lam / 2 ^ 49 ∧
      |t| ≤ 1 / 9000 * |SH| + 1 / 8000 * |h| + 4 * lam + 1 / 2 ^ 180 := by
  replace es0 := weaken_η es0; replace ea1 := weaken_η ea1; replace em2 := weaken_η em2
  replace ea2 := weaken_η ea2; replace ea3 := weaken_η ea3; replace em4 := weaken_η em4
  replace ea4 := weaken_η ea4; replace ea5 := weaken_η ea5; replace em6 := weaken_η em6
  replace et := weaken_η et
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hB0 : 0 ≤ |SH| := abs_nonneg SH
  have hse' : |se| ≤ 1 / 9007199254740992 * (|SH| + |h|) + 1 / 2 ^ 200 := by
    rw [hse]
    have : |SH + p| ≤ |SH| + |p| := abs_add_le _ _
    have h1 : |SH + p - s0| = |s0 - (SH + p)| := abs_sub_comm _ _
    rw [h1]; linarith only [es0, this, hp]
  -- magnitudes
  have hm1 : |SL + se| ≤ 1 / 2 ^ 51 * |SH| + 1 / 2 ^ 52 * |h| + 2 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [hSL, hse', hB0, hH0])
  have ha1 : |a1| ≤ 1 / 2 ^ 50 * |SH| + 1 / 2 ^ 51 * |h| + 4 / 2 ^ 200 := by
    have := abs_le_of_sub ea1; linarith only [this, hm1, hB0, hH0]
  have hCLh : |CL * h| ≤ 1 / 2 ^ 52 * |h| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hCL hH0
  have hm2 : |m2| ≤ 1 / 2 ^ 51 * |h| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em2; linarith only [this, hCLh, hH0]
  have hpe' : |pe| ≤ 1 / 2 ^ 22 * |h| + 1 / 2 ^ 190 := by
    have := abs_le_of_sub hpe; linarith only [this, hpt1, hH0]
  have hm2pe : |m2 + pe| ≤ 1 / 2 ^ 21 * |h| + 2 / 2 ^ 190 :=
    (abs_add_le _ _).trans (by linarith only [hm2, hpe', hH0])
  have ha2 : |a2| ≤ 1 / 2 ^ 20 * |h| + 3 / 2 ^ 190 := by
    have := abs_le_of_sub ea2; linarith only [this, hm2pe, hH0]
  have hm3 : |a1 + a2| ≤ 1 / 2 ^ 50 * |SH| + 1 / 2 ^ 19 * |h| + 4 / 2 ^ 190 :=
    (abs_add_le _ _).trans (by linarith only [ha1, ha2, hB0, hH0])
  have ha3 : |a3| ≤ 1 / 2 ^ 49 * |SH| + 1 / 2 ^ 18 * |h| + 5 / 2 ^ 190 := by
    have := abs_le_of_sub ea3; linarith only [this, hm3, hB0, hH0]
  have hSHpc : |SH * pc| ≤ 1 / 12000 * |SH| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hpc1 hB0
  have hm4 : |m4| ≤ 1 / 11900 * |SH| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub em4; linarith only [this, hSHpc, hB0]
  have hm4a : |m4 + a3| ≤ 1 / 11000 * |SH| + 1 / 2 ^ 18 * |h| + 6 / 2 ^ 190 :=
    (abs_add_le _ _).trans (by linarith only [hm4, ha3, hB0, hH0])
  have ha4 : |a4| ≤ 1 / 10000 * |SH| + 1 / 2 ^ 17 * |h| + 7 / 2 ^ 190 := by
    have := abs_le_of_sub ea4; linarith only [this, hm4a, hB0, hH0]
  have hm5 : |l + ps| ≤ 1 / 20000 * |h| + 1 / 2 ^ 190 + lam :=
    (abs_add_le _ _).trans (by linarith only [hl, hps1, hH0])
  have ha5 : |a5| ≤ 1 / 19000 * |h| + 2 / 2 ^ 190 + 2 * lam := by
    have := abs_le_of_sub ea5; linarith only [this, hm5, hH0, hlam]
  have hCa5 : |CH * a5| ≤ 1 / 19000 * |h| + 2 / 2 ^ 190 + 2 * lam := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans ha5
  have hm6 : |m6| ≤ 1 / 18000 * |h| + 3 / 2 ^ 190 + 3 * lam := by
    have := abs_le_of_sub em6; linarith only [this, hCa5, hH0, hlam]
  have hm6a : |m6 + a4| ≤ 1 / 10000 * |SH| + 1 / 9000 * |h| + 10 / 2 ^ 190 + 3 * lam :=
    (abs_add_le _ _).trans (by linarith only [hm6, ha4, hH0, hB0])
  have htb : |t| ≤ 1 / 9000 * |SH| + 1 / 8000 * |h| + 4 * lam + 1 / 2 ^ 180 := by
    have := abs_le_of_sub et; linarith only [this, hm6a, hH0, hB0, hlam]
  refine ⟨?_, htb⟩
  -- the rounding of the tail
  have e : t - (SL + se + (CL * h + pt) + SH * pc + CH * (l + ps)) =
      (t - (m6 + a4)) + (m6 - CH * a5) + CH * (a5 - (l + ps)) + (a4 - (m4 + a3)) +
        (m4 - SH * pc) + (a3 - (a1 + a2)) + (a1 - (SL + se)) + (a2 - (m2 + pe)) +
        (m2 - CL * h) + (pe - pt) := by ring
  rw [e]
  have hCa : |CH * (a5 - (l + ps))| ≤ |a5 - (l + ps)| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
  have a10 : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 : ℝ,
      |x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10| ≤
        |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9| + |x10| := by
    intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
    have := abs_add6 x1 x2 x3 x4 x5 x6
    have h7 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6) x7
    have h8 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7) x8
    have h9 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8) x9
    have h10 := abs_add_le (x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9) x10
    linarith
  refine (a10 _ _ _ _ _ _ _ _ _ _).trans ?_
  linarith only [et, em6, hCa, ea5, ea4, em4, ea3, ea1, ea2, em2, hpe, hm1, hm2pe, hm3, hm4a, hm5,
    hm6a, hCa5, hSHpc, hCLh, hB0, hH0, hlam, abs_nonneg (m6 + a4), abs_nonneg (CH * a5),
    abs_nonneg (l + ps), abs_nonneg (m4 + a3), abs_nonneg (SH * pc), abs_nonneg (a1 + a2),
    abs_nonneg (SL + se), abs_nonneg (m2 + pe), abs_nonneg (CL * h)]

/-! ## The leading product and its error -/

/-- `ch = 0` or `rh = 0` gives a zero high part. -/
private theorem hi_zero {a b : Binary64} (h : |val b| ≤ |val a|) (h0 : val a = 0) :
    val b = 0 :=
  abs_nonpos_iff.1 (by rw [h0, abs_zero] at h; exact h)

private theorem rn_zero {a b : Binary64} (h : Fin64 (a * b)) (h0 : val a = 0 ∨ val b = 0) :
    val (a * b) = 0 := by
  rw [mul_val h]
  rcases h0 with h0 | h0 <;> rw [h0] <;> simp [roundAt_of_onGrid onGrid_zero]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **The split product.** `p = chh·rhh` is exact, `pe = chh·(rh - rhh) + (ch - chh)·rh` is within
`2^-74·|rh|` of `pt = ch·rh - p`, which is at most `2^-23·|rh|`. -/
private theorem nf_prod {ch rh : Binary64} (fch : Fin64 ch) (frh : Fin64 rh) (hCH : |val ch| ≤ 1)
    (hh : |val rh| ≤ 1 / 80) (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) :
    Fin64 (hi ch 27 * hi rh 26) ∧
      Fin64 (hi ch 27 * (rh - hi rh 26) + (ch - hi ch 27) * rh) ∧
      |val (hi ch 27 * hi rh 26)| ≤ |val rh| ∧
      (val (hi ch 27 * hi rh 26) = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |val (hi ch 27 * hi rh 26)|) ∧
      |val ch * val rh - val (hi ch 27 * hi rh 26)| ≤ 1 / 2 ^ 23 * |val rh| ∧
      |val (hi ch 27 * (rh - hi rh 26) + (ch - hi ch 27) * rh) -
        (val ch * val rh - val (hi ch 27 * hi rh 26))| ≤ 1 / 2 ^ 74 * |val rh| + 1 / 2 ^ 190 := by
  have hch0' : val ch = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val ch| := by
    rcases hch0 with h | h
    · exact Or.inl h
    · right
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-8 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [show (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num] at this
      exact this.trans h
  have hrh0' : val rh = 0 ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val rh| := by
    rcases hrh0 with h | h
    · exact Or.inl h
    · right
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-200 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [show (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 by norm_num] at this
      exact this.trans h
  obtain ⟨fchh, ⟨M1, e1, hM1e, hM1, -⟩, gc, hcl, hcb⟩ := hi_spec fch hch0' 27 ⟨by norm_num, by norm_num⟩
  obtain ⟨frhh, ⟨M2, e2, hM2e, hM2, -⟩, gr, hrl, hrb⟩ := hi_spec frh hrh0' 26 ⟨by norm_num, by norm_num⟩
  rw [show (2 : ℝ) ^ (((27 : ℕ) : ℤ) - 52) = 1 / 2 ^ 25 by norm_num] at hcl
  rw [show (2 : ℝ) ^ (((26 : ℕ) : ℤ) - 52) = 1 / 2 ^ 26 by norm_num] at hrl
  generalize hi ch 27 = chh at fchh hM1e gc hcl hcb ⊢
  generalize hi rh 26 = rhh at frhh hM2e gr hrl hrb ⊢
  have hH0 := abs_nonneg (val rh)
  have hC0 := abs_nonneg (val ch)
  have hrh1 : |val rh| ≤ 1 := hh.trans (by norm_num)
  -- p = chh·rhh, exact
  have hpb : |val chh * val rhh| ≤ |val rh| := by
    rw [abs_mul]
    calc |val chh| * |val rhh| ≤ 1 * |val rh| :=
          mul_le_mul (hcb.trans hCH) hrb (abs_nonneg _) (by norm_num)
      _ = |val rh| := one_mul _
  have fp : Fin64 (chh * rhh) := mul_fin fchh frhh (fin_le (by linarith only [hpb, hrh1]))
  have hpv : val (chh * rhh) = val chh * val rhh := by
    rcases hch0 with h0 | h1
    · rw [rn_zero fp (Or.inl (hi_zero hcb h0)), hi_zero hcb h0, zero_mul]
    rcases hrh0 with h0 | h2
    · rw [rn_zero fp (Or.inr (hi_zero hrb h0)), hi_zero hrb h0, mul_zero]
    refine mul_exact fp ?_
    rw [mul_comm]
    refine onGrid_mul_split hM2e hM1e (by simpa using hM2) (by simpa using hM1) ?_ ?_
    · refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -201)).trans ?_
      rw [show (2 : ℝ) ^ (-201 : ℤ) = 1 / 2 ^ 201 by norm_num]
      have : |val rh| ≤ |val rhh| + |val rh - val rhh| := by
        have := abs_add_le (val rhh) (val rh - val rhh); rwa [add_sub_cancel] at this
      linarith only [this, hrl, h2, hrh1]
    · refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-500 : ℤ) ≤ -9)).trans ?_
      rw [show (2 : ℝ) ^ (-9 : ℤ) = 1 / 2 ^ 9 by norm_num]
      have : |val ch| ≤ |val chh| + |val ch - val chh| := by
        have := abs_add_le (val chh) (val ch - val chh); rwa [add_sub_cancel] at this
      linarith only [this, hcl, h1, hCH]
  -- the remainders
  have frl : Fin64 (rh - rhh) := sub_fin frh frhh (fin_le (by
    have := abs_sub (val rh) (val rhh); linarith only [this, hrb, hrh1]))
  have hrlv : val (rh - rhh) = val rh - val rhh := sub_exact frl gr
  have fcl : Fin64 (ch - chh) := sub_fin fch fchh (fin_le (by
    have := abs_sub (val ch) (val chh); linarith only [this, hcb, hCH]))
  have hclv : val (ch - chh) = val ch - val chh := sub_exact fcl gc
  -- q1 = RN(chh·(rh - rhh)), q2 = RN((ch - chh)·rh)
  have t1 : |val chh * val (rh - rhh)| ≤ 1 / 2 ^ 26 * |val rh| := by
    rw [hrlv, abs_mul]
    calc |val chh| * |val rh - val rhh| ≤ 1 * (1 / 2 ^ 26 * |val rh|) :=
          mul_le_mul (hcb.trans hCH) hrl (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have t2 : |val (ch - chh) * val rh| ≤ 1 / 2 ^ 25 * |val rh| := by
    rw [hclv, abs_mul]
    calc |val ch - val chh| * |val rh| ≤ (1 / 2 ^ 25 * 1) * |val rh| :=
          mul_le_mul_of_nonneg_right (hcl.trans (mul_le_mul_of_nonneg_left hCH (by norm_num))) hH0
      _ = _ := by ring
  have fq1 : Fin64 (chh * (rh - rhh)) := mul_fin fchh frl (fin_le (by linarith only [t1, hrh1]))
  have eq1 : |val (chh * (rh - rhh)) - val chh * val (rh - rhh)| ≤
      1 / 9007199254740992 * |val chh * val (rh - rhh)| + 1 / 2 ^ 200 := by
    rw [mul_val fq1]; exact weaken_η (roundAt_err _)
  have fq2 : Fin64 ((ch - chh) * rh) := mul_fin fcl frh (fin_le (by linarith only [t2, hrh1]))
  have eq2 : |val ((ch - chh) * rh) - val (ch - chh) * val rh| ≤
      1 / 9007199254740992 * |val (ch - chh) * val rh| + 1 / 2 ^ 200 := by
    rw [mul_val fq2]; exact weaken_η (roundAt_err _)
  have bq1 : |val (chh * (rh - rhh))| ≤ 1 / 2 ^ 25 * |val rh| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eq1; linarith only [this, t1, hH0]
  have bq2 : |val ((ch - chh) * rh)| ≤ 1 / 2 ^ 24 * |val rh| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eq2; linarith only [this, t2, hH0]
  have tq : |val (chh * (rh - rhh)) + val ((ch - chh) * rh)| ≤ 1 / 2 ^ 23 * |val rh| + 2 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [bq1, bq2, hH0])
  have fpe : Fin64 (chh * (rh - rhh) + (ch - chh) * rh) := add_fin fq1 fq2 (fin_le (by
    linarith only [tq, hrh1]))
  have epe : |val (chh * (rh - rhh) + (ch - chh) * rh) -
      (val (chh * (rh - rhh)) + val ((ch - chh) * rh))| ≤
      1 / 9007199254740992 * |val (chh * (rh - rhh)) + val ((ch - chh) * rh)| + 1 / 2 ^ 200 := by
    rw [add_val fpe]; exact weaken_η (roundAt_err _)
  -- pt = chh·(rh - rhh) + (ch - chh)·rh
  have ept : val ch * val rh - val (chh * rhh) =
      val chh * val (rh - rhh) + val (ch - chh) * val rh := by
    rw [hpv, hrlv, hclv]; ring
  refine ⟨fp, fpe, hpv ▸ hpb, ?_, ?_, ?_⟩
  · rw [hpv]
    rcases hch0 with h0 | h1
    · left; rw [hi_zero hcb h0, zero_mul]
    rcases hrh0 with h0 | h2
    · left; rw [hi_zero hrb h0, mul_zero]
    right
    refine (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1022 : ℤ) ≤ -210)).trans ?_
    rw [show (2 : ℝ) ^ (-210 : ℤ) = 1 / 2 ^ 9 * (1 / 2 ^ 201) by norm_num, abs_mul]
    have a1 : |val rh| ≤ |val rhh| + |val rh - val rhh| := by
      have := abs_add_le (val rhh) (val rh - val rhh); rwa [add_sub_cancel] at this
    have a2 : |val ch| ≤ |val chh| + |val ch - val chh| := by
      have := abs_add_le (val chh) (val ch - val chh); rwa [add_sub_cancel] at this
    exact mul_le_mul (by linarith only [a2, hcl, h1, hCH]) (by linarith only [a1, hrl, h2, hrh1])
      (by norm_num) (abs_nonneg _)
  · rw [ept]; exact (abs_add_le _ _).trans (by linarith only [t1, t2, hH0])
  · rw [ept]
    have e : val (chh * (rh - rhh) + (ch - chh) * rh) -
        (val chh * val (rh - rhh) + val (ch - chh) * val rh) =
        (val (chh * (rh - rhh) + (ch - chh) * rh) - (val (chh * (rh - rhh)) + val ((ch - chh) * rh))) +
          (val (chh * (rh - rhh)) - val chh * val (rh - rhh)) +
          (val ((ch - chh) * rh) - val (ch - chh) * val rh) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add epe eq1)) eq2) |>.trans ?_
    linarith only [tq, t1, t2, hH0]

open FloatLib.Floats.Formats.BinaryInterchange in
set_option maxRecDepth 20000 in
/-- Fast2Sum for `s0 = sh + p`: `sh - s0` is exact, and `se = (sh - s0) + p` is the rounding error
of `s0`, for `sh` zero or at least `1/64`, and `p` zero or normal and below `1/64`. -/
private theorem nf_f2s {sh p : Binary64} (hsh : Fin64 sh) (hp : Fin64 p)
    (hs0 : Fin64 (sh + p)) (hd : Fin64 (sh - (sh + p))) (hse : Fin64 ((sh - (sh + p)) + p))
    (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|) (hp0 : val p = 0 ∨ 2 ^ (-1022 : ℤ) ≤ |val p|)
    (hsmall : |val p| < 1 / 64) :
    val ((sh - (sh + p)) + p) = val sh + val p - val (sh + p) := by
  have gp := onGrid_val hp
  have gsh := onGrid_val hsh
  have hs0v := add_val hs0
  have hdv : val (sh - (sh + p)) = val sh - val (sh + p) := by
    apply sub_exact hd
    rcases hsh0 with h0 | h1
    · rw [hs0v, h0, zero_add, roundAt_of_onGrid gp, zero_sub]; exact onGrid_neg gp
    by_cases hp00 : val p = 0
    · rw [hs0v, hp00, add_zero, roundAt_of_onGrid gsh, sub_self]; exact onGrid_zero
    obtain ⟨Es, hEs1, hEs2⟩ := exists_binade (show val sh ≠ 0 by intro h; rw [h, abs_zero] at h1; norm_num at h1)
    obtain ⟨Ep, hEp1, hEp2⟩ := exists_binade (neg_ne_zero.2 hp00)
    have hEpEs : Ep ≤ Es := by
      by_contra hc
      have : (2 : ℝ) ^ (Es + 1) ≤ 2 ^ Ep := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [abs_neg] at hEp1; linarith
    have hEp0 : -1022 ≤ Ep := by
      by_contra hc
      rcases hp0 with h0 | h2
      · exact hp00 h0
      rw [abs_neg] at hEp2
      have : (2 : ℝ) ^ (Ep + 1) ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      linarith
    obtain ⟨n, hn⟩ := exists_int_of_le gsh Es hEs1
    have := sub_round_onGrid2 (a := val sh) (b := -val p) (Es - 52) Ep ⟨n, hn⟩
      (onGrid_neg gp) hEp1 hEp2 (by omega) ?_ hEp0
    · rwa [sub_neg_eq_add, ← hs0v] at this
    · rw [sub_neg_eq_add]
      have : |val sh + val p| ≤ 2 * |val sh| := by
        refine (abs_add_le _ _).trans ?_; linarith
      refine this.trans_lt ?_
      rw [show Es - 52 + 54 = (Es + 1) + 1 by ring, zpow_add_one₀ (by norm_num)]
      linarith
  rw [add_exact hse]
  · rw [hdv]; ring
  rw [hdv]
  have := add_err_onGrid gsh gp
  rw [← hs0v] at this
  convert this using 1; ring

/-! ## The binary64 program -/

/-- The kernel without FMA: `(s0, t)`; the result is `s0 + t`. -/
def nfKS (S1 S2 S3 C2 C3 MH sh sl ch cl rh rl : Binary64) : Binary64 × Binary64 :=
  let z := rh * rh
  let ps := (rh * z) * (z * (z * S3 + S2) + S1)
  let pc := z * (z * (z * C3 + C2) + MH)
  let chh := hi ch 27
  let rhh := hi rh 26
  let p := chh * rhh
  let pe := chh * (rh - rhh) + (ch - chh) * rh
  let s0 := sh + p
  let se := (sh - s0) + p
  (s0, ch * (rl + ps) + (sh * pc + ((sl + se) + (cl * rh + pe))))

/-- A multiply-add in two roundings, on the program: finite, within `two_step`, and bounded. -/
private theorem rn_ma {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hAB : 2 * (A * B) + 1 + C ≤ 2 ^ 64)
    (hAB' : A * B ≤ 2 ^ 64) :
    Fin64 (a * b + c) ∧
      |val (a * b + c) - (val a * val b + val c)| ≤
        1 / 9007199254740992 * |val a * val b + val c| + 1 / 2 ^ 52 * |val a * val b| +
          3 * (1 / 2 ^ 200) ∧
      |val (a * b + c)| ≤ 2 * (2 * (A * B) + 1 + C) + 1 := by
  obtain ⟨fm, em, bm⟩ := rn_mul ha hb hA hB hAB'
  obtain ⟨fs, es, bs⟩ := rn_add fm hc bm hC hAB
  exact ⟨fs, two_step em es, bs⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The roundings of the kernel program without FMA**: both parts are finite, the polynomials are
within the bounds `d1K_real_of` asks, and the tail `t` within `2^-64·(|sh| + |rh|)` of its exact
value. `lam` bounds `rl` absolutely. -/
theorem nfK_parts {S1 S2 S3 C2 C3 MH sh sl ch cl rh rl : Binary64} {εc εs lam : ℝ}
    (fS1 : Fin64 S1) (fS2 : Fin64 S2) (fS3 : Fin64 S3) (fC2 : Fin64 C2) (fC3 : Fin64 C3)
    (fMH : Fin64 MH) (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl)
    (frh : Fin64 rh) (frl : Fin64 rl)
    (hS1 : |val S1| ≤ 1 / 5) (hS2 : |val S2| ≤ 1 / 64) (hS3 : |val S3| ≤ 1 / 1024)
    (hC2 : |val C2| ≤ 1 / 16) (hC3 : |val C3| ≤ 1 / 256) (hMH : val MH = -1 / 2)
    (hεc : 0 ≤ εc) (hεc1 : εc ≤ 1 / 2 ^ 52) (hεs : 0 ≤ εs) (hεs1 : εs ≤ 1 / 2 ^ 52)
    (hpolyc : |Real.cos (val rh) - 1 - val rh * val rh *
      (-1 / 2 + val rh * val rh * (val C2 + val rh * val rh * val C3))| ≤ εc * (val rh * val rh))
    (hpolys : |Real.sin (val rh) - val rh - val rh * (val rh * val rh) *
      (val S1 + val rh * val rh * (val S2 + val rh * val rh * val S3))| ≤
        εs * (|val rh| * (val rh * val rh)))
    (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|)
    (hlam : 0 ≤ lam) (hlam1 : lam ≤ 1 / 2 ^ 70)
    (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + lam)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) :
    Fin64 (nfKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).1 ∧
      Fin64 (nfKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).2 ∧ ∃ pc ps p : ℝ,
      |pc - (Real.cos (val rh) - 1)| ≤
        εc * (val rh * val rh) + 1 / 2 ^ 51 * (val rh * val rh) + 1 / 2 ^ 190 ∧
      |pc| ≤ εc * (val rh * val rh) + 51 / 100 * (val rh * val rh) + 1 / 2 ^ 190 ∧
      |ps - (Real.sin (val rh) - val rh)| ≤ εs * (|val rh| * (val rh * val rh)) +
        1 / 2 ^ 52 * (|val rh| * (val rh * val rh)) + 1 / 2 ^ 190 ∧
      |ps| ≤ εs * (|val rh| * (val rh * val rh)) + 21 / 100 * (|val rh| * (val rh * val rh)) +
        1 / 2 ^ 190 ∧
      (|pc| ≤ 1 / 12000 → |ps| ≤ 1 / 30000 * |val rh| + 1 / 2 ^ 190 →
        |val (nfKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).2 -
          (val sl + (val sh + p - val (nfKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).1) +
            (val cl * val rh + (val ch * val rh - p)) + val sh * pc + val ch * (val rl + ps))| ≤
          1 / 2 ^ 64 * |val sh| + 1 / 2 ^ 64 * |val rh| + 1 / 2 ^ 160 + lam / 2 ^ 49) ∧
      |val (nfKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).2| ≤
        1 / 9000 * |val sh| + 1 / 8000 * |val rh| + 4 * lam + 1 / 2 ^ 180 := by
  dsimp only [nfKS]
  have h1 : |val rh| ≤ 1 := hh.trans (by norm_num)
  have hl1 : |val rl| ≤ 1 := by
    have : 1 / 2 ^ 50 * |val rh| ≤ 1 / 2 ^ 50 := by
      rw [mul_comm]; exact mul_le_of_le_one_left (by norm_num) h1
    linarith
  have b1 : |val S1| ≤ 1 := hS1.trans (by norm_num)
  have b2 : |val S2| ≤ 1 := hS2.trans (by norm_num)
  have b3 : |val S3| ≤ 1 := hS3.trans (by norm_num)
  have c2 : |val C2| ≤ 1 := hC2.trans (by norm_num)
  have c3 : |val C3| ≤ 1 := hC3.trans (by norm_num)
  have mh : |val MH| ≤ 1 := by rw [hMH]; norm_num
  have hSL1 : |val sl| ≤ 1 := hSL.trans (by have := mul_le_of_le_one_left (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52) hSH; linarith)
  have hCL1 : |val cl| ≤ 1 := hCL.trans (by norm_num)
  -- the polynomials
  obtain ⟨fz, ez, bz⟩ := rn_mul frh frh h1 h1 (by norm_num)
  obtain ⟨fq2, eq2, bq2⟩ := rn_ma fz fS3 fS2 bz b3 b2 (by norm_num) (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := rn_ma fz fq2 fS1 bz bq2 b1 (by norm_num) (by norm_num)
  obtain ⟨frz, erz, brz⟩ := rn_mul frh fz h1 bz (by norm_num)
  obtain ⟨fps, eps, bps⟩ := rn_mul frz fq1 brz bq1 (by norm_num)
  obtain ⟨fc2, ec2, bc2⟩ := rn_ma fz fC3 fC2 bz c3 c2 (by norm_num) (by norm_num)
  obtain ⟨fc1, ec1, bc1⟩ := rn_ma fz fc2 fMH bz bc2 mh (by norm_num) (by norm_num)
  obtain ⟨fpc, epc, bpc⟩ := rn_mul fz fc1 bz bc1 (by norm_num)
  rw [hMH] at ec1
  obtain ⟨hpc, hpcb⟩ := nf_cos_poly hh hC2 hC3 hεc ez ec2 ec1 epc hpolyc
  obtain ⟨hps, hpsb⟩ := nf_sin_poly hh hS1 hS2 hS3 hεs ez erz eq2 eq1 eps hpolys
  -- the leading product
  obtain ⟨fp, fpe, hpb, hp0, hpt, hpe⟩ := nf_prod fch frh hCH hh hch0 hrh0
  generalize hi ch 27 * (rh - hi rh 26) + (ch - hi ch 27) * rh = pe at fpe hpe ⊢
  generalize hi ch 27 * hi rh 26 = p at fp hpb hp0 hpt hpe ⊢
  have hp1 : |val p| ≤ 1 := hpb.trans h1
  have hsmall : |val p| < 1 / 64 := by linarith only [hpb, hh]
  obtain ⟨fs0, es0, bs0⟩ := rn_add fsh fp hSH hp1 (by norm_num)
  obtain ⟨fd, -, bd⟩ := rn_sub fsh fs0 hSH bs0 (by norm_num)
  obtain ⟨fse, -, bse⟩ := rn_add fd fp bd hp1 (by norm_num)
  have hse := nf_f2s fsh fp fs0 fd fse hsh0 hp0 hsmall
  -- the tail
  have bpe : |val pe| ≤ 1 := by
    have := abs_le_of_sub hpe; linarith only [this, hpt, hh, abs_nonneg (val rh)]
  obtain ⟨fa1, ea1, ba1⟩ := rn_add fsl fse hSL1 bse (by norm_num)
  obtain ⟨fm2, em2, bm2⟩ := rn_mul fcl frh hCL1 h1 (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := rn_add fm2 fpe bm2 bpe (by norm_num)
  obtain ⟨fa3, ea3, ba3⟩ := rn_add fa1 fa2 ba1 ba2 (by norm_num)
  obtain ⟨fm4, em4, bm4⟩ := rn_mul fsh fpc hSH bpc (by norm_num)
  obtain ⟨fa4, ea4, ba4⟩ := rn_add fm4 fa3 bm4 ba3 (by norm_num)
  obtain ⟨fa5, ea5, ba5⟩ := rn_add frl fps hl1 bps (by norm_num)
  obtain ⟨fm6, em6, bm6⟩ := rn_mul fch fa5 hCH ba5 (by norm_num)
  obtain ⟨ft, et, -⟩ := rn_add fm6 fa4 bm6 ba4 (by norm_num)
  have hl' : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + lam := hl
  have hpc1 : |val (rh * rh * (rh * rh * (rh * rh * C3 + C2) + MH))| ≤ 1 / 12000 := by
    have hX : val rh * val rh ≤ 1 / 6400 := by
      rw [← abs_mul_abs_self]; exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have : εc * (val rh * val rh) ≤ 1 / 2 ^ 52 * (1 / 6400) :=
      mul_le_mul hεc1 hX (mul_self_nonneg _) (by norm_num)
    linarith only [hpcb, this, hX, mul_self_nonneg (val rh)]
  have hps1 : |val (rh * (rh * rh) * (rh * rh * (rh * rh * S3 + S2) + S1))| ≤
      1 / 30000 * |val rh| + 1 / 2 ^ 190 := by
    have hH0 := abs_nonneg (val rh)
    have hX : val rh * val rh ≤ 1 / 6400 := by
      rw [← abs_mul_abs_self]; exact (mul_le_mul hh hh hH0 (by norm_num)).trans (by norm_num)
    have hPX : |val rh| * (val rh * val rh) ≤ 1 / 6400 * |val rh| := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hX hH0
    have : εs * (|val rh| * (val rh * val rh)) ≤ 1 / 2 ^ 52 * (1 / 6400 * |val rh|) :=
      mul_le_mul hεs1 hPX (mul_nonneg hH0 (mul_self_nonneg _)) (by norm_num)
    linarith only [hpsb, this, hPX, hH0]
  obtain ⟨-, htb⟩ := nf_tail_round hCH hSL hCL hlam hl' hpc1 hps1 hpb hpt hpe es0 (by rw [hse]) ea1
    em2 ea2 ea3 em4 ea4 ea5 em6 et
  refine ⟨fs0, ft, _, _, val p, hpc, hpcb, hps, hpsb, ?_, htb⟩
  intro hpc1 hps1
  have := (nf_tail_round hCH hSL hCL hlam hl' hpc1 hps1 hpb hpt hpe es0 (by rw [hse]) ea1 em2 ea2 ea3
    em4 ea4 ea5 em6 et).1
  rw [← hse]; exact this

set_option maxHeartbeats 1000000 in
/-- **The kernel program without FMA** against `sin(a + rh + rl)`, as `d1K_round`: both parts are
finite and their sum is within `2^-58·(|S| + |rh|) + 2^-118`. -/
theorem nfK_round {S1 S2 S3 C2 C3 MH sh sl ch cl rh rl : Binary64} {S C εt εc εs : ℝ}
    (fS1 : Fin64 S1) (fS2 : Fin64 S2) (fS3 : Fin64 S3) (fC2 : Fin64 C2) (fC3 : Fin64 C3)
    (fMH : Fin64 MH) (fsh : Fin64 sh) (fsl : Fin64 sl) (fch : Fin64 ch) (fcl : Fin64 cl)
    (frh : Fin64 rh) (frl : Fin64 rl)
    (hS1 : |val S1| ≤ 1 / 5) (hS2 : |val S2| ≤ 1 / 64) (hS3 : |val S3| ≤ 1 / 1024)
    (hC2 : |val C2| ≤ 1 / 16) (hC3 : |val C3| ≤ 1 / 256) (hMH : val MH = -1 / 2)
    (hεc : 0 ≤ εc) (hεc1 : εc ≤ 1 / 2 ^ 52) (hεs : 0 ≤ εs) (hεs1 : εs ≤ 1 / 2 ^ 52)
    (hpolyc : |Real.cos (val rh) - 1 - val rh * val rh *
      (-1 / 2 + val rh * val rh * (val C2 + val rh * val rh * val C3))| ≤ εc * (val rh * val rh))
    (hpolys : |Real.sin (val rh) - val rh - val rh * (val rh * val rh) *
      (val S1 + val rh * val rh * (val S2 + val rh * val rh * val S3))| ≤
        εs * (|val rh| * (val rh * val rh)))
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hSH : |val sh| ≤ 1) (hCH : |val ch| ≤ 1)
    (hSL : |val sl| ≤ 1 / 2 ^ 52 * |val sh|) (hCL : |val cl| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60)
    (htS : |val sh + val sl - S| ≤ εt * |S|) (htC : |val ch + val cl - C| ≤ εt)
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|)
    (hh : |val rh| ≤ 1 / 80) (hl : |val rl| ≤ 1 / 2 ^ 50 * |val rh| + 1 / 2 ^ 70)
    (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|) :
    Fin64 (nfKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).1 ∧
      Fin64 (nfKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).2 ∧
      |val (nfKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).1 +
          val (nfKS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).2 -
        (S * Real.cos (val rh + val rl) + C * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 58 * |S| + 1 / 2 ^ 58 * |val rh| + 1 / 2 ^ 118 := by
  obtain ⟨f0, f1, pc, ps, p, hpc, hpcb, hps, hpsb, hround, -⟩ := nfK_parts fS1 fS2 fS3 fC2 fC3 fMH
    fsh fsl fch fcl frh frl hS1 hS2 hS3 hC2 hC3 hMH hεc hεc1 hεs hεs1 hpolyc hpolys hSH hCH hSL hCL hch0 hsh0
    (by norm_num) le_rfl hh hl hrh0
  refine ⟨f0, f1, d1K_real_of hS hC hCH hSL hCL hεt1 hεc1 hεs1 htS htC hh hl hpc hpcb hps hpsb
    (p := p) (pe := val ch * val rh - p) rfl rfl fun hpc1 hps1 => ?_⟩
  have := (hround hpc1 hps1)
  rw [show (1 : ℝ) / 2 ^ 70 / 2 ^ 49 = 1 / 2 ^ 119 by norm_num] at this
  exact this

end Mathri.NoFma
