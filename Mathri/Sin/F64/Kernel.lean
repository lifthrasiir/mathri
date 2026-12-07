/-
The kernel of the faithful binary64 `sin` (`p = 0`). With a table entry `sh + sl ≈ sin a`,
`ch + cl ≈ cos a` (`a = jπ/128`) and the reduced argument `rh + rl`:

    z = rh·rh
    ps = (rh·z)·fma(z, fma(z, S3, S2), S1)        ≈ sin rh - rh
    pc = z·fma(z, fma(z, C3, C2), -1/2)           ≈ cos rh - 1
    p = ch·rh;  pe = fma(ch, rh, -p)              p + pe = ch·rh exactly
    s0 = sh + p;  se = (sh - s0) + p              s0 + se = sh + p exactly
    t = fma(ch, rl + ps, fma(sh, pc, (sl + se) + fma(cl, rh, pe)))

and the result is `s0 + t`. This module bounds `|s0 + t - sin(a + rh + rl)|` by
`Ka·|sin a| + Kc·|rh| + 2^-180` with `Ka, Kc` around `2^-58`: the leading part `sh + ch·rh` is kept
exactly, everything else is small.
-/
import Mathri.F64.EFT
import Mathri.Sin.F32.CR.Kernel
import Mathri.Sin.F32.P0.Faithful

namespace Mathri.Sin

open Mathri.F64 Mathri.Real FloatLib.Floats

/-! ## The polynomials, on real numbers -/

theorem η_le' : η ≤ 1 / 2 ^ 200 := η_le

/-- `cos h - 1` from `z ≈ h²` and an FMA Horner scheme in `z`. -/
theorem d1_cos_poly {h z c2 c1 pc C2 C3 εc : ℝ} (hh : |h| ≤ 1 / 80) (hC2 : |C2| ≤ 1 / 16)
    (hC3 : |C3| ≤ 1 / 256) (hεc : 0 ≤ εc)
    (ez : |z - h * h| ≤ u * |h * h| + η) (ec2 : |c2 - (z * C3 + C2)| ≤ u * |z * C3 + C2| + η)
    (ec1 : |c1 - (z * c2 + -1 / 2)| ≤ u * |z * c2 + -1 / 2| + η)
    (epc : |pc - z * c1| ≤ u * |z * c1| + η)
    (hpoly : |Real.cos h - 1 - h * h * (-1 / 2 + h * h * (C2 + h * h * C3))| ≤ εc * (h * h)) :
    |pc - (Real.cos h - 1)| ≤ εc * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190 ∧
      |pc| ≤ εc * (h * h) + 51 / 100 * (h * h) + 1 / 2 ^ 190 := by
  replace ez := weaken_η ez; replace ec2 := weaken_η ec2; replace ec1 := weaken_η ec1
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
    linarith only [ec2, h1, h2, hX1, hX0, hη0, hηs]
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
    linarith only [ec1, h1, h2, hX1, hX0, hη0, hηs]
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

/-- `sin h - h` from `z ≈ h²`, `rz ≈ h·z` and an FMA Horner scheme in `z`. -/
theorem d1_sin_poly {h z rz q2 q1 ps S1 S2 S3 εs : ℝ} (hh : |h| ≤ 1 / 80) (hS1 : |S1| ≤ 1 / 5)
    (hS2 : |S2| ≤ 1 / 64) (hS3 : |S3| ≤ 1 / 1024) (hεs : 0 ≤ εs)
    (ez : |z - h * h| ≤ u * |h * h| + η) (erz : |rz - h * z| ≤ u * |h * z| + η)
    (eq2 : |q2 - (z * S3 + S2)| ≤ u * |z * S3 + S2| + η)
    (eq1 : |q1 - (z * q2 + S1)| ≤ u * |z * q2 + S1| + η)
    (eps : |ps - rz * q1| ≤ u * |rz * q1| + η)
    (hpoly : |Real.sin h - h - h * (h * h) * (S1 + h * h * (S2 + h * h * S3))| ≤
      εs * (|h| * (h * h))) :
    |ps - (Real.sin h - h)| ≤ εs * (|h| * (h * h)) + 1 / 2 ^ 52 * (|h| * (h * h)) + 1 / 2 ^ 190 ∧
      |ps| ≤ εs * (|h| * (h * h)) + 21 / 100 * (|h| * (h * h)) + 1 / 2 ^ 190 := by
  replace ez := weaken_η ez; replace erz := weaken_η erz; replace eq2 := weaken_η eq2
  replace eq1 := weaken_η eq1; replace eps := weaken_η eps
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
    linarith only [eq2, h1, h2, hX1, hX0, hη0, hηs]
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
    linarith only [eq1, h1, h2, hX1, hX0, hη0, hηs]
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

/-! ## The whole kernel, on real numbers -/

/-- The correction of a small `l` to `sin(h + l)` and `cos(h + l)`. -/
theorem d1_add_small (h l : ℝ) :
    |Real.cos (h + l) - Real.cos h| ≤ |h| * |l| + l ^ 2 / 2 ∧
      |Real.sin (h + l) - Real.sin h - l| ≤ |h| * l ^ 2 / 2 + h ^ 2 / 2 * |l| + |l| ^ 3 / 6 := by
  have hc := abs_cos_sub_one_le l
  have hs := abs_sin_sub_self_le l
  have hsl : |Real.sin l| ≤ |l| := abs_sin_le_abs' l
  have hsh : |Real.sin h| ≤ |h| := abs_sin_le_abs' h
  have hch : |Real.cos h| ≤ 1 := Real.abs_cos_le_one h
  have hch1 := abs_cos_sub_one_le h
  constructor
  · have e : Real.cos (h + l) - Real.cos h = Real.cos h * (Real.cos l - 1) - Real.sin h * Real.sin l := by
      rw [Real.cos_add]; ring
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |Real.cos h| * |Real.cos l - 1| ≤ 1 * (l ^ 2 / 2) :=
      mul_le_mul hch hc (abs_nonneg _) zero_le_one
    have h2 : |Real.sin h| * |Real.sin l| ≤ |h| * |l| :=
      mul_le_mul hsh hsl (abs_nonneg _) (abs_nonneg _)
    linarith
  · have e : Real.sin (h + l) - Real.sin h - l =
        Real.sin h * (Real.cos l - 1) + (Real.cos h - 1) * Real.sin l + (Real.sin l - l) := by
      rw [Real.sin_add]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hs)
    · rw [abs_mul]
      calc |Real.sin h| * |Real.cos l - 1| ≤ |h| * (l ^ 2 / 2) :=
            mul_le_mul hsh hc (abs_nonneg _) (abs_nonneg _)
        _ = _ := by ring
    · rw [abs_mul]; exact mul_le_mul hch1 hsl (abs_nonneg _) (by positivity)

/-- The correction of a small `l` to `sin(h + l)` and `cos(h + l)`, in the sizes the kernel needs. -/
theorem d1_small_l {h l : ℝ} (hh : |h| ≤ 1 / 80) (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70) :
    |l| ≤ 1 / 2 ^ 56 ∧ |Real.cos (h + l) - Real.cos h| ≤ 1 / 79 * |l| ∧
      |Real.sin (h + l) - Real.sin h - l| ≤ 1 / 2 ^ 62 * |h| + 1 / 2 ^ 168 := by
  obtain ⟨hΔc, hΔs⟩ := d1_add_small h l

  obtain ⟨hΔc, hΔs⟩ := d1_add_small h l
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hXH : h * h = |h| * |h| := (abs_mul_abs_self h).symm
  have hX1 : h * h ≤ 1 / 6400 := by
    rw [hXH]; exact (mul_le_mul hh hh hH0 (by norm_num)).trans (by norm_num)
  have hl0 : 0 ≤ |l| := abs_nonneg l
  have hl1 : |l| ≤ 1 / 2 ^ 56 := by linarith only [hl, hh]
  have hl2 : l ^ 2 ≤ 1 / 2 ^ 56 * |l| := by
    rw [sq, ← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hl1 hl0
  have hl3 : |l| ^ 3 ≤ 1 / 2 ^ 112 * |l| := by
    have : |l| ^ 3 = |l| * |l| * |l| := by ring
    rw [this]; have := mul_le_mul hl1 hl1 hl0 (by norm_num)
    exact mul_le_mul_of_nonneg_right (this.trans (by norm_num)) hl0
  have hhl : |h| * |l| ≤ 1 / 80 * |l| := mul_le_mul_of_nonneg_right hh hl0
  have hhl2 : |h| * l ^ 2 / 2 ≤ 1 / 2 ^ 60 * |l| := by
    have : |h| * l ^ 2 ≤ 1 / 80 * (1 / 2 ^ 56 * |l|) := mul_le_mul hh hl2 (sq_nonneg _) (by norm_num)
    linarith only [this, hl0]
  have hXl : h ^ 2 / 2 * |l| ≤ 1 / 2 ^ 63 * |h| := by
    have : |h| * |l| ≤ 1 / 80 * (1 / 2 ^ 56) := mul_le_mul hh hl1 hl0 (by norm_num)
    have e : h ^ 2 / 2 * |l| = |h| * (|h| * |l|) / 2 := by rw [← sq_abs]; ring
    rw [e]
    have := mul_le_mul_of_nonneg_left this hH0
    linarith only [this, hH0]
  have hhl2' : |h| * l ^ 2 / 2 ≤ 1 / 2 ^ 63 * |h| := by
    have : l ^ 2 ≤ 1 / 2 ^ 62 := by
      have := mul_le_mul hl1 hl1 hl0 (by norm_num); rw [sq, ← abs_mul_abs_self]; linarith only [this]
    have := mul_le_mul_of_nonneg_left this hH0
    linarith only [this]
  have hl3' : |l| ^ 3 / 6 ≤ 1 / 2 ^ 168 := by
    have : |l| ^ 3 ≤ (1 / 2 ^ 56) ^ 3 := pow_le_pow_left₀ hl0 hl1 3
    have e : (1 / 2 ^ 56 : ℝ) ^ 3 = 1 / 2 ^ 168 := by norm_num
    linarith only [this, e]
  have hΔc' : |Real.cos (h + l) - Real.cos h| ≤ 1 / 79 * |l| := by
    linarith only [hΔc, hhl, hl2, hl0]
  have hΔs' : |Real.sin (h + l) - Real.sin h - l| ≤ 1 / 2 ^ 62 * |h| + 1 / 2 ^ 168 := by
    linarith only [hΔs, hhl2', hXl, hl3']
  exact ⟨hl1, hΔc', hΔs'⟩

/-- The rounding of the tail `t` of the kernel: within `2^-64·(|SH| + |h|) + 2^-189` of the exact
tail `SL + se + (CL·h + pe) + SH·pc + CH·(l + ps)`; the hypotheses are one operation each. -/
theorem d1_tail_round {SH SL CH CL h l pc ps p pe s0 se a1 a2 a3 a4 a5 t : ℝ}
    (hCH : |CH| ≤ 1) (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70) (hpc1 : |pc| ≤ 1 / 12000)
    (hps1 : |ps| ≤ 1 / 30000 * |h| + 1 / 2 ^ 190)
    (ep : |p - CH * h| ≤ u * |CH * h| + η) (hpe : pe = CH * h - p)
    (es0 : |s0 - (SH + p)| ≤ u * |SH + p| + η) (hse : se = SH + p - s0)
    (ea1 : |a1 - (SL + se)| ≤ u * |SL + se| + η) (ea2 : |a2 - (CL * h + pe)| ≤ u * |CL * h + pe| + η)
    (ea3 : |a3 - (a1 + a2)| ≤ u * |a1 + a2| + η) (ea4 : |a4 - (SH * pc + a3)| ≤ u * |SH * pc + a3| + η)
    (ea5 : |a5 - (l + ps)| ≤ u * |l + ps| + η) (et : |t - (CH * a5 + a4)| ≤ u * |CH * a5 + a4| + η) :
    |t - (SL + se + (CL * h + pe) + SH * pc + CH * (l + ps))| ≤
      1 / 2 ^ 64 * |SH| + 1 / 2 ^ 64 * |h| + 16 / 2 ^ 190 + 1 / 2 ^ 119 := by
  replace ep := weaken_η ep; replace es0 := weaken_η es0; replace ea1 := weaken_η ea1
  replace ea2 := weaken_η ea2; replace ea3 := weaken_η ea3; replace ea4 := weaken_η ea4
  replace ea5 := weaken_η ea5; replace et := weaken_η et
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hB0 : 0 ≤ |SH| := abs_nonneg SH

  have hCHh : |CH * h| ≤ |h| := by rw [abs_mul]; exact mul_le_of_le_one_left hH0 hCH
  have hp : |p| ≤ |h| + 1 / 2 ^ 53 * |h| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ep; linarith only [this, hCHh]
  have hpe' : |pe| ≤ 1 / 9007199254740992 * |h| + 1 / 2 ^ 200 := by rw [hpe, abs_sub_comm]; linarith only [ep, hCHh]
  have hse' : |se| ≤ 1 / 9007199254740992 * (|SH| + |h| + 1 / 2 ^ 53 * |h|) + 2 / 2 ^ 200 := by
    rw [hse]
    have : |SH + p| ≤ |SH| + |p| := abs_add_le _ _
    have h1 : |SH + p - s0| = |s0 - (SH + p)| := abs_sub_comm _ _
    rw [h1]; linarith only [es0, this, hp]
  -- the tail before rounding: magnitudes
  have hm1 : |SL + se| ≤ 1 / 2 ^ 51 * |SH| + 1 / 2 ^ 52 * |h| + 2 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [hSL, hse', hB0, hH0])
  have ha1 : |a1| ≤ 1 / 2 ^ 50 * |SH| + 1 / 2 ^ 51 * |h| + 4 / 2 ^ 200 := by
    have := abs_le_of_sub ea1; linarith only [this, hm1, hB0, hH0]
  have hm2 : |CL * h + pe| ≤ 1 / 2 ^ 51 * |h| + 1 / 2 ^ 200 := by
    have : |CL * h| ≤ 1 / 2 ^ 52 * |h| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hCL hH0
    exact (abs_add_le _ _).trans (by linarith only [this, hpe', hH0])
  have ha2 : |a2| ≤ 1 / 2 ^ 50 * |h| + 3 / 2 ^ 200 := by have := abs_le_of_sub ea2; linarith only [this, hm2, hB0, hH0]
  have hm3 : |a1 + a2| ≤ 1 / 2 ^ 50 * |SH| + 1 / 2 ^ 49 * |h| + 7 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [ha1, ha2, hB0, hH0])
  have ha3 : |a3| ≤ 1 / 2 ^ 49 * |SH| + 1 / 2 ^ 48 * |h| + 9 / 2 ^ 200 := by
    have := abs_le_of_sub ea3; linarith only [this, hm3, hB0, hH0]
  have hSHpc : |SH * pc| ≤ 1 / 12000 * |SH| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hpc1 hB0
  have hm4 : |SH * pc + a3| ≤ 1 / 11000 * |SH| + 1 / 2 ^ 48 * |h| + 9 / 2 ^ 200 :=
    (abs_add_le _ _).trans (by linarith only [hSHpc, ha3, hB0, hH0])
  have ha4 : |a4| ≤ 1 / 10000 * |SH| + 1 / 2 ^ 47 * |h| + 11 / 2 ^ 200 := by
    have := abs_le_of_sub ea4; linarith only [this, hm4, hB0, hH0]
  have hm5 : |l + ps| ≤ 1 / 20000 * |h| + 1 / 2 ^ 190 + 1 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith only [hl, hps1, hH0])
  have ha5 : |a5| ≤ 1 / 19000 * |h| + 2 / 2 ^ 190 + 2 / 2 ^ 70 := by
    have := abs_le_of_sub ea5; linarith only [this, hm5, hH0]
  have hCa5 : |CH * a5| ≤ 1 / 19000 * |h| + 2 / 2 ^ 190 + 2 / 2 ^ 70 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans ha5
  have hm6 : |CH * a5 + a4| ≤ 1 / 10000 * |SH| + 1 / 9000 * |h| + 3 / 2 ^ 190 + 2 / 2 ^ 70 :=
    (abs_add_le _ _).trans (by linarith only [hCa5, ha4, hH0, hB0])
  -- the rounding of the tail
  have e : t - (SL + se + (CL * h + pe) + SH * pc + CH * (l + ps)) =
      (t - (CH * a5 + a4)) + CH * (a5 - (l + ps)) + (a4 - (SH * pc + a3)) +
        (a3 - (a1 + a2)) + (a1 - (SL + se)) + (a2 - (CL * h + pe)) := by ring
  rw [e]
  have hCa : |CH * (a5 - (l + ps))| ≤ |a5 - (l + ps)| := by
    rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hCH
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add et hCa)) ea4)) ea3)) ea1)) ea2) |>.trans ?_
  linarith only [hm1, hm2, hm3, hm4, hm5, hm6, ea5, hB0, hH0]

set_option maxHeartbeats 2000000 in
/-- The rounding and approximation error of a kernel, on real numbers. `S = sin a`, `C = cos a`;
`(SH, SL)`, `(CH, CL)` the table entry; `pc`, `ps` the two polynomials (`d1_cos_poly`,
`d1_sin_poly`); `p + pe = CH·h` and `s0 + se = SH + p` exactly; `hround` the rounding of the tail
(`d1_tail_round` with FMA, `Mathri.NoFma.nf_tail_round` without). -/
theorem d1K_real_of {S C SH SL CH CL h l pc ps p pe s0 se t εt εc εs : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hCH : |CH| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60) (hεc1 : εc ≤ 1 / 2 ^ 52) (hεs1 : εs ≤ 1 / 2 ^ 52)
    (htS : |SH + SL - S| ≤ εt * |S|) (htC : |CH + CL - C| ≤ εt)
    (hh : |h| ≤ 1 / 80) (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70)
    (hpc : |pc - (Real.cos h - 1)| ≤ εc * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190)
    (hpcb : |pc| ≤ εc * (h * h) + 51 / 100 * (h * h) + 1 / 2 ^ 190)
    (hps : |ps - (Real.sin h - h)| ≤
      εs * (|h| * (h * h)) + 1 / 2 ^ 52 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (hpsb : |ps| ≤ εs * (|h| * (h * h)) + 21 / 100 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (hpe : pe = CH * h - p) (hse : se = SH + p - s0)
    (hround : |pc| ≤ 1 / 12000 → |ps| ≤ 1 / 30000 * |h| + 1 / 2 ^ 190 →
      |t - (SL + se + (CL * h + pe) + SH * pc + CH * (l + ps))| ≤
        1 / 2 ^ 64 * |SH| + 1 / 2 ^ 64 * |h| + 1 / 2 ^ 160 + 1 / 2 ^ 119) :
    |s0 + t - (S * Real.cos (h + l) + C * Real.sin (h + l))| ≤
      1 / 2 ^ 58 * |S| + 1 / 2 ^ 58 * |h| + 1 / 2 ^ 118 := by
  -- the trigonometric corrections of `l`
  obtain ⟨hl1, hΔc', hΔs'⟩ := d1_small_l hh hl
  have hH0 : 0 ≤ |h| := abs_nonneg h
  have hX0 : 0 ≤ h * h := mul_self_nonneg h
  have hX1 : h * h ≤ 1 / 6400 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hh hh hH0 (by norm_num)).trans (by norm_num)
  have hPX : |h| * (h * h) ≤ 1 / 6400 * |h| := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hX1 hH0
  have hlh : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70 := hl
  -- products with `|S|`
  have hA0 : 0 ≤ |S| := abs_nonneg S
  have hB0 : 0 ≤ |SH| := abs_nonneg SH
  have hεA : εt * |S| ≤ 1 / 2 ^ 60 * |S| := mul_le_mul_of_nonneg_right hεt1 hA0
  -- `|SH| ≤ 2·|S|`
  have hBA : |SH| ≤ 2 * |S| := by
    have h1 := abs_le_of_sub htS
    have h2 : |SH| ≤ |SH + SL| + |SL| := by
      have := abs_sub (SH + SL) SL; rwa [add_sub_cancel_right] at this
    linarith only [h1, h2, hSL, hεA, hεt1, hA0, hB0]
  -- the polynomial terms
  have hpc1 : |pc| ≤ 1 / 12000 := by
    have : εc * (h * h) ≤ (1 / 2 ^ 52 * (1 / 6400)) := mul_le_mul hεc1 hX1 hX0 (by norm_num)
    linarith only [hpcb, this, hX1, hX0]
  have hps1 : |ps| ≤ 1 / 30000 * |h| + 1 / 2 ^ 190 := by
    have : εs * (|h| * (h * h)) ≤ 1 / 2 ^ 52 * (1 / 6400 * |h|) :=
      mul_le_mul hεs1 hPX (mul_nonneg hH0 hX0) (by norm_num)
    linarith only [hpsb, this, hPX, hH0]
  have hpcS : |S| * |pc - (Real.cos h - 1)| ≤ 1 / 2 ^ 62 * |S| + 1 / 2 ^ 190 := by
    have h1 : εc * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190 ≤ 1 / 2 ^ 62 + 1 / 2 ^ 190 := by
      have : εc * (h * h) ≤ 1 / 2 ^ 52 * (1 / 6400) := mul_le_mul hεc1 hX1 hX0 (by norm_num)
      linarith only [this, hX1, hX0]
    calc |S| * |pc - (Real.cos h - 1)| ≤ |S| * (1 / 2 ^ 62 + 1 / 2 ^ 190) :=
          mul_le_mul_of_nonneg_left (hpc.trans h1) hA0
      _ = 1 / 2 ^ 62 * |S| + |S| * (1 / 2 ^ 190) := by ring
      _ ≤ _ := by
          have : |S| * (1 / 2 ^ 190) ≤ 1 / 2 ^ 190 := mul_le_of_le_one_left (by norm_num) hS
          linarith only [this]
  have hps2 : |ps - (Real.sin h - h)| ≤ 1 / 2 ^ 62 * |h| + 1 / 2 ^ 190 := by
    have h1 : εs * (|h| * (h * h)) ≤ 1 / 2 ^ 52 * (1 / 6400 * |h|) :=
      mul_le_mul hεs1 hPX (mul_nonneg hH0 hX0) (by norm_num)
    have h2 : 1 / 2 ^ 52 * (|h| * (h * h)) ≤ 1 / 2 ^ 52 * (1 / 6400 * |h|) :=
      mul_le_mul_of_nonneg_left hPX (by norm_num)
    linarith only [hps, h1, h2, hH0]
  -- the exact steps
  have hround := hround hpc1 hps1
  have hCHh : |CH * h| ≤ |h| := by rw [abs_mul]; exact mul_le_of_le_one_left hH0 hCH
  -- the approximation error of the exact tail
  have hS1 : |SH - S| ≤ 1 / 2 ^ 60 * |S| + 1 / 2 ^ 52 * |SH| := by
    have e : SH - S = (SH + SL - S) - SL := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith only [htS, hεA, hSL])
  have hC1 : |CH - C| ≤ 1 / 2 ^ 51 := by
    have e : CH - C = (CH + CL - C) - CL := by ring
    rw [e]; exact (abs_sub _ _).trans (by linarith only [htC, hεt1, hCL])
  have hT3 : |(SH - S) * pc| ≤ 1 / 12000 * (1 / 2 ^ 60 * |S| + 1 / 2 ^ 52 * |SH|) := by
    rw [abs_mul, mul_comm]; exact mul_le_mul hpc1 hS1 (abs_nonneg _) (by norm_num)
  have hT4 : |(CH - C) * ps| ≤ 1 / 2 ^ 51 * (1 / 30000 * |h| + 1 / 2 ^ 190) := by
    rw [abs_mul]; exact mul_le_mul hC1 hps1 (abs_nonneg _) (by norm_num)
  have hT5 : |C * (ps - (Real.sin h - h))| ≤ 1 / 2 ^ 62 * |h| + 1 / 2 ^ 190 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans hps2
  have hT6 : |(CH - C) * l| ≤ 1 / 2 ^ 51 * (1 / 2 ^ 50 * |h| + 1 / 2 ^ 70) := by
    rw [abs_mul]; exact mul_le_mul hC1 hlh (abs_nonneg _) (by norm_num)
  have hT7 : |S * (Real.cos (h + l) - Real.cos h)| ≤ 1 / 2 ^ 62 * |S| := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hΔc'.trans (by linarith only [hl1])) hA0
  have hT8 : |C * (Real.sin (h + l) - Real.sin h - l)| ≤ 1 / 2 ^ 62 * |h| + 1 / 2 ^ 168 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hC).trans hΔs'
  have hT2 : |(CH + CL - C) * h| ≤ 1 / 2 ^ 60 * |h| := by
    rw [abs_mul]; exact mul_le_mul (htC.trans hεt1) le_rfl hH0 (by norm_num)
  have hT3' : |S * (pc - (Real.cos h - 1))| ≤ 1 / 2 ^ 62 * |S| + 1 / 2 ^ 190 := by
    rw [abs_mul]; exact hpcS
  have e : s0 + t - (S * Real.cos (h + l) + C * Real.sin (h + l)) =
      (t - (SL + se + (CL * h + pe) + SH * pc + CH * (l + ps))) + (SH + SL - S) +
        (CH + CL - C) * h + ((SH - S) * pc + S * (pc - (Real.cos h - 1))) +
        ((CH - C) * ps + C * (ps - (Real.sin h - h))) + (CH - C) * l -
        S * (Real.cos (h + l) - Real.cos h) - C * (Real.sin (h + l) - Real.sin h - l) := by
    rw [hse, hpe]; ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hround htS))
    hT2)) ((abs_add_le _ _).trans (add_le_add hT3 hT3')))) ((abs_add_le _ _).trans
    (add_le_add hT4 hT5)))) hT6)) hT7)) hT8) |>.trans ?_
  linarith only [hround, htS, hεA, hT2, hT3, hT3', hT4, hT5, hT6, hT7, hT8, hBA, hA0, hB0, hH0]

/-- The rounding and approximation error of the kernel, on real numbers. `S = sin a`, `C = cos a`;
`(SH, SL)`, `(CH, CL)` the table entry; `pc`, `ps` the two polynomials (`d1_cos_poly`,
`d1_sin_poly`); the remaining hypotheses are one operation each. -/
theorem d1K_real {S C SH SL CH CL h l pc ps p pe s0 se a1 a2 a3 a4 a5 t εt εc εs : ℝ}
    (hS : |S| ≤ 1) (hC : |C| ≤ 1) (hCH : |CH| ≤ 1)
    (hSL : |SL| ≤ 1 / 2 ^ 52 * |SH|) (hCL : |CL| ≤ 1 / 2 ^ 52)
    (hεt1 : εt ≤ 1 / 2 ^ 60) (hεc1 : εc ≤ 1 / 2 ^ 52) (hεs1 : εs ≤ 1 / 2 ^ 52)
    (htS : |SH + SL - S| ≤ εt * |S|) (htC : |CH + CL - C| ≤ εt)
    (hh : |h| ≤ 1 / 80) (hl : |l| ≤ 1 / 2 ^ 50 * |h| + 1 / 2 ^ 70)
    (hpc : |pc - (Real.cos h - 1)| ≤ εc * (h * h) + 1 / 2 ^ 51 * (h * h) + 1 / 2 ^ 190)
    (hpcb : |pc| ≤ εc * (h * h) + 51 / 100 * (h * h) + 1 / 2 ^ 190)
    (hps : |ps - (Real.sin h - h)| ≤
      εs * (|h| * (h * h)) + 1 / 2 ^ 52 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (hpsb : |ps| ≤ εs * (|h| * (h * h)) + 21 / 100 * (|h| * (h * h)) + 1 / 2 ^ 190)
    (ep : |p - CH * h| ≤ u * |CH * h| + η) (hpe : pe = CH * h - p)
    (es0 : |s0 - (SH + p)| ≤ u * |SH + p| + η) (hse : se = SH + p - s0)
    (ea1 : |a1 - (SL + se)| ≤ u * |SL + se| + η) (ea2 : |a2 - (CL * h + pe)| ≤ u * |CL * h + pe| + η)
    (ea3 : |a3 - (a1 + a2)| ≤ u * |a1 + a2| + η) (ea4 : |a4 - (SH * pc + a3)| ≤ u * |SH * pc + a3| + η)
    (ea5 : |a5 - (l + ps)| ≤ u * |l + ps| + η) (et : |t - (CH * a5 + a4)| ≤ u * |CH * a5 + a4| + η) :
    |s0 + t - (S * Real.cos (h + l) + C * Real.sin (h + l))| ≤
      1 / 2 ^ 58 * |S| + 1 / 2 ^ 58 * |h| + 1 / 2 ^ 118 := by
  refine d1K_real_of hS hC hCH hSL hCL hεt1 hεc1 hεs1 htS htC hh hl hpc hpcb hps hpsb hpe hse
    fun hpc1 hps1 => ?_
  have := d1_tail_round hCH hSL hCL hl hpc1 hps1 ep hpe es0 hse ea1 ea2 ea3 ea4 ea5 et
  linarith only [this]

/-! ## The binary64 program -/

/-- One rounded FMA: finite, within `u·|z| + η`, and at most `2|z| + 1`. -/
theorem rn_fma {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hAB : A * B + C ≤ 2 ^ 64) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤ u * |val a * val b + val c| + η ∧
      |val (ExecFloat.Binary.fma a b c)| ≤ 2 * (A * B + C) + 1 := by
  have hp : |val a * val b + val c| ≤ A * B + C := (abs_add_le _ _).trans (add_le_add (pm hA hB) hC)
  have hf : Fin64 (ExecFloat.Binary.fma a b c) := fma_fin ha hb hc (hp.trans (hAB.trans two64_le))
  have he : |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
      u * |val a * val b + val c| + η := by
    rw [fma_val hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have h1 : u * |val a * val b + val c| ≤ A * B + C := by
    have : u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a * val b + val c)]
  have h2 : η ≤ 1 := η_le.trans (by norm_num)
  linarith

/-- The kernel: `(s0, t)`; the result is `s0 + t`. -/
def d1KS (S1 S2 S3 C2 C3 MH sh sl ch cl rh rl : Binary64) : Binary64 × Binary64 :=
  let z := rh * rh
  let ps := (rh * z) * ExecFloat.Binary.fma z (ExecFloat.Binary.fma z S3 S2) S1
  let pc := z * ExecFloat.Binary.fma z (ExecFloat.Binary.fma z C3 C2) MH
  let p := ch * rh
  let pe := ExecFloat.Binary.fma ch rh (-p)
  let s0 := sh + p
  let se := (sh - s0) + p
  (s0, ExecFloat.Binary.fma ch (rl + ps)
    (ExecFloat.Binary.fma sh pc ((sl + se) + ExecFloat.Binary.fma cl rh pe)))

open FloatLib.Floats.Formats.BinaryInterchange in
set_option maxRecDepth 20000 in
/-- The three exact steps of the kernel: `pe`, `sh - s0` and `se`. -/
theorem d1_eft {sh ch rh : Binary64} (hsh : Fin64 sh) (hch : Fin64 ch) (hrh : Fin64 rh)
    (hp : Fin64 (ch * rh)) (hpe : Fin64 (ExecFloat.Binary.fma ch rh (-(ch * rh))))
    (hs0 : Fin64 (sh + ch * rh)) (hd : Fin64 (sh - (sh + ch * rh)))
    (hse : Fin64 ((sh - (sh + ch * rh)) + ch * rh))
    (hch0 : val ch = 0 ∨ 1 / 256 ≤ |val ch|) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hsh0 : val sh = 0 ∨ 1 / 64 ≤ |val sh|) (hsmall : |val (ch * rh)| < 1 / 64) :
    val (ExecFloat.Binary.fma ch rh (-(ch * rh))) = val ch * val rh - val (ch * rh) ∧
      val ((sh - (sh + ch * rh)) + ch * rh) = val sh + val (ch * rh) - val (sh + ch * rh) := by
  have gp := onGrid_val hp
  have gsh := onGrid_val hsh
  have hpv := mul_val hp
  constructor
  · -- TwoProd
    rw [fma_exact hpe, val_neg hp]
    · ring
    rw [val_neg hp, ← sub_eq_add_neg, hpv]
    rcases hch0 with h0 | h1
    · rw [h0, zero_mul, roundAt_of_onGrid onGrid_zero]; simpa using onGrid_zero
    rcases hrh0 with h0 | h2
    · rw [h0, mul_zero, roundAt_of_onGrid onGrid_zero]; simpa using onGrid_zero
    have e8 : (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 := by norm_num
    have e200 : (2 : ℝ) ^ (-200 : ℤ) = 1 / 2 ^ 200 := by norm_num
    have := mul_err_onGrid (onGrid_val hch) (onGrid_val hrh) (Ea := -8) (Eb := -200)
      (by rw [e8]; exact h1) (by rw [e200]; exact h2) (by norm_num)
    have e : val ch * val rh - Model.roundAt fmt (val ch * val rh) =
        -(Model.roundAt fmt (val ch * val rh) - val ch * val rh) := by ring
    rw [e]; exact onGrid_neg this
  · -- Fast2Sum: `sh - s0` is exact, then `(sh - s0) + p` is the rounding error of `s0`
    have hs0v := add_val hs0
    have hdv : val (sh - (sh + ch * rh)) = val sh - val (sh + ch * rh) := by
      apply sub_exact hd
      rcases hsh0 with h0 | h1
      · -- `sh = 0`: `s0 = p`
        rw [hs0v, h0, zero_add, roundAt_of_onGrid gp, zero_sub]; exact onGrid_neg gp
      by_cases hp0 : val (ch * rh) = 0
      · rw [hs0v, hp0, add_zero, roundAt_of_onGrid gsh, sub_self]; exact onGrid_zero
      obtain ⟨Es, hEs1, hEs2⟩ := exists_binade (show val sh ≠ 0 by intro h; rw [h, abs_zero] at h1; norm_num at h1)
      obtain ⟨Ep, hEp1, hEp2⟩ := exists_binade (neg_ne_zero.2 hp0)
      have hEpEs : Ep ≤ Es := by
        by_contra hc
        have : (2 : ℝ) ^ (Es + 1) ≤ 2 ^ Ep := zpow_le_zpow_right₀ (by norm_num) (by omega)
        rw [abs_neg] at hEp1; linarith
      have hEp0 : -1022 ≤ Ep := by
        -- `|p| ≥ 2^-1022`: the product is at least `2^-408` and `p` is within `u·|·| + η` of it
        by_contra hc
        have hlt : |val (ch * rh)| < 1 / 2 ^ 250 := by
          rw [abs_neg] at hEp2
          refine hEp2.trans_le ?_
          rw [show (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by omega)
        rcases hch0 with h0 | hc1
        · apply hp0; rw [hpv, h0, zero_mul, roundAt_of_onGrid onGrid_zero]
        rcases hrh0 with h0 | hr1
        · apply hp0; rw [hpv, h0, mul_zero, roundAt_of_onGrid onGrid_zero]
        have hprod : 1 / 2 ^ 208 ≤ |val ch * val rh| := by
          rw [abs_mul]
          calc (1 : ℝ) / 2 ^ 208 = 1 / 256 * (1 / 2 ^ 200) := by norm_num
            _ ≤ _ := mul_le_mul hc1 hr1 (by norm_num) (abs_nonneg _)
        have herr := roundAt_err (val ch * val rh)
        rw [← hpv] at herr
        have hη250 : η ≤ 1 / 2 ^ 250 := by
          rw [show (1 : ℝ) / 2 ^ 250 = 2 ^ (-250 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have h3 := abs_sub_abs_le_abs_sub (val ch * val rh) (val (ch * rh))
        rw [abs_sub_comm] at h3
        have hux : u * |val ch * val rh| ≤ 1 / 2 * |val ch * val rh| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _); norm_num
        generalize u = U at herr hux
        generalize η = E at herr hη250
        linarith
      obtain ⟨n, hn⟩ := exists_int_of_le gsh Es hEs1
      have := sub_round_onGrid2 (a := val sh) (b := -val (ch * rh)) (Es - 52) Ep ⟨n, hn⟩
        (onGrid_neg gp) hEp1 hEp2 (by omega) ?_ hEp0
      · rwa [sub_neg_eq_add, ← hs0v] at this
      · rw [sub_neg_eq_add]
        have : |val sh + val (ch * rh)| ≤ 2 * |val sh| := by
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

/-- One rounded subtraction: finite, within `u·|z| + η`, and at most `2|z| + 1`. -/
theorem rn_sub {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 64) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ u * |val a - val b| + η ∧
      |val (a - b)| ≤ 2 * (A + B) + 1 := by
  have hp : |val a - val b| ≤ A + B := (abs_sub _ _).trans (add_le_add hA hB)
  have hf : Fin64 (a - b) := sub_fin ha hb (hp.trans (hAB.trans two64_le))
  have he : |val (a - b) - (val a - val b)| ≤ u * |val a - val b| + η := by
    rw [sub_val hf]; exact roundAt_err _
  refine ⟨hf, he, ?_⟩
  have := abs_le_of_sub he
  have h1 : u * |val a - val b| ≤ A + B := by
    have : u ≤ 1 := by norm_num
    nlinarith [abs_nonneg (val a - val b)]
  have h2 : η ≤ 1 := η_le.trans (by norm_num)
  linarith

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- The kernel program against `sin(a + rh + rl) = S·cos(rh + rl) + C·sin(rh + rl)`, `S = sin a`,
`C = cos a`: both parts are finite and their sum is within `2^-58·(|S| + |rh|) + 2^-180`. -/
theorem d1K_round {S1 S2 S3 C2 C3 MH sh sl ch cl rh rl : Binary64} {S C εt εc εs : ℝ}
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
    Fin64 (d1KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).1 ∧
      Fin64 (d1KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).2 ∧
      |val (d1KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).1 +
          val (d1KS S1 S2 S3 C2 C3 MH sh sl ch cl rh rl).2 -
        (S * Real.cos (val rh + val rl) + C * Real.sin (val rh + val rl))| ≤
        1 / 2 ^ 58 * |S| + 1 / 2 ^ 58 * |val rh| + 1 / 2 ^ 118 := by
  dsimp only [d1KS]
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
  obtain ⟨fq2, eq2, bq2⟩ := rn_fma fz fS3 fS2 bz b3 b2 (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := rn_fma fz fq2 fS1 bz bq2 b1 (by norm_num)
  obtain ⟨frz, erz, brz⟩ := rn_mul frh fz h1 bz (by norm_num)
  obtain ⟨fps, eps, bps⟩ := rn_mul frz fq1 brz bq1 (by norm_num)
  obtain ⟨fc2, ec2, bc2⟩ := rn_fma fz fC3 fC2 bz c3 c2 (by norm_num)
  obtain ⟨fc1, ec1, bc1⟩ := rn_fma fz fc2 fMH bz bc2 mh (by norm_num)
  obtain ⟨fpc, epc, bpc⟩ := rn_mul fz fc1 bz bc1 (by norm_num)
  rw [hMH] at ec1
  obtain ⟨hpc, hpcb⟩ := d1_cos_poly hh hC2 hC3 hεc ez ec2 ec1 epc hpolyc
  obtain ⟨hps, hpsb⟩ := d1_sin_poly hh hS1 hS2 hS3 hεs ez erz eq2 eq1 eps hpolys
  -- the exact steps
  obtain ⟨fp, ep, bp⟩ := rn_mul fch frh hCH h1 (by norm_num)
  have fnp : Fin64 (-(ch * rh)) := neg_fin fp
  have bnp : |val (-(ch * rh))| ≤ 2 * (1 * 1) + 1 := by rw [val_neg fp, abs_neg]; exact bp
  obtain ⟨fpe, -, bpe⟩ := rn_fma fch frh fnp hCH h1 bnp (by norm_num)
  obtain ⟨fs0, es0, bs0⟩ := rn_add fsh fp hSH bp (by norm_num)
  obtain ⟨fd, -, bd⟩ := rn_sub fsh fs0 hSH bs0 (by norm_num)
  obtain ⟨fse, -, bse⟩ := rn_add fd fp bd bp (by norm_num)
  have hsmall : |val (ch * rh)| < 1 / 64 := by
    have hchrh : |val ch * val rh| ≤ 1 / 80 := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hCH).trans hh
    have := abs_le_of_sub ep
    have hη := η_le
    rw [u_eq] at this
    generalize η = E at this hη
    linarith
  obtain ⟨hpe, hse⟩ := d1_eft fsh fch frh fp fpe fs0 fd fse hch0 hrh0 hsh0 hsmall
  -- the tail
  obtain ⟨fa1, ea1, ba1⟩ := rn_add fsl fse hSL1 bse (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := rn_fma fcl frh fpe hCL1 h1 bpe (by norm_num)
  obtain ⟨fa3, ea3, ba3⟩ := rn_add fa1 fa2 ba1 ba2 (by norm_num)
  obtain ⟨fa4, ea4, ba4⟩ := rn_fma fsh fpc fa3 hSH bpc ba3 (by norm_num)
  obtain ⟨fa5, ea5, ba5⟩ := rn_add frl fps hl1 bps (by norm_num)
  obtain ⟨ft, et, -⟩ := rn_fma fch fa5 fa4 hCH ba5 ba4 (by norm_num)
  refine ⟨fs0, ft, ?_⟩
  exact d1K_real hS hC hCH hSL hCL hεt1 hεc1 hεs1 htS htC hh hl hpc hpcb hps hpsb
    ep (by rw [hpe]) es0 (by rw [hse]) ea1 ea2 ea3 ea4 ea5 et

end Mathri.Sin
