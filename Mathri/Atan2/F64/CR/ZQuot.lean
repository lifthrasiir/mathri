/-
The quotient of the two-stage binary64 `atan2` and `atan2pi` on real numbers, scaled by the larger
operand: `H = n/D`, `n = ±(Q - t)`, `D = 1 + t·Q`, from `nh = RN(n)`, `nl` within `τ` of `n - nh`,
`dh` near `D`, `dl` near `D - dh`, `zh = RN(nh/dh)`, `R = RN(1/dh)` and `r` near
`(nh - zh·dh) + (nl - zh·dl)`: `zh` is within `2^-50·|H|` of `H`, and `zh + R·r` within
`2^-70·|H| + 2·τ` (`kq_quot`). The bounds are those of the operations without FMA
(`Mathri.Atan2.F64.CR.ZRed`); with FMA they are far smaller.
-/
module

public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atan2

open Mathri.F64

set_option exponentiation.threshold 2000

set_option maxHeartbeats 400000 in
/-- **The quotient.** `X = |n|`. -/
theorem kq_quot {D n nh nl dh dl zh R r1 r2 r τ : ℝ} (hD1 : 1 ≤ D) (hD2 : D ≤ 3)
    (en : |nh - n| ≤ 1 / 9007199254740992 * |n| + 1 / 2 ^ 400) (hnl : |nl - (n - nh)| ≤ τ)
    (ed : |dh - D| ≤ 151 / 100 / 9007199254740992 * |D| + 2 / 2 ^ 400)
    (el : |dl - (D - dh)| ≤ 1 / 2 ^ 76)
    (ez : |zh - nh / dh| ≤ 1 / 9007199254740992 * |nh / dh| + 1 / 2 ^ 400)
    (eR : |R - 1 / dh| ≤ 1 / 9007199254740992 * |1 / dh| + 1 / 2 ^ 400)
    (e1 : |r1 - (nh - zh * dh)| ≤ |n| / 2 ^ 73 + 1 / 2 ^ 395)
    (e2 : |r2 - (nl - zh * dl)| ≤ 1 / 2 ^ 50 * (|nl| + |zh * dl|) + 1 / 2 ^ 395)
    (er : |r - (r1 + r2)| ≤ 1 / 9007199254740992 * |r1 + r2| + 1 / 2 ^ 400) :
    |zh - n / D| ≤ |n / D| / 2 ^ 50 + 1 / 2 ^ 390 ∧
      |zh + R * r - n / D| ≤ |n / D| / 2 ^ 70 + 2 * τ + 1 / 2 ^ 380 := by
  have hD0 : 0 < D := by linarith only [hD1]
  set X := |n| with hX
  have hX0 : 0 ≤ X := abs_nonneg n
  rw [abs_of_pos hD0] at ed
  obtain ⟨d1, d2⟩ := abs_le.1 ed
  have hdh : 99 / 100 ≤ dh := by linarith only [d1, hD1]
  have hdh0 : 0 < dh := by linarith only [hdh]
  have hdh2 : dh ≤ 301 / 100 := by linarith only [d2, hD2]
  have bDd : |D - dh| ≤ 47 / 10 / 2 ^ 53 := by rw [abs_sub_comm]; linarith only [ed, hD2]
  have bdl : |dl| ≤ 48 / 10 / 2 ^ 53 := by have := abs_le_of_sub el; linarith only [this, bDd]
  have bnh : |nh| ≤ X * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 400 := by
    have := abs_le_of_sub en; linarith only [this]
  have hτ0 : 0 ≤ τ := (abs_nonneg _).trans hnl
  have bnx : |n - nh| ≤ X / 2 ^ 53 + 1 / 2 ^ 400 := by
    rw [abs_sub_comm]; linarith only [en]
  have bnl : |nl| ≤ X / 2 ^ 53 + 1 / 2 ^ 400 + τ := by
    have := abs_le_of_sub hnl; linarith only [this, bnx]
  -- `δ = nh - zh·dh`
  have hq : |nh / dh| * dh = |nh| := by rw [abs_div, abs_of_pos hdh0]; field_simp
  have hδ : |nh - zh * dh| ≤ X * (101 / 100 / 2 ^ 53) + 4 / 2 ^ 400 := by
    have e : nh - zh * dh = -((zh - nh / dh) * dh) := by field_simp; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hdh0]
    have k := mul_le_mul_of_nonneg_right ez hdh0.le
    nlinarith only [k, hq, bnh, hdh2, hX0]
  have bzh : |zh| ≤ X * (102 / 100) + 1 / 2 ^ 397 := by
    have h1 : |zh * dh| ≤ X * (1 + 3 / 2 ^ 53) + 6 / 2 ^ 400 := by
      have := abs_sub nh (nh - zh * dh)
      rw [show nh - (nh - zh * dh) = zh * dh by ring] at this
      linarith only [this, hδ, bnh, hX0]
    rw [abs_mul, abs_of_pos hdh0] at h1
    have h2 := mul_le_mul_of_nonneg_left hdh (abs_nonneg zh)
    linarith only [h1, h2, hX0]
  have bzd : |zh * dl| ≤ X * (50 / 10 / 2 ^ 53) + 1 / 2 ^ 430 := by
    have := pm bzh bdl; linarith only [this, hX0]
  have bn2 : |nl - zh * dl| ≤ X * (61 / 10 / 2 ^ 53) + 2 / 2 ^ 400 + τ := by
    have := abs_sub nl (zh * dl); linarith only [this, bnl, bzd, hX0]
  have bn3 : |n - nh - zh * dl| ≤ X * (61 / 10 / 2 ^ 53) + 2 / 2 ^ 400 := by
    have := abs_sub (n - nh) (zh * dl); linarith only [this, bnx, bzd, hX0]
  have b1 : |r1| ≤ X * (102 / 100 / 2 ^ 53) + 2 / 2 ^ 395 := by
    have := abs_le_of_sub e1; linarith only [this, hδ, hX0]
  have b2 : |r2| ≤ X * (62 / 10 / 2 ^ 53) + 2 / 2 ^ 395 + 2 * τ := by
    have := abs_le_of_sub e2; linarith only [this, bn2, bnl, bzd, hX0, hτ0]
  have b12 := abs_add_le r1 r2
  -- `ρ = n - zh·D`
  have bzD : |zh * (D - dh - dl)| ≤ X * (103 / 100 / 2 ^ 76) + 1 / 2 ^ 470 := by
    rw [abs_sub_comm] at el
    have := pm bzh el; linarith only [this, hX0]
  have hρ : |r - (n - zh * D)| ≤ X * (23 / 10 / 2 ^ 74) + 3 / 2 ^ 395 + 11 / 10 * τ := by
    have e : r - (n - zh * D) = ((r - (r1 + r2)) + (r1 - (nh - zh * dh)) + (r2 - (nl - zh * dl))) +
        (nl - (n - nh)) + zh * (D - dh - dl) := by ring
    rw [e]
    have k1 := abs_add_three ((r - (r1 + r2)) + (r1 - (nh - zh * dh)) + (r2 - (nl - zh * dl)))
      (nl - (n - nh)) (zh * (D - dh - dl))
    have k2 := abs_add_three (r - (r1 + r2)) (r1 - (nh - zh * dh)) (r2 - (nl - zh * dl))
    linarith only [k1, k2, er, e1, e2, bnl, bzd, b1, b2, b12, bzD, hX0, hnl, hτ0]
  have bρ : |n - zh * D| ≤ X * (75 / 10 / 2 ^ 53) + 16 / 2 ^ 400 := by
    have e : n - zh * D = (nh - zh * dh) + (n - nh - zh * dl) - zh * (D - dh - dl) := by ring
    rw [e]
    have k1 := abs_sub ((nh - zh * dh) + (n - nh - zh * dl)) (zh * (D - dh - dl))
    have k2 := abs_add_le (nh - zh * dh) (n - nh - zh * dl)
    linarith only [k1, k2, hδ, bn3, bzD, hX0]
  -- `R`
  have h1d : |1 / dh| ≤ 102 / 100 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ hdh0]; linarith only [hdh]
  have bR : |R| ≤ 103 / 100 := by have := abs_le_of_sub eR; linarith only [this, h1d]
  have hRD : |R * D - 1| ≤ 9 / 2 ^ 53 := by
    have e : R * D - 1 = (R - 1 / dh) * dh + R * (D - dh) := by field_simp; ring
    rw [e]
    have k1 := pm (eR.trans (by linarith only [h1d] :
      1 / 9007199254740992 * |1 / dh| + 1 / 2 ^ 400 ≤ 103 / 100 / 2 ^ 53)) (show |dh| ≤ 301 / 100 by
      rw [abs_of_pos hdh0]; exact hdh2)
    have k2 := pm bR bDd
    have k3 := abs_add_le ((R - 1 / dh) * dh) (R * (D - dh))
    linarith only [k1, k2, k3]
  -- against `H`
  have hH : n / D * D = n := by field_simp
  have hHX : X ≤ 3 * |n / D| := by
    have : X = |n / D| * D := by
      rw [hX]; conv_lhs => rw [← hH]
      rw [abs_mul, abs_of_pos hD0]
    rw [this]; nlinarith only [abs_nonneg (n / D), hD2]
  have hHX' : X = |n / D| * D := by
    rw [hX]; conv_lhs => rw [← hH]
    rw [abs_mul, abs_of_pos hD0]
  have hHa := abs_nonneg (n / D)
  constructor
  · have e : zh - n / D = -(n - zh * D) / D := by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos hD0, div_le_iff₀ hD0]
    rw [hHX'] at bρ
    have : 1 / 2 ^ 390 ≤ 1 / 2 ^ 390 * D := by linarith only [hD1]
    have h3 := mul_nonneg hHa hD0.le
    linarith only [bρ, this, h3]
  · have e : (zh + R * r - n / D) = R * (r - (n - zh * D)) + (R * D - 1) * ((n - zh * D) / D) := by
      field_simp; ring
    have hdiv : |(n - zh * D) / D| ≤ X * (75 / 10 / 2 ^ 53) + 16 / 2 ^ 400 := by
      rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
      have h3 := le_mul_of_one_le_right ((abs_nonneg _).trans bρ) hD1
      linarith only [bρ, h3]
    rw [e]
    have k1 := pm bR hρ
    have k2 := pm hRD hdiv
    have k3 := abs_add_le (R * (r - (n - zh * D))) ((R * D - 1) * ((n - zh * D) / D))
    linarith only [k1, k2, k3, hHX, hX0, hτ0]

/-- The head alone, closer. -/
theorem kq_head {D n nh dh zh : ℝ} (hD1 : 1 ≤ D)
    (en : |nh - n| ≤ 1 / 9007199254740992 * |n| + 1 / 2 ^ 400)
    (ed : |dh - D| ≤ 151 / 100 / 9007199254740992 * |D| + 2 / 2 ^ 400)
    (ez : |zh - nh / dh| ≤ 1 / 9007199254740992 * |nh / dh| + 1 / 2 ^ 400) :
    |zh - n / D| ≤ |n / D| / 2 ^ 51 + 1 / 2 ^ 390 := by
  have hD0 : 0 < D := by linarith only [hD1]
  rw [abs_of_pos hD0] at ed
  have hdh : D * (1 - 16 / 10 / 2 ^ 53) ≤ dh := by
    have := (abs_le.1 ed).1; linarith only [this, hD1]
  have hdh0 : 0 < dh := lt_of_lt_of_le (by positivity) hdh
  set H := n / D
  have hn : n = H * D := (div_mul_cancel₀ n hD0.ne').symm
  have hna : |n| = |H| * D := by rw [hn, abs_mul, abs_of_pos hD0]
  have hH := abs_nonneg H
  have k : |nh / dh - H| ≤ |H| * (26 / 10 / 2 ^ 53) + 4 / 2 ^ 400 := by
    rw [show nh / dh - H = ((nh - n) - H * (dh - D)) / dh by rw [hn]; field_simp; ring, abs_div,
      abs_of_pos hdh0, div_le_iff₀ hdh0]
    have k1 := abs_sub (nh - n) (H * (dh - D))
    have k2 : |H * (dh - D)| ≤ |H| * (151 / 100 / 9007199254740992 * D + 2 / 2 ^ 400) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left ed hH
    have k3 := mul_le_mul_of_nonneg_left hdh hH
    have k4 := mul_le_mul_of_nonneg_left hD1 hH
    rw [hna] at en
    linarith only [k1, k2, en, k3, k4, hdh, hD1, hH]
  have k1 := abs_le_of_sub k
  rw [show zh - H = (zh - nh / dh) + (nh / dh - H) by ring]
  have k2 := abs_add_le (zh - nh / dh) (nh / dh - H)
  linarith only [k1, k2, k, ez, hH]

end Mathri.Atan2
