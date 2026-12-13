/-
The error of the binary32 `atan` core in a rounding mode `m` (`Mathri.Atan.atKM`), on real
numbers. Each operation is within `|z|/2^52 + 2^-100` of its exact value `z` (`wM`: `2u·|z| + 2η`).

Against round-to-nearest (`Mathri.Atan.atK_real`), `q - t` is rounded and `t` is within `1/64`
of `q`, not `1/128`: so `|h| ≤ 1/63` and the series is cut at `|h|^9 ≤ 2^-47.8·|h|`. The bound is
loose, `|K - arctan Q| ≤ arctan Q/2^50 + 2^-48` (`atKM_real`): the absolute part covers a table
index rounded up from a tiny `Q` (`t = 1/64`, then `arctan Q` is a difference of two terms near
`1/64`), and the callers need `2^-25` relatively only for `Q ≥ 2^-13`.
-/
module

public import Mathri.Atan.F32.Err
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin

/-- An operation in any mode, with numerals. -/
theorem wM {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) :
    |x - z| ≤ |z| / 2 ^ 52 + 1 / 2 ^ 100 := by
  have h1 := η_le
  rw [u_eq] at h
  have h2 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 101 := by norm_num
  linarith only [h, h1, h2]

/-- The polynomial in any mode, on `|h| ≤ 1/63`. -/
private theorem atPolyM_real {h c1 c2 c3 S m b3 a2 b2 P mP y : ℝ} (hh : |h| ≤ 1 / 63)
    (hc1 : |c1 + 1 / 3| ≤ 1 / 2 ^ 54) (hc2 : |c2 - 1 / 5| ≤ 1 / 2 ^ 55)
    (hc3 : |c3 + 1 / 7| ≤ 1 / 2 ^ 55)
    (eS : |S - h * h| ≤ |h * h| / 2 ^ 52 + 1 / 2 ^ 100)
    (em : |m - h * S| ≤ |h * S| / 2 ^ 52 + 1 / 2 ^ 100)
    (eb3 : |b3 - S * c3| ≤ |S * c3| / 2 ^ 52 + 1 / 2 ^ 100)
    (ea2 : |a2 - (c2 + b3)| ≤ |c2 + b3| / 2 ^ 52 + 1 / 2 ^ 100)
    (eb2 : |b2 - S * a2| ≤ |S * a2| / 2 ^ 52 + 1 / 2 ^ 100)
    (eP : |P - (c1 + b2)| ≤ |c1 + b2| / 2 ^ 52 + 1 / 2 ^ 100)
    (emP : |mP - m * P| ≤ |m * P| / 2 ^ 52 + 1 / 2 ^ 100)
    (ey : |y - (h + mP)| ≤ |h + mP| / 2 ^ 52 + 1 / 2 ^ 100) :
    |y - Real.arctan h| ≤ |h| / 2 ^ 46 + 1 / 2 ^ 95 := by
  have ha := abs_nonneg h
  have hc1a : |c1| ≤ 1 / 3 + 1 / 2 ^ 54 := by
    obtain ⟨l, r⟩ := abs_le.1 hc1; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have hc2a : |c2| ≤ 1 / 5 + 1 / 2 ^ 55 := by
    obtain ⟨l, r⟩ := abs_le.1 hc2; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have hc3a : |c3| ≤ 1 / 7 + 1 / 2 ^ 55 := by
    obtain ⟨l, r⟩ := abs_le.1 hc3; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have hs1 : |h * h| ≤ 1 / 63 * (1 / 63) := pm hh hh
  set s := h * h with hs
  have hSs : |S - s| ≤ 1 / 2 ^ 60 := by linarith only [eS, hs1]
  have hSa : |S| ≤ 1 / 3900 := by have := abs_le_of_sub hSs; linarith only [this, hs1]
  have hSc3 : |S * c3| ≤ 1 / 3900 * (1 / 7 + 1 / 2 ^ 55) := pm hSa hc3a
  have hb3 : |b3| ≤ 1 / 27000 := by have := abs_le_of_sub eb3; linarith only [this, hSc3]
  have hc2b3 : |c2 + b3| ≤ 1 / 5 + 1 / 2 ^ 55 + 1 / 27000 :=
    (abs_add_le _ _).trans (by linarith only [hc2a, hb3])
  have ha2a : |a2| ≤ 21 / 100 := by have := abs_le_of_sub ea2; linarith only [this, hc2b3]
  have hSa2 : |S * a2| ≤ 1 / 3900 * (21 / 100) := pm hSa ha2a
  have hb2 : |b2| ≤ 1 / 18000 := by have := abs_le_of_sub eb2; linarith only [this, hSa2]
  have hc1b2 : |c1 + b2| ≤ 1 / 3 + 1 / 2 ^ 54 + 1 / 18000 :=
    (abs_add_le _ _).trans (by linarith only [hc1a, hb2])
  have hPa : |P| ≤ 34 / 100 := by have := abs_le_of_sub eP; linarith only [this, hc1b2]
  set E := -1 / 3 + s / 5 - s * s / 7 with hE
  have hPE : |P - E| ≤ 1 / 2 ^ 51 := by
    have e : P - E = ((P - (c1 + b2)) + (c1 + 1 / 3) + (b2 - S * a2)) +
        (S * (a2 - (c2 + b3)) + S * (c2 - 1 / 5) + S * (b3 - S * c3)) +
        (S * S * (c3 + 1 / 7) + (S - s) * (1 / 5 - (S + s) / 7)) := by rw [hE]; ring
    have t1 := pm hSa ea2
    have t2 := pm hSa hc2
    have t3 := pm hSa eb3
    have t4 := pm (pm hSa hSa) hc3
    have hq : |1 / 5 - (S + s) / 7| ≤ 1 := by
      obtain ⟨l1, r1⟩ := abs_le.1 hSa; obtain ⟨l2, r2⟩ := abs_le.1 hs1
      exact abs_le.2 ⟨by linarith only [r1, r2], by linarith only [l1, l2]⟩
    have t5 := pm hSs hq
    have g1 := abs_add3 (P - (c1 + b2)) (c1 + 1 / 3) (b2 - S * a2)
    have g2 := abs_add3 (S * (a2 - (c2 + b3))) (S * (c2 - 1 / 5)) (S * (b3 - S * c3))
    have g3 := abs_add_le (S * S * (c3 + 1 / 7)) ((S - s) * (1 / 5 - (S + s) / 7))
    rw [e]; refine (abs_add3 _ _ _).trans ?_
    linarith only [g1, g2, g3, t1, t2, t3, t4, t5, eP, hc1b2, hc1, eb2, hSa2, hc2b3, hSc3]
  -- `m ≈ h·s`
  have hhS : |h * S| ≤ |h| * (1 / 3900) := pm le_rfl hSa
  have hm1 : |h * S - h * s| ≤ |h| * (1 / 2 ^ 60) := by rw [← mul_sub]; exact pm le_rfl hSs
  have hm : |m - h * s| ≤ |h| / 2 ^ 59 + 1 / 2 ^ 100 := by
    have e : m - h * s = (m - h * S) + (h * S - h * s) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [em, hhS, hm1, ha]
  have hhs : |h * s| ≤ |h| * (1 / 63 * (1 / 63)) := pm le_rfl hs1
  have hma : |m| ≤ |h| / 3900 + 1 / 2 ^ 100 := by
    have := abs_le_of_sub hm; linarith only [this, hhs, ha]
  -- `mP ≈ h·s·E`
  have hmP1 : |m * P| ≤ (|h| / 3900 + 1 / 2 ^ 100) * (34 / 100) := pm hma hPa
  have hmP2 := pm hm hPa
  have hmP3 : |h * s * (P - E)| ≤ |h| * (1 / 63 * (1 / 63)) * (1 / 2 ^ 51) := pm hhs hPE
  have hmPE : |mP - h * s * E| ≤ |h| / 2 ^ 60 + 1 / 2 ^ 98 := by
    have e : mP - h * s * E = (mP - m * P) + (m - h * s) * P + h * s * (P - E) := by ring
    rw [e]; refine (abs_add3 _ _ _).trans ?_
    linarith only [emP, hmP1, hmP2, hmP3, ha]
  have hmPa : |mP| ≤ |h| / 10000 + 1 / 2 ^ 98 := by
    have := abs_le_of_sub emP; linarith only [this, hmP1, ha]
  have hhmP : |h + mP| ≤ |h| + (|h| / 10000 + 1 / 2 ^ 98) :=
    (abs_add_le _ _).trans (by linarith only [hmPa])
  -- the series
  have hser := Mathri.Real.atan_series7 (h := h) (by linarith only [hh])
  rw [abs_sub_comm] at hser
  have hh2 : h ^ 2 ≤ (1 / 63) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ ha hh 2
  have htail : |h| * (h ^ 2) ^ 4 / (1 - h ^ 2) ≤ |h| * (1 / 2 ^ 47) := by
    calc |h| * (h ^ 2) ^ 4 / (1 - h ^ 2) ≤ |h| * ((1 / 63) ^ 2) ^ 4 / (1 - (1 / 63) ^ 2) := by
          gcongr
      _ = |h| * (((1 / 63) ^ 2) ^ 4 / (1 - (1 / 63) ^ 2)) := by ring
      _ ≤ |h| * (1 / 2 ^ 47) := mul_le_mul_of_nonneg_left (by norm_num) ha
  have e : y - Real.arctan h = (y - (h + mP)) + (mP - h * s * E) +
      ((h - h ^ 3 / 3 + h ^ 5 / 5 - h ^ 7 / 7) - Real.arctan h) := by rw [hE, hs]; ring
  rw [e]; refine (abs_add3 _ _ _).trans ?_
  linarith only [ey, hhmP, hmPE, hser, htail, ha]

/-- `n/dd` against `H = N/D`, with `dd` within `2^-49` of `D ∈ [1, 2]`. -/
private theorem quotM_real {n N dd D H : ℝ} (hD1 : 1 ≤ D) (hD2 : D ≤ 2) (hH : N = H * D)
    (hdd : |dd - D| ≤ 1 / 2 ^ 49) (en : |n - N| ≤ |N| / 2 ^ 52 + 1 / 2 ^ 100) :
    |n / dd - H| ≤ |H| / 2 ^ 47 + 1 / 2 ^ 98 := by
  have hdd1 : 1 / 2 ≤ dd := by have := (abs_le.1 hdd).1; linarith only [this, hD1]
  have hdd0 : 0 < dd := by linarith only [hdd1]
  have e : n / dd - H = ((n - N) + H * (D - dd)) / dd := by
    field_simp; rw [hH]; ring
  have hNa : |N| ≤ 2 * |H| := by
    rw [hH, abs_mul, abs_of_pos (by linarith only [hD1] : (0 : ℝ) < D)]
    exact mul_le_mul_of_nonneg_left hD2 (abs_nonneg H) |>.trans_eq (mul_comm _ _)
  have h1 : |H * (D - dd)| ≤ |H| * (1 / 2 ^ 49) := by
    rw [abs_mul, abs_sub_comm]; exact mul_le_mul_of_nonneg_left hdd (abs_nonneg H)
  have h2 : |(n - N) + H * (D - dd)| ≤ 2 * |H| / 2 ^ 52 + 1 / 2 ^ 100 + |H| * (1 / 2 ^ 49) :=
    (abs_add_le _ _).trans (by linarith only [en, hNa, h1])
  rw [e, abs_div, abs_of_pos hdd0, div_le_iff₀ hdd0]
  have hH0 := abs_nonneg H
  have h3 : (|H| / 2 ^ 47 + 1 / 2 ^ 98) * (1 / 2) ≤ (|H| / 2 ^ 47 + 1 / 2 ^ 98) * dd :=
    mul_le_mul_of_nonneg_left hdd1 (by positivity)
  linarith only [h2, h3, hH0]

/-- `|(Q - t)/(1 + Q·t)| ≤ 1/64` for `|Q - t| ≤ 1/64`. -/
private theorem abs_atH_le64 {Q t : ℝ} (hQ0 : 0 ≤ Q) (ht0 : 0 ≤ t) (hQt : |Q - t| ≤ 1 / 64) :
    |(Q - t) / (1 + Q * t)| ≤ 1 / 64 := by
  have hD : 1 ≤ 1 + Q * t := le_add_of_nonneg_right (mul_nonneg hQ0 ht0)
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + Q * t by linarith only [hD])]
  exact (div_le_self (abs_nonneg _) hD).trans hQt

/-- **The error of the core in any mode**, each hypothesis one operation. -/
theorem atKM_real {Q t T c1 c2 c3 n p dd h S m b3 a2 b2 P mP y r : ℝ}
    (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hQt : |Q - t| ≤ 1 / 64)
    (hT : |T - Real.arctan t| ≤ (1 + 1 / 64) * u * Real.arctan t)
    (hc1 : |c1 + 1 / 3| ≤ 1 / 2 ^ 54) (hc2 : |c2 - 1 / 5| ≤ 1 / 2 ^ 55)
    (hc3 : |c3 + 1 / 7| ≤ 1 / 2 ^ 55)
    (en : |n - (Q - t)| ≤ |Q - t| / 2 ^ 52 + 1 / 2 ^ 100)
    (ep : |p - Q * t| ≤ |Q * t| / 2 ^ 52 + 1 / 2 ^ 100)
    (ed : |dd - (1 + p)| ≤ |1 + p| / 2 ^ 52 + 1 / 2 ^ 100)
    (eh : |h - n / dd| ≤ |n / dd| / 2 ^ 52 + 1 / 2 ^ 100)
    (eS : |S - h * h| ≤ |h * h| / 2 ^ 52 + 1 / 2 ^ 100)
    (em : |m - h * S| ≤ |h * S| / 2 ^ 52 + 1 / 2 ^ 100)
    (eb3 : |b3 - S * c3| ≤ |S * c3| / 2 ^ 52 + 1 / 2 ^ 100)
    (ea2 : |a2 - (c2 + b3)| ≤ |c2 + b3| / 2 ^ 52 + 1 / 2 ^ 100)
    (eb2 : |b2 - S * a2| ≤ |S * a2| / 2 ^ 52 + 1 / 2 ^ 100)
    (eP : |P - (c1 + b2)| ≤ |c1 + b2| / 2 ^ 52 + 1 / 2 ^ 100)
    (emP : |mP - m * P| ≤ |m * P| / 2 ^ 52 + 1 / 2 ^ 100)
    (ey : |y - (h + mP)| ≤ |h + mP| / 2 ^ 52 + 1 / 2 ^ 100)
    (er : |r - (T + y)| ≤ |T + y| / 2 ^ 52 + 1 / 2 ^ 100) :
    |r - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 50 + 1 / 2 ^ 48 := by
  have hx0 : 0 ≤ Q * t := mul_nonneg hQ0 ht0
  have hx1 : Q * t ≤ 1 := (mul_le_mul hQ1 ht1 ht0 zero_le_one).trans_eq (one_mul 1)
  set D := 1 + Q * t with hDd
  have hD1 : 1 ≤ D := by linarith only [hx0]
  have hD2 : D ≤ 2 := by linarith only [hx1]
  -- the divisor
  rw [abs_of_nonneg hx0] at ep
  have h1p : |1 + p| ≤ 3 := by
    have := abs_le_of_sub ep
    rw [abs_of_nonneg hx0] at this
    exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [this, hx1])
  have hdd : |dd - D| ≤ 1 / 2 ^ 49 := by
    have e : dd - D = (dd - (1 + p)) + (p - Q * t) := by rw [hDd]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [ed, ep, h1p, hx1]
  -- the quotient
  set H := (Q - t) / D with hHd
  have hH : Q - t = H * D := by rw [hHd]; field_simp
  have hHa : |H| ≤ 1 / 64 := abs_atH_le64 hQ0 ht0 hQt
  have hq := quotM_real hD1 hD2 hH hdd en
  have hH0 := abs_nonneg H
  have hha : |h - H| ≤ |H| / 2 ^ 46 + 1 / 2 ^ 97 := by
    have := abs_le_of_sub hq
    have e : h - H = (h - n / dd) + (n / dd - H) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [eh, hq, this, hH0]
  have hh : |h| ≤ 1 / 63 := by have := abs_le_of_sub hha; linarith only [this, hHa, hH0]
  have ey' := atPolyM_real hh hc1 hc2 hc3 eS em eb3 ea2 eb2 eP emP ey
  -- `arctan h` against `arctan H`
  have hp : |h * H| ≤ 1 / 63 * (1 / 64) := pm hh hHa
  have hp' := neg_abs_le (h * H)
  have hat : |Real.arctan h - Real.arctan H| ≤ 2 * |h - H| := by
    refine (Mathri.Real.abs_arctan_sub_le (by linarith only [hp, hp'])).trans ?_
    rw [div_le_iff₀ (by linarith only [hp, hp'])]
    have hdd := mul_le_mul_of_nonneg_left
      (show (1 / 2 : ℝ) ≤ 1 + h * H by linarith only [hp, hp']) (abs_nonneg (h - H))
    linarith only [hdd]
  -- the table
  set A := Real.arctan Q with hAd
  set θ := Real.arctan t with hθd
  have hθ : θ = A - Real.arctan H := by
    rw [hHd, hDd, ← Mathri.Real.arctan_sub_eq (by linarith only [hx0])]; ring
  have hθ0 : 0 ≤ θ := Real.arctan_nonneg.2 ht0
  have hθ1 : θ ≤ 1 := (Real.arctan_le_self ht0).trans ht1
  have hA0 : 0 ≤ A := Real.arctan_nonneg.2 hQ0
  have hTθ : |T - θ| ≤ 1 / 2 ^ 52 := by
    rw [u_eq] at hT
    have : (1 + 1 / 64) * (1 / 9007199254740992) * θ ≤ (1 + 1 / 64) * (1 / 9007199254740992) :=
      mul_le_of_le_one_right (by norm_num) hθ1
    linarith only [hT, this]
  have e1 : T + y - A = (T - θ) + (y - Real.arctan h) + (Real.arctan h - Real.arctan H) := by
    rw [hθ]; ring
  have hTyA : |T + y - A| ≤ 1 / 2 ^ 49 := by
    rw [e1]; refine (abs_add3 _ _ _).trans ?_
    have := abs_le_of_sub hha
    linarith only [hTθ, ey', hat, hha, this, hHa, hH0]
  have hTy : |T + y| ≤ A + 1 / 2 ^ 49 := by
    have := abs_add_le A (T + y - A)
    rw [add_sub_cancel, abs_of_nonneg hA0] at this; linarith only [this, hTyA]
  have e2 : r - A = (r - (T + y)) + (T + y - A) := by ring
  rw [e2]; refine (abs_add_le _ _).trans ?_
  linarith only [er, hTy, hTyA, hA0]

end Mathri.Atan
