/-
The error of the binary32 `atan` core (`Mathri.Atan.atKF`), on real numbers.

With `Q ∈ [0, 1]`, `t = i/64` within `1/128` of `Q`, the exact difference `n = Q - t`, and each
other operation of the core rounded once (each hypothesis below is one operation, within
`u·|exact| + η`), the result `r` is within `7·u·arctan Q` of `arctan Q` (`atK_real`).

The budget, with `A = arctan Q`, `H = (Q - t)/(1 + Q·t)` and `θ = arctan t = A - arctan H`
(`Mathri.Real.arctan_sub_eq`):

* `d = RN(1 + RN(Q·t))` is within `u·(1 + 2Q·t)` of `D = 1 + Q·t`, so `h = RN(n/d)` is within
  `(5/2)·u·|H|` of `H` (`(1 + 2Q·t)/(1 + Q·t) ≤ 3/2`);
* the polynomial: the last addition `u·|h|`, the correction term `(h·S)·P` (at most `2^-14·|h|`)
  a few `u` of itself, the truncation of the series `|h|^9/(1 - h²)` and the coefficients against
  `-1/3`, `1/5`, `-1/7`: together within `(9/8)·u·|h|` of `arctan h`;
* the table `(1 + 1/64)·u·θ`, and the last addition `u·|T + y|`;
* `|H| ≤ (1 + 2^-13)·A` (for `i = 0`, `H = Q` and `A ≥ Q/(1 + Q²)`; otherwise `|H| ≤ 1/128 ≤
  (1 + 2^-13)·arctan(1/128) ≤ (1 + 2^-13)·A`), and `θ ≤ A + |H|`.

In all, `2.02·u·A + 4.65·u·|H| ≤ 6.7·u·A`.
-/
module

public import Mathri.Real.Atan
public import Mathri.Sin.F32.CR.Kernel

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin

theorem abs_add3 (a b c : ℝ) : |a + b + c| ≤ |a| + |b| + |c| := by
  have h1 := abs_add_le (a + b) c
  have h2 := abs_add_le a b
  linarith only [h1, h2]

private theorem η_nonneg : 0 ≤ η := by positivity

/-- `|H| ≤ 1/128`. -/
private theorem abs_atH_le {Q t : ℝ} (hQ0 : 0 ≤ Q) (ht0 : 0 ≤ t) (hQt : |Q - t| ≤ 1 / 128) :
    |(Q - t) / (1 + Q * t)| ≤ 1 / 128 := by
  have hD : 1 ≤ 1 + Q * t := le_add_of_nonneg_right (mul_nonneg hQ0 ht0)
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 1 + Q * t by linarith only [hD])]
  exact (div_le_self (abs_nonneg _) hD).trans hQt

/-- `d = RN(1 + RN(Q·t))` and `h = RN((Q - t)/d)`: `h` is within `(5/2)·u·|H| + η` of `H`. -/
private theorem atRed_real {Q t p d h : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ep : |p - Q * t| ≤ u * |Q * t| + η)
    (ed : |d - (1 + p)| ≤ u * |1 + p| + η)
    (eh : |h - (Q - t) / d| ≤ u * |(Q - t) / d| + η) :
    |h - (Q - t) / (1 + Q * t)| ≤ (5 / 2 + 1 / 2 ^ 40) * u * |(Q - t) / (1 + Q * t)| + η := by
  replace ep := weaken_η ep; replace ed := weaken_η ed
  rw [u_eq] at eh ⊢
  have hx0 : 0 ≤ Q * t := mul_nonneg hQ0 ht0
  have hx1 : Q * t ≤ 1 := (mul_le_mul hQ1 ht1 ht0 zero_le_one).trans_eq (one_mul 1)
  set x := Q * t with hx
  set n := Q - t with hn
  rw [abs_of_nonneg hx0] at ep
  have h1p : |1 + p| ≤ 1 + x + (1 / 9007199254740992 * x + 1 / 2 ^ 200) := by
    have e1 : |(1 + p) - (1 + x)| ≤ 1 / 9007199254740992 * x + 1 / 2 ^ 200 := by
      rw [show (1 + p) - (1 + x) = p - x by ring]; exact ep
    have := abs_le_of_sub e1
    rwa [abs_of_nonneg (show (0 : ℝ) ≤ 1 + x by linarith only [hx0])] at this
  have hdD : |d - (1 + x)| ≤ 1 / 9007199254740992 * (1 + 2 * x) + 1 / 2 ^ 105 := by
    have e : d - (1 + x) = (d - (1 + p)) + (p - x) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [ed, ep, h1p, hx0, hx1]
  obtain ⟨hdl, hdr⟩ := abs_le.1 hdD
  have hd0 : 0 < d := by linarith only [hdl, hx0, hx1]
  set κ : ℝ := 3 / 2 * (1 / 9007199254740992) + 1 / 2 ^ 100 with hκ
  have hκd : |(1 + x) - d| ≤ κ * d := by
    rw [abs_sub_comm, hκ]; linarith only [hdD, hdl, hx0, hx1]
  have hD0 : 0 < 1 + x := by linarith only [hx0]
  have e : n / d - n / (1 + x) = n / (1 + x) * ((1 + x) - d) / d := by
    field_simp
  have hnd : |n / d - n / (1 + x)| ≤ κ * |n / (1 + x)| := by
    rw [e, abs_div, abs_mul, abs_of_pos hd0, div_le_iff₀ hd0]
    calc |n / (1 + x)| * |(1 + x) - d| ≤ |n / (1 + x)| * (κ * d) :=
          mul_le_mul_of_nonneg_left hκd (abs_nonneg _)
      _ = κ * |n / (1 + x)| * d := by ring
  have hnda := abs_le_of_sub hnd
  have e2 : h - n / (1 + x) = (h - n / d) + (n / d - n / (1 + x)) := by ring
  rw [e2]; refine (abs_add_le _ _).trans ?_
  have hH := abs_nonneg (n / (1 + x))
  rw [hκ] at hnd hnda
  linarith only [eh, hnd, hnda, hH]

/-- The polynomial `y = h + (h·S)·P`: within `(8/7)·u·|h| + 3η` of `arctan h`. -/
private theorem atPoly_real {h c1 c2 c3 S m b3 a2 b2 P mP y : ℝ} (hh : |h| ≤ 1 / 127)
    (hc1 : |c1 + 1 / 3| ≤ 1 / 2 ^ 54) (hc2 : |c2 - 1 / 5| ≤ 1 / 2 ^ 55)
    (hc3 : |c3 + 1 / 7| ≤ 1 / 2 ^ 55)
    (eS : |S - h * h| ≤ u * |h * h| + η)
    (em : |m - h * S| ≤ u * |h * S| + η)
    (eb3 : |b3 - S * c3| ≤ u * |S * c3| + η)
    (ea2 : |a2 - (c2 + b3)| ≤ u * |c2 + b3| + η)
    (eb2 : |b2 - S * a2| ≤ u * |S * a2| + η)
    (eP : |P - (c1 + b2)| ≤ u * |c1 + b2| + η)
    (emP : |mP - m * P| ≤ u * |m * P| + η)
    (ey : |y - (h + mP)| ≤ u * |h + mP| + η) :
    |y - Real.arctan h| ≤ 8 / 7 * u * |h| + 3 * η := by
  replace eS := weaken_η eS; replace eb3 := weaken_η eb3; replace ea2 := weaken_η ea2
  replace eb2 := weaken_η eb2; replace eP := weaken_η eP
  have hη0 := η_nonneg
  rw [u_eq] at em emP ey ⊢
  have ha := abs_nonneg h
  have hc1a : |c1| ≤ 1 / 3 + 1 / 2 ^ 54 := by
    obtain ⟨l, r⟩ := abs_le.1 hc1; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have hc2a : |c2| ≤ 1 / 5 + 1 / 2 ^ 55 := by
    obtain ⟨l, r⟩ := abs_le.1 hc2; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have hc3a : |c3| ≤ 1 / 7 + 1 / 2 ^ 55 := by
    obtain ⟨l, r⟩ := abs_le.1 hc3; exact abs_le.2 ⟨by linarith only [l], by linarith only [r]⟩
  have hs1 : |h * h| ≤ 1 / 127 * (1 / 127) := pm hh hh
  set s := h * h with hs
  have hSs : |S - s| ≤ 1 / 2 ^ 66 := by linarith only [eS, hs1]
  have hSa : |S| ≤ 1 / 16000 := by have := abs_le_of_sub hSs; linarith only [this, hs1]
  -- the coefficient `P` against `E(s) = -1/3 + s/5 - s²/7`
  have hSc3 : |S * c3| ≤ 1 / 16000 * (1 / 7 + 1 / 2 ^ 55) := pm hSa hc3a
  have hb3 : |b3| ≤ 1 / 100000 := by have := abs_le_of_sub eb3; linarith only [this, hSc3]
  have hc2b3 : |c2 + b3| ≤ 1 / 5 + 1 / 2 ^ 55 + 1 / 100000 :=
    (abs_add_le _ _).trans (by linarith only [hc2a, hb3])
  have ha2a : |a2| ≤ 21 / 100 := by have := abs_le_of_sub ea2; linarith only [this, hc2b3]
  have hSa2 : |S * a2| ≤ 1 / 16000 * (21 / 100) := pm hSa ha2a
  have hb2 : |b2| ≤ 1 / 2 ^ 16 := by have := abs_le_of_sub eb2; linarith only [this, hSa2]
  have hc1b2 : |c1 + b2| ≤ 1 / 3 + 1 / 2 ^ 54 + 1 / 2 ^ 16 :=
    (abs_add_le _ _).trans (by linarith only [hc1a, hb2])
  have hPa : |P| ≤ 34 / 100 := by have := abs_le_of_sub eP; linarith only [this, hc1b2]
  set E := -1 / 3 + s / 5 - s * s / 7 with hE
  have hPE : |P - E| ≤ 1 / 2 ^ 52 := by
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
  have hhS : |h * S| ≤ |h| * (1 / 16000) := pm le_rfl hSa
  have hm1 : |h * S - h * s| ≤ |h| * (1 / 2 ^ 66) := by rw [← mul_sub]; exact pm le_rfl hSs
  have hm : |m - h * s| ≤ 1 / 9007199254740992 * (|h| * (1 / 16000)) + η + |h| * (1 / 2 ^ 66) := by
    have e : m - h * s = (m - h * S) + (h * S - h * s) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [em, hhS, hm1]
  have hhs : |h * s| ≤ |h| * (1 / 127 * (1 / 127)) := pm le_rfl hs1
  have hma : |m| ≤ |h| * (1 / 16000) + η := by
    have := abs_le_of_sub hm; linarith only [this, hhs, ha]
  -- `mP ≈ h·s·E`
  have hmP1 : |m * P| ≤ (|h| * (1 / 16000) + η) * (34 / 100) := pm hma hPa
  have hmP2 := pm hm hPa
  have hmP3 : |h * s * (P - E)| ≤ |h| * (1 / 127 * (1 / 127)) * (1 / 2 ^ 52) := pm hhs hPE
  have hmPE : |mP - h * s * E| ≤ |h| / 2 ^ 64 + 3 / 2 * η := by
    have e : mP - h * s * E = (mP - m * P) + (m - h * s) * P + h * s * (P - E) := by ring
    rw [e]; refine (abs_add3 _ _ _).trans ?_
    linarith only [emP, hmP1, hmP2, hmP3, ha, hη0]
  have hmPa : |mP| ≤ |h| / 2 ^ 14 + 2 * η := by
    have := abs_le_of_sub emP; linarith only [this, hmP1, ha, hη0]
  have hhmP : |h + mP| ≤ |h| + (|h| / 2 ^ 14 + 2 * η) :=
    (abs_add_le _ _).trans (by linarith only [hmPa])
  -- the series
  have hser := Mathri.Real.atan_series7 (h := h) (by linarith only [hh])
  rw [abs_sub_comm] at hser
  have hh2 : h ^ 2 ≤ (1 / 127) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ ha hh 2
  have htail : |h| * (h ^ 2) ^ 4 / (1 - h ^ 2) ≤ |h| * (2 / 15 * (1 / 9007199254740992)) := by
    calc |h| * (h ^ 2) ^ 4 / (1 - h ^ 2) ≤ |h| * ((1 / 127) ^ 2) ^ 4 / (1 - (1 / 127) ^ 2) := by
          gcongr
      _ = |h| * (((1 / 127) ^ 2) ^ 4 / (1 - (1 / 127) ^ 2)) := by ring
      _ ≤ |h| * (2 / 15 * (1 / 9007199254740992)) := by gcongr; norm_num
  have e : y - Real.arctan h = (y - (h + mP)) + (mP - h * s * E) +
      ((h - h ^ 3 / 3 + h ^ 5 / 5 - h ^ 7 / 7) - Real.arctan h) := by rw [hE, hs]; ring
  rw [e]; refine (abs_add3 _ _ _).trans ?_
  linarith only [ey, hhmP, hmPE, hser, htail, ha, hη0]

/-- `|H| ≤ (1 + 2^-13)·arctan Q`, with `t = 0` or `Q ≥ 1/128`. -/
private theorem atH_le {Q t : ℝ} (hQ0 : 0 < Q) (ht0 : 0 ≤ t) (hQt : |Q - t| ≤ 1 / 128)
    (hti : t = 0 ∨ 1 / 128 ≤ Q) :
    |(Q - t) / (1 + Q * t)| ≤ (1 + 1 / 2 ^ 13) * Real.arctan Q := by
  rcases hti with rfl | hQ
  · simp only [sub_zero, mul_zero, add_zero, div_one] at hQt ⊢
    rw [abs_of_pos hQ0] at hQt ⊢
    have hA := Mathri.Real.div_one_add_sq_le_arctan hQ0.le
    have hQ2 : Q ^ 2 ≤ (1 / 128) ^ 2 := pow_le_pow_left₀ hQ0.le hQt 2
    have h3 := mul_le_mul_of_nonneg_left hQ2 hQ0.le
    have h4 : Q ≤ (1 + 1 / 2 ^ 13) * (Q / (1 + Q ^ 2)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith only [h3, hQ0]
    exact h4.trans (mul_le_mul_of_nonneg_left hA (by norm_num))
  · have h0 := (abs_atH_le hQ0.le ht0 hQt)
    have h1 := Mathri.Real.div_one_add_sq_le_arctan (x := 1 / 128) (by norm_num)
    have h2 : Real.arctan (1 / 128) ≤ Real.arctan Q := Real.arctan_strictMono.monotone hQ
    have e : (1 / 128 : ℝ) / (1 + (1 / 128) ^ 2) = 128 / 16385 := by norm_num
    rw [e] at h1
    linarith only [h0, h1, h2]


/-- **The error of the core**, each hypothesis one operation. -/
theorem atK_real {Q t T c1 c2 c3 p d h S m b3 a2 b2 P mP y r : ℝ}
    (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) (hQη : η ≤ Q / 2 ^ 800)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hQt : |Q - t| ≤ 1 / 128) (hti : t = 0 ∨ 1 / 128 ≤ Q)
    (hT : |T - Real.arctan t| ≤ (1 + 1 / 64) * u * Real.arctan t)
    (hc1 : |c1 + 1 / 3| ≤ 1 / 2 ^ 54) (hc2 : |c2 - 1 / 5| ≤ 1 / 2 ^ 55)
    (hc3 : |c3 + 1 / 7| ≤ 1 / 2 ^ 55)
    (ep : |p - Q * t| ≤ u * |Q * t| + η)
    (ed : |d - (1 + p)| ≤ u * |1 + p| + η)
    (eh : |h - (Q - t) / d| ≤ u * |(Q - t) / d| + η)
    (eS : |S - h * h| ≤ u * |h * h| + η)
    (em : |m - h * S| ≤ u * |h * S| + η)
    (eb3 : |b3 - S * c3| ≤ u * |S * c3| + η)
    (ea2 : |a2 - (c2 + b3)| ≤ u * |c2 + b3| + η)
    (eb2 : |b2 - S * a2| ≤ u * |S * a2| + η)
    (eP : |P - (c1 + b2)| ≤ u * |c1 + b2| + η)
    (emP : |mP - m * P| ≤ u * |m * P| + η)
    (ey : |y - (h + mP)| ≤ u * |h + mP| + η)
    (er : |r - (T + y)| ≤ u * |T + y| + η) :
    |r - Real.arctan Q| ≤ 7 * u * Real.arctan Q := by
  have hx0 : 0 ≤ Q * t := mul_nonneg hQ0.le ht0
  have hθ : Real.arctan t = Real.arctan Q - Real.arctan ((Q - t) / (1 + Q * t)) := by
    rw [← Mathri.Real.arctan_sub_eq (by linarith only [hx0])]; ring
  have hHa := abs_atH_le hQ0.le ht0 hQt
  have hHA := atH_le hQ0 ht0 hQt hti
  have eh' := atRed_real hQ0.le hQ1 ht0 ht1 ep ed eh
  have hθ0 : 0 ≤ Real.arctan t := Real.arctan_nonneg.2 ht0
  have hAQ : Q / 2 ≤ Real.arctan Q := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hQ0.le)
    have : Q ^ 2 ≤ 1 := pow_le_one₀ hQ0.le hQ1
    exact div_le_div_of_nonneg_left hQ0.le (by positivity) (by linarith only [this])
  have hη0 := η_nonneg
  have hηl := η_le
  set H := (Q - t) / (1 + Q * t) with hHd
  set A := Real.arctan Q with hAd
  set θ := Real.arctan t with hθd
  rw [u_eq] at eh' hT er ⊢
  have hηA : η ≤ A / 2 ^ 799 := by linarith only [hQη, hAQ]
  have hH0 := abs_nonneg H
  have hh : |h| ≤ 1 / 127 := by
    have := abs_le_of_sub eh'; linarith only [this, hHa, hηl, hH0]
  have ey' := atPoly_real hh hc1 hc2 hc3 eS em eb3 ea2 eb2 eP emP ey
  rw [u_eq] at ey'
  have hp : |h * H| ≤ 1 / 127 * (1 / 128) := pm hh hHa
  have hp' := neg_abs_le (h * H)
  have hat : |Real.arctan h - Real.arctan H| ≤ |h - H| * (16000 / 15999) := by
    refine (Mathri.Real.abs_arctan_sub_le (by linarith only [hp, hp'])).trans ?_
    rw [div_le_iff₀ (by linarith only [hp, hp'])]
    have hdd := mul_le_mul_of_nonneg_left
      (show (15999 / 16000 : ℝ) ≤ 1 + h * H by linarith only [hp, hp']) (abs_nonneg (h - H))
    linarith only [hdd]
  have hθle : θ ≤ A + |H| := by
    have h1 := Mathri.Real.abs_arctan_le H
    have h2 := neg_abs_le (Real.arctan H)
    linarith only [hθ, h1, h2]
  have hTθ : |T - θ| ≤ (1 + 1 / 64) * (1 / 9007199254740992) * (A + |H|) :=
    hT.trans (mul_le_mul_of_nonneg_left hθle (by norm_num))
  have hha := abs_le_of_sub eh'
  have e1 : T + y - A = (T - θ) + (y - Real.arctan h) + (Real.arctan h - Real.arctan H) := by
    rw [hθ]; ring
  have hTyA : |T + y - A| ≤ |T - θ| + |y - Real.arctan h| + |Real.arctan h - Real.arctan H| := by
    rw [e1]; exact abs_add3 _ _ _
  have hA0 : 0 ≤ A := by linarith only [hAQ, hQ0]
  have hTy : |T + y| ≤ A + |T + y - A| := by
    have := abs_add_le A (T + y - A)
    rwa [add_sub_cancel, abs_of_nonneg hA0] at this
  have e2 : r - A = (r - (T + y)) + (T + y - A) := by ring
  rw [e2]; refine (abs_add_le _ _).trans ?_
  linarith only [er, hTy, hTyA, hTθ, ey', hha, hat, eh', hHA, hηA, hη0, hH0, hA0]

end Mathri.Atan
