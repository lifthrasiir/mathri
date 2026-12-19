/-
The table branch of the extended binary64 `atan_p0` core (`Mathri.Atan.a64KerXB`) on real numbers,
for `Q ≥ 129/2048` with no low part: with the table point `t` within `2^-7·Q` of `Q`,
`n = Q - t` exact and `H = (Q - t)/(1 + Q·t)` (so `arctan Q = arctan t + arctan H`):

* `h = RN(n/d)`, `d` within `3u` of `1 + Q·t` (one rounded FMA, or a product and a sum), is within
  `5u·|H|` of `H`, and `|H| ≤ 0.51·2^-7`, so `|h| ≤ 1/127` (`a64X_red`);
* with `y` within `1.5u·|h|` of `arctan h` (`Mathri.Atan.a64_poly7`) and `L = RN(Tl + y)`, `Th + L`
  is within about `8·2^-60·arctan Q` of `arctan Q`, within `2^-56·arctan Q` (`a64XB_real`).
-/
module

public import Mathri.Atan.F64.P0.CoreB
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `Q/(1 + (127/128)·Q²) ≤ 51/100` for every `Q ≥ 0`. -/
private theorem a64X_peak {Q : ℝ} (hQ : 0 ≤ Q) : Q ≤ 51 / 100 * (1 + 127 / 128 * Q ^ 2) := by
  nlinarith only [sq_nonneg (Q - 1), hQ]

/-- **The reduced argument** `h = RN(n/d)` against `H = (Q - t)/(1 + Q·t)`. -/
theorem a64X_red {Q t d h : ℝ} (hQ0 : 0 < Q) (hQt : |Q - t| ≤ Q / 2 ^ 7)
    (hd : |d - (1 + Q * t)| ≤ 3 / 2 ^ 53 * (1 + Q * t))
    (eh : |h - (Q - t) / d| ≤ u * |(Q - t) / d| + η) :
    |h - (Q - t) / (1 + Q * t)| ≤ 6 / 2 ^ 53 * |(Q - t) / (1 + Q * t)| + 1 / 2 ^ 199 ∧
      |(Q - t) / (1 + Q * t)| ≤ 51 / 100 / 2 ^ 7 ∧ |h| ≤ 1 / 127 := by
  replace eh := weaken_η eh
  obtain ⟨ht1, ht2⟩ := abs_le.1 hQt
  have ht0 : 0 < t := by linarith only [hQ0, ht2]
  have hx0 : 0 ≤ Q * t := (mul_pos hQ0 ht0).le
  set D := 1 + Q * t with hD
  have hD1 : 1 ≤ D := by linarith only [hx0]
  have hD0 : 0 < D := by linarith only [hD1]
  obtain ⟨hdl, hdr⟩ := abs_le.1 hd
  have hd0 : 0 < d := by linarith only [hdl, hD1]
  set n := Q - t with hn
  set H := n / D with hHd
  -- `|H| ≤ 0.51·2^-7`
  have hHb : |H| ≤ 51 / 100 / 2 ^ 7 := by
    rw [hHd, abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
    have htq : 127 / 128 * Q ≤ t := by linarith only [ht2]
    have hqt : 127 / 128 * Q ^ 2 ≤ Q * t := by
      have := mul_le_mul_of_nonneg_left htq hQ0.le; nlinarith only [this]
    have := a64X_peak hQ0.le
    have : Q / 2 ^ 7 ≤ 51 / 100 / 2 ^ 7 * D := by
      rw [hD]; nlinarith only [this, hqt]
    linarith only [hQt, this]
  -- `n/d` against `H`
  have e : n / d - H = H * (D - d) / d := by rw [hHd]; field_simp
  have hκ : |D - d| ≤ 3 / 2 ^ 53 * D := by rw [abs_sub_comm]; exact hd
  have hnd : |n / d - H| ≤ 4 / 2 ^ 53 * |H| := by
    rw [e, abs_div, abs_mul, abs_of_pos hd0, div_le_iff₀ hd0]
    have h1 := mul_le_mul_of_nonneg_left hκ (abs_nonneg H)
    have h2 : |H| * (3 / 2 ^ 53 * D) ≤ 4 / 2 ^ 53 * |H| * d := by
      have := abs_nonneg H; nlinarith only [this, hdl, hD1]
    linarith only [h1, h2]
  have hnda := abs_le_of_sub hnd
  have hHa := abs_nonneg H
  have hhH : |h - H| ≤ 6 / 2 ^ 53 * |H| + 1 / 2 ^ 199 := by
    rw [show h - H = (h - n / d) + (n / d - H) by ring]
    refine (abs_add_le _ _).trans ?_
    have hu2 : 1 / 9007199254740992 * (4 / 2 ^ 53 * |H|) ≤ 1 / 2 ^ 53 * |H| := by
      have := hHa; nlinarith only [this]
    linarith only [eh, hnd, hnda, hHa, hu2]
  refine ⟨hhH, hHb, ?_⟩
  have := abs_le_of_sub hhH
  linarith only [this, hHb]

/-- **The error of the table branch**, on real numbers. -/
theorem a64XB_real {Q t Th Tl h y L : ℝ} (hQ0 : 129 / 2048 ≤ Q)
    (hQt : |Q - t| ≤ Q / 2 ^ 7)
    (hTab : |Th + Tl - Real.arctan t| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ Th / 2 ^ 52)
    (hh : |h - (Q - t) / (1 + Q * t)| ≤ 6 / 2 ^ 53 * |(Q - t) / (1 + Q * t)| + 1 / 2 ^ 199)
    (hH1 : |(Q - t) / (1 + Q * t)| ≤ 51 / 100 / 2 ^ 7)
    (hy : |y - Real.arctan h| ≤ 3 / 2 * (1 / 2 ^ 53) * |h| + 1 / 2 ^ 198)
    (eL : |L - (Tl + y)| ≤ u * |Tl + y| + η) :
    |Th + L - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 56 ∧ |L| ≤ 1 / 2 ^ 6 ∧ Th ≤ 8 / 5 ∧
      1 / 17 ≤ Real.arctan Q ∧ Real.arctan Q ≤ 8 / 5 := by
  have hl0 : |(0 : ℝ)| ≤ Q / 2 ^ 50 := by rw [abs_zero]; positivity
  obtain ⟨hHA, -⟩ := a64_Hbound (t := t) hQ0 hl0 hQt
  simp only [add_zero] at hHA
  replace eL := weaken_η eL
  obtain ⟨ht1, ht2⟩ := abs_le.1 hQt
  have hq0 : 0 < Q := by linarith only [hQ0]
  have ht0 : 0 < t := by linarith only [hQ0, ht2]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q) (t := t) (by nlinarith only [hq0, ht0])
  set H := (Q - t) / (1 + Q * t) with hHd
  set A := Real.arctan Q with hAd
  set θ := Real.arctan t with hθd
  have hθ0 : 0 ≤ θ := Real.arctan_nonneg.2 ht0.le
  have hθ1 : θ ≤ 8 / 5 - 1 / 100 := by
    have := Real.arctan_lt_pi_div_two t
    have := Real.pi_lt_d2
    linarith
  have hA1 : A ≤ 8 / 5 := by
    have := Real.arctan_lt_pi_div_two Q
    have := Real.pi_lt_d2
    linarith
  obtain ⟨hT1, hT2⟩ := abs_le.1 hTab
  obtain ⟨hTl1, hTl2⟩ := abs_le.1 hTl
  have hTh : Th ≤ 8 / 5 := by linarith only [hT2, hTl1, hθ0, hθ1]
  have hTla : |Tl| ≤ 2 / 2 ^ 52 := by linarith only [hTl, hTh]
  -- `A ≥ 1/17`
  have hA : 1 / 17 ≤ A := by
    refine le_trans ?_ (Real.arctan_strictMono.monotone hQ0)
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan (by norm_num))
    norm_num
  -- `h`, `y`
  have hHa := abs_nonneg H
  have hha : |h| ≤ |H| * (1 + 6 / 2 ^ 53) + 1 / 2 ^ 199 := by
    have := abs_le_of_sub hh; linarith only [this]
  have hh1 : |h| ≤ 1 / 127 := by linarith only [hha, hH1]
  have hya : |y| ≤ |h| * (1 + 2 / 2 ^ 53) + 1 / 2 ^ 198 := by
    have h1 := abs_le_of_sub hy
    have h2 := Mathri.Real.abs_arctan_le h
    linarith only [h1, h2, abs_nonneg h]
  -- `arctan h` against `arctan H`
  have hp : |h * H| ≤ 1 / 127 * (1 / 127) := pm hh1 (hH1.trans (by norm_num))
  have hp' := neg_abs_le (h * H)
  have hat : |Real.arctan h - Real.arctan H| ≤ |h - H| * (16129 / 16128) := by
    refine (Mathri.Real.abs_arctan_sub_le (by linarith only [hp, hp'])).trans ?_
    rw [div_le_iff₀ (by linarith only [hp, hp'])]
    have hdd := mul_le_mul_of_nonneg_left
      (show (16128 / 16129 : ℝ) ≤ 1 + h * H by linarith only [hp, hp']) (abs_nonneg (h - H))
    linarith only [hdd]
  have hTyl : |Tl + y| ≤ |Tl| + |y| := abs_add_le _ _
  have hθA : θ = A - Real.arctan H := by rw [← hsub]; ring
  refine ⟨?_, ?_, hTh, hA, hA1⟩
  · have e : Th + L - A = (L - (Tl + y)) + (Th + Tl - θ) + (y - Real.arctan h) +
        (Real.arctan h - Real.arctan H) := by rw [hθA]; ring
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    linarith only [eL, hTyl, hTla, hya, hTab, hθ1, hy, hat, hh, hha, hHA, hA, hHa]
  · have := abs_le_of_sub eL
    linarith only [this, hTyl, hTla, hya, hha, hH1]

end Mathri.Atan
