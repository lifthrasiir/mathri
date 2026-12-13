/-
The error of the table branch of the binary64 `atan` core (`Mathri.Atan.a64KerB`) on real
numbers (`a64B_real`), from `a64_red`, `a64_poly7` and `a64_Hbound`: about `10.9·2^-60·arctan q`
in all, within `2^-56·arctan q`.
-/
module

public import Mathri.Atan.F64.P0.CoreB
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- **The error of the table branch**, on real numbers. -/
theorem a64B_real {Q l t Th Tl h y L : ℝ} (hQ0 : 129 / 2048 ≤ Q) (hQ1 : Q ≤ 1)
    (hl : |l| ≤ Q / 2 ^ 50) (hQt : |Q - t| ≤ Q / 2 ^ 7) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hTab : |Th + Tl - Real.arctan t| ≤ Real.arctan t / 2 ^ 100) (hTl : |Tl| ≤ Th / 2 ^ 52)
    (hh : |h - (Q - t + l) / (1 + (Q + l) * t)| ≤
      8 / 2 ^ 53 * |(Q - t + l) / (1 + (Q + l) * t)| + 1 / 2 ^ 197)
    (hy : |y - Real.arctan h| ≤ 3 / 2 * (1 / 2 ^ 53) * |h| + 1 / 2 ^ 198)
    (eL : |L - (Tl + y)| ≤ u * |Tl + y| + η) :
    |Th + L - Real.arctan (Q + l)| ≤ Real.arctan (Q + l) / 2 ^ 56 ∧ |L| ≤ Q / 2 ^ 6 ∧
      Th ≤ 4 / 5 := by
  obtain ⟨hHA, hHQ⟩ := a64_Hbound hQ0 hl hQt
  replace eL := weaken_η eL
  obtain ⟨hl1, hl2⟩ := abs_le.1 hl
  have hq0 : 0 < Q + l := by linarith only [hQ0, hl1]
  have hsub := Mathri.Real.arctan_sub_eq (q := Q + l) (t := t) (by nlinarith only [hq0, ht0])
  rw [show Q + l - t = Q - t + l by ring] at hsub
  set H := (Q - t + l) / (1 + (Q + l) * t) with hHd
  set A := Real.arctan (Q + l) with hAd
  set θ := Real.arctan t with hθd
  -- `θ ≤ π/4 < 0.79`, `Th ≤ 4/5`
  have hθ0 : 0 ≤ θ := Real.arctan_nonneg.2 ht0.le
  have hθ1 : θ ≤ 79 / 100 := by
    have := Mathri.Real.arctan_le_pi_div_four ht1
    have := Real.pi_lt_d2
    linarith
  obtain ⟨hT1, hT2⟩ := abs_le.1 hTab
  obtain ⟨hTl1, hTl2⟩ := abs_le.1 hTl
  have hTh : Th ≤ 4 / 5 := by linarith only [hT2, hTl1, hθ0, hθ1]
  have hTla : |Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh]
  -- `A ≥ 1/40`
  have hA : 1 / 40 ≤ A := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hq0.le)
    rw [le_div_iff₀ (by positivity)]
    have : Q + l ≤ 2 := by linarith only [hQ1, hl2]
    nlinarith only [this, hq0, hQ0, hl1]
  -- `h`, `y`
  have hHa := abs_nonneg H
  have hha : |h| ≤ |H| * (1 + 8 / 2 ^ 53) + 1 / 2 ^ 197 := by
    have := abs_le_of_sub hh; linarith only [this]
  have hH1 : |H| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 49 := by linarith only [hHQ, hQ1, hQ0]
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
  constructor
  · have e : Th + L - A = (L - (Tl + y)) + (Th + Tl - θ) + (y - Real.arctan h) +
        (Real.arctan h - Real.arctan H) := by rw [hθA]; ring
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    linarith only [eL, hTyl, hTla, hya, hTab, hθ1, hy, hat, hh, hha, hHA, hA, hHa]
  constructor
  · have := abs_le_of_sub eL
    linarith only [this, hTyl, hTla, hya, hha, hHQ, hQ0]
  · exact hTh

end Mathri.Atan
