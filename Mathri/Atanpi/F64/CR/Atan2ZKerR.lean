/-
The small terms of the kernel of the two-stage binary64 `atan2pi` (`Mathri.Atanpi.atan2piZK`) on real
numbers, against `F = |f|`: the product `ph ≈ zh·K` (`kpi_ph`), its order with `fh` (`kpi_ord`), the low part `low ≈ zh·Kl + fl + (zh·K - ph)` (`kpi_low`), the product
`(R·K)·r` (`kpi_Rr`), and `x1 = RN((R·K)·r + low)`, close to `G0 + κ·H - ph` (`kpi_x1`), `κ = 1/π`.
-/
module

public import Mathri.F64.Err
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64

set_option exponentiation.threshold 2000

theorem kpi_ph {κ F H zh K Kl ph : ℝ} (κ0 : 3 / 10 ≤ κ) (κ1 : κ ≤ 1) (κ2 : κ ≤ 334 / 1000)
    (hF0 : 1 / 2 ^ 63 ≤ F) (hH : |H| ≤ 1 / 128) (hHF : κ * |H| ≤ 101 / 100 * F)
    (hHF' : |H| ≤ 34 / 10 * F) (hzb : |zh| ≤ |H| + (|H| / 2 ^ 51 + 1 / 2 ^ 390))
    (hK : |K + Kl - κ| ≤ 1 / 2 ^ 100) (bKl : |Kl| ≤ 1 / 2 ^ 54)
    (eph : |ph - zh * K| ≤ 1 / 9007199254740992 * |zh * K| + 1 / 2 ^ 200) :
    |ph| ≤ κ * |H| * (1002 / 1000) + 1 / 2 ^ 79 * |H| + 1 / 2 ^ 190 ∧ |ph| ≤ 1 / 127 ∧
      |ph| ≤ 102 / 100 * F ∧ |zh * K - ph| ≤ F / 2 ^ 52 := by
  have hHa := abs_nonneg H
  have κp : 0 < κ := by linarith only [κ0]
  have hκH : 3 / 10 * |H| ≤ κ * |H| := mul_le_mul_of_nonneg_right κ0 hHa
  have hzK : |zh * K| ≤ κ * |H| * (1001 / 1000) + 1 / 2 ^ 80 * |H| + 1 / 2 ^ 380 := by
    have k1 : |K| ≤ κ + 1 / 2 ^ 53 := by
      have h1 := abs_add_le (K + Kl - κ) κ
      have h2 := abs_sub ((K + Kl - κ) + κ) Kl
      rw [show (K + Kl - κ) + κ - Kl = K by ring] at h2
      rw [abs_of_pos κp] at h1
      linarith only [h1, h2, hK, bKl]
    have k2 := mul_le_mul k1 hzb (abs_nonneg _) (by linarith only [κ0])
    rw [abs_mul, mul_comm]
    refine k2.trans ?_
    linarith only [mul_le_mul_of_nonneg_right κ1 hHa, hκH, hHa, κ0, κ1]
  have hphb : |ph| ≤ κ * |H| * (1002 / 1000) + 1 / 2 ^ 79 * |H| + 1 / 2 ^ 190 := by
    have := abs_le_of_sub eph
    linarith only [this, hzK, hκH, hHa]
  refine ⟨hphb, ?_, by linarith only [hphb, hHF, hHF', hF0], ?_⟩
  · have := mul_le_mul_of_nonneg_right κ2 hHa
    linarith only [hphb, this, hH]
  · rw [abs_sub_comm]; linarith only [eph, hzK, hHF, hHF', hF0]

/-- The order of `fh` and `ph` that Fast2Sum asks. -/
theorem kpi_ord {κ H t c h fh ph : ℝ} (κ0 : 3 / 10 ≤ κ)
    (hh : (t = 0 ∧ h = 0) ∨ (1 / 2 ^ 15 ≤ |h| ∧ 2 * (κ * |H|) ≤ |h|))
    (hfh : (c = 0 ∧ fh = h) ∨ 7 / 10 * κ ≤ |fh|)
    (hphb : |ph| ≤ κ * |H| * (1002 / 1000) + 1 / 2 ^ 79 * |H| + 1 / 2 ^ 190) (hph1 : |ph| ≤ 1 / 127) :
    fh = 0 ∨ (1 / 2 ^ 100 ≤ |fh| ∧ |ph| ≤ |fh|) := by
  have hκH : 3 / 10 * |H| ≤ κ * |H| := mul_le_mul_of_nonneg_right κ0 (abs_nonneg H)
  rcases hfh with ⟨-, h1⟩ | h1
  · rw [h1]
    rcases hh with ⟨-, h2⟩ | ⟨h2, h3⟩
    · exact Or.inl h2
    · exact Or.inr ⟨by linarith only [h2], by linarith only [hphb, h2, h3, hκH, abs_nonneg H]⟩
  · exact Or.inr ⟨by linarith only [h1, κ0], by linarith only [hph1, h1, κ0]⟩

/-- `fh` against `F`. -/
theorem kpi_fh {κ f H G0 fh fl : ℝ} (κ0 : 3 / 10 ≤ κ) (hF0 : 1 / 2 ^ 63 ≤ |f|)
    (hf : f = G0 + κ * Real.arctan H) (hHF : κ * |H| ≤ 101 / 100 * |f|) (bfl : |fl| ≤ |f| / 2 ^ 44)
    (efl : |fl - (G0 - fh)| ≤ |f| / 2 ^ 84) : |fh| ≤ 10 * |f| := by
  have κp : 0 < κ := by linarith only [κ0]
  have k1 : |κ * Real.arctan H| ≤ κ * |H| := by
    rw [abs_mul, abs_of_pos κp]
    exact mul_le_mul_of_nonneg_left (Mathri.Real.abs_arctan_le H) κp.le
  have e : fh = f + -(κ * Real.arctan H) + -fl + (fl - (G0 - fh)) := by linear_combination -hf
  have k2 := abs_add4 f (-(κ * Real.arctan H)) (-fl) (fl - (G0 - fh))
  rw [← e, abs_neg, abs_neg] at k2
  linarith only [k2, k1, hHF, bfl, efl, hF0]

theorem kpi_low {F zh K Kl fl ph l0 pl low : ℝ} (hF0 : 1 / 2 ^ 63 ≤ F) (hzKl : |zh * Kl| ≤ F / 2 ^ 52)
    (hplb : |zh * K - ph| ≤ F / 2 ^ 52) (bfl : |fl| ≤ F / 2 ^ 44)
    (e0 : |l0 - (zh * Kl + fl)| ≤ 1 / 9007199254740992 * |zh * Kl + fl| +
      1.001 / 2 ^ 53 * |zh * Kl| + 1 / 2 ^ 200)
    (epl : |pl - (zh * K - ph)| ≤ F / 2 ^ 72)
    (el : |low - (l0 + pl)| ≤ 1 / 9007199254740992 * |l0 + pl| + 1 / 2 ^ 200) :
    |low - (zh * Kl + fl + (zh * K - ph))| ≤ F / 2 ^ 71 ∧ |low| ≤ F / 2 ^ 42 := by
  have h1 := abs_add_le (zh * Kl) fl
  have h2 := abs_le_of_sub e0
  have h3 := abs_le_of_sub epl
  have h4 := abs_add_le l0 pl
  have h5 := abs_le_of_sub el
  refine ⟨?_, by linarith only [h1, h2, h3, h4, h5, hzKl, hplb, bfl, hF0]⟩
  rw [show low - (zh * Kl + fl + (zh * K - ph)) =
    (low - (l0 + pl)) + (l0 - (zh * Kl + fl)) + (pl - (zh * K - ph)) by ring]
  have k := abs_add_three (low - (l0 + pl)) (l0 - (zh * Kl + fl)) (pl - (zh * K - ph))
  linarith only [k, el, e0, epl, h1, h2, h3, h4, hzKl, hplb, bfl, hF0]

theorem kpi_Rr {F K R r k : ℝ} (hF0 : 1 / 2 ^ 63 ≤ F) (bK : |K| ≤ 1 / 3) (hRr : |R * r| ≤ F / 2 ^ 46)
    (ek : |k * r - R * K * r| ≤ 1 / 9007199254740992 * |R * K * r| + 1 / 2 ^ 400) :
    |k * r| ≤ F / 2 ^ 45 := by
  have h1 := pm hRr bK
  rw [show R * r * K = R * K * r by ring] at h1
  have h2 := abs_le_of_sub ek
  linarith only [h1, h2, hF0]

theorem kpi_x1 {κ F H Q zh K Kl R r k ph fl low x1 G0 : ℝ} (κ0 : 3 / 10 ≤ κ) (κ3 : κ ≤ 334 / 1000)
    (hF0 : 1 / 2 ^ 63 ≤ F) (hHF : |H| ≤ 34 / 10 * F) (hQF : Q ≤ 7 * F) (hzF : |zh| ≤ 35 / 10 * F)
    (hRr : |R * r| ≤ F / 2 ^ 46)
    (hzz : |zh + R * r - H| ≤ |H| / 2 ^ 70 + Q / 2 ^ 76 + 1 / 2 ^ 379) (bK : |K| ≤ 1 / 3)
    (bKl : |Kl| ≤ 1 / 2 ^ 54) (hK : |K + Kl - κ| ≤ 1 / 2 ^ 100) (efl : |fl - G0| ≤ F / 2 ^ 84)
    (hlow : |low - (zh * Kl + fl + (zh * K - ph))| ≤ F / 2 ^ 71) (hlowb : |low| ≤ F / 2 ^ 42)
    (hkb : |k * r| ≤ F / 2 ^ 45)
    (ek : |k * r - R * K * r| ≤ 1 / 9007199254740992 * |R * K * r| + 1 / 2 ^ 400)
    (ex : |x1 - (k * r + low)| ≤ 1 / 9007199254740992 * |k * r + low| +
      1.001 / 2 ^ 53 * |k * r| + 1 / 2 ^ 200) :
    |x1 - (G0 + κ * H - ph)| ≤ F / 2 ^ 69 ∧ |x1| ≤ F / 2 ^ 40 := by
  have hx := abs_add_le (k * r) low
  have hxb := abs_le_of_sub ex
  refine ⟨?_, by linarith only [hx, hxb, hkb, hlowb, hF0]⟩
  have κp : 0 < κ := by linarith only [κ0]
  have m1 : |x1 - (k * r + low)| ≤ F / 2 ^ 88 := by linarith only [ex, hx, hkb, hlowb, hF0]
  have m2 : |k * r - R * K * r| ≤ F / 2 ^ 88 := by
    have h1 := pm hRr bK
    rw [show R * r * K = R * K * r by ring] at h1
    linarith only [ek, h1, hF0]
  have m3 : |κ * (zh + R * r - H)| ≤ 6 / 5 * F / 2 ^ 70 := by
    have h1 := pm (abs_of_pos κp).le hzz
    have h2 := mul_le_mul_of_nonneg_right κ3 ((abs_nonneg _).trans hzz)
    linarith only [h1, h2, hHF, hQF, hF0]
  have m4 : |(K + Kl - κ) * (zh + R * r)| ≤ F / 2 ^ 90 := by
    have h1 := abs_add_le zh (R * r)
    have h2 := pm hK (h1.trans (add_le_add hzF hRr))
    linarith only [h2, hF0]
  have m5 : |R * r * Kl| ≤ F / 2 ^ 90 := by
    have := pm hRr bKl; linarith only [this, hF0]
  rw [show x1 - (G0 + κ * H - ph) =
    ((x1 - (k * r + low)) + (k * r - R * K * r) + (low - (zh * Kl + fl + (zh * K - ph))) + (fl - G0)) +
      (κ * (zh + R * r - H) + ((K + Kl - κ) * (zh + R * r) - R * r * Kl)) by ring]
  have k1 := abs_add4 (x1 - (k * r + low)) (k * r - R * K * r)
    (low - (zh * Kl + fl + (zh * K - ph))) (fl - G0)
  have k2 := abs_add_le (κ * (zh + R * r - H)) ((K + Kl - κ) * (zh + R * r) - R * r * Kl)
  have k3 := abs_sub ((K + Kl - κ) * (zh + R * r)) (R * r * Kl)
  refine (abs_add_le _ _).trans ?_
  linarith only [k1, k2, k3, m1, m2, m3, m4, m5, hlow, efl, hF0]

end Mathri.Atanpi
