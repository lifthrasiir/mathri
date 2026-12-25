/-
**The kernel of the binary64 `mathri_atan2pi_p0`** (`Mathri.Atanpi.F64.P0.Atan2RowFn`) is faithful
(`kcPiF_close`), on the arguments `RowArg` of a row with an exact constant `C`: the small terms
(`kcPi_x1`) and the sum of `Mathri.Atan2.F64.P0.RowSpec`.
-/
module

public import Mathri.Atanpi.F64.P0.Atan2RowFn
public import Mathri.Atan2.F64.P0.RowSpec
import Mathri.Atanpi.F64.CR.Atan2ZKerF
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atan2.F64.CR.ZKerF
import Mathri.F64.Exact
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan2 Mathri.Atan2.Row FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The small terms on real numbers: `Z = z + R·r - g·H`, `T = f0 - fh`. -/
private theorem kcPi_x1 {κ F G z K Kl R r k ph l low x1 T : ℝ} (κ0 : 3 / 10 ≤ κ)
    (hF : 1 / 2 ^ 61 ≤ F) (hzF : |z| ≤ 35 / 10 * F) (hRr : |R * r| ≤ F / 2 ^ 47)
    (hzz : κ * |z + R * r - G| ≤ 0.35 / 2 ^ 53 * F) (bK : |K| ≤ 1 / 3) (bKl : |Kl| ≤ 1 / 2 ^ 54)
    (hK : |K + Kl - κ| ≤ 1 / 2 ^ 100) (el : |l - T| ≤ 0.016 / 2 ^ 53 * F)
    (hlow : |low - (z * Kl + l + (z * K - ph))| ≤ F / 2 ^ 71) (hlowb : |low| ≤ F / 2 ^ 42)
    (ek : |k * r - R * K * r| ≤ 1 / 9007199254740992 * |R * K * r| + 1 / 2 ^ 400)
    (ex : |x1 - (k * r + low)| ≤ 1 / 9007199254740992 * |k * r + low| + 1.001 / 2 ^ 53 * |k * r| +
      1 / 2 ^ 200) (hkb : |k * r| ≤ F / 2 ^ 47) :
    |x1 - (T + κ * G - ph)| ≤ 0.37 / 2 ^ 53 * F ∧ |x1| ≤ F / 2 ^ 40 := by
  have hx := abs_add_le (k * r) low
  have hxb := abs_le_of_sub ex
  refine ⟨?_, by linarith only [hx, hxb, hkb, hlowb, hF]⟩
  have κp : 0 < κ := by linarith only [κ0]
  have m1 : |x1 - (k * r + low)| ≤ F / 2 ^ 88 := by linarith only [ex, hx, hkb, hlowb, hF]
  have m2 : |k * r - R * K * r| ≤ F / 2 ^ 88 := by
    have h1 := pm hRr bK
    rw [show R * r * K = R * K * r by ring] at h1
    linarith only [ek, h1, hF]
  have m3 : |κ * (z + R * r - G)| ≤ 0.35 / 2 ^ 53 * F := by rwa [abs_mul, abs_of_pos κp]
  have m4 : |(K + Kl - κ) * (z + R * r)| ≤ F / 2 ^ 90 := by
    have h1 := abs_add_le z (R * r)
    have h2 := pm hK (h1.trans (add_le_add hzF hRr))
    linarith only [h2, hF]
  have m5 : |R * r * Kl| ≤ F / 2 ^ 90 := by
    have := pm hRr bKl; linarith only [this, hF]
  rw [show x1 - (T + κ * G - ph) =
    ((x1 - (k * r + low)) + (k * r - R * K * r) + (low - (z * Kl + l + (z * K - ph))) + (l - T)) +
      (κ * (z + R * r - G) + ((K + Kl - κ) * (z + R * r) - R * r * Kl)) by ring]
  have k1 := abs_add4 (x1 - (k * r + low)) (k * r - R * K * r)
    (low - (z * Kl + l + (z * K - ph))) (l - T)
  have k2 := abs_add_le (κ * (z + R * r - G)) ((K + Kl - κ) * (z + R * r) - R * r * Kl)
  have k3 := abs_sub ((K + Kl - κ) * (z + R * r)) (R * r * Kl)
  refine (abs_add_le _ _).trans ?_
  linarith only [k1, k2, k3, m1, m2, m3, m4, m5, hlow, el, hF]

/-- **The kernel of `atan2pi` is faithful.** -/
theorem kcPiF_close {F H A₀ C₀ : ℝ} {a b c t C g : Binary64}
    (A : RowArg (1 / Real.pi) F H A₀ C₀ a b c t C g) (hq : 1 / 2 ^ 58 ≤ val a / val b) {W : KcW}
    {fm : Bool} (hW : KcPoly W fm) (hC : val C = C₀) :
    Fin64 (kcPiF W fm a b c t C g) ∧ |val (kcPiF W fm a b c t C g) - F| ≤ ulp F := by
  have hF := A.F61 hq
  have hF7 := A.F4
  obtain ⟨fK, fKl, bK, bKl, hK⟩ := ap64_K
  have κ0 : 0.317 ≤ 1 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_d2]
  obtain ⟨fz, fR, fr, aR, ar, hz, hzz, hzs⟩ := kc_red A hq fm rfl rfl rfl
  obtain ⟨ffh, fL, hfL, hLF, hf7, hfF, hS, hord⟩ := kc_front A hF fm
  have hHF := A.HF
  have hH0 := A.H0
  have hκ1 := A.κ1
  have et60 := A.et60
  have aH : |val g * H| = |H| := by rw [abs_mul, A.g1, one_mul]
  have hHa := abs_nonneg H
  have hC0 := abs_nonneg C₀
  unfold kcPiF
  dsimp only
  generalize kcZ fm a b c g = z at *
  generalize d64 wOne64 / kcD fm a b c g = R at *
  generalize kcR fm a b c g = r at *
  generalize kcL fm t C g = l at *
  generalize ma fm g t C = fh at *
  have hκp : 0 < 1 / Real.pi := by linarith only [κ0]
  have hκH : 0.317 * |H| ≤ 1 / Real.pi * |H| := mul_le_mul_of_nonneg_right κ0 hHa
  have t380 : (1 : ℝ) / 2 ^ 380 ≤ 1 / 2 ^ 200 := by norm_num
  have hzb := abs_le_of_sub hz
  rw [aH] at hzb
  have hz1 : |val z| ≤ 1 / 20 := by
    have t : (6 : ℝ) / 2 ^ 53 * 0.0387 + 1 / 2 ^ 380 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [hzb, hH0, t]
  have hzF : |val z| ≤ 35 / 10 * |F| := by linarith only [hzb, hκH, hHF, t380, hF]
  -- `ph`
  obtain ⟨fph, eph, -⟩ := rn_mul fz fK hz1 bK (by norm_num)
  replace eph := weaken_η eph
  have hzK := pm (le_refl |val z|) bK
  have hzKl := pm (le_refl |val z|) bKl
  have hz0 := abs_nonneg (val z)
  have hph1 : |val (z * d64 wIPh)| ≤ 1 / 20 := by
    have := abs_le_of_sub eph; linarith only [this, hzK, hz1]
  have hphκ : |val (z * d64 wIPh) - 1 / Real.pi * val z| ≤
      2.6 / 2 ^ 53 * (1 / Real.pi * |val z|) + 1 / 2 ^ 190 := by
    rw [show val (z * d64 wIPh) - 1 / Real.pi * val z = (val (z * d64 wIPh) - val z * val (d64 wIPh)) +
      val z * (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) - val z * val (d64 wIPl) by ring]
    have k1 := abs_sub ((val (z * d64 wIPh) - val z * val (d64 wIPh)) +
      val z * (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi)) (val z * val (d64 wIPl))
    have k2 := abs_add_le (val (z * d64 wIPh) - val z * val (d64 wIPh))
      (val z * (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi))
    have k3 := pm (le_refl |val z|) hK
    have k4 := mul_le_mul_of_nonneg_right κ0 hz0
    -- `K ≤ κ + 2^-54 + 2^-100`
    have k5 : |val z * val (d64 wIPh)| ≤ 1 / Real.pi * |val z| + |val z| / 2 ^ 53 := by
      have h1 := abs_add_le (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) (1 / Real.pi)
      have h2 := abs_sub (val (d64 wIPh) + val (d64 wIPl)) (val (d64 wIPl))
      rw [sub_add_cancel, abs_of_pos hκp] at h1
      rw [add_sub_cancel_right] at h2
      have h3 : |val (d64 wIPh)| ≤ 1 / Real.pi + 1 / 2 ^ 53 := by linarith only [h1, h2, hK, bKl]
      have := pm (le_refl |val z|) h3
      linarith only [this]
    linarith only [k1, k2, k3, k4, k5, eph, hzKl, hz0]
  have hplb : |val z * val (d64 wIPh) - val (z * d64 wIPh)| ≤ |F| / 2 ^ 52 := by
    rw [abs_sub_comm]; linarith only [eph, hzK, hzF, hF]
  have hzKl' : |val z * val (d64 wIPl)| ≤ |F| / 2 ^ 52 := by linarith only [hzKl, hzF, hF]
  obtain ⟨fl2, hlow, hlowb⟩ := a2pZLow_spec fm fz fph fL (hF.trans' (by norm_num))
    (hF7.trans (by norm_num)) hz1 hzF hph1 hzKl' hplb (by linarith only [hLF, abs_nonneg F]) hzs
  -- `R·K`
  have hRr : |val R * val r| ≤ |F| / 2 ^ 47 := by
    rw [show val R * val r = (val z + val R * val r - val g * H) - (val z - val g * H) by ring]
    have k1 := abs_sub (val z + val R * val r - val g * H) (val z - val g * H)
    have k2 := mul_le_mul_of_nonneg_right κ0 (abs_nonneg (val z + val R * val r - val g * H))
    linarith only [k1, k2, hzz, hz, hκH, hHF, t380, hF]
  obtain ⟨fk, ek⟩ := z2_mul_wide fR fK (r := r) aR bK ar
  have hkb : |val (R * d64 wIPh) * val r| ≤ |F| / 2 ^ 47 := by
    have h1 := pm hRr bK
    rw [show val R * val r * val (d64 wIPh) = val R * val (d64 wIPh) * val r by ring] at h1
    have h2 := abs_le_of_sub ek
    have t : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 := by norm_num
    linarith only [h1, h2, hF, t]
  obtain ⟨fx, ex⟩ := z2_ma_wide fm fk fr fl2 (hkb.trans (by linarith only [hF7])) (by
    have := abs_add_le (val (R * d64 wIPh) * val r) (val (a2pZLow fm z (z * d64 wIPh) l))
    linarith only [this, hkb, hlowb, hF7])
  have el : |val l - (C₀ + val g * (1 / Real.pi * A₀) - val fh)| ≤ 0.016 / 2 ^ 53 * |F| := by
    rw [show val l - (C₀ + val g * (1 / Real.pi * A₀) - val fh) =
      val g * (val t - 1 / Real.pi * A₀) by rw [← hC]; linear_combination hfL, abs_mul, A.g1, one_mul]
    linarith only [et60, hS, hC0, A.t0, abs_nonneg F]
  obtain ⟨hx, hxs⟩ := kcPi_x1 (by linarith only [κ0]) hF hzF hRr hzz bK bKl hK el hlow hlowb ek ex hkb
  exact kc_end A hF hW ffh fz fph fx hf7 hfF hord hz hphκ hx hxs

end Mathri.Atanpi
