/-
The polynomials of the binary64 `asinpi` and `acospi` tiers with FMA against `S(z) = arcsin(z)/(π·z)`:
the generated `Mathri.Atanpi.F64.P0.AsinPoly.pe` satisfies `ArcGOK` (`p0_gok`), and
`Mathri.Atanpi.F64.P26.AsinPoly.pe` satisfies `ArcFOK` (`p26_fok`). The errors are those of the
evaluation, of the coefficients rounded after the product by `1/π`, of `w` against `z²` (the
polynomial is Lipschitz) and of the approximation of `arcsin`, which `asin_p0` and `asin_p26` prove.
-/
module

public import Mathri.Atanpi.F64.ArcKer
public import Mathri.Atanpi.F64.P0.AsinPoly
public import Mathri.Atanpi.F64.P26.AsinPoly
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.Mul
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.P0.SqApprox
import Mathri.Atan.F64.P0.SqCore
import Mathri.Atan.F64.P26.AsinPoly
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.Sinh FloatLib.Floats

set_option exponentiation.threshold 2000

/-- **The error on real numbers**: `x ≈ h + v·T`, `T ≈ piQ·P(v)`, `k + h ≈ 1/π`, `v ≈ z²`,
`z + z³·P(z²) ≈ arcsin z`. -/
private theorem arc_poly {x k h v T Pv PZ z ω EP ND EH ε : ℝ} (z0 : 0 < z) (z1 : z ≤ 1 / 2)
    (v0 : 0 ≤ v) (v1 : v ≤ 1 / 4) (hω : 0 ≤ ω) (hv : |v - z * z| ≤ ω * (1 / 2 ^ 55 + 1 / 2 ^ 200))
    (he : |x - (h + v * T)| ≤ EP) (hn : |T - piQ * Pv| ≤ ND)
    (hL : |v * Pv - z * z * PZ| ≤ 1 / 4 * |v - z * z|) (hP : |PZ| ≤ 1 / 5)
    (hh : |k + h - 1 / Real.pi| ≤ EH) (ha : |Real.arcsin z - (z + z ^ 3 * PZ)| ≤ ε * z) :
    |k + x - arcS z| ≤ (EP + ND / 4 + EH + 319 / 1000 * ε + 1 / 2 ^ 120) + ω * (1 / 2 ^ 58) := by
  obtain ⟨-, i0, i1⟩ := ip_close
  have hq := piQ_near
  have hq1 : |(piQ : ℝ)| ≤ 32 / 100 := by
    have := abs_le_of_sub hq
    rw [abs_of_pos (by linarith only [i0] : 0 < 1 / Real.pi)] at this; linarith only [this, i1]
  have hzz : z * z ≤ 1 / 2 * (1 / 2) := mul_le_mul z1 z1 z0.le (by norm_num)
  have hzz0 : 0 ≤ z * z := mul_self_nonneg z
  have e : k + x - arcS z = (x - (h + v * T)) + v * (T - piQ * Pv) + piQ * (v * Pv - z * z * PZ) +
      (piQ - 1 / Real.pi) * (z * z * PZ) + ((k + h - 1 / Real.pi) -
      1 / Real.pi * ((Real.arcsin z - (z + z ^ 3 * PZ)) / z)) := by
    unfold arcS; field_simp; ring
  have k1 : |v * (T - piQ * Pv)| ≤ 1 / 4 * ND := pm (by rw [abs_of_nonneg v0]; exact v1) hn
  have k2 := pm hq1 hL
  have k3 : |(piQ - 1 / Real.pi) * (z * z * PZ)| ≤ 1 / 2 ^ 120 * (1 / 4 * (1 / 5)) :=
    pm hq (pm (by rw [abs_of_nonneg hzz0]; linarith only [hzz]) hP)
  have k4 : |1 / Real.pi * ((Real.arcsin z - (z + z ^ 3 * PZ)) / z)| ≤ 319 / 1000 * ε :=
    pm (by rw [abs_of_pos (by linarith only [i0])]; exact i1)
      (by rw [abs_div, abs_of_pos z0, div_le_iff₀ z0]; exact ha)
  have t1 := abs_add4 (x - (h + v * T)) (v * (T - piQ * Pv)) (piQ * (v * Pv - z * z * PZ))
    ((piQ - 1 / Real.pi) * (z * z * PZ))
  have t2 := abs_sub (k + h - 1 / Real.pi) (1 / Real.pi * ((Real.arcsin z - (z + z ^ 3 * PZ)) / z))
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [t1, t2, k1, k2, k3, k4, he, hh, hv, hω]

section P0
open Mathri.Atanpi.F64.P0 Mathri.Atan.F64.P0.SqData

private theorem sq_lip4 {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 4) (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 4) :
    |x * hb sqP x - y * hb sqP y| ≤ 1 / 4 * |x - y| := by
  have h := hb_lip (0 :: sqP) (b := 1 / 4) hx0 (by norm_num; exact hx1) hy0 (by norm_num; exact hy1)
  have : hbLip (0 :: sqP) (1 / 4) ≤ 1 / 4 := by decide +kernel
  simp only [hb, Rat.cast_zero, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  exact ((Rat.cast_le (K := ℝ)).2 this).trans (by norm_num)

/-- **The polynomial of `_p0` and `_p2`**: within `0.7·2^-56` of `S(z) - RN(1/π)`. -/
theorem p0_gok : ArcGOK AsinPoly.pe (693 / 1000 / 2 ^ 56) (1 / 2 ^ 58) := by
  intro w z ω hw
  have hzz : z * z ≤ 1 / 2 * (1 / 2) := mul_le_mul hw.z1 hw.z1 hw.z0.le (by norm_num)
  have hzz0 : 0 ≤ z * z := mul_self_nonneg z
  obtain ⟨fg, eg⟩ := AsinPoly.pe_err hw.fw hw.w0 hw.w1
  have hn := AsinPoly.near hw.w0 hw.w1
  have hPv := sqP_le hw.w0 hw.w1
  have hPZ := sqP_le hzz0 (by linarith only [hzz])
  have hap := sq_approx (z := z) (by rw [abs_of_pos hw.z0]; exact hw.z1)
  rw [abs_of_pos hw.z0, sq] at hap
  obtain ⟨-, -, -, bKl, hK⟩ := ap64_K
  have vL : val (d64 wIPl) = ((-3193047846271019 / 2 ^ 107 : ℚ) : ℝ) :=
    (of_decodes (w := wIPl) (q := -3193047846271019 / 2 ^ 107) (by decide +kernel)).2
  have eL : hb AsinPoly.csL (val w) = val (d64 wIPl) + val w * hb AsinPoly.csT (val w) := by
    rw [vL]; rfl
  rw [eL] at eg
  refine ⟨fg, ?_, ?_⟩
  · have hq1 : |(piQ : ℝ)| ≤ 32 / 100 := by
      have := abs_le_of_sub piQ_near
      obtain ⟨-, i0, i1⟩ := ip_close
      rw [abs_of_pos (by linarith only [i0] : 0 < 1 / Real.pi)] at this; linarith only [this, i1]
    have k1 := pm hq1 hPv
    have k2 := abs_le_of_sub hn
    have k3 : |val w * hb AsinPoly.csT (val w)| ≤ 1 / 4 * (32 / 100 * (19 / 100) + 5777795 / 2 ^ 82) :=
      pm (by rw [abs_of_nonneg hw.w0]; exact hw.w1) (k2.trans (by linarith only [k1]))
    have k4 := abs_add_le (val (d64 wIPl)) (val w * hb AsinPoly.csT (val w))
    have k5 := abs_le_of_sub eg
    linarith only [k3, k4, k5, bKl]
  · refine (arc_poly (EH := 1 / 2 ^ 100) hw.z0 hw.z1 hw.w0 hw.w1 hw.ω0 hw.hw eg hn
      (sq_lip4 hw.w0 hw.w1 hzz0 (by linarith only [hzz])) (hPZ.trans (by norm_num)) hK hap).trans ?_
    norm_num

end P0

section P26
open Mathri.Atanpi.F64.P26

/-- **The polynomial of `_p26`**: within `0.32·2^-27.6` of `S(z)`. -/
theorem p26_fok : ArcFOK AsinPoly.pe (451 / 1000 / 2 ^ 28) (1 / 2 ^ 58) := by
  intro w z ω hw
  have hzz : z * z ≤ 1 / 2 * (1 / 2) := mul_le_mul hw.z1 hw.z1 hw.z0.le (by norm_num)
  have hzz0 : 0 ≤ z * z := mul_self_nonneg z
  obtain ⟨fg, eg⟩ := AsinPoly.pe_err hw.fw hw.w0 hw.w1
  have hn := AsinPoly.near hw.w0 hw.w1
  obtain ⟨hap, hlip, -, hP, -⟩ := Mathri.Atan.F64.P26.AsinPoly.ok
  have hPv := hP _ hw.w0 hw.w1
  have hPZ := hP _ hzz0 (by linarith only [hzz])
  have hap := hap z hw.z0.le hw.z1
  rw [sq] at hap
  have hl := hlip _ _ hw.w0 hw.w1 hzz0 (by linarith only [hzz])
  obtain ⟨-, vK⟩ := ipH_word
  obtain ⟨-, -, bK, bKl, hK⟩ := ap64_K
  have eL : hb AsinPoly.csL (val w) = val (d64 wIPh) + val w * hb AsinPoly.csT (val w) := by
    rw [vK]; show ((5734161139222659 / 2 ^ 54 : ℚ) : ℝ) + _ = _; push_cast; rfl
  rw [eL] at eg
  refine ⟨fg, ?_, ?_⟩
  · have hq1 : |(piQ : ℝ)| ≤ 32 / 100 := by
      have := abs_le_of_sub piQ_near
      obtain ⟨-, i0, i1⟩ := ip_close
      rw [abs_of_pos (by linarith only [i0] : 0 < 1 / Real.pi)] at this; linarith only [this, i1]
    have k1 := pm hq1 hPv
    have k2 := abs_le_of_sub hn
    have k3 : |val w * hb AsinPoly.csT (val w)| ≤ 1 / 4 * (1 / 10) :=
      pm (by rw [abs_of_nonneg hw.w0]; exact hw.w1) (k2.trans (by linarith only [k1]))
    have k4 := abs_add_le (val (d64 wIPh)) (val w * hb AsinPoly.csT (val w))
    have k5 := abs_le_of_sub eg
    linarith only [k3, k4, k5, bK]
  · have hK1 : |0 + val (d64 wIPh) - 1 / Real.pi| ≤ 1 / 2 ^ 53 := by
      rw [zero_add, show val (d64 wIPh) - 1 / Real.pi =
        (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) - val (d64 wIPl) by ring]
      have := abs_sub (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) (val (d64 wIPl))
      linarith only [this, hK, bKl]
    have := arc_poly (k := 0) hw.z0 hw.z1 hw.w0 hw.w1 hw.ω0 hw.hw eg hn
      (hl.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
      (hPZ.trans (by norm_num)) hK1 hap
    rw [zero_add] at this
    refine this.trans ?_
    norm_num

end P26

end Mathri.Atanpi
