/-
The tiers of `atanpif` in binary32 arithmetic (`Mathri.Atanpi.Fold32`) from the error `e·2^-24` of their
polynomial `G` against `arctan(t)/(π·t)` (`GOK g c0 e`): within `2^p` ulp for `4·e + 1.15 ≤ 2^p`
(`foldV_spec`, `foldS_spec`). In units of `2^-24`, for `f = arctan(a)/π`:

* `a ≤ 1`: `t = a`, the value before the last rounding is within `e·t`, and `f ≥ t/4` up to `t = 4/5`,
  from there `1/8 ≤ f ≤ 1/4` (`lo_fin`);
* `a > 1`: `t = RN(1/a)`, `f = 1/2 - arctan(1/a)/π` in `[1/4, 1/2]`: within `e + 0.33` (`hi_fin`).

`gok_of`: `GOK` from the rounding errors of `G` and its distance to the polynomial of `atan_p27`.
-/
module

public import Mathri.Atanpi.F32.FoldFn
public import Mathri.Atanpi.F32.ArcSpec
public import Mathri.Atanpi.F64.CR.ZTab
public import Mathri.Atan.F64.P27.AtanData
public import Mathri.Real.Tanh
import Mathri.Atan.F64.P27.AtanPoly
import Mathri.Atan.F64.PnAtanKer
import Mathri.Atanpi.F32.CR.Spec
import Mathri.Atanpi.F64.MulReal
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Ops
import Mathri.F32.Word
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi.Fold32

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atanpi.Arc32 (c32 oddF ofAx uu ηη big pm tri k0 kh k1)
open Mathri.Sinh (hb)

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

/-- `G` and `c0` within about `e·2^-24` of `arctan(t)/(π·t)`. -/
structure GOK (g : Binary32 → Binary32) (c0 : Nat) (e : ℝ) : Prop where
  e0 : 3 / 10 ≤ e
  e1 : e ≤ 2 ^ 17
  /-- At a rounded `t²`. -/
  at_t : ∀ (w : Binary32) (t : ℝ), Fin32 w → 0 ≤ t → t ≤ 1 → 0 ≤ val w → val w ≤ 1 →
    |val w - t * t| ≤ 1 / 2 ^ 24 + 1 / 2 ^ 100 →
    Fin32 (g w) ∧ |val (g w)| ≤ 1 ∧ |t * val (g w) - Real.arctan t / Real.pi| ≤ t * (e / 2 ^ 24)
  /-- At `0`. -/
  at_0 : Fin32 (g (c32 0 * c32 0)) ∧ |val (g (c32 0 * c32 0)) - 1 / Real.pi| ≤ (e - 12 / 100) / 2 ^ 24
  at_c : Fin32 (c32 c0) ∧ |val (c32 c0) - 1 / Real.pi| ≤ (e - 1 / 4) / 2 ^ 24

private theorem zz : Fin32 (c32 0 * c32 0) ∧ val (c32 0 * c32 0) = 0 := by
  obtain ⟨fz, vz⟩ := k0
  have fw : Fin32 (c32 0 * c32 0) := mul_fin fz fz (big (by rw [vz]; norm_num))
  refine ⟨fw, ?_⟩
  rw [mul_val fw, vz, mul_zero]
  exact roundAt_of_onGrid (by rw [← vz]; exact onGrid_val fz)

open Mathri.Atan.F64.P27 in
/-- **The polynomial** from its rounding errors `r` and its distance `E` from that of `atan_p27`. -/
theorem gok_of {g : Binary32 → Binary32} {c0 : Nat} {Q : ℝ → ℝ} {r E e : ℝ}
    (hr : ∀ w : Binary32, Fin32 w → 0 ≤ val w → val w ≤ 1 →
      Fin32 (g w) ∧ |val (g w) - Q (val w)| ≤ r / 2 ^ 24)
    (hE : ∀ v : ℝ, 0 ≤ v → v ≤ 1 → |Q v - piQ * (1 + v * hb AtanData.csL v)| ≤ E)
    (hc : Fin32 (c32 c0) ∧ val (c32 c0) = Q 0) (hr0 : 1 / 4 ≤ r) (h0 : 0 ≤ E) (e1 : e ≤ 2 ^ 17)
    (he : r + E * 2 ^ 24 + 15 / 100 ≤ e) : GOK g c0 e := by
  have hq := piQ_near
  obtain ⟨-, i0, i1⟩ := ip_close
  have hq1 : |(piQ : ℝ)| ≤ 3191 / 10000 := by
    have := tri hq (show |1 / Real.pi| ≤ 319 / 1000 by
      rw [abs_of_nonneg (by linarith only [i0])]; exact i1)
    linarith only [this]
  have hq0 : |Q 0 - 1 / Real.pi| ≤ E + 1 / 2 ^ 120 := by
    have h1 := hE 0 le_rfl zero_le_one
    rw [zero_mul, add_zero, mul_one] at h1
    exact (abs_sub_le _ _ _).trans (add_le_add h1 hq)
  refine ⟨by linarith only [hr0, h0, he], e1, fun w t fw t0 t1 w0 w1 hw => ?_, ?_, ?_⟩
  · obtain ⟨fg, eg⟩ := hr w fw w0 w1
    have d := hE _ w0 w1
    have a := AtanPoly.approx t t0 t1
    have htt0 : 0 ≤ t * t := mul_self_nonneg t
    have htt : t * t ≤ 1 := (mul_le_mul t1 t1 t0 zero_le_one).trans (by norm_num)
    have l := AtanPoly.lip _ _ w0 w1 htt0 htt
    have hP1 := AtanPoly.P_le htt0 htt
    have hP2 := AtanPoly.P_le w0 w1
    rw [show t + t ^ 3 * hb AtanData.csL (t ^ 2) = t * (1 + t * t * hb AtanData.csL (t * t)) by
      rw [pow_two]; ring] at a
    generalize hb AtanData.csL (t * t) = P1 at *
    generalize hb AtanData.csL (val w) = P2 at *
    generalize Q (val w) = q at *
    have hwa : |val w| ≤ 1 := by rwa [abs_of_nonneg w0]
    have hta : |t| ≤ t := (abs_of_nonneg t0).le
    have htta : |t * t| ≤ 1 := by rwa [abs_of_nonneg htt0]
    have z1 := pm hwa hP2
    have z2 := pm htta hP1
    have y1 : |1 + val w * P2| ≤ 201 / 100 := by
      have := abs_add_le 1 (val w * P2); rw [abs_one] at this; linarith only [this, z1]
    have y2 : |1 + t * t * P1| ≤ 201 / 100 := by
      have := abs_add_le 1 (t * t * P1); rw [abs_one] at this; linarith only [this, z2]
    refine ⟨fg, ?_, ?_⟩
    · have k := tri d (pm hq1 y1)
      have := tri eg k
      have hh : r / 2 ^ 24 + E ≤ 1 / 100 := by linarith only [he, e1]
      linarith only [this, hh]
    · have e' : t * val (g w) - Real.arctan t / Real.pi = t * ((val (g w) - q) +
          (q - piQ * (1 + val w * P2)) + piQ * (val w * P2 - t * t * P1) +
          (piQ - 1 / Real.pi) * (1 + t * t * P1)) -
          1 / Real.pi * (Real.arctan t - t * (1 + t * t * P1)) := by ring
      have m1 : |piQ * (val w * P2 - t * t * P1)| ≤ 3191 / 10000 * (33334 / 100000 * (1 / 2 ^ 24 + 1 / 2 ^ 100)) := by
        refine pm hq1 (l.trans ?_)
        refine mul_le_mul (by norm_num) hw (abs_nonneg _) (by norm_num)
      have m2 := pm hq y2
      have m3 := pm (show |1 / Real.pi| ≤ 319 / 1000 by
        rw [abs_of_nonneg (by linarith only [i0])]; exact i1) a
      have s1 := abs_add_le ((val (g w) - q) + (q - piQ * (1 + val w * P2)) + piQ * (val w * P2 - t * t * P1))
        ((piQ - 1 / Real.pi) * (1 + t * t * P1))
      have s2 := abs_add_three (val (g w) - q) (q - piQ * (1 + val w * P2)) (piQ * (val w * P2 - t * t * P1))
      have s3 := pm hta (show |(val (g w) - q) + (q - piQ * (1 + val w * P2)) + piQ * (val w * P2 - t * t * P1) +
          (piQ - 1 / Real.pi) * (1 + t * t * P1)| ≤ (e - 4 / 100) / 2 ^ 24 by
        linarith only [s1, s2, eg, d, m1, m2, he])
      rw [e']
      refine (abs_sub _ _).trans ?_
      linarith only [s3, m3, t0]
  · obtain ⟨fw, vw⟩ := zz
    obtain ⟨fg, eg⟩ := hr _ fw vw.ge (by rw [vw]; exact zero_le_one)
    rw [vw] at eg
    refine ⟨fg, (abs_sub_le _ (Q 0) _).trans ?_⟩
    linarith only [eg, hq0, he]
  · refine ⟨hc.1, ?_⟩
    rw [hc.2]
    linarith only [hq0, he, hr0]

/-! ## The last rounding -/

private theorem arc_small {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2 ^ 12) :
    |t * (1 / Real.pi) - Real.arctan t / Real.pi| ≤ t * (11 / 100 / 2 ^ 24) := by
  obtain ⟨-, i0, i1⟩ := ip_close
  have h1 := Atan.pn_arctan_ge t0
  have h2 := Mathri.Real.abs_arctan_le t
  rw [abs_of_nonneg t0, abs_of_nonneg (Real.arctan_nonneg.2 t0)] at h2
  have h3 : t ^ 3 ≤ t * (1 / 2 ^ 24) := by
    rw [show t ^ 3 = t * t ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ t0 t1 2).trans (by norm_num)) t0
  rw [show t * (1 / Real.pi) - Real.arctan t / Real.pi = 1 / Real.pi * (t - Real.arctan t) by ring, abs_mul,
    abs_of_nonneg (by linarith only [i0] : 0 ≤ 1 / Real.pi), abs_of_nonneg (by linarith only [h2])]
  have := mul_le_mul i1 (show t - Real.arctan t ≤ t * (1 / 2 ^ 24) / 3 by linarith only [h1, h3])
    (by linarith only [h2]) (by norm_num)
  linarith only [this, t0]

private theorem arc_small' {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2 ^ 15) :
    |t * (1 / Real.pi) - Real.arctan t / Real.pi| ≤ t * (1 / 500 / 2 ^ 24) := by
  obtain ⟨-, i0, i1⟩ := ip_close
  have h1 := Atan.pn_arctan_ge t0
  have h2 := Mathri.Real.abs_arctan_le t
  rw [abs_of_nonneg t0, abs_of_nonneg (Real.arctan_nonneg.2 t0)] at h2
  have h3 : t ^ 3 ≤ t * (1 / 2 ^ 30) := by
    rw [show t ^ 3 = t * t ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ t0 t1 2).trans (by norm_num)) t0
  rw [show t * (1 / Real.pi) - Real.arctan t / Real.pi = 1 / Real.pi * (t - Real.arctan t) by ring, abs_mul,
    abs_of_nonneg (by linarith only [i0] : 0 ≤ 1 / Real.pi), abs_of_nonneg (by linarith only [h2])]
  have := mul_le_mul i1 (show t - Real.arctan t ≤ t * (1 / 2 ^ 30) / 3 by linarith only [h1, h3])
    (by linarith only [h2]) (by norm_num)
  linarith only [this, t0]

private theorem eta_ulp (f : ℝ) : (η : ℝ) ≤ 1 / 2 * ulp f := by
  obtain ⟨n, hn1, hn, -, -⟩ := ulp_spec f
  rw [hn]
  exact le_trans (by norm_num [η]) (mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) hn1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2))

/-- **Up to `1`**: `y = RN(v)`, `v` within `e·t` of `arctan(t)/π`. -/
private theorem lo_fin {y v t e : ℝ} {p : ℤ} (hy : |y - v| ≤ 1 / 2 ^ 24 * |v| + η) (t0 : 0 ≤ t) (t1 : t ≤ 1)
    (e0 : 0 ≤ e) (e1 : e ≤ 2 ^ 17) (h : |v - atanpiR t| ≤ t * (e / 2 ^ 24))
    (hp : (1 / 2 ^ 30 ≤ t ∧ 4 * e + 115 / 100 ≤ 2 ^ p) ∨ 4 * e + 155 / 100 ≤ (2 : ℝ) ^ p) :
    |y - atanpiR t| ≤ 2 ^ p * ulp (atanpiR t) := by
  obtain ⟨-, i0, i1⟩ := ip_close
  have hR : atanpiR t = 1 / Real.pi * Real.arctan t := by unfold atanpiR; ring
  have h1 := Atan.pn_arctan_ge t0
  have h2 := Mathri.Real.arctan_le_pi_div_four t1
  have hpi : 1 / Real.pi * (Real.pi / 4) = 1 / 4 := by have := Real.pi_pos; field_simp
  have f1 : atanpiR t ≤ 1 / 4 := by
    rw [hR, ← hpi]; exact mul_le_mul_of_nonneg_left h2 (by linarith only [i0])
  have f0 : 0 ≤ atanpiR t := by
    rw [hR]; exact mul_nonneg (by linarith only [i0]) (Real.arctan_nonneg.2 t0)
  have hη := eta_ulp (atanpiR t)
  have hηa := ηη
  have hu := ulp_ge (atanpiR t)
  rw [abs_of_nonneg f0, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  have hv := tri h (abs_of_nonneg f0).le
  have ht := abs_sub_le y v (atanpiR t)
  have hu0 : 0 ≤ ulp (atanpiR t) := le_trans (by positivity) hu
  have hte : t * (e / 2 ^ 24) ≤ t * (1 / 2 ^ 7) := mul_le_mul_of_nonneg_left (by linarith only [e1]) t0
  have key : |y - atanpiR t| ≤ (t * e + atanpiR t + t / 100) / 2 ^ 24 + η := by
    have : 1 / 2 ^ 24 * (t * (e / 2 ^ 24)) ≤ 1 / 2 ^ 24 * (t * (1 / 2 ^ 7)) :=
      mul_le_mul_of_nonneg_left hte (by norm_num)
    linarith only [ht, hy, h, hv, this, t0]
  by_cases h8 : t ≤ 4 / 5
  · have ht3 : t ^ 3 ≤ t * (16 / 25) := by
      rw [show t ^ 3 = t * t ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ t0 h8 2).trans (by norm_num)) t0
    have f4 : t * (1 / 4) ≤ atanpiR t := by
      have := mul_le_mul i0 (show t * (7866 / 10000) ≤ Real.arctan t by linarith only [h1, ht3, t0])
        (mul_nonneg t0 (by norm_num)) (by linarith only [i0])
      rw [hR]; linarith only [this, t0]
    have k1 : t * e ≤ 4 * e * atanpiR t := by
      have := mul_le_mul_of_nonneg_right f4 e0; linarith only [this]
    have k2 := mul_le_mul_of_nonneg_left hu (by linarith only [e0] : 0 ≤ 4 * e + 104 / 100)
    rcases hp with ⟨t30, hp⟩ | hp
    · have k3 := mul_le_mul_of_nonneg_right hp hu0
      have k4 : (η : ℝ) ≤ 1 / 100 * ulp (atanpiR t) := by
        refine hηa.trans ?_
        linarith only [hu, f4, t30]
      linarith only [key, k1, k2, k3, k4, f4, hu0]
    · have k3 := mul_le_mul_of_nonneg_right hp hu0
      linarith only [key, k1, k2, k3, hη, f4, hu0]
  · have h8' := not_le.1 h8
    have f8 : 1 / 8 ≤ atanpiR t := by
      have h9 : Real.arctan (4 / 5) ≤ Real.arctan t := Real.arctan_strictMono.monotone h8'.le
      have h10 := Atan.pn_arctan_ge (show (0 : ℝ) ≤ 4 / 5 by norm_num)
      have := mul_le_mul i0 (show (6 : ℝ) / 10 ≤ Real.arctan t by norm_num at h10; linarith only [h9, h10])
        (by norm_num) (by linarith only [i0])
      rw [hR]; linarith only [this]
    obtain ⟨n, -, hn, -, hE⟩ := ulp_spec (atanpiR t)
    have h6 : 1 / 2 ^ 26 ≤ ulp (atanpiR t) := by
      have := hE (-3) (by rw [abs_of_nonneg f0]; norm_num; linarith only [f8])
      rw [hn, show (1 : ℝ) / 2 ^ 26 = 2 ^ (-26 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by linarith only [this])
    have hp' : 4 * e + 115 / 100 ≤ (2 : ℝ) ^ p := by
      rcases hp with hp | hp
      · exact hp.2
      · linarith only [hp]
    have k3 := mul_le_mul_of_nonneg_right hp' hu0
    have k2 := mul_le_mul_of_nonneg_left h6 (by linarith only [e0] : 0 ≤ 4 * e + 115 / 100)
    have k1 : t * e ≤ e := mul_le_of_le_one_left e0 t1
    linarith only [key, k1, k2, k3, f1, hηa, t1]

/-- **From `1` on**: `y = RN(v)`, `v` within `e` of `1/2 - T·S(T)`, `T = RN(1/a)`. -/
private theorem hi_fin {y v a T e : ℝ} {p : ℤ} (hy : |y - v| ≤ 1 / 2 ^ 24 * |v| + η) (a1 : 1 ≤ a)
    (T0 : 0 ≤ T) (hT : |T - 1 / a| ≤ 1 / 2 ^ 24 + 1 / 2 ^ 100)
    (e0 : 0 ≤ e) (e1 : e ≤ 2 ^ 17) (h : |v - (1 / 2 - Real.arctan T / Real.pi)| ≤ e / 2 ^ 24)
    (hp : 2 * e + 170 / 100 ≤ (2 : ℝ) ^ p) :
    |y - atanpiR a| ≤ 2 ^ p * ulp (atanpiR a) := by
  obtain ⟨-, i0, i1⟩ := ip_close
  have a0 : 0 < a := by linarith only [a1]
  have hR : atanpiR a = 1 / 2 - 1 / Real.pi * Real.arctan (1 / a) := by
    unfold atanpiR
    rw [one_div a, Real.arctan_inv_of_pos a0]; have := Real.pi_pos; field_simp; ring
  have ha1 : 1 / a ≤ 1 := (div_le_one a0).2 a1
  have ha0 : 0 ≤ 1 / a := by positivity
  have hat : |Real.arctan T - Real.arctan (1 / a)| ≤ |T - 1 / a| := by
    have h2 := mul_nonneg T0 ha0
    exact (Mathri.Real.abs_arctan_sub_le (by linarith only [h2])).trans
      (div_le_self (abs_nonneg _) (by linarith only [h2]))
  have x1 := pm (show |1 / Real.pi| ≤ 319 / 1000 by
    rw [abs_of_nonneg (by linarith only [i0])]; exact i1) (hat.trans hT)
  have hpi : 1 / Real.pi * (Real.pi / 4) = 1 / 4 := by have := Real.pi_pos; field_simp
  have f1 : 1 / Real.pi * Real.arctan (1 / a) ≤ 1 / 4 := by
    rw [← hpi]
    exact mul_le_mul_of_nonneg_left (Mathri.Real.arctan_le_pi_div_four ha1) (by linarith only [i0])
  have f0 : 0 ≤ 1 / Real.pi * Real.arctan (1 / a) :=
    mul_nonneg (by linarith only [i0]) (Real.arctan_nonneg.2 ha0)
  have hd : |v - atanpiR a| ≤ (e + 32 / 100) / 2 ^ 24 := by
    have e' : v - atanpiR a = (v - (1 / 2 - Real.arctan T / Real.pi)) -
        1 / Real.pi * (Real.arctan T - Real.arctan (1 / a)) := by rw [hR]; ring
    rw [e']
    refine (abs_sub _ _).trans ?_
    linarith only [h, x1]
  have hfa : |atanpiR a| ≤ 1 / 2 := by
    rw [hR, abs_of_nonneg (by linarith only [f1])]; linarith only [f0]
  have hv := tri hd hfa
  have ht := abs_sub_le y v (atanpiR a)
  obtain ⟨n, -, hn, -, hE⟩ := ulp_spec (atanpiR a)
  have h6 : 1 / 2 ^ 25 ≤ ulp (atanpiR a) := by
    have := hE (-2) (by
      rw [hR, abs_of_nonneg (by linarith only [f1])]; norm_num at f1 ⊢; linarith only [f1])
    rw [hn, show (1 : ℝ) / 2 ^ 25 = 2 ^ (-25 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by linarith only [this])
  have k3 := mul_le_mul_of_nonneg_right hp (le_trans (by positivity) h6)
  have k2 := mul_le_mul_of_nonneg_left h6 (by linarith only [e0] : 0 ≤ 2 * e + 170 / 100)
  have := ηη
  linarith only [ht, hy, hd, hv, k2, k3, this, e1, e0]

/-! ## Division -/

private theorem div_fin {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) : Fin32 (a / b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_ (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

private theorem div_val {a b : Binary32} (hb : Fin32 b) (h : Fin32 (a / b)) :
    val (a / b) = Model.roundAt fmt (val a / val b) := by
  have h' : (Model.div (ExecFloat.Binary.toModel a) (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'

/-! ## The cores -/

section
variable {g : Binary32 → Binary32} {c0 : Nat} {e : ℝ} (hg : GOK g c0 e) {p : ℤ}
include hg

/-- `t·G(s²)` for `s = t` or, for a small `t`, `0`. -/
private theorem at_s {t s : Binary32} (ft : Fin32 t) (t0 : 0 ≤ val t) (t1 : val t ≤ 1)
    (hs : s = t ∨ (s = c32 0 ∧ val t ≤ 1 / 2 ^ 15)) :
    Fin32 (g (s * s)) ∧ |val (g (s * s))| ≤ 1 ∧
      |val t * val (g (s * s)) - Real.arctan (val t) / Real.pi| ≤ val t * (e / 2 ^ 24) := by
  rcases hs with rfl | ⟨rfl, hs⟩
  · have hq0 := mul_self_nonneg (val s)
    have hq1 : val s * val s ≤ 1 := (mul_le_mul t1 t1 t0 zero_le_one).trans (by norm_num)
    have fw : Fin32 (s * s) := mul_fin ft ft (big (by rw [abs_of_nonneg hq0]; exact hq1.trans (by norm_num)))
    have ew := mul_err fw
    have vw := mul_val fw
    rw [uu, abs_of_nonneg hq0] at ew
    have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
    have g0 : OnGrid (0 : ℝ) := by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num)
    refine hg.at_t _ _ fw t0 t1 ?_ ?_ ?_
    · rw [vw, ← roundAt_of_onGrid g0]; exact Model.roundAt_mono fmt hq0
    · rw [vw, ← roundAt_of_onGrid g1]; exact Model.roundAt_mono fmt hq1
    · have := ηη; linarith only [ew, this, hq1]
  · obtain ⟨f0, h0⟩ := hg.at_0
    have h1 := arc_small' t0 hs
    obtain ⟨-, i0, i1⟩ := ip_close
    refine ⟨f0, ?_, ?_⟩
    · have := tri h0 (show |1 / Real.pi| ≤ 319 / 1000 by rw [abs_of_nonneg (by linarith only [i0])]; exact i1)
      linarith only [this, hg.e1]
    · have k := pm (abs_of_nonneg t0).le h0
      rw [show val t * val (g (c32 0 * c32 0)) - Real.arctan (val t) / Real.pi =
        val t * (val (g (c32 0 * c32 0)) - 1 / Real.pi) +
          (val t * (1 / Real.pi) - Real.arctan (val t) / Real.pi) by ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [k, h1, t0]

/-- `c0` in the place of `G`. -/
private theorem at_c0 {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1 / 2 ^ 12) :
    |val (c32 c0)| ≤ 1 ∧
      |t * val (c32 c0) - Real.arctan t / Real.pi| ≤ t * ((e - 14 / 100) / 2 ^ 24) := by
  obtain ⟨-, h0⟩ := hg.at_c
  have h1 := arc_small t0 t1
  obtain ⟨-, i0, i1⟩ := ip_close
  constructor
  · have := tri h0 (show |1 / Real.pi| ≤ 319 / 1000 by rw [abs_of_nonneg (by linarith only [i0])]; exact i1)
    linarith only [this, hg.e1]
  · have k := pm (abs_of_nonneg t0).le h0
    rw [show t * val (c32 c0) - Real.arctan t / Real.pi =
      t * (val (c32 c0) - 1 / Real.pi) + (t * (1 / Real.pi) - Real.arctan t / Real.pi) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [k, h1, t0]

omit hg in
/-- `1/a` rounded. -/
private theorem inv_a {a : Binary32} (fa : Fin32 a) (h : 1 < val a) :
    Fin32 (c32 0x3f800000 / a) ∧ 0 ≤ val (c32 0x3f800000 / a) ∧ val (c32 0x3f800000 / a) ≤ 1 ∧
      |val (c32 0x3f800000 / a) - 1 / val a| ≤ 1 / 2 ^ 24 + 1 / 2 ^ 100 := by
  obtain ⟨f1, v1⟩ := k1
  have a0 : 0 < val a := by linarith only [h]
  have ha1 : 1 / val a ≤ 1 := (div_le_one a0).2 h.le
  have ha0 : 0 ≤ 1 / val a := by positivity
  have fd : Fin32 (c32 0x3f800000 / a) := div_fin f1 fa a0.ne' (big (by
    rw [v1, abs_of_nonneg ha0]; exact ha1.trans (by norm_num)))
  have vd := div_val fa fd
  rw [v1] at vd
  have g1 : OnGrid (1 : ℝ) := by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num)
  have g0 : OnGrid (0 : ℝ) := by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num)
  refine ⟨fd, ?_, ?_, ?_⟩
  · rw [vd, ← roundAt_of_onGrid g0]; exact Model.roundAt_mono fmt ha0
  · rw [vd]; exact (Model.roundAt_mono fmt ha1).trans (roundAt_of_onGrid g1).le
  · have := round_err (1 / val a)
    rw [uu, abs_of_nonneg ha0] at this
    rw [vd]
    have h' := ηη
    linarith only [this, h', ha1]

omit hg in
/-- `a/1`. -/
private theorem quo_lo {a : Binary32} (fa : Fin32 a) (a0 : 0 ≤ val a) (h : val a ≤ 1) :
    Fin32 (quo a false) ∧ val (quo a false) = val a := by
  obtain ⟨f1, v1⟩ := k1
  simp only [quo, Bool.false_eq_true, ↓reduceIte]
  have fd : Fin32 (a / c32 0x3f800000) := div_fin fa f1 (by rw [v1]; exact one_ne_zero) (big (by
    rw [v1, div_one, abs_of_nonneg a0]; exact h.trans (by norm_num)))
  refine ⟨fd, ?_⟩
  rw [div_val f1 fd, v1, div_one]; exact roundAt_of_onGrid (onGrid_val fa)

omit hg in
private theorem quo_fin {a : Binary32} {hi : Bool} (fa : Fin32 a) (a0 : 0 ≤ val a)
    (hh : hi = true ↔ 1 < val a) : Fin32 (quo a hi) := by
  cases hi with
  | true => exact (inv_a fa (hh.1 rfl)).1
  | false => exact (quo_lo fa a0 (not_lt.1 fun h => Bool.false_ne_true (hh.2 h))).1

/-- **The core** at a finite `a`, `q` for `1/a` or `a`, `s` for `q` or `0`. -/
private theorem foldG_ok (hp : 4 * e + 115 / 100 ≤ (2 : ℝ) ^ p) {a s q : Binary32} {hi : Bool} (fa : Fin32 a)
    (a0 : 0 ≤ val a) (hh : hi = true ↔ 1 < val a) (hq1 : hi = true → q = c32 0x3f800000 / a)
    (hq0 : hi = false → Fin32 q ∧ val q = val a) (hs : s = q ∧ (hi = false → 1 / 2 ^ 30 ≤ val q) ∨
      (s = c32 0 ∧ val q ≤ 1 / 2 ^ 15)) :
    Fin32 (foldG g q s hi) ∧ |val (foldG g q s hi) - atanpiR (val a)| ≤ 2 ^ p * ulp (atanpiR (val a)) := by
  have hs' : s = q ∨ (s = c32 0 ∧ val q ≤ 1 / 2 ^ 15) := hs.imp And.left id
  cases hi with
  | true =>
    have h := hh.1 rfl
    rw [hq1 rfl] at hs' ⊢
    simp only [foldG, ↓reduceIte]
    obtain ⟨ft, t0, t1, ht⟩ := inv_a fa h
    generalize c32 0x3f800000 / a = t at *
    obtain ⟨fG, bG, hG⟩ := at_s hg ft t0 t1 hs'
    obtain ⟨fh, vh⟩ := kh
    have bv : |val (-t) * val (g (s * s))| ≤ 1 * 1 :=
      pm (by rw [val_neg ft, abs_neg, abs_of_nonneg t0]; exact t1) bG
    have fy : Fin32 (ExecFloat.Binary.fma (-t) (g (s * s)) (c32 0x3f000000)) :=
      fma_fin (neg_fin ft) fG fh (big (by
        have := abs_add_le (val (-t) * val (g (s * s))) (val (c32 0x3f000000))
        rw [vh, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
        rw [vh]; linarith only [this, bv]))
    refine ⟨fy, ?_⟩
    have hr := fma_err fy
    rw [uu, vh] at hr
    refine hi_fin hr h.le t0 ht (by linarith only [hg.e0]) hg.e1 ?_ (by linarith only [hp, hg.e0])
    rw [val_neg ft, show -val t * val (g (s * s)) + 1 / 2 - (1 / 2 - Real.arctan (val t) / Real.pi) =
      -(val t * val (g (s * s)) - Real.arctan (val t) / Real.pi) by ring, abs_neg]
    refine hG.trans (mul_le_of_le_one_left ?_ t1)
    exact div_nonneg (by linarith only [hg.e0]) (by norm_num)
  | false =>
    have h : val a ≤ 1 := not_lt.1 fun h => Bool.false_ne_true (hh.2 h)
    obtain ⟨ft, vt⟩ := hq0 rfl
    obtain ⟨fz, vz⟩ := k0
    simp only [foldG, Bool.false_eq_true, ↓reduceIte]
    have bt : |val q| ≤ 1 := by rw [vt, abs_of_nonneg a0]; exact h
    rcases hs with ⟨rfl, ha⟩ | ⟨rfl, hs⟩
    · obtain ⟨fG, bG, hG⟩ := at_s hg ft (by rw [vt]; exact a0) (by rw [vt]; exact h) (.inl rfl)
      have fy := fma_fin ft fG fz (big (by
        rw [vz, add_zero]; exact (pm bt bG).trans (by norm_num)))
      refine ⟨fy, ?_⟩
      have hr := fma_err fy
      rw [uu, vz, add_zero] at hr
      rw [vt] at hr hG
      exact lo_fin hr a0 h (by linarith only [hg.e0]) hg.e1 hG (.inl ⟨by have := ha rfl; rwa [vt] at this, hp⟩)
    · obtain ⟨f0, h0⟩ := hg.at_0
      obtain ⟨-, i0, i1⟩ := ip_close
      have bG := tri h0 (show |1 / Real.pi| ≤ 319 / 1000 by
        rw [abs_of_nonneg (by linarith only [i0])]; exact i1)
      rw [vt] at hs
      have h1 := arc_small' a0 hs
      have fy := fma_fin ft f0 fz (big (by
        rw [vz, add_zero]; refine (pm bt bG).trans ?_; linarith only [hg.e1]))
      refine ⟨fy, ?_⟩
      have hr := fma_err fy
      rw [uu, vz, add_zero, vt] at hr
      refine lo_fin (e := e - 118 / 1000) hr a0 h (by linarith only [hg.e0]) (by linarith only [hg.e1]) ?_
        (.inr (by linarith only [hp]))
      have k := pm (abs_of_nonneg a0).le h0
      · change |val a * val (g (c32 0 * c32 0)) - Real.arctan (val a) / Real.pi| ≤ _
        rw [show val a * val (g (c32 0 * c32 0)) - Real.arctan (val a) / Real.pi =
          val a * (val (g (c32 0 * c32 0)) - 1 / Real.pi) +
            (val a * (1 / Real.pi) - Real.arctan (val a) / Real.pi) by ring]
        refine (abs_add_le _ _).trans ?_
        linarith only [k, h1, a0]

/-- A huge `a`. -/
private theorem huge_ok (hp : 4 * e + 115 / 100 ≤ (2 : ℝ) ^ p) {a : Binary32} (fa : Fin32 a)
    (h : 2 ^ 15 ≤ val a) :
    Fin32 (ExecFloat.Binary.fma (-(c32 0x3f800000 / a)) (c32 c0) (c32 0x3f000000)) ∧
      |val (ExecFloat.Binary.fma (-(c32 0x3f800000 / a)) (c32 c0) (c32 0x3f000000)) - atanpiR (val a)| ≤
        2 ^ p * ulp (atanpiR (val a)) := by
  obtain ⟨ft, t0, t1, ht⟩ := inv_a fa (by linarith only [h])
  have hs : val (c32 0x3f800000 / a) ≤ 1 / 2 ^ 12 := by
    have h1 : 1 / val a ≤ 1 / 2 ^ 15 := one_div_le_one_div_of_le (by norm_num) h
    have h2 := (abs_le.1 ht).2
    linarith only [h1, h2]
  generalize c32 0x3f800000 / a = t at *
  obtain ⟨bG, hG⟩ := at_c0 hg t0 hs
  obtain ⟨fh, vh⟩ := kh
  have bv : |val (-t) * val (c32 c0)| ≤ 1 * 1 :=
    pm (by rw [val_neg ft, abs_neg, abs_of_nonneg t0]; exact t1) bG
  have fy : Fin32 (ExecFloat.Binary.fma (-t) (c32 c0) (c32 0x3f000000)) :=
    fma_fin (neg_fin ft) hg.at_c.1 fh (big (by
      have := abs_add_le (val (-t) * val (c32 c0)) (val (c32 0x3f000000))
      rw [vh, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
      rw [vh]; linarith only [this, bv]))
  refine ⟨fy, ?_⟩
  have hr := fma_err fy
  rw [uu, vh] at hr
  refine hi_fin hr (by linarith only [h]) t0 ht (by linarith only [hg.e0]) hg.e1 ?_
    (by linarith only [hp, hg.e0])
  rw [val_neg ft, show -val t * val (c32 c0) + 1 / 2 - (1 / 2 - Real.arctan (val t) / Real.pi) =
    -(val t * val (c32 c0) - Real.arctan (val t) / Real.pi) by ring, abs_neg]
  refine hG.trans ((mul_le_of_le_one_left ?_ t1).trans ?_)
  · exact div_nonneg (by linarith only [hg.e0]) (by norm_num)
  · linarith only []

/-- `1/2` from `2^24` on. -/
private theorem half_ok (hp : 4 * e + 115 / 100 ≤ (2 : ℝ) ^ p) {a : ℝ} (h : 2 ^ 24 ≤ a) :
    Fin32 (c32 0x3f000000) ∧ |val (c32 0x3f000000) - atanpiR a| ≤ 2 ^ p * ulp (atanpiR a) := by
  obtain ⟨fh, vh⟩ := kh
  refine ⟨fh, ?_⟩
  have h1 : 1 / a ≤ 1 / 2 ^ 24 := one_div_le_one_div_of_le (by norm_num) h
  have h0 : 0 ≤ 1 / a := div_nonneg zero_le_one (le_trans (by norm_num) h)
  refine hi_fin (v := 1 / 2) (T := 0) (e := e) ?_ (le_trans (by norm_num) h) le_rfl ?_
    (by linarith only [hg.e0]) hg.e1 ?_ (by linarith only [hp, hg.e0])
  · rw [vh, sub_self, abs_zero]; positivity
  · rw [zero_sub, abs_neg, abs_of_nonneg h0]; exact h1.trans (by norm_num)
  · rw [Real.arctan_zero, zero_div, sub_zero, sub_self, abs_zero]
    exact div_nonneg (by linarith only [hg.e0]) (by norm_num)

/-! ## The functions -/

omit hg in
/-- `a = |x|` and its word. -/
private theorem arg {x : Binary32} (hx : Fin32 x) :
    Fin32 (ofAx (wordOf x &&& 0x7fffffff#32)) ∧ val (ofAx (wordOf x &&& 0x7fffffff#32)) = |val x| ∧
      ∀ c : ℕ, 2 ^ 23 ≤ c → ((wordOf x &&& 0x7fffffff#32).toNat < c → |val x| ≤ wordAbs32 c) ∧
        (¬ (wordOf x &&& 0x7fffffff#32).toNat < c → wordAbs32 c ≤ |val x|) ∧
        (c < (wordOf x &&& 0x7fffffff#32).toNat ↔ wordAbs32 c < |val x|) := by
  have hf := (fin_iff_word x).1 hx
  have ew : (wordOf x &&& 0x7fffffff#32) = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [ax_toNat, BitVec.toNat_ofNat]; omega
  obtain ⟨fa, va⟩ := abs_word hx
  rw [← ew] at fa va
  refine ⟨fa, va, fun c hc => ?_⟩
  rw [ax_toNat]
  obtain ⟨d1, d2, d3⟩ := word_cmp32 hx hc
  refine ⟨fun h => (d1 h).le, fun h => ?_, d3, fun h => ?_⟩
  · rcases Nat.lt_or_eq_of_le (not_lt.1 h) with h' | h'
    · exact (d3 h').le
    · exact (d2 h'.symm).ge
  · by_contra hc'
    rcases Nat.lt_or_eq_of_le (not_lt.1 hc') with h' | h'
    · exact absurd (d1 h') (not_lt.2 h.le)
    · exact h.ne' (d2 h')

omit hg in
private theorem ulp_neg32 (v : ℝ) : ulp (-v) = ulp v :=
  le_antisymm (Model.ulpAt_mono fmt (by rw [abs_neg])) (Model.ulpAt_mono fmt (by rw [abs_neg]))

omit hg in
/-- **`atanpi`** from its values `k` on the words of a finite `a`, at `0` and at `∞`. -/
private theorem oddF_atanpi {k : BitVec 32 → Binary32}
    (hk : ∀ x : Binary32, Fin32 x → Fin32 (k (wordOf x &&& 0x7fffffff#32)) ∧
      |val (k (wordOf x &&& 0x7fffffff#32)) - atanpiR (|val x|)| ≤ 2 ^ p * ulp (atanpiR (|val x|)))
    (z1 : k 0x7f800000#32 = ExecFloat.Binary.ofNatBits 0x3f000000) (z0 : k 0#32 = ExecFloat.Binary.ofNatBits 0) :
    AtanpiSpec32 (oddF 0x7f800001#32 k) p := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · obtain ⟨fK, eK⟩ := hk x hx
    have hf := (fin_iff_word x).1 hx
    unfold oddF
    rw [ite_eq_left (by rw [ax_toNat]; change _ < 0x7f800001; omega), sgnOr_eq]
    obtain ⟨p, q, -⟩ := val_word_sign x hx
    split_ifs with hs
    · rw [abs_of_nonneg (p hs)] at eK; exact ⟨fK, eK⟩
    · rw [abs_of_nonpos (q (by omega)), atanpiR_neg, ulp_neg32] at eK
      refine ⟨neg_fin fK, ?_⟩
      rw [val_neg fK, ← abs_neg]
      refine le_trans (le_of_eq ?_) eK
      congr 1; ring
  · have hn := nan_ax hx
    unfold oddF
    rw [ite_eq_right (by
      rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn ⊢; omega)]
    exact nan32_isNaN
  · unfold oddF
    rw [show wordOf (ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) &&& 0x7fffffff#32 = 0x7f800000#32 by decide,
      z1]
    decide +kernel
  · unfold oddF
    rw [show wordOf (ExecFloat.Binary.ofNatBits 0xff800000 : Binary32) &&& 0x7fffffff#32 = 0x7f800000#32 by decide,
      z1]
    decide +kernel
  · have hw := bits32_lt x
    have h := word_zero hx h0
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with e | e <;>
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e] <;> unfold oddF
    · rw [show wordOf (ExecFloat.Binary.ofNatBits 0 : Binary32) &&& 0x7fffffff#32 = 0#32 by decide, z0]
      decide +kernel
    · rw [show wordOf (ExecFloat.Binary.ofNatBits 0x80000000 : Binary32) &&& 0x7fffffff#32 = 0#32 by decide, z0]
      decide +kernel

omit hg in
private theorem hiB_iff {x : Binary32} (hx : Fin32 x) :
    hiB (wordOf x &&& 0x7fffffff#32) = true ↔ 1 < val (ofAx (wordOf x &&& 0x7fffffff#32)) := by
  obtain ⟨-, va, hc⟩ := arg hx
  rw [va]
  unfold hiB
  rw [decide_eq_true_iff]
  exact (hc 0x3f800000 (by norm_num)).2.2.trans (by
    rw [show wordAbs32 0x3f800000 = 1 by unfold wordAbs32; norm_num])

/-- **The SPMD program.** -/
theorem foldV_spec (hp : 4 * e + 115 / 100 ≤ (2 : ℝ) ^ p)
    (z1 : foldV g 0x7f800000#32 = ExecFloat.Binary.ofNatBits 0x3f000000)
    (z0 : foldV g 0#32 = ExecFloat.Binary.ofNatBits 0) : AtanpiSpec32 (oddF 0x7f800001#32 (foldV g)) p := by
  refine oddF_atanpi (fun x hx => ?_) z1 z0
  obtain ⟨fa, va, -⟩ := arg hx
  have hh := hiB_iff hx
  have a0 : 0 ≤ val (ofAx (wordOf x &&& 0x7fffffff#32)) := by rw [va]; exact abs_nonneg _
  unfold foldV
  dsimp only
  rw [← va]
  have k15 : Fin32 (c32 0x38000000) ∧ val (c32 0x38000000) = 1 / 2 ^ 15 := by
    have := of_decodes (w := 0x38000000) (q := 1 / 2 ^ 15) (by decide +kernel); push_cast at this; exact this
  have ft : Fin32 (quo (ofAx (wordOf x &&& 0x7fffffff#32)) (hiB (wordOf x &&& 0x7fffffff#32))) :=
    quo_fin fa a0 hh
  refine foldG_ok hg hp fa a0 hh (fun h => by rw [h]; rfl)
    (fun h => by rw [h]; exact quo_lo fa a0 (not_lt.1 fun h' => Bool.false_ne_true (h ▸ hh.2 h'))) ?_
  by_cases h : quo (ofAx (wordOf x &&& 0x7fffffff#32)) (hiB (wordOf x &&& 0x7fffffff#32)) < c32 0x38000000
  · rw [ite_eq_left h]
    exact .inr ⟨rfl, by rw [← k15.2]; exact ((lt_iff ft k15.1).1 h).le⟩
  · rw [ite_eq_right h]
    refine .inl ⟨rfl, fun _ => ?_⟩
    have := not_lt.1 (mt (lt_iff ft k15.1).2 h)
    rw [k15.2] at this
    exact le_trans (by norm_num) this

/-- **The scalar program.** -/
theorem foldS_spec {hi : BitVec 32} {half : Bool} (hp : 4 * e + 115 / 100 ≤ (2 : ℝ) ^ p)
    (h15 : 0x47000000 ≤ hi.toNat) (h24 : half = true → 0x4b800000 ≤ hi.toNat)
    (z1 : foldS g c0 hi half 0x7f800000#32 = ExecFloat.Binary.ofNatBits 0x3f000000)
    (z0 : foldS g c0 hi half 0#32 = ExecFloat.Binary.ofNatBits 0) :
    AtanpiSpec32 (oddF 0x7f800001#32 (foldS g c0 hi half)) p := by
  refine oddF_atanpi (fun x hx => ?_) z1 z0
  obtain ⟨fa, va, hc⟩ := arg hx
  have hh := hiB_iff hx
  have a0 : 0 ≤ val (ofAx (wordOf x &&& 0x7fffffff#32)) := by rw [va]; exact abs_nonneg _
  have w12 : wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold wordAbs32; norm_num
  have w15 : wordAbs32 0x47000000 = 2 ^ 15 := by unfold wordAbs32; norm_num
  have w24 : wordAbs32 0x4b800000 = 2 ^ 24 := by unfold wordAbs32; norm_num
  have c12 := hc 0x39800000 (by norm_num)
  have c15 := hc 0x47000000 (by norm_num)
  have c24 := hc 0x4b800000 (by norm_num)
  rw [w12, ← va] at c12
  rw [w15, ← va] at c15
  rw [w24, ← va] at c24
  rw [← va]
  unfold foldS
  by_cases h1 : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
  · rw [ite_eq_left h1]
    have hs := c12.1 h1
    obtain ⟨bG, hG⟩ := at_c0 hg a0 hs
    have ha1 : val (ofAx (wordOf x &&& 0x7fffffff#32)) ≤ 1 := hs.trans (by norm_num)
    have fy := mul_fin fa hg.at_c.1 (big (by
      refine (pm (show |val (ofAx (wordOf x &&& 0x7fffffff#32))| ≤ 1 by
        rw [abs_of_nonneg a0]; exact ha1) bG).trans (by norm_num)))
    refine ⟨fy, ?_⟩
    have hr := mul_err fy
    rw [uu] at hr
    exact lo_fin (e := e - 14 / 100) hr a0 ha1 (by linarith only [hg.e0]) (by linarith only [hg.e1]) hG
      (.inr (by linarith only [hp]))
  rw [ite_eq_right h1]
  by_cases h2 : (wordOf x &&& 0x7fffffff#32).toNat < hi.toNat
  · rw [ite_eq_left h2]
    refine foldG_ok hg hp fa a0 hh (fun h => by rw [h]; rfl) (fun h => by rw [h]; exact ⟨fa, rfl⟩)
      (.inl ⟨rfl, fun hl => ?_⟩)
    rw [hl]
    exact le_trans (by norm_num) (c12.2.1 h1)
  rw [ite_eq_right h2]
  cases half with
  | true => exact half_ok hg hp (c24.2.1 fun h => h2 (lt_of_lt_of_le h (h24 rfl)))
  | false => exact huge_ok hg hp fa (c15.2.1 fun h => h2 (lt_of_lt_of_le h h15))

end

end Mathri.Atanpi.Fold32
