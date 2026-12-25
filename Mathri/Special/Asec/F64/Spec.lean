/-
**The binary64 `asec` is within `8` ulp** (`asecF_spec`), with no axiom, on any faithful `atan2`: the
argument `√(a² - 1)` is within `4·2^-53`, relative (`radL_near`), `arctan` keeps its relative error
(`Mathri.F64.near_ulp`), and for `x < 0` the result `π - arctan s` lies above `π/2`.
-/
module

public import Mathri.Special.Asec.F64.Fn
public import Mathri.Special.Asec.Spec
public import Mathri.Atan2.Spec
import Mathri.Special.Acsc.F64.Spec
import Mathri.F64.Class
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Special.Asec

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Acsc (rad radR w1 rad_near rad_one dom_iff asec_arctan)
open Mathri.Real (atan2R)

private theorem w100 : Fin64 (d64 0x4630000000000000) ∧ val (d64 0x4630000000000000) = 2 ^ 100 := by
  have := of_decodes (w := 0x4630000000000000) (q := 2 ^ 100) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem radL_near {a : Binary64} (fa : Fin64 a) (h1 : 1 < val a) :
    Fin64 (radL a) ∧ NearU (4 + 1 / 2 ^ 34) (val (radL a)) (radR (val a)) ∧ 0 < val (radL a) := by
  unfold radL
  split_ifs with h
  · rw [lt_iff fa w100.1, w100.2] at h
    obtain ⟨f, n, -, -, p⟩ := rad_near fa h1 h.le
    exact ⟨f, n, p⟩
  · rw [lt_iff fa w100.1, w100.2, not_lt] at h
    refine ⟨fa, ?_, by linarith only [h1]⟩
    set v := val a
    have h2 : v - 1 ≤ radR v := Real.le_sqrt_of_sq_le (by nlinarith only [h1])
    have h3 : radR v ≤ v := Real.sqrt_le_iff.2 ⟨by linarith only [h1], by nlinarith only⟩
    have h4 : (1 : ℝ) ≤ (4 + 1 / 2 ^ 34) / 2 ^ 53 * (2 ^ 100 - 1) := by norm_num
    have h5 := mul_le_mul_of_nonneg_left (show 2 ^ 100 - 1 ≤ radR v by linarith only [h, h2])
      (by positivity : (0 : ℝ) ≤ (4 + 1 / 2 ^ 34) / 2 ^ 53)
    have h6 : 0 ≤ radR v := Real.sqrt_nonneg _
    unfold NearU
    rw [abs_of_nonneg h6, abs_of_nonneg (by linarith only [h3])]
    linarith only [h2, h4, h5]

/-- `asec` on a finite `x > 1`. -/
private theorem pos_case {r s : Binary64} {v : ℝ} (h1 : 1 < v)
    (n : NearU (4 + 1 / 2 ^ 34) (val s) (radR v))
    (ey : |val r - atan2R (val s) 1| ≤ ulp (atan2R (val s) 1)) :
    |val r - asecR v| ≤ 8 * ulp (asecR v) := by
  have e : atan2R (val s) 1 = Real.arctan (val s) := by
    unfold atan2R; rw [ite_eq_left one_pos, div_one]
  rw [e] at ey
  unfold asecR
  rw [asec_arctan h1.le]
  refine (near_ulp Mathri.Real.subHom_arctan (by norm_num) (by norm_num) (Real.sqrt_nonneg _) n ey).trans ?_
  exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) (ulp_ge _))

/-- `asec` on a finite `-v < -1`. -/
private theorem neg_case {r s : Binary64} {v : ℝ} (h1 : 1 < v) (hs : 0 < val s)
    (n : NearU (4 + 1 / 2 ^ 34) (val s) (radR v))
    (ey : |val r - atan2R (val s) (-1)| ≤ ulp (atan2R (val s) (-1))) :
    |val r - asecR (-v)| ≤ 8 * ulp (asecR (-v)) := by
  have e : atan2R (val s) (-1) = Real.pi - Real.arctan (val s) := by
    unfold atan2R
    rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num), ite_eq_left hs.le, div_neg, div_one,
      Real.arctan_neg]; ring
  have hR : 0 ≤ radR v := Real.sqrt_nonneg _
  have e2 : asecR (-v) = Real.pi - Real.arctan (radR v) := by
    unfold asecR; rw [inv_neg, Real.arccos_neg, asec_arctan h1.le]
  have k := Mathri.Real.subHom_arctan.err (ε := (4 + 1 / 2 ^ 34) / 2 ^ 53) hR (by positivity)
    (by norm_num) (by unfold NearU at n; rwa [abs_of_nonneg hR] at n)
  rw [e] at ey
  rw [e2]
  have t0 := Mathri.Real.subHom_arctan.nonneg hR
  have t1 := Real.arctan_lt_pi_div_two (radR v)
  have t0' := Mathri.Real.subHom_arctan.nonneg hs.le
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d2
  set θ := Real.arctan (radR v)
  set θ' := Real.arctan (val s)
  have hF : 1 ≤ Real.pi - θ := by linarith only [t1, p3]
  have u1 : ulp (Real.pi - θ') ≤ 2 * ulp (Real.pi - θ) := ulp_le_two (by
    rw [abs_of_nonneg (by linarith only [hF] : 0 ≤ Real.pi - θ),
      abs_of_nonneg (by linarith only [Real.arctan_lt_pi_div_two (val s), p3])]
    linarith only [t0', t1])
  have u2 := ulp_ge_pow (v := Real.pi - θ) (E := 0) (by
    rw [abs_of_nonneg (by linarith only [hF]), zpow_zero]; exact hF)
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at u2
  have k2 : (4 + 1 / 2 ^ 34) / 2 ^ 53 * θ ≤ 4 * (1 / 2 ^ 52) := by
    have := mul_le_mul_of_nonneg_left (show θ ≤ 1.58 by linarith only [t1, p4])
      (by positivity : (0 : ℝ) ≤ (4 + 1 / 2 ^ 34) / 2 ^ 53)
    refine this.trans (by norm_num)
  obtain ⟨a1, a2⟩ := abs_le.1 (k.trans k2)
  obtain ⟨b1, b2⟩ := abs_le.1 (ey.trans u1)
  have hU : 0 ≤ ulp (Real.pi - θ) := le_trans (by positivity) u2
  rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, u2, hU]

private theorem ones (x : Binary64) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ a64Sgn (d64 0x3ff0000000000000) x = d64 0x3ff0000000000000) ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧
        a64Sgn (d64 0x3ff0000000000000) x = -(d64 0x3ff0000000000000)) := by
  rw [sp64_sgn]
  split_ifs with c
  · exact Or.inl ⟨c, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

/-- **`asec` is within `8` ulp**, with no axiom. -/
theorem asecF_spec {T : Binary64 → Binary64 → Binary64} (hT : Mathri.Atan2.Atan2Spec64 T 0) :
    AsecSpec64 (asecF T) 3 := by
  obtain ⟨h, -, hz, -, -, hinf⟩ := hT
  have e8 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
  have f1 := w1.1
  have fm1 : Fin64 (-(d64 0x3ff0000000000000)) := neg_fin f1
  have vm1 : val (-(d64 0x3ff0000000000000)) = -1 := by rw [val_neg f1, w1.2]
  refine ⟨fun x hx h1 hne => ?_, ?_, ?_, ?_, fun x hx h1 => ?_, fun x hx => ?_⟩
  · obtain ⟨fa, va⟩ := absW_fin hx
    obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
    unfold asecF
    rw [ite_eq_left ((dom_iff hx).2 h1), e8]
    rcases h1.eq_or_lt with h1 | h1
    · -- `x = -1`
      rcases ones x with ⟨c, -⟩ | ⟨c, e⟩
      · rw [abs_of_nonneg (s1 c)] at h1; exact absurd h1.symm hne
      · have hv := s2 c
        rw [abs_of_nonpos hv] at h1
        have hv1 : val x = -1 := by linarith only [h1]
        rw [e, rad_one fa (by rw [va, hv1]; norm_num)]
        have k : T (radL (d64 0x3ff0000000000000)) (-(d64 0x3ff0000000000000)) =
            ExecFloat.Binary.ofNatBits 0x400921fb54442d18 :=
          (hz _ _ (by decide +kernel) (zero_of_magword (by decide +kernel)).2 (by decide +kernel)).trans
            (by decide +kernel)
        rw [k, hv1]
        unfold asecR
        rw [inv_neg, inv_one, Real.arccos_neg_one]
        refine ⟨Mathri.Atan.sp64_PIh.1, Mathri.Atan.sp64_pi.2.trans ?_⟩
        have := ulp_ge Real.pi
        have hp := Real.pi_gt_three
        rw [abs_of_pos Real.pi_pos, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
        linarith only [this, hp]
    · obtain ⟨fr, nr, pr⟩ := radL_near fa (by rw [va]; exact h1)
      rw [va] at nr
      rcases ones x with ⟨c, e⟩ | ⟨c, e⟩
      · rw [abs_of_nonneg (s1 c)] at h1 nr
        obtain ⟨fy, ey⟩ := h _ _ fr f1 pr.ne' (by rw [w1.2]; exact one_ne_zero)
        rw [w1.2, zpow_zero, one_mul] at ey
        rw [e]
        exact ⟨fy, pos_case h1 nr ey⟩
      · rw [abs_of_nonpos (s2 c)] at h1 nr
        obtain ⟨fy, ey⟩ := h _ _ fr fm1 pr.ne' (by rw [vm1]; norm_num)
        rw [vm1, zpow_zero, one_mul] at ey
        rw [e]
        have := neg_case h1 pr nr ey
        rw [neg_neg] at this
        exact ⟨fy, this⟩
  · unfold asecF
    rw [ite_eq_left (by decide)]
    exact (hz _ _ (by decide +kernel) (zero_of_magword (by decide +kernel)).2 (by decide +kernel)).trans
      (by decide +kernel)
  · unfold asecF
    rw [ite_eq_left (by decide)]
    exact (hinf _ _ (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  · unfold asecF
    rw [ite_eq_left (by decide)]
    exact (hinf _ _ (by decide +kernel) (by decide +kernel)).trans (by decide +kernel)
  · unfold asecF
    rw [ite_eq_right (by rw [dom_iff hx]; exact not_le.2 h1)]; exact sp64_isNaN_nan
  · unfold asecF
    rw [ite_eq_right (lt_nan_right (absW_nan hx))]; exact sp64_isNaN_nan

end Mathri.Special.Asec
