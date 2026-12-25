/-
**The binary64 `acsc` is within `8` ulp** (`acscF_spec`), with no axiom, on any faithful `atan2`: the
argument `√(a² - 1)` is within `4·2^-53`, relative (`rad_near`), and `arctan` keeps its relative error
(`Mathri.F64.near_ulp`); from `2^27` up `acsc a = 1/a` to `2^-53`, relative.
-/
module

public import Mathri.Special.Acsc.F64.Fn
public import Mathri.Special.Acsc.Spec
public import Mathri.Atan2.Spec
import Mathri.Special.F32.Via64
import Mathri.F64.Class
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Special.Acsc

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem w27 : Fin64 (d64 0x41a0000000000000) ∧ val (d64 0x41a0000000000000) = 2 ^ 27 := by
  have := of_decodes (w := 0x41a0000000000000) (q := 2 ^ 27) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wlt1 : Fin64 (d64 0x3fefffffffffffff) ∧ val (d64 0x3fefffffffffffff) = 1 - 1 / 2 ^ 53 := by
  have := of_decodes (w := 0x3fefffffffffffff) (q := 1 - 1 / 2 ^ 53) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- The domain test of `acsc` and `asec`: `1 ≤ |x|`, on a finite `x`. -/
theorem dom_iff {x : Binary64} (hx : Fin64 x) :
    d64 0x3fefffffffffffff < d64 (absW x).toNat ↔ 1 ≤ |val x| := by
  obtain ⟨fa, va⟩ := absW_fin hx
  rw [lt_iff wlt1.1 fa, wlt1.2, va]
  constructor
  · intro h
    by_contra hc
    rw [not_le] at hc
    have hg := onGrid_val fa
    rw [va] at hg
    set v := |val x|
    have hv : 0 < v := lt_trans (by norm_num) h
    obtain ⟨n, hn⟩ := exists_int_of_le hg (-1) (by
      rw [abs_of_pos hv]; refine le_trans ?_ h.le; norm_num)
    rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hn
    have a1 : (n : ℝ) < 2 ^ 53 := by rw [hn] at hc; linarith only [hc]
    have a2 : (2 : ℝ) ^ 53 - 1 < n := by rw [hn] at h; linarith only [h]
    have b1 : n < 2 ^ 53 := by exact_mod_cast a1
    have b2 : (2 : ℤ) ^ 53 - 1 < n := by exact_mod_cast a2
    omega
  · intro h; exact lt_of_lt_of_le (by norm_num) h

/-- The sign bit is clear on a value at least `1`: `atan2` at `+1`. -/
private theorem bits_one : ExecFloat.Binary.toNatBits (d64 0x3ff0000000000000) = 0x3ff0000000000000 :=
  toNatBits_ofNatBits_lt _ (by norm_num)

/-- `rad 1 = 0`. -/
theorem rad_one {a : Binary64} (fa : Fin64 a) (h : val a = 1) : a = d64 0x3ff0000000000000 := by
  have hw := word_nonzero fa (by rw [h]; exact one_ne_zero)
  obtain ⟨-, s2, -, -⟩ := val_word_sign a fa
  have hs : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by
    by_contra hc
    have := s2 (by omega); rw [h] at this; exact absurd this (by norm_num)
  obtain ⟨c1, c2, c3⟩ := word_cmp fa (c := 0x3ff0000000000000) (by norm_num)
  have e1 : wordAbs 0x3ff0000000000000 = 1 := sp64_wa_one
  rw [e1, h, abs_one] at c1 c3
  have e : ExecFloat.Binary.toNatBits a % 2 ^ 63 = 0x3ff0000000000000 := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits a % 2 ^ 63) 0x3ff0000000000000 with c | c | c
    · exact absurd (c1 c) (lt_irrefl _)
    · exact c
    · exact absurd (c3 c) (lt_irrefl _)
  rw [Nat.mod_eq_of_lt hs] at e
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, e]

/-- **`acsc a`** for a finite `a ≥ 1`. -/
theorem acscK_spec {T : Binary64 → Binary64 → Binary64} (hT : Mathri.Atan2.Atan2Spec64 T 0)
    {a : Binary64} (fa : Fin64 a) (h1 : 1 ≤ val a) :
    Fin64 (acscK T a) ∧
      |val (acscK T a) - Real.arcsin (val a)⁻¹| ≤ 8 * ulp (Real.arcsin (val a)⁻¹) := by
  have h0 : 0 < val a := by linarith only [h1]
  unfold acscK
  split_ifs with h
  · rw [lt_iff fa w27.1, w27.2] at h
    rcases h1.eq_or_lt with h1 | h1
    · rw [rad_one fa h1.symm]
      have e : T (d64 0x3ff0000000000000) (rad (d64 0x3ff0000000000000)) =
          ExecFloat.Binary.ofNatBits 0x3ff921fb54442d18 :=
        (hT.2.2.2.1 _ _ w1.1 (by rw [w1.2]; exact one_ne_zero) (by decide +kernel)
          (zero_of_magword (by decide +kernel)).2).trans (by decide +kernel)
      rw [e, w1.2, inv_one, Real.arcsin_one]
      obtain ⟨-, k⟩ := Mathri.Atan.sp64_pi2
      refine ⟨Mathri.Atan.sp64_PI2h.1, k.trans ?_⟩
      have := ulp_ge (Real.pi / 2)
      have hp := Real.pi_gt_three
      rw [abs_of_pos (by linarith only [hp]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
      linarith only [this, hp]
    · obtain ⟨fr, nr, -, -, hr⟩ := rad_near fa h1 (h.le.trans (by norm_num))
      have hR : 0 ≤ (radR (val a))⁻¹ := inv_nonneg.2 (Real.sqrt_nonneg _)
      obtain ⟨fy, ey⟩ := hT.1 _ _ w1.1 fr (by rw [w1.2]; exact one_ne_zero) hr.ne'
      have e : Mathri.Real.atan2R (val (d64 0x3ff0000000000000)) (val (rad a)) =
          Real.arctan (val (rad a))⁻¹ := by
        unfold Mathri.Real.atan2R; rw [ite_eq_left hr, w1.2, one_div]
      rw [e, zpow_zero, one_mul] at ey
      rw [acsc_arctan h1]
      refine ⟨fy, (near_ulp Mathri.Real.subHom_arctan (by norm_num) (by norm_num) hR
        (nr.inv (by norm_num) (by norm_num)) ey).trans ?_⟩
      exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) (ulp_ge _))
  · rw [lt_iff fa w27.1, w27.2, not_lt] at h
    have hi := inv_pos.2 h0
    have ht : (val a)⁻¹ ≤ 1 / 2 ^ 26 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) ((by norm_num : (2 : ℝ) ^ 26 ≤ 2 ^ 27).trans h)
    have f : Fin64 (d64 0x3ff0000000000000 / a) := div_fin w1.1 fa h0.ne' (by
      rw [w1.2, one_div, abs_of_pos hi]
      exact ht.trans ((by norm_num : (1 : ℝ) / 2 ^ 26 ≤ 2 ^ (0 : ℤ)).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
    refine ⟨f, ?_⟩
    rw [div_val fa f, w1.2, one_div]
    refine (small_ulp (Mathri.Atan.sp64_asin_tiny (by rwa [abs_of_pos hi]))).trans ?_
    exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) (ulp_ge _))

theorem acscR_neg (v : ℝ) : acscR (-v) = -acscR v := by
  unfold acscR; rw [inv_neg, Real.arcsin_neg]

/-- **`acsc` is within `8` ulp**, with no axiom. -/
theorem acscF_spec {T : Binary64 → Binary64 → Binary64} (hT : Mathri.Atan2.Atan2Spec64 T 0) :
    AcscSpec64 (acscF T) 3 := by
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x hx h1 => ?_, fun x hx => ?_⟩
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold acscF
    rw [ite_eq_left ((dom_iff hx).2 h1)]
    have k := acscK_spec hT fa (by rw [va]; exact h1)
    rw [va] at k
    have := odd_shell (g := acscR) acscR_neg hx k.1 k.2
    rwa [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num] at this
  · unfold acscF acscK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · unfold acscF acscK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · unfold acscF
    rw [ite_eq_right (by rw [dom_iff hx]; exact not_le.2 h1)]; exact sp64_isNaN_nan
  · unfold acscF
    rw [ite_eq_right (lt_nan_right (absW_nan hx))]; exact sp64_isNaN_nan

end Mathri.Special.Acsc
