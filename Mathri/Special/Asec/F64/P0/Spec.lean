/-
**The binary64 `asec_p0` is faithful** (`asecF_spec`), with no axiom, given the contract of the `atan`
core (`Mathri.Atan.A64KerOK`): the core on the reduced argument is within `2^-55`, relative, of
`arctan S` or `arctan(1/S)` (`Mathri.Special.Acsc.P0.redK_spec`), `arccos(1/a) = arctan S = π/2 - arctan(1/S)` and
`arccos(-1/a) = π - arccos(1/a)`; from `2^54` up `asec x` is `π/2` to `2^-53`.
-/
module

public import Mathri.Special.Asec.F64.P0.Fn
public import Mathri.Special.Asec.Spec
import Mathri.Special.Acsc.F64.P0.Spec
import Mathri.Special.Acsc.F64.Spec
import Mathri.F64.Class
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Special.Asec.P0

open Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Acsc (radR w1 dom_iff asec_arctan)
open Mathri.Special.Acsc.P0 (rt redK redK_spec arctan_inv' radR_pos pi2_ulp arcsin_tiny)

private theorem w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := zero64_spec

private theorem w54 : Fin64 (d64 0x4350000000000000) ∧ val (d64 0x4350000000000000) = 2 ^ 54 := by
  have := of_decodes (w := 0x4350000000000000) (q := 2 ^ 54) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- **`asec x`** for a finite `|x| ≥ 1` but `1`. -/
theorem asecK_spec {W : A64Words} (hK : A64KerOK W) {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x)
    (va : val a = |val x|) (h1 : 1 ≤ |val x|) (hne : val x ≠ 1) :
    Fin64 (asecK W a x) ∧ |val (asecK W a x) - asecR (val x)| ≤ ulp (asecR (val x)) := by
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sp64_PI2_ok
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := sp64_PI_ok
  have hpi : 3 / 2 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  -- the two signs
  have hx : (0 < val x ∧ val x = val a ∧ asecR (val x) = Real.arccos (val a)⁻¹) ∨
      (¬ 0 < val x ∧ val x = -val a ∧ asecR (val x) = Real.pi - Real.arccos (val a)⁻¹) := by
    unfold asecR
    by_cases h : 0 < val x
    · rw [abs_of_pos h] at va
      exact Or.inl ⟨h, va.symm, by rw [va]⟩
    · rw [abs_of_nonpos (not_lt.1 h)] at va
      have e : val x = -val a := by rw [va, neg_neg]
      exact Or.inr ⟨h, e, by rw [e, inv_neg, Real.arccos_neg]⟩
  rw [← va] at h1
  unfold asecK
  by_cases h : a < d64 0x4350000000000000
  · rw [ite_eq_left h]
    rw [lt_iff fa w54.1, w54.2] at h
    by_cases h' : d64 0x3ff0000000000000 < a
    · rw [ite_eq_left h']
      rw [lt_iff w1.1 fa, w1.2] at h'
      have k := redK_spec hK fa h' h
      have hR := radR_pos h'
      rw [asec_arctan h1] at hx
      have ei := arctan_inv' hR
      rcases hx with ⟨p, -, e⟩ | ⟨p, -, e⟩
      · rw [ite_eq_left ((lt_iff w0.1 fx).2 (by rw [w0.2]; exact p)), e]
        by_cases hs : (rt a).1 < d64 0x3ff0000000000000
        · rw [ite_eq_left hs] at k ⊢; exact sp64_out_sum k
        · rw [ite_eq_right hs] at k ⊢
          rw [show Real.arctan (radR (val a)) = Real.pi / 2 - Real.arctan (radR (val a))⁻¹ by rw [ei]; ring]
          exact sp64_out_sub k g1 g2 g3 g4 g5 g6 sp64_pi_ge
      · rw [ite_eq_right (by rw [lt_iff w0.1 fx, w0.2]; exact p), e]
        by_cases hs : (rt a).1 < d64 0x3ff0000000000000
        · rw [ite_eq_left hs] at k ⊢; exact sp64_out_sub k j1 j2 j3 j4 j5 j6 hpi
        · rw [ite_eq_right hs] at k ⊢
          rw [show Real.pi - Real.arctan (radR (val a)) = Real.pi / 2 + Real.arctan (radR (val a))⁻¹ by
            rw [ei]; ring]
          exact sp64_out_add k g1 g2 g3 g4 g5 g6 sp64_pi_ge
    · rw [ite_eq_right h']
      rw [lt_iff w1.1 fa, w1.2, not_lt] at h'
      have e1 := le_antisymm h' h1
      rcases hx with ⟨-, e, -⟩ | ⟨p, -, e⟩
      · exact absurd (e.trans e1) hne
      · rw [ite_eq_right (by rw [lt_iff w0.1 fx, w0.2]; exact p), e, e1, inv_one, Real.arccos_one, sub_zero]
        refine ⟨sp64_PIh.1, sp64_pi.2.trans ?_⟩
        have u := ulp_ge_pow (v := Real.pi) (E := 1) (by
          rw [abs_of_pos Real.pi_pos]; norm_num; linarith only [Real.pi_gt_three])
        exact le_trans (by norm_num) u
  · rw [ite_eq_right h]
    rw [lt_iff fa w54.1, w54.2, not_lt] at h
    have h0 : 0 < val a := by linarith only [h1]
    have hi := inv_pos.2 h0
    have ht : (val a)⁻¹ ≤ 1 / 2 ^ 54 := by rw [one_div]; exact inv_anti₀ (by positivity) h
    obtain ⟨t1, t2⟩ := arcsin_tiny hi.le (ht.trans (by norm_num))
    have t3 : (1 : ℝ) / 2 ^ 54 * (1 + 1 / 2 ^ 54) ≤ 1 / 2 ^ 53 := by norm_num
    have t4 := t2.trans ((mul_le_mul_of_nonneg_right ht (by positivity)).trans t3)
    have t0 := hi.le.trans t1
    refine ⟨sp64_PI2h.1, pi2_ulp ?_⟩
    rcases hx with ⟨-, -, e⟩ | ⟨-, -, e⟩
    · rw [e, Real.arccos_eq_pi_div_two_sub_arcsin, abs_le]; constructor <;> linarith only [t0, t4]
    · rw [e, Real.arccos_eq_pi_div_two_sub_arcsin, abs_le]; constructor <;> linarith only [t0, t4]

/-- **`asec_p0` is faithful**, with no axiom. -/
theorem asecF_spec {W : A64Words} (hK : A64KerOK W) : AsecSpec64 (asecF W) 0 := by
  refine ⟨fun x hx h1 hne => ?_, ?_, ?_, ?_, fun x hx h1 => ?_, fun x hx => ?_⟩
  · obtain ⟨fa, va⟩ := absW_fin hx
    unfold asecF
    rw [ite_eq_left ((dom_iff hx).2 h1), zpow_zero, one_mul]
    exact asecK_spec hK fa hx va h1 hne
  · unfold asecF asecK
    rw [ite_eq_left (by decide), ite_eq_left (by decide), ite_eq_right (by decide),
      ite_eq_left (by decide)]; rfl
  · unfold asecF asecK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; rfl
  · unfold asecF asecK
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; rfl
  · unfold asecF
    rw [ite_eq_right (by rw [dom_iff hx]; exact not_le.2 h1)]; exact sp64_isNaN_nan
  · unfold asecF
    rw [ite_eq_right (lt_nan_right (absW_nan hx))]; exact sp64_isNaN_nan

end Mathri.Special.Asec.P0
