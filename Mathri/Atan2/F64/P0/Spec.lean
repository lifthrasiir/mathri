/-
**The binary64 `atan2_p0` is faithful** (`atan2G_p0`), given the core's contract `A64KerOK W`,
with no axiom. In the general case (`Mathri.Atan2.a2Gen_cases`):

* the tiny branch returns `RN(Q)`, and `Q` is within `2^-54` relative of `arctan Q`
  (`atan_tiny54`);
* the clamp returns `RN(π/2)` or `RN(π)`, within an ulp of `π/2 ± t` or `π - t`, `t ≤ 2^-55`
  (`clamp_faith`, for `t ≤ 2^-54`);
* the tail (`a2TailP0`) runs the reduction `a64DivS` of the binary64 `atan` on `A/B` (within
  `2^-65`), the core (within `2^-55` of `arctan Q`, `Mathri.Atan.sp64_ker`), and one of its
  combinations with `π/2` or `π` (`a2TailP0_faith`).
-/
module

public import Mathri.Atan2.F64.Spec
public import Mathri.Atan.F64.SpecKer
public import Mathri.Atan.F64.RedDivS

@[expose] public section

namespace Mathri.Atan2

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (A64Words A64KerOK wPI2h wPI2l wPIh wPIl sp64_ker sp64_out_sum sp64_out_sub
  sp64_out_add sp64_PI2_ok sp64_PI_ok sp64_pi_ge sp64_faith sp64_pi2 sp64_pi sp64_PI2h sp64_PIh
  a64DivS_spec)

set_option exponentiation.threshold 2000

/-- Below `2^-54`, `Q` is within `2^-54` relative of `arctan Q`. -/
private theorem atan_tiny54 {Q : ℝ} (h0 : 0 ≤ Q) (h : Q ≤ 1 / 2 ^ 54) :
    |Q - Real.arctan Q| ≤ Real.arctan Q / 2 ^ 54 := by
  have hQ : |Q| = Q := abs_of_nonneg h0
  have hs : Q ^ 2 ≤ 1 / 2 ^ 108 := by
    calc Q ^ 2 ≤ (1 / 2 ^ 54) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = 1 / 2 ^ 108 := by norm_num
  have hx1 : |Q| < 1 := by rw [hQ]; exact h.trans_lt (by norm_num)
  have he := Mathri.Real.atan_series_err hx1 1
  simp only [Finset.sum_range_one, pow_zero, one_mul, pow_one, Nat.cast_zero, mul_zero, zero_add,
    div_one] at he
  have hs1 : 0 < 1 - Q ^ 2 := by linarith only [hs]
  have he' : |Real.arctan Q - Q| * (1 - Q ^ 2) ≤ |Q| * Q ^ 2 := by rwa [le_div_iff₀ hs1] at he
  have h1 : |Q| * Q ^ 2 ≤ |Q| * (1 / 2 ^ 108) := mul_le_mul_of_nonneg_left hs (abs_nonneg Q)
  have h2 : |Real.arctan Q - Q| * (1 - 1 / 2 ^ 108) ≤ |Real.arctan Q - Q| * (1 - Q ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith only [hs]) (abs_nonneg _)
  have h3 : |Q| - |Real.arctan Q - Q| ≤ |Real.arctan Q| := by
    have := abs_sub_abs_le_abs_sub Q (Real.arctan Q)
    rw [abs_sub_comm] at this; linarith only [this]
  rw [abs_of_nonneg (Real.arctan_nonneg.2 h0)] at h3
  rw [abs_sub_comm]
  linarith only [he', h1, h2, h3, abs_nonneg (Real.arctan Q - Q), hQ]

/-- **The clamp**: `RN(π/2)` or `RN(π)` within an ulp of `a2G xpos inv t`, `0 ≤ t ≤ 2^-54`. -/
private theorem clamp_faith (xpos inv : Bool) (himp : xpos = true → inv = true) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1 / 2 ^ 54) :
    Fin64 (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh) ∧
      |val (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh) - a2G xpos inv t| ≤
        ulp (a2G xpos inv t) := by
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_lt_four
  have p2 := abs_le.1 sp64_pi2.2
  have p1 := abs_le.1 sp64_pi.2
  unfold a2G
  cases xpos <;> cases inv
  · -- `π - t`
    simp only [Bool.false_eq_true, ite_false]
    refine ⟨sp64_PIh.1, ?_⟩
    have hu := ulp_ge_pow (v := Real.pi - t) (E := 1)
      (by rw [abs_of_pos (by linarith only [hpi, h1])]; norm_num; linarith only [hpi, h1])
    rw [show (2 : ℝ) ^ ((1 : ℤ) - 52) = 2 / 2 ^ 52 by norm_num] at hu
    rw [abs_le]; constructor <;> linarith only [p1.1, p1.2, hu, h0, h1]
  · -- `π/2 + t`
    simp only [Bool.false_eq_true, ite_false, ite_true]
    refine ⟨sp64_PI2h.1, ?_⟩
    have hu := ulp_ge_pow (v := Real.pi / 2 + t) (E := 0)
      (by rw [abs_of_pos (by linarith only [hpi, h0])]; norm_num; linarith only [hpi, h0])
    rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
    rw [abs_le]; constructor <;> linarith only [p2.1, p2.2, hu, h0, h1]
  · exact absurd (himp rfl) (by simp)
  · -- `π/2 - t`
    simp only [ite_true]
    refine ⟨sp64_PI2h.1, ?_⟩
    have hu := ulp_ge_pow (v := Real.pi / 2 - t) (E := 0)
      (by rw [abs_of_pos (by linarith only [hpi, h1])]; norm_num; linarith only [hpi, h1])
    rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
    rw [abs_le]; constructor <;> linarith only [p2.1, p2.2, hu, h0, h1]

/-- The contract of a faithful tail: on `B ∈ [1/2, 1)`, `2^-55 ≤ A/B ≤ 1`, within an ulp of
`a2G xpos inv (arctan (A/B))`. -/
def TailFaith (tF : Binary64 → Binary64 → Bool → Bool → Binary64) : Prop :=
  ∀ (A B : Binary64) (xpos inv : Bool), Fin64 A → Fin64 B → 1 / 2 ≤ val B → val B < 1 →
    val A ≤ val B → 1 / 2 ^ 55 ≤ val A / val B →
    Fin64 (tF A B xpos inv) ∧
      |val (tF A B xpos inv) - a2G xpos inv (Real.arctan (val A / val B))| ≤
        ulp (a2G xpos inv (Real.arctan (val A / val B)))

/-- **The faithful tail** keeps the contract. -/
private theorem a2TailP0_faith {W : A64Words} (hK : A64KerOK W) : TailFaith (a2TailP0 fm W) := by
  intro A B xpos inv fA fB hB1 hB2 hAB hQ
  have hBp : 0 < val B := by linarith only [hB1]
  have hQp : 0 < val A / val B := lt_of_lt_of_le (by norm_num) hQ
  have hAp : 0 < val A := by
    have := mul_pos hQp hBp
    rwa [div_mul_cancel₀ _ hBp.ne'] at this
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨f1, f2, h3, h4, h5, h6⟩ := a64DivS_spec (fm := fm) fA fz fB (by linarith only [hAB, hB2])
    (by rw [vz, abs_zero]; positivity) hB1 (by linarith only [hB2]) hQ hAB
  rw [vz, add_zero] at h6
  have k := sp64_ker hK f1 f2 h3 h4 h5 hQp
    (h6.trans (div_le_div_of_nonneg_left hQp.le (by norm_num) (by norm_num)))
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sp64_PI2_ok
  obtain ⟨j1, j2, j3, j4, j5, j6⟩ := sp64_PI_ok
  have hpi : 3 / 2 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  unfold a2TailP0 a2G
  cases xpos <;> cases inv
  · exact sp64_out_sub k j1 j2 j3 j4 j5 j6 hpi
  · exact sp64_out_add k g1 g2 g3 g4 g5 g6 sp64_pi_ge
  · exact sp64_out_sum k
  · exact sp64_out_sub k g1 g2 g3 g4 g5 g6 sp64_pi_ge

/-- **`atan2` within an ulp** for a tail within an ulp, with no axiom. -/
private theorem atan2G_faith {tF : Binary64 → Binary64 → Bool → Bool → Binary64} (hT : TailFaith tF) :
    Atan2Spec64 (atan2G (a2Gen (fun a b => a / b) tF)) 0 := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2G_ends _⟩
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, -, -, hF, hout⟩ :=
    a2Gen_cases id (fun a b => a / b) tF hy hx hy0 hx0
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 ≤ val a / val b := div_nonneg ha.le hb.le
  obtain ⟨r, fr, er, hg⟩ : ∃ r : Binary64, Fin64 r ∧
      |val r - a2F (val y) (val x)| ≤ ulp (a2F (val y) (val x)) ∧
      a2Gen (fun a b => a / b) tF (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
        (bits64 y &&& 0x7fffffffffffffff#64) = r := by
    rw [hF]
    rcases hout with ⟨hxp, hinv, hQ, -, hr⟩ | ⟨himp, hQ, hr⟩ |
        ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
    · subst hxp hinv
      replace hQ := hQ.trans (by norm_num : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 54)
      have hQ1 : |val a / val b| ≤ 2 ^ (1023 : ℤ) := by
        rw [abs_of_nonneg hQ0]
        exact hQ.trans (by
          rw [show (1 : ℝ) / 2 ^ 54 = 2 ^ (-54 : ℤ) by norm_num]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
      have fq := div_fin fa fb hb.ne' hQ1
      refine ⟨a / b, fq, ?_, hr⟩
      rw [div_val fb fq]
      simp only [a2G, ite_true, Bool.false_eq_true, ite_false]
      exact sp64_faith (Real.arctan_nonneg.2 hQ0) (atan_tiny54 hQ0 hQ)
    · obtain ⟨f, e⟩ := clamp_faith xpos inv himp (Real.arctan_nonneg.2 hQ0)
        ((Real.arctan_le_self hQ0).trans (hQ.trans (by norm_num)))
      exact ⟨_, f, e, hr⟩
    · obtain ⟨f, e⟩ := hT A B xpos inv fA fB hB1 hB2 hAB hQ
      rw [hq] at e
      exact ⟨_, f, e, hr⟩
  obtain ⟨f, e, hu⟩ := shell64_close _ hy hx hy0 hx0 fr hg er
  refine ⟨f, ?_⟩
  rw [zpow_zero, one_mul, hu]; exact e

/-- **`atan2_p0` is faithful**, given the core's contract, with no axiom. -/
theorem atan2G_p0 {W : A64Words} (hK : A64KerOK W) :
    Atan2Spec64 (atan2G (a2Gen (fun a b => a / b) (a2TailP0 fm W))) 0 :=
  atan2G_faith (a2TailP0_faith hK)

end Mathri.Atan2
