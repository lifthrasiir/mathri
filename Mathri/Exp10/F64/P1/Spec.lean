/-
The binary64 `exp10_p1` (`Mathri.Exp10.e10P1Fn`) against its promise: within 2 ulp.

On `|x| < 304` (read off the word, which also excludes NaN and ±∞) the fast path is within 2 ulp
(`e10P1Fast_spec`). Elsewhere the result is `p0`'s, which keeps the ends of `Exp10SpecEnds64` and
is within 1 ulp (`e10F64_spec`). `e10P1Shell_spec` states this for any fast path, for the other
tiers on the same test.
-/
module

public import Mathri.Exp10.F64.P1.Kernel
public import Mathri.Exp10.F64.Spec
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The test of the fast path: `|x| < 304`, on the word. -/
abbrev e10P1Cond (x : Binary64) : Prop :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1T.toNat

private theorem wordAbs_p1T : wordAbs 0x4073000000000000 = 304 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- Below the word of `304`, `x` is finite and `|x| < 304`. -/
theorem e10P1_cond {x : Binary64} (h : e10P1Cond x) : Fin64 x ∧ |val x| < 304 := by
  unfold e10P1Cond at h
  rw [word64_abs_toNat, show wP1T.toNat = 0x4073000000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x4073000000000000) (by norm_num)).1 h
  rwa [wordAbs_p1T] at this

/-- **Within `2^N` ulp**, from a fast path within `2^N` ulp on `|x| < 304` and a slow function
within 1 ulp. -/
theorem e10P1Shell_spec {fast slow : Binary64 → Binary64} {N : ℤ} (hN : 0 ≤ N)
    (hfast : ∀ x : Binary64, Fin64 x → |val x| < 304 →
      Fin64 (fast x) ∧ |val (fast x) - (10 : ℝ) ^ val x| ≤ 2 ^ N * ulp ((10 : ℝ) ^ val x))
    (hslow : Exp10Spec64 slow 0) :
    Exp10Spec64 (fun x => if e10P1Cond x then fast x else slow x) N := by
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hslow
  have hT : Real.log 10 ≤ 2302586 / 10 ^ 6 := by
    obtain ⟨-, h2⟩ := ln10_mem
    have : (ln10Hi : ℝ) ≤ 2302586 / 10 ^ 6 := by unfold ln10Hi; norm_num
    linarith only [this, h2]
  have hT0 := log10_pos
  have hL1 : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hsmall : ∀ x : Binary64, |val x| < 304 → |val x * Real.log 10| < 700 := by
    intro x hx
    rw [abs_mul, abs_of_pos hT0]
    calc |val x| * Real.log 10 ≤ 304 * Real.log 10 := mul_le_mul_of_nonneg_right hx.le hT0.le
      _ ≤ 304 * (2302586 / 10 ^ 6) := mul_le_mul_of_nonneg_left hT (by norm_num)
      _ < 700 := by norm_num
  -- off the fast path, `p0`
  have hslowE : ∀ x : Binary64, ¬ (Fin64 x ∧ |val x| < 304) →
      (if e10P1Cond x then fast x else slow x) = slow x :=
    fun x hx => ite_eq_right_iff.2 (fun h => absurd (e10P1_cond h) hx)
  refine ⟨fun x hx hX => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩ <;>
    beta_reduce
  · by_cases hc : e10P1Cond x
    · rw [ite_eq_left hc]
      exact hfast x hx (e10P1_cond hc).2
    · rw [ite_eq_right hc]
      obtain ⟨hf, hb⟩ := hp0 x hx hX
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge ((10 : ℝ) ^ val x))
      have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ N := zpow_le_zpow_right₀ (by norm_num) hN
      exact mul_le_mul_of_nonneg_right this hu
  · rw [hslowE x (fun hc => by
      have := abs_lt.1 (hsmall x hc.2); linarith only [this.2, h, hL1])]
    exact hhi x hx h
  · rw [hslowE x (fun hc => by
      have := abs_lt.1 (hsmall x hc.2); linarith only [this.1, h, hL1])]
    exact hlo x hx h
  · rw [hslowE x (fun hc => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hc.1))]
    exact hnan x hx
  · rw [hslowE inf64 (fun hc => absurd hc.1 (by decide))]; exact hinf
  · rw [hslowE ninf64 (fun hc => absurd hc.1 (by decide))]; exact hninf

/-- **Within 2 ulp**, with no axiom. -/
theorem e10P1Fn_spec {V : E10P1Words} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ}
    (hI : E10P1Inst V inv M l2l c1 c2 c3 c4) (name : String) :
    Exp10Spec64 (e10P1Fn V name).run 1 := by
  rw [show (e10P1Fn V name).run = e10P1F V from funext (e10P1Fn_run V name)]
  obtain ⟨inv0, M0, l2l0, hI0⟩ := hI.p0
  exact e10P1Shell_spec (by norm_num)
    (fun x hx h => by rw [zpow_one]; exact e10P1Fast_spec hI hx h) (e10F64_spec hI0)

end Mathri.Exp10
