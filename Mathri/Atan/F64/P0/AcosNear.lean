/-
The programs of the binary64 `acos` on selects (`Mathri.Atan.acos64IRk`) with the arm for small arguments up to
`2^-26` instead of `2^-55` (`acosNear64IRk`): `π/2 - x` from the two parts of `π/2`, within an ulp. Of the inputs
spread over all exponents half of those above `2^-55` are there, and in the SPMD versions one of them took all the
lanes through the kernel.
-/
module

public import Mathri.Atan.F64.Fn
public import Mathri.Atan.Spec
public import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats
open Formats.BinaryInterchange

/-- `acos` around the function `K` on `a = |x|` and `x`'s word, `acos64IRk` with the wider first arm. -/
def acosNear64IRk (K : (Γ : List Ty) → Exp (.f64 :: .u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-26 gives pi/2 - x, x = 1 gives 0, x = -1 gives pi, |x| > 1 gives NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3e50000000000000#64))
      (.let_ "h" (.f64 wPI2h) (.let_ "l" (.sub64 (.f64 wPI2l) (v# 3)) (.add64 (v# 1) (v# 0))))
      (.let_ "a" (.ofBits64 (v# 0)) (.let_ "ux" (v# 2) (.let_ "a" (v# 1) (K _)))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wPIh))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- `π/2 - x` in two additions is within an ulp of `arccos x`. -/
private theorem near_ulp {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 1 / 2 ^ 26) :
    Fin64 (d64 wPI2h + (d64 wPI2l - x)) ∧
      |val (d64 wPI2h + (d64 wPI2l - x)) - Real.arccos (val x)| ≤ ulp (Real.arccos (val x)) := by
  obtain ⟨fh, vh⟩ := sp64_PI2h
  obtain ⟨fl, vl⟩ := sp64_PI2l
  have big : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (le_of_eq (zpow_one (2 : ℝ)).symm) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have X := abs_le.1 h
  have q0 : (0 : ℝ) < 4967757600021511 / 2 ^ 106 := by positivity
  have q1 : (4967757600021511 : ℝ) / 2 ^ 106 + 1 / 2 ^ 26 ≤ 1 / 2 ^ 25 := by norm_num
  have hl : |val (d64 wPI2l) - val x| ≤ 1 / 2 ^ 25 := by
    rw [vl, abs_le]; constructor <;> linarith only [X.1, X.2, q0, q1]
  have fL := sub_fin fl fx (hl.trans (le_trans (by norm_num) big))
  have eL := rn_err (val (d64 wPI2l) - val x)
  rw [← sub_val fL] at eL
  have b1 := div_le_div_of_nonneg_right hl (by positivity : (0 : ℝ) ≤ 2 ^ 53)
  have q2 : (1 : ℝ) / 2 ^ 25 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 77 := by norm_num
  have E := abs_le.1 (eL.trans (by linarith only [b1, q2]) : _ ≤ (1 : ℝ) / 2 ^ 77)
  have L := abs_le.1 hl
  have q3 : (884279719003555 : ℝ) / 2 ^ 49 + 1 / 2 ^ 25 + 1 / 2 ^ 77 ≤ 8 / 5 := by norm_num
  have q4 : (0 : ℝ) ≤ 884279719003555 / 2 ^ 49 - 1 / 2 ^ 25 - 1 / 2 ^ 77 := by norm_num
  have hz : |val (d64 wPI2h) + val (d64 wPI2l - x)| ≤ 8 / 5 := by
    rw [vh, abs_le]; constructor <;> linarith only [E.1, E.2, L.1, L.2, q3, q4]
  have fy := add_fin fh fL (hz.trans (le_trans (by norm_num) big))
  have ey := rn_err (val (d64 wPI2h) + val (d64 wPI2l - x))
  rw [← add_val fy] at ey
  have b2 := div_le_div_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ 2 ^ 53)
  have Y := abs_le.1 (ey.trans (add_le_add_left b2 _))
  have A := abs_le.1 (fk_asin_small h)
  have b3 := div_le_div_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 54)
  have P := abs_le.1 sp64_pi2.1
  have hpi := Real.pi_gt_three
  refine ⟨fy, ?_⟩
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  have q5 : 3 / 4 * ((1 : ℝ) / 2 ^ 26 / 2 ^ 54) + 1 / 2 ^ 26 ≤ 1 / 2 := by norm_num
  have hu := ulp_ge_pow (v := Real.pi / 2 - Real.arcsin (val x)) (E := 0)
    (by
      have : (1 : ℝ) ≤ Real.pi / 2 - Real.arcsin (val x) := by linarith only [hpi, A.2, b3, X.2, q5]
      rw [abs_of_pos (by linarith only [this])]; norm_num; linarith only [this])
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  have q6 : (8 : ℝ) / 5 / 2 ^ 53 + 1 / 2 ^ 200 + 1 / 2 ^ 77 + 1 / 2 ^ 90 + 3 / 4 * (1 / 2 ^ 26 / 2 ^ 54) ≤
      1 / 2 ^ 52 := by norm_num
  rw [abs_le]
  constructor <;> linarith only [Y.1, Y.2, E.1, E.2, P.1, P.2, A.1, A.2, b3, hu, q6]

theorem acosNear64_spec {K : (Γ : List Ty) → Exp (.f64 :: .u64 :: Γ) .f64} {name : String} {p : ℤ} (hp : 0 ≤ p)
    (h : AcosSpec64 (⟨name, acos64IRk K⟩ : Fn1D).run p) : AcosSpec64 (⟨name, acosNear64IRk K⟩ : Fn1D).run p := by
  have key : ∀ x, (⟨name, acosNear64IRk K⟩ : Fn1D).run x = (⟨name, acos64IRk K⟩ : Fn1D).run x ∨
      (Fin64 x ∧ |val x| ≤ 1 / 2 ^ 26 ∧
        (⟨name, acosNear64IRk K⟩ : Fn1D).run x = d64 wPI2h + (d64 wPI2l - x)) := by
    intro x
    unfold Fn1D.run acosNear64IRk acos64IRk
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    by_cases s : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e50000000000000#64).toNat
    · right
      have s' := s
      rw [show bits64 x = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) from rfl, sp64_absW] at s'
      change _ < 0x3e50000000000000 at s'
      have fx : Fin64 x := (sp64_dom (by unfold wOne64; omega)).1
      have a := sp64_abs_le_of fx (c := 0x3e50000000000000) (by norm_num) s'
      rw [sp64_wa_as, max_eq_left (by norm_num)] at a
      rw [ite_eq_left (s.trans (by decide)), ite_eq_left s]
      exact ⟨fx, a, rfl⟩
    · left
      have s2 : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3c80000000000000#64).toNat := fun t =>
        s (t.trans (by decide))
      rw [ite_eq_right s, ite_eq_right s2]
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun x fx hx => ?_, fun x hx => ?_⟩ <;> rcases key x with e | ⟨fx', a, e⟩ <;> rw [e]
  · exact h1 x fx hx
  · obtain ⟨f, b⟩ := near_ulp fx a
    exact ⟨f, b.trans (le_mul_of_one_le_left ((mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge _))
      (one_le_zpow₀ (by norm_num) hp))⟩
  · exact h2 x hx
  · exact absurd ⟨fx', a.trans (by norm_num)⟩ hx

end Mathri.Atan
