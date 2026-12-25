/-
The fast path of `mathri_cbrt_in` with FMA, in round-to-nearest, on a normal `x`: the kernel of
`mathri_cbrt_cr` (`Mathri.Cbrt.F64.d6LetsIR`) and the neighbour test (`Mathri.F64.NbrS`).

    g, P                                            ∛x = g·(1 + W), P within 11.8·2^-64 of W (`dP_err`)
    w = a little less than half a unit of g
    lo = g + fma(g, P, -w);  hi = g + fma(g, P, w)
    [lo, hi] if they are neighbours in one binade, else slow(x)

`slow` is a whole `cbrt_in`, called cold: on about 1.5% of the inputs, among them the cubes of binary64
values (`lo = hi` there), and on the other `x`.
-/
module

public import Mathri.Cbrt.F64.CR.FastD6
public import Mathri.Cbrt.F64.Spec
public import Mathri.F64.NbrIR
public import Mathri.Promise.DualIn
import Mathri.Cbrt.F64.CR.D6Err
import Mathri.Cbrt.F64.CR.D6Word
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real

set_option exponentiation.threshold 2000

/-- `53·2^52 + δ·2^53` for `δ = 31/2048`. -/
def wNbrC : BitVec 64 := 0x03507c0000000000#64

/-- The Lean model. -/
noncomputable def d6InF (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if dNormal (bits64 x) then nbrSelS (nbrTQS wNbrC (dG (bits64 x)) (dP (bits64 x))) (slow x)
  else slow x

/-- The program. -/
def d6InFn (slow : Fn1DI) (slowName name : String) : Fn1DI := ⟨name,
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrt(x), normal x.") (.bits64 (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    (d6LetsIR (.note (.rem "\nlo, hi = g + (g*P -+ w): they enclose cbrt(x) if they are neighbours.")
      (nbrTQSIR wNbrC (.succ (.succ (.succ .zero))) .zero (slow.cold slowName (v# 13)))))
    (.note (.rem "\nSubnormals, zero, infinities and NaN.") (slow.cold slowName (v# 2)))))⟩

theorem d6InFn_run (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (d6InFn slow slowName name).run x = d6InF slow.run x := by
  unfold d6InFn d6LetsIR dGLetsIR dSigIR dRIR d6InF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h : dNormal (bits64 x)
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h),
      nbrTQSIR_eval (z := slow.run x) wNbrC _ _ _ (fun a b c => rfl)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-- **The fast path encloses strictly**, given a slow path that does. -/
theorem d6InFn_spec {slow : Fn1DI} (hS : CbrtSpec64In slow.run) (slowName name : String) :
    CbrtSpec64In (d6InFn slow slowName name).run := by
  rw [show (d6InFn slow slowName name).run = d6InF slow.run from
    funext (d6InFn_run slow slowName name)]
  obtain ⟨hin, hinf, hninf, hnan, hz⟩ := hS
  have hslow : ∀ x : Binary64, ¬ (Fin64 x ∧ val x ≠ 0) → d6InF slow.run x = slow.run x := by
    intro x hx
    unfold d6InF
    rw [ite_eq_right]
    intro h
    obtain ⟨h1, h2⟩ := (dNormal_iff (toNatBits_lt64 _)).1 h
    have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    exact hx ⟨fx, (val_word_sign x fx).2.2.1 (by omega)⟩
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold d6InF
    split_ifs with h
    · have hw := toNatBits_lt64 x
      obtain ⟨h1, h2⟩ := (dNormal_iff hw).1 h
      have hv := val_word hx h1
      obtain ⟨G', W, fG, vG, bG, hc, fP, bW, eP⟩ := dP_err hw h1 h2
      rw [← hv] at hc
      change Fin64 (dG (bits64 x)) at fG
      change val (dG (bits64 x)) = G' at vG
      change Fin64 (dP (bits64 x)) at fP
      change |val (dP (bits64 x)) - W| ≤ _ at eP
      have hx0 : (2 : ℝ) ^ (-1023 : ℤ) ≤ |val x| := by
        rw [hv, abs_mul, show |(if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (1 : ℝ) else -1)| = 1 by
          split_ifs <;> simp, one_mul]
        exact ((zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (wordAbs_bounds _).1).trans
          (le_abs_self _)
      have hP : |val (dP (bits64 x))| ≤ 161 / 100000 := by
        have e1 := abs_le.1 eP
        have e2 := abs_le.1 bW
        rw [abs_le]; constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2]
      have hG0 : (2 : ℝ) ^ (-900 : ℤ) ≤ |G'| := by
        have k1 : (2 : ℝ) ^ (-341 : ℤ) ≤ |cbrt (val x)| := by
          rw [← cbrt_abs, ← cbrt_two_zpow_three (-341)]
          exact cbrt_le_cbrt (by rwa [show (3 : ℤ) * -341 = -1023 by norm_num])
        have k2 : |1 + W| ≤ 2 := by
          have e2 := abs_le.1 bW
          rw [abs_le]; constructor <;> linarith only [e2.1, e2.2]
        rw [hc, abs_mul] at k1
        have k3 := mul_le_mul_of_nonneg_left k2 (abs_nonneg G')
        have k4 : (2 : ℝ) ^ (-900 : ℤ) * 2 ≤ 2 ^ (-341 : ℤ) := by norm_num
        linarith only [k1, k3, k4]
      refine nbrSelS_enclX (nbr_tqs (D := 31 * 2 ^ 42) (ε := 118 / 10 / 2 ^ 64) (κ := 161 / 100000)
        (by decide) (by norm_num) (by norm_num) fG fP (by rwa [vG]) (by
          rw [vG]; exact bG.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (by norm_num)
        hP ?_ (by norm_num)) (hin x hx)
      rw [vG, hc, show G' * val (dP (bits64 x)) + G' - G' * (1 + W) =
        (val (dP (bits64 x)) - W) * G' by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right eP (abs_nonneg _)
    · exact hin x hx
  · rw [hslow _ (fun h => absurd h.1 (by decide))]; exact hinf
  · rw [hslow _ (fun h => absurd h.1 (by decide))]; exact hninf
  · rw [hslow x (fun h => sp64_nan_not_fin hx h.1)]; exact hnan x hx
  · rw [hslow x (fun h => h.2 h0)]; exact hz x hx h0

end Mathri.Cbrt.F64
