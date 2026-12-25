/-
`mathri_rsqrt_p2` on `2^-900 ≤ x < 2^1000`: `√x·(1/x)`, the root and the division side by side, where
`1/√x` waits for the root before it divides. Three roundings leave it within `3.2·2^-53/√x`
(`Mathri.Rsqrt.F64.fast_err`), below 4 ulp. Elsewhere `slow`, a whole program within 4 ulp, called cold.
No FMA.
-/
module

public import Mathri.Rsqrt.F64.CR.Fast
public import Mathri.Rsqrt.F64.Spec
public import Mathri.IR.Cold
import Mathri.Rsqrt.F64.CR.FastErr
import Mathri.Rsqrt.F64.CR.FastSpec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Special
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Rsqrt.F64.P2

open Mathri.IR Mathri.F64 Mathri.Rsqrt.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- The model. -/
def sideF (slow : Binary64 → Binary64) (x : Binary64) : Binary64 := if fRange x then fP x else slow x

/-- The program. The arm computes on `z = x` in the range and on `1` out of it, where an SPMD version
runs it too: `√x·(1/x)` would raise invalid at `±0` and overflow at a subnormal `x`. -/
def sideFn (slow : Fn1D) (slowName name : String) : Fn1D := ⟨name,
  -- c: [c, x]
  .note (.rem "sqrt(x)*(1/x) for 2^-900 <= x < 2^1000, within 3.2*2^-53 (relative).") <|
  .let_ "c" (.ult (.isub (.bits64 (v# 0)) (.word 0x07b0000000000000#64)) (.word 0x76c0000000000000#64))
  (.ite (.expect (v# 0) true)
    -- z: [z, c, x]
    (.let_ "z" (.ite (v# 0) (v# 1) (.f64 wOne64))
      (.mul64 (.sqrt64 (v# 0)) (.div64 (.f64 wOne64) (v# 0))))
    (slow.cold slowName (v# 1)))⟩

theorem sideFn_run (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (sideFn slow slowName name).run x = sideF slow.run x := by
  unfold sideFn sideF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h : fRange x
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h), ite_eq_left (show _ < _ from h)]; rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-- **The program is within 4 ulp**, given a slow path that is. -/
theorem sideFn_spec {slow : Fn1D} (hS : RsqrtSpec64 slow.run 2) (slowName name : String) :
    RsqrtSpec64 (sideFn slow slowName name).run 2 := by
  rw [show (sideFn slow slowName name).run = sideF slow.run from
    funext (sideFn_run slow slowName name)]
  obtain ⟨hin, e1, e2, e3, e4, e5, e6⟩ := hS
  have hp : ∀ {x : Binary64}, fRange x → Fin64 x ∧ 0 < val x := fun h =>
    ⟨(fRange_spec h).1, (two_zpow_pos _).trans_le (fRange_spec h).2.1⟩
  have hslow : ∀ {x : Binary64}, ¬ fRange x → sideF slow.run x = slow.run x := fun h => by
    unfold sideF; rw [ite_eq_right h]
  refine ⟨fun x hx hpos => ?_, ?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · by_cases h : fRange x
    · unfold sideF
      rw [ite_eq_left h]
      obtain ⟨-, h1, h2⟩ := fRange_spec h
      obtain ⟨fp, -, -, -, bp⟩ := fast_err hx h1 h2
      have hr : 0 ≤ rsqrtR (val x) := (inv_pos.2 (Real.sqrt_pos.2 hpos)).le
      have hu := ulp_ge (rsqrtR (val x))
      rw [abs_of_nonneg hr, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
      refine ⟨fp, bp.trans ?_⟩
      rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
      linarith only [hu, hr]
    · rw [hslow h]; exact hin x hx hpos
  · rw [hslow (by unfold fRange zero64; decide)]; exact e1
  · rw [hslow (by unfold fRange nzero64; decide)]; exact e2
  · rw [hslow (by unfold fRange inf64; decide)]; exact e3
  · rw [hslow (fun h => absurd (hp h).2 (not_lt.2 hneg.le))]; exact e4 x hx hneg
  · rw [hslow (by unfold fRange ninf64; decide)]; exact e5
  · rw [hslow (fun h => sp64_nan_not_fin hx (hp h).1)]; exact e6 x hx

end Mathri.Rsqrt.F64.P2
