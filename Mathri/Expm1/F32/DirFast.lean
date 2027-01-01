/-
`Mathri.Exp2.e2FnGM` (`+∞` for `MAX`) of a program with a fast path (`Mathri.FastM.fastFn`) whose
inputs are all far from the overflow: the test is needed only on the slow path (`dirFastFn`), which is
printed in place (`Mathri.FastM.tabAnyFn`): vector code of its own in the SPMD versions, where inputs of
every magnitude need it for nearly every vector. It is what
the `pN` tiers with FMA run outside round-to-nearest, where a public name already pays for reading the
rounding mode.
-/
module

public import Mathri.Exp2.F32.AnyMode.CREnds
public import Mathri.Exp2.F32.AnyMode.TabAny
public import Mathri.Expm1.F32.WideFn

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.FastM FloatLib.Floats

/-- `fastFn` with `+∞` for `MAX` on the slow path. -/
def dirFastFn (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1) (sname name : String) : Fn1 :=
  tabAnyFn R ker (e2FnGM slow name) sname name

/-- **It is `e2FnGM` of the program**, where that is a correct rounding of `Y` and `|Y|` on the fast path is
at most `2^128·(1 - 2^-21)`. -/
theorem dirFastFn_runM {m : Mode} {R : Range} (hR : R.ok) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    {slow : Fn1} {crName : String} {Y : ℝ → ℝ}
    (hr : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
      F32.IsRound m (Y (F32.val x)) ((fastFn R ker slow crName).runM m x))
    (hY : ∀ X : ℝ, |X| < F32.wordAbs32 R.hi → |Y X| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) (sname name : String)
    (x : Binary32) :
    (dirFastFn R ker slow sname name).runM m x = (e2FnGM (fastFn R ker slow crName) name).runM m x := by
  by_cases h : R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ∧
      ¬ (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& R.mask = 0 ∧ R.mask ≠ 0)
  · obtain ⟨hx, h1, h2⟩ := range_mag hR h.1
    have h0 : F32.val x ≠ 0 := fun hc => by
      have := lt_of_lt_of_le (lt_of_lt_of_le (by positivity) (F32.wordAbs32_bounds R.lo).1) h1
      rw [hc, abs_zero] at this; exact lt_irrefl _ this
    rw [e2FnGM_main (hr x hx h0) (hY _ h2)]
    unfold dirFastFn
    rw [tabAnyFn_runM m R hK, fastFn_runM m R hK]
    unfold fastF
    simp only [h.1, h.2, ite_true, ite_false]
  · rw [e2FnGM_runM]
    unfold dirFastFn
    rw [tabAnyFn_runM m R hK, fastFn_runM m R hK]
    unfold fastF
    by_cases h1 : R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    · have h2 := not_not.1 fun hc => h ⟨h1, hc⟩
      simp only [h1, h2, ne_eq, not_false_eq_true, and_self, ite_true, e2FnGM_runM]
    · simp only [h1, ite_false, e2FnGM_runM]

end Mathri.Expm1
