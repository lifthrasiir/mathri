/-
`mathri_log2p1f_cr` with FMA (docs/log2p1f.md): the kernel `LK` (`Mathri.Log.F32.CR.LK.Fn`) at `1 + x` for
`|x| ≥ 2^-7`, with its bracket test and the table of `mathri_log2f_cr`, and the program of
`Mathri.Log2p1.F32.CR.GenFma` where the test fails and off the domain, as a cold function.
Smaller inputs take a polynomial, in line (`Mathri.Log1p.F32.CR.LK.Split`).
Correctly rounded in every rounding mode; the fast path needs no axiom, the fallback
`Mathri.TMD.log2p1f_cell`.
-/
module

public import Mathri.Log2.F32.CR.LK.Data
public import Mathri.Log1p.F32.CR.LK.Split
public import Mathri.Log1p.F32.CR.LK.ArmsData
public import Mathri.Log2p1.F32.CR.GenFma

@[expose] public section

namespace Mathri.Log2p1.F32.CR.LK.Gen

open Mathri.Log.LK

/-- `mathri_log2p1f_cr` with FMA. -/
def fn : Mathri.IR.Fn1 :=
  splitFn false Mathri.Log2.F32.CR.LK.Data.W smB2 Mathri.Log2p1.F32.CR.GenFma.fn "log2p1f_cr_slow" "log2p1f_cr_small"
    "mathri_log2p1f_cr"

/-- **`mathri_log2p1f_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.log2p1f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log2p1Spec32RM m (fn.runM m) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := Mathri.Log2p1.F32.CR.GenFma.spec m
  rw [show fn.runM m = lkShell m Mathri.Log2.F32.CR.LK.Data.W opTest (opArg m) (Mathri.Log2p1.F32.CR.GenFma.fn.runM m)
      (smF m smB2 (Mathri.Log2p1.F32.CR.GenFma.fn.runM m)) from splitFn_runM false m _ _ _ _ _ _]
  have e := fun x h => (splitShell_else m Mathri.Log2.F32.CR.LK.Data.W (Mathri.Log2p1.F32.CR.GenFma.fn.runM m)
    (smF m smB2 (Mathri.Log2p1.F32.CR.GenFma.fn.runM m)) (x := x) h).trans (smF_else m smB2 h)
  have hi : ¬ (F32.Fin32 F32.inf32 ∧ -1 < F32.val F32.inf32 ∧ F32.val F32.inf32 ≠ 0) :=
    fun h => absurd h.1 (by decide)
  refine ⟨fun x hx hd h0 => ?_, ⟨fun x hx h0 => ?_, fun x hx h0 => ?_, fun x hx h0 => ?_, fun x hx => ?_,
      (e _ hi).trans h6, ?_⟩⟩
  · have eg : ∀ X : ℝ, log2p1R X = 1 / Real.log 2 * Real.log (1 + X) := fun X => by
      unfold log2p1R Real.logb; ring
    have h := h1 x hx hd h0
    rw [eg] at h ⊢
    exact splitShell_isRound m Mathri.Log2.F32.CR.LK.Data.ok hx hd h (smF_isRound m Mathri.Log2.F32.CR.LK.Data.ok smB2_ok h0 h)
  · rw [e x fun h => h.2.2 h0]; exact h2 x hx h0
  · rw [e x fun h => (ne_of_gt h.2.1) h0]; exact h3 x hx h0
  · rw [e x fun h => lt_asymm h0 h.2.1]; exact h4 x hx h0
  · rw [e x fun h => ?_]
    · exact h5 x hx
    · have := FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
        (x := FloatLib.Floats.ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans h.1)
  · rw [e _ fun h => absurd h.1 (by decide)]; exact h7

/-- `mathri_log2p1f_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLog2p1fCR where
  fn := fn
  theorem_ := "Mathri.Log2p1.F32.CR.LK.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log2p1Spec32CR_of_RM (spec .nearest)

end Mathri.Log2p1.F32.CR.LK.Gen
