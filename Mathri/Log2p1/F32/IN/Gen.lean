/-
`mathri_log2p1f_in` with FMA (docs/log2p1f.md): in round-to-nearest the neighbour test on the kernel `LK` of
`mathri_log2p1f_cr` at `1 + x` for `|x| ≥ 2^-7`, and on a polynomial for `2^-120 ≤ |x| < 2^-7`
(`Mathri.Log.LK.armInFn`); `Mathri.Log2p1.F32.IN.Inst.certified`, which alone needs the axiom, for the other
inputs, where the test fails and in the other rounding modes. The FMA-free variant is
`Mathri.Log2p1.F32.IN.NoFma`.
-/
module

public import Mathri.Log2.F32.CR.LK.Data
public import Mathri.Log1p.F32.CR.LK.ArmsFn
public import Mathri.Log1p.F32.CR.LK.ArmsData
public import Mathri.Log2p1.F32.IN.Inst
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log2p1.F32.IN.Gen

open Mathri.Log.LK

/-- `mathri_log2p1f_in` around the slow program `g`, with FMA or without (`nf`). -/
def fnOf (nf : Bool) (g : Mathri.IR.Fn1I) (cold : String) : Mathri.IR.Fn1I :=
  armInFn nf Mathri.Log2.F32.CR.LK.Data.W smB2 g cold "mathri_log2p1f_in"

/-- `mathri_log2p1f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := fnOf false Inst.fn "log2p1f_in_full"

private theorem hg0 {g : Mathri.IR.Fn1I} (hg : ∀ m, Log2p1Spec32In (g.runM m)) : Log2p1Spec32In g.run :=
  g.runM_nearest ▸ hg .nearest

private theorem fast_spec (nf : Bool) {g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32 × FloatLib.Floats.Binary32}
    (hg : Log2p1Spec32In g) : Log2p1Spec32In (armInF nf Mathri.Log2.F32.CR.LK.Data.W smB2 g) := by
  have eg : ∀ X : ℝ, log2p1R X = 1 / Real.log 2 * Real.log (1 + X) := fun X => by
    unfold log2p1R Real.logb; ring
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hg
  have e := fun x h => armInF_else nf Mathri.Log2.F32.CR.LK.Data.W smB2 (slow := g) (x := x) (h2 x) h
  refine ⟨fun x hx hd h0 => ?_, fun x hx h0 => ?_, fun x hx h0 => ?_, fun x hx h0 => ?_, fun x hx => ?_,
    ?_, ?_⟩
  · have h := h1 x hx hd h0
    rw [eg] at h ⊢
    exact armInF_spec nf Mathri.Log2.F32.CR.LK.Data.ok smB2_ok h0 h
  · rw [e x fun h => h.2.2 h0]; exact h2 x hx h0
  · rw [e x fun h => (ne_of_gt h.2.1) h0]; exact h3 x hx h0
  · rw [e x fun h => lt_asymm h0 h.2.1]; exact h4 x hx h0
  · rw [e x fun h => ?_]
    · exact h5 x hx
    · have := FloatLib.Floats.Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
        (x := FloatLib.Floats.ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans h.1)
  · rw [e _ fun h => absurd h.1 (by decide)]; exact h6
  · rw [e _ fun h => absurd h.1 (by decide)]; exact h7

/-- **It keeps the promise of `g` in every rounding mode.** -/
theorem specOf (nf : Bool) {g : Mathri.IR.Fn1I} (hg : ∀ m, Log2p1Spec32In (g.runM m)) (cold : String)
    (m : Mathri.IR.Mode) : Log2p1Spec32In ((fnOf nf g cold).runM m) := by
  exact armInFn_spec nf Log2p1Spec32In _ _ (fast_spec nf (hg0 hg)) hg m

/-- **`mathri_log2p1f_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Log2p1Spec32In (fn.runM m) := specOf false Inst.spec _ m

/-- The enclosure with FMA. -/
def certified : CertifiedLog2p1fIn where
  fn := fn
  theorem_ := "Mathri.Log2p1.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_log2p1f_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := log2p1fIn
  onRun f := Log2p1Spec32In f
  promise_iff f := by
    show Log2p1Spec32In f.run ↔ Log2p1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log2p1.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Log2p1.F32.IN.Gen.spec"

end Mathri.Log2p1.F32.IN.Gen
