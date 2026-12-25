/-
`mathri_log10p1f_in` with FMA (docs/log10p1f.md): in round-to-nearest the neighbour test on the kernel `LK` of
`mathri_log10p1f_cr` at `1 + x` for `|x| ≥ 2^-7`, and on a polynomial for `2^-120 ≤ |x| < 2^-7`
(`Mathri.Log.LK.armInFn`); `Mathri.Log10p1.F32.IN.Inst.certified`, which alone needs the axiom, for the other
inputs, where the test fails and in the other rounding modes. The FMA-free variant is
`Mathri.Log10p1.F32.IN.NoFma`.
-/
module

public import Mathri.Log10.F32.CR.LK.Data
public import Mathri.Log1p.F32.CR.LK.ArmsFn
public import Mathri.Log1p.F32.CR.LK.ArmsData
public import Mathri.Log10p1.F32.IN.Inst
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log10p1.F32.IN.Gen

open Mathri.Log.LK

/-- `mathri_log10p1f_in` around the slow program `g`, with FMA or without (`nf`). -/
def fnOf (nf : Bool) (g : Mathri.IR.Fn1I) (cold : String) : Mathri.IR.Fn1I :=
  armInFn nf Mathri.Log10.F32.CR.LK.Data.W smB10 g cold "mathri_log10p1f_in"

/-- `mathri_log10p1f_in` with FMA. -/
def fn : Mathri.IR.Fn1I := fnOf false Inst.fn "log10p1f_in_full"

private theorem hg0 {g : Mathri.IR.Fn1I} (hg : ∀ m, Log10p1Spec32In (g.runM m)) : Log10p1Spec32In g.run :=
  g.runM_nearest ▸ hg .nearest

private theorem fast_spec (nf : Bool) {g : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32 × FloatLib.Floats.Binary32}
    (hg : Log10p1Spec32In g) : Log10p1Spec32In (armInF nf Mathri.Log10.F32.CR.LK.Data.W smB10 g) := by
  have eg : ∀ X : ℝ, l10p1 X = 1 / Real.log 10 * Real.log (1 + X) := fun X => by
    unfold l10p1 Real.logb; ring
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have e := fun x h => armInF_else nf Mathri.Log10.F32.CR.LK.Data.W smB10 (slow := g) (x := x) (h5 x) h
  have hm : ¬ (F32.Fin32 (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ∧
      -1 < F32.val (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ∧
      F32.val (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ≠ 0) := fun h => by
    have := (Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2
    rw [this] at h
    norm_num at h
  refine ⟨fun x hx hd => ?_, (e _ fun h => absurd h.1 (by decide)).trans h2, (e _ hm).trans h3,
    fun x hx hi => ?_, fun x hx h0 => ?_⟩
  · have h := h1 x hx hd
    by_cases h0 : F32.val x = 0
    · rwa [e x fun h => h.2.2 h0]
    rw [eg] at h ⊢
    exact armInF_spec nf Mathri.Log10.F32.CR.LK.Data.ok smB10_ok h0 h
  · rw [e x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h4 x hx hi
  · rw [e x fun h => h.2.2 h0]; exact h5 x hx h0

/-- **It keeps the promise of `g` in every rounding mode.** -/
theorem specOf (nf : Bool) {g : Mathri.IR.Fn1I} (hg : ∀ m, Log10p1Spec32In (g.runM m)) (cold : String)
    (m : Mathri.IR.Mode) : Log10p1Spec32In ((fnOf nf g cold).runM m) := by
  exact armInFn_spec nf Log10p1Spec32In _ _ (fast_spec nf (hg0 hg)) hg m

/-- **`mathri_log10p1f_in` with FMA keeps its promise in every rounding mode.** -/
theorem spec (m : Mathri.IR.Mode) : Log10p1Spec32In (fn.runM m) := specOf false Inst.spec _ m

/-- The enclosure with FMA. -/
def certified : CertifiedLog10p1fIn where
  fn := fn
  theorem_ := "Mathri.Log10p1.F32.IN.Gen.certified"
  sound := fn.runM_nearest ▸ spec .nearest

/-- `mathri_log10p1f_in` with FMA in every rounding mode. -/
def any : AnyModeIn where
  F := log10p1fIn
  onRun f := Log10p1Spec32In f
  promise_iff f := by
    show Log10p1Spec32In f.run ↔ Log10p1Spec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := fn
  implThm := "Mathri.Log10p1.F32.IN.Gen.certified"
  anyMode := spec
  theorem_ := "Mathri.Log10p1.F32.IN.Gen.spec"

end Mathri.Log10p1.F32.IN.Gen
