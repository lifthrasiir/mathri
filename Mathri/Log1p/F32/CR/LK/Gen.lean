/-
`mathri_log1pf_cr` with FMA (docs/log1pf.md): the kernel `LK` (`Mathri.Log.F32.CR.LK.Fn`) at `1 + x` for
`|x| ≥ 2^-7`, with its bracket test and the table of `mathri_logf_cr`, and the program of
`Mathri.Log1p.F32.CR.Gen` where the test fails and off the domain, as a cold function.
Smaller inputs take a product below `2^-25` and a polynomial, in line (`Mathri.Log1p.F32.CR.LK.Split`).
Correctly rounded in every rounding mode; the fast path needs no axiom, the fallback
`Mathri.TMD.log1pf_cell`.
-/
module

public import Mathri.Log.F32.CR.LK.Data
public import Mathri.Log1p.F32.CR.LK.Split
public import Mathri.Log1p.F32.CR.LK.ArmsData
public import Mathri.Log1p.F32.CR.Gen
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log1p.F32.CR.LK.Gen

open Mathri.Log.LK

/-- `mathri_log1pf_cr` with FMA. -/
def fn : Mathri.IR.Fn1 :=
  splitFn true Mathri.Log.F32.CR.LK.Data.W smE Mathri.Log1p.F32.CR.Gen.log1pfFn "log1pf_cr_slow" "log1pf_cr_small"
    "mathri_log1pf_cr"

/-- The small arm keeps the promise. -/
private theorem smF_spec (m : Mathri.IR.Mode) {f : FloatLib.Floats.Binary32 → FloatLib.Floats.Binary32} (hf : Log1pSpec32RM m f) :
    Log1pSpec32RM m (smF m smE f) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  have e := fun x h => smF_else m smE (f := f) (x := x) h
  have hi : ¬ (F32.Fin32 F32.inf32 ∧ -1 < F32.val F32.inf32 ∧ F32.val F32.inf32 ≠ 0) :=
    fun h => absurd h.1 (by decide)
  refine ⟨fun x hx hd h0 => ?_, (e _ hi).trans h2, (e _ fun h => absurd h.2.1 ?_).trans h3, fun x hx hx' => ?_,
    fun x hx h0 => ?_⟩
  · have eg : ∀ X : ℝ, Real.log (1 + X) = 1 * Real.log (1 + X) := fun X => by
      rw [one_mul]
    have h := h1 x hx hd h0
    rw [eg] at h ⊢
    exact smF_isRound m Mathri.Log.F32.CR.LK.Data.ok smE_ok h0 h
  · have := (Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2
    rw [this]; norm_num
  · rw [e x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h4 x hx hx'
  · rw [e x fun h => h.2.2 h0]; exact h5 x hx h0

/-- **`mathri_log1pf_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.log1pf_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log1pSpec32RM m (fn.runM m) := by
  have hs := Mathri.Log1p.F32.CR.Gen.log1pf_spec m
  obtain ⟨h1, h2, h3, h4, h5⟩ := Mathri.Log1p.tinyArmF_spec m (smF_spec m hs)
  rw [show fn.runM m = lkShell m Mathri.Log.F32.CR.LK.Data.W opTest (opArg m) (Mathri.Log1p.F32.CR.Gen.log1pfFn.runM m)
      (Mathri.Log1p.tinyArmF m (smF m smE (Mathri.Log1p.F32.CR.Gen.log1pfFn.runM m))) from splitFn_runM true m _ _ _ _ _ _]
  have e := fun x h => splitShell_else m Mathri.Log.F32.CR.LK.Data.W (Mathri.Log1p.F32.CR.Gen.log1pfFn.runM m)
    (Mathri.Log1p.tinyArmF m (smF m smE (Mathri.Log1p.F32.CR.Gen.log1pfFn.runM m))) (x := x) h
  have hi : ¬ (F32.Fin32 F32.inf32 ∧ -1 < F32.val F32.inf32 ∧ F32.val F32.inf32 ≠ 0) :=
    fun h => absurd h.1 (by decide)
  have hm : ¬ (F32.Fin32 (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ∧
      -1 < F32.val (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ∧
      F32.val (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ≠ 0) := fun h => by
    have := (Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2
    rw [this] at h
    norm_num at h
  refine ⟨fun x hx hd h0 => ?_, ⟨(e _ hi).trans h2, (e _ hm).trans h3, fun x hx hx' => ?_, fun x hx h0 => ?_⟩⟩
  · have eg : ∀ X : ℝ, Real.log (1 + X) = 1 * Real.log (1 + X) := fun X => by
      rw [one_mul]
    have h := h1 x hx hd h0
    have h' := hs.1 x hx hd h0
    rw [eg] at h h' ⊢
    exact splitShell_isRound m Mathri.Log.F32.CR.LK.Data.ok hx hd h' h
  · rw [e x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h4 x hx hx'
  · rw [e x fun h => h.2.2 h0]; exact h5 x hx h0

/-- `mathri_log1pf_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLog1pfCR where
  fn := fn
  theorem_ := "Mathri.Log1p.F32.CR.LK.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log1pSpec32CR_of_RM (spec .nearest)

end Mathri.Log1p.F32.CR.LK.Gen
