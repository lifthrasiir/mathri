/-
`mathri_log10p1f_cr` with FMA (docs/log10p1f.md): the kernel `LK` (`Mathri.Log.F32.CR.LK.Fn`) at `1 + x` for
`|x| ≥ 2^-7`, with its bracket test and the table of `mathri_log10f_cr`, and the program of
`Mathri.Log10p1.F32.Inst` where the test fails and off the domain, as a cold function.
Smaller inputs take a polynomial, in line (`Mathri.Log1p.F32.CR.LK.Split`).
Correctly rounded in every rounding mode; the fast path needs no axiom, the fallback
`Mathri.TMD.log10p1f_cell`.
-/
module

public import Mathri.Log10.F32.CR.LK.Data
public import Mathri.Log1p.F32.CR.LK.Split
public import Mathri.Log1p.F32.CR.LK.ArmsData
public import Mathri.Log10p1.F32.Inst
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Log10p1.F32.CR.LK.Gen

open Mathri.Log.LK

/-- `mathri_log10p1f_cr` with FMA. -/
def fn : Mathri.IR.Fn1 :=
  splitFn false Mathri.Log10.F32.CR.LK.Data.W smB10 Mathri.Log10p1.F32.Inst.crFn "log10p1f_cr_slow" "log10p1f_cr_small"
    "mathri_log10p1f_cr"

/-- **`mathri_log10p1f_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.log10p1f_cell`. -/
theorem spec (m : Mathri.IR.Mode) : Log10p1Spec32RM m (fn.runM m) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Mathri.Log10p1.F32.Inst.log10p1f_spec m
  rw [show fn.runM m = lkShell m Mathri.Log10.F32.CR.LK.Data.W opTest (opArg m) (Mathri.Log10p1.F32.Inst.crFn.runM m)
      (smF m smB10 (Mathri.Log10p1.F32.Inst.crFn.runM m)) from splitFn_runM false m _ _ _ _ _ _]
  have e := fun x h => (splitShell_else m Mathri.Log10.F32.CR.LK.Data.W (Mathri.Log10p1.F32.Inst.crFn.runM m)
    (smF m smB10 (Mathri.Log10p1.F32.Inst.crFn.runM m)) (x := x) h).trans (smF_else m smB10 h)
  have hi : ¬ (F32.Fin32 F32.inf32 ∧ -1 < F32.val F32.inf32 ∧ F32.val F32.inf32 ≠ 0) :=
    fun h => absurd h.1 (by decide)
  have hm : ¬ (F32.Fin32 (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ∧
      -1 < F32.val (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ∧
      F32.val (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) ≠ 0) := fun h => by
    have := (Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2
    rw [this] at h
    norm_num at h
  refine ⟨fun x hx hd h0 => ?_, ⟨(e _ hm).trans h2, fun x hx hx' => ?_, (e _ hi).trans h4, fun x hx h0 => ?_⟩⟩
  · have eg : ∀ X : ℝ, l10p1 X = 1 / Real.log 10 * Real.log (1 + X) := fun X => by
      unfold l10p1 Real.logb; ring
    have h := h1 x hx hd h0
    rw [eg] at h ⊢
    exact splitShell_isRound m Mathri.Log10.F32.CR.LK.Data.ok hx hd h (smF_isRound m Mathri.Log10.F32.CR.LK.Data.ok smB10_ok h0 h)
  · rw [e x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h3 x hx hx'
  · rw [e x fun h => h.2.2 h0]; exact h5 x hx h0

/-- `mathri_log10p1f_cr` with FMA in round-to-nearest, as the family promises. -/
def cr : CertifiedLog10p1fCR where
  fn := fn
  theorem_ := "Mathri.Log10p1.F32.CR.LK.Gen.cr"
  sound := (funext fn.runM_nearest : fn.runM .nearest = fn.run) ▸ log10p1Spec32CR_of_RM (spec .nearest)

end Mathri.Log10p1.F32.CR.LK.Gen
