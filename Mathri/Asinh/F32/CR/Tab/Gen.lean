/-
`mathri_asinhf_cr`, `mathri_acoshf_cr` and `mathri_atanhf_cr` with FMA (docs/asinhf.md): fast paths
with a bracket test, by cells (`asFn`, `acFn`) and on the kernel `LK` of the logarithms (`atFn`), and the
programs of `Mathri.Asinh.F32.CR.CellPoly.FmaInst` for the other inputs and where a test fails, as cold
functions. Correctly rounded in every rounding mode; the fast paths need no axiom, the fallbacks
`Mathri.TMD.asinhf_cell`, `acoshf_cell`, `atanhf_cell`.
-/
module

public import Mathri.Asinh.F32.CR.Tab.AsinhData
public import Mathri.Asinh.F32.CR.Tab.AcoshData
public import Mathri.Asinh.F32.CR.LK.Data
public import Mathri.Asinh.F32.CR.Tab.Asinh
public import Mathri.Asinh.F32.CR.Tab.Acosh
public import Mathri.Asinh.F32.CR.Tab.Atanh
public import Mathri.Asinh.F32.CR.CellPoly.FmaInst
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Asinh.F32.CR.Tab.Gen

open Mathri.Asinh Mathri.Asinh.Tab Mathri.Asinh.F32.CR.CellPoly FloatLib.Floats

private theorem not_fin_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) :
    ¬ Mathri.F32.Fin32 x := fun hf => by
  have := Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
    (x := ExecFloat.Binary.toModel x) h
  exact Bool.false_ne_true (this.symm.trans hf)

/-! ## `asinhf` -/

/-- `mathri_asinhf_cr` with FMA. -/
def asinhfFn : Mathri.IR.Fn1 :=
  asFn AsinhData.tab FmaInst.asinhfFn "asinhf_cr_slow" "mathri_asinhf_cr"

/-- **`mathri_asinhf_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.asinhf_cell`. -/
theorem asinhf_spec (m : Mathri.IR.Mode) : AsinhSpec32RM m (asinhfFn.runM m) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := FmaInst.asinhf_spec m
  rw [show asinhfFn.runM m = _ from asFn_runM m _ _ _ _]
  have e := fun x h => asShell_else m AsinhData.tab (FmaInst.asinhfFn.runM m) (x := x) h
  refine ⟨fun x hx h0 => asShell_isRound m AsinhData.ok hx h0 (h1 x hx h0),
    (e _ fun h => absurd h.1 (by decide)).trans h2, (e _ fun h => absurd h.1 (by decide)).trans h3,
    fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [e x fun h => not_fin_nan hx h.1]; exact h4 x hx
  · rw [e x fun h => h.2 h0]; exact h5 x hx h0

/-- `mathri_asinhf_cr` with FMA in round-to-nearest, as the family promises. -/
def asinhf_cr : CertifiedAsinhfCR where
  fn := asinhfFn
  theorem_ := "Mathri.Asinh.F32.CR.Tab.Gen.asinhf_cr"
  sound := (funext asinhfFn.runM_nearest : asinhfFn.runM .nearest = asinhfFn.run) ▸
    asinhSpec32CR_of_RM (asinhf_spec .nearest)

/-! ## `acoshf` -/

/-- `mathri_acoshf_cr` with FMA. -/
def acoshfFn : Mathri.IR.Fn1 :=
  acFn AcoshData.tab FmaInst.acoshfFn "acoshf_cr_slow" "mathri_acoshf_cr"

/-- **`mathri_acoshf_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.acoshf_cell`. -/
theorem acoshf_spec (m : Mathri.IR.Mode) : AcoshSpec32RM m (acoshfFn.runM m) := by
  obtain ⟨h1, h2, h3⟩ := FmaInst.acoshf_spec m
  rw [show acoshfFn.runM m = _ from acFn_runM m _ _ _ _]
  have e := fun x h => acShell_else m AcoshData.tab (FmaInst.acoshfFn.runM m) (x := x) h
  refine ⟨fun x hx hd => acShell_isRound m AcoshData.ok (h1 x hx hd),
    (e _ fun h => absurd h.1 (by decide)).trans h2, fun x hx hx' => ?_⟩
  rw [e x fun h => hx ⟨h.1, h.2.le⟩]; exact h3 x hx hx'

/-- `mathri_acoshf_cr` with FMA in round-to-nearest, as the family promises. -/
def acoshf_cr : CertifiedAcoshfCR where
  fn := acoshfFn
  theorem_ := "Mathri.Asinh.F32.CR.Tab.Gen.acoshf_cr"
  sound := (funext acoshfFn.runM_nearest : acoshfFn.runM .nearest = acoshfFn.run) ▸
    acoshSpec32CR_of_RM (acoshf_spec .nearest)

/-! ## `atanhf` -/

/-- `mathri_atanhf_cr` with FMA. -/
def atanhfFn : Mathri.IR.Fn1 :=
  atFn Mathri.Asinh.F32.CR.LK.Data.W FmaInst.atanhfFn "atanhf_cr_slow" "mathri_atanhf_cr"

private theorem val_one : Mathri.F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 ∧
    Mathri.F32.val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = -1 := by
  have a := (Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2
  have b := (Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2
  exact ⟨a.trans (by norm_num), b.trans (by norm_num)⟩

/-- **`mathri_atanhf_cr` with FMA is correctly rounded in every rounding mode**, under
`Mathri.TMD.atanhf_cell`. -/
theorem atanhf_spec (m : Mathri.IR.Mode) : AtanhSpec32RM m (atanhfFn.runM m) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := FmaInst.atanhf_spec m
  rw [show atanhfFn.runM m = _ from atFn_runM m _ _ _ _]
  have e := fun x h => atShell_else m Mathri.Asinh.F32.CR.LK.Data.W (FmaInst.atanhfFn.runM m)
    (x := x) h
  refine ⟨fun x hx hd h0 => atShell_isRound m Mathri.Asinh.F32.CR.LK.Data.ok hx h0 (h1 x hx hd h0),
    (e _ fun h => ?_).trans h2, (e _ fun h => ?_).trans h3, fun x hx => ?_, fun x hx => ?_,
    fun x hx h0 => atShell_zero m _ _ hx h0⟩
  · have := h.2; rw [val_one.1] at this; norm_num at this
  · have := h.2; rw [val_one.2] at this; norm_num at this
  · rw [e x fun h => hx ⟨h.1, h.2.le⟩]; exact h4 x hx
  · rw [e x fun h => not_fin_nan hx h.1]; exact h5 x hx

/-- `mathri_atanhf_cr` with FMA in round-to-nearest, as the family promises. -/
def atanhf_cr : CertifiedAtanhfCR where
  fn := atanhfFn
  theorem_ := "Mathri.Asinh.F32.CR.Tab.Gen.atanhf_cr"
  sound := (funext atanhfFn.runM_nearest : atanhfFn.runM .nearest = atanhfFn.run) ▸
    atanhSpec32CR_of_RM (atanhf_spec .nearest)

/-- `mathri_atanhf_cr_diff` with FMA: the same by two logarithms in place of a division. -/
def atanhfDiffFn : Mathri.IR.Fn1 :=
  atdFn Mathri.Asinh.F32.CR.LK.Data.W FmaInst.atanhfFn "atanhf_cr_diff_slow" "mathri_atanhf_cr_diff"

/-- **`mathri_atanhf_cr_diff` is correctly rounded in every rounding mode**, under
`Mathri.TMD.atanhf_cell`. -/
theorem atanhfDiff_spec (m : Mathri.IR.Mode) : AtanhSpec32RM m (atanhfDiffFn.runM m) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := FmaInst.atanhf_spec m
  rw [show atanhfDiffFn.runM m = _ from atdFn_runM m _ _ _ _]
  have e := fun x h => atdShell_else m Mathri.Asinh.F32.CR.LK.Data.W (FmaInst.atanhfFn.runM m)
    (x := x) h
  refine ⟨fun x hx hd h0 => atdShell_isRound m Mathri.Asinh.F32.CR.LK.Data.ok hx h0 (h1 x hx hd h0),
    (e _ fun h => ?_).trans h2, (e _ fun h => ?_).trans h3, fun x hx => ?_, fun x hx => ?_,
    fun x hx h0 => atdShell_zero m _ _ hx h0⟩
  · have := h.2; rw [val_one.1] at this; norm_num at this
  · have := h.2; rw [val_one.2] at this; norm_num at this
  · rw [e x fun h => hx ⟨h.1, h.2.le⟩]; exact h4 x hx
  · rw [e x fun h => not_fin_nan hx h.1]; exact h5 x hx

/-- `mathri_atanhf_cr_diff` in round-to-nearest, as the family promises. -/
def atanhf_cr_diff : CertifiedAtanhfCR where
  fn := atanhfDiffFn
  theorem_ := "Mathri.Asinh.F32.CR.Tab.Gen.atanhf_cr_diff"
  sound := (funext atanhfDiffFn.runM_nearest : atanhfDiffFn.runM .nearest = atanhfDiffFn.run) ▸
    atanhSpec32CR_of_RM (atanhfDiff_spec .nearest)

end Mathri.Asinh.F32.CR.Tab.Gen
