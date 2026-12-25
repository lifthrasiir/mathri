/-
`mathri_asinhf_in`, `mathri_acoshf_in` and `mathri_atanhf_in` with FMA, the strict enclosures of `arsinh x`,
`arcosh x` and `artanh x` in every rounding mode: in round-to-nearest-even the kernels of `mathri_<f>f_cr`
with the neighbour test (`Mathri.Asinh.F32.IN.Tab`), in front of the CellPoly programs of
`Mathri.Asinh.F32.IN.Inst`, which run in the other modes too and are the variants without FMA. The fast paths
need no axiom, those programs `Mathri.TMD.asinhf_cell`, `acoshf_cell` and `atanhf_cell`.
-/
module

public import Mathri.Asinh.F32.CR.Tab.AsinhData
public import Mathri.Asinh.F32.CR.Tab.AcoshData
public import Mathri.Asinh.F32.CR.LK.Data
public import Mathri.Asinh.F32.IN.Inst
public import Mathri.Asinh.F32.IN.Tab
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Asinh.F32.IN.Gen

open Mathri.Asinh Mathri.Asinh.Tab Mathri.IR FloatLib.Floats
open Mathri.Asinh.F32.CR.Tab

private theorem not_fin_nan {x : Binary32} (h : ExecFloat.Binary.isNaN x = true) :
    ¬ Mathri.F32.Fin32 x := fun hf => by
  have := Formats.BinaryInterchange.Model.isFinite_eq_false_of_isNaN
    (x := ExecFloat.Binary.toModel x) h
  exact Bool.false_ne_true (this.symm.trans hf)

/-- `g` as the program of the other modes, a call. -/
def rest (g : Fn1I) (cold : String) : Fn1I := ⟨cold, g.cold cold (v# 0)⟩

/-! ## `asinhf_in` -/

/-- The program in round-to-nearest-even. -/
def asinhRn : Fn1I := asInRnFn AsinhData.tab Inst.asinhFn "asinhf_in_full" "mathri_asinhf_in"

theorem asinhRn_spec : AsinhSpec32In asinhRn.run := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Inst.asinhf_in.sound
  rw [show asinhRn.run = asInF AsinhData.tab Inst.asinhFn.run from funext (asInRnFn_run _ _ _ _)]
  have e := fun x h => asInF_else AsinhData.tab Inst.asinhFn.run (x := x) h
  refine ⟨fun x hx => asInF_spec AsinhData.ok hx (h1 x hx),
    (e _ fun h => absurd h.1 (by decide)).trans h2, (e _ fun h => absurd h.1 (by decide)).trans h3,
    fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [e x fun h => not_fin_nan hx h.1]; exact h4 x hx
  · rw [e x fun h => h.2 h0]; exact h5 x hx h0

/-- The program. -/
def asinhFn : Fn1I := F32.dualInFn "mathri_asinhf_in" asinhRn (rest Inst.asinhFn "asinhf_in_full")

theorem asinhf_spec (m : Mode) : AsinhSpec32In (asinhFn.runM m) :=
  F32.dualInFn_spec (g := rest Inst.asinhFn "asinhf_in_full") _ _ asinhRn_spec (fun m _ => Inst.asinhf_spec m) m

/-- The enclosure of `arsinh x`. -/
def asinhf_in : CertifiedAsinhfIn where
  fn := asinhFn
  theorem_ := "Mathri.Asinh.F32.IN.Gen.asinhf_in"
  sound := asinhFn.runM_nearest ▸ asinhf_spec .nearest

/-- `mathri_asinhf_in` with FMA in every rounding mode. -/
def asinhAny : AnyModeIn where
  F := asinhfIn
  onRun f := AsinhSpec32In f
  promise_iff f := by
    show AsinhSpec32In f.run ↔ AsinhSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := asinhFn
  implThm := "Mathri.Asinh.F32.IN.Gen.asinhf_in"
  anyMode := asinhf_spec
  theorem_ := "Mathri.Asinh.F32.IN.Gen.asinhf_spec"

/-! ## `acoshf_in` -/

/-- The program in round-to-nearest-even. -/
def acoshRn : Fn1I := acInRnFn AcoshData.tab Inst.acoshFn "acoshf_in_full" "mathri_acoshf_in"

theorem acoshRn_spec : AcoshSpec32In acoshRn.run := by
  obtain ⟨h1, h2, h3⟩ := Inst.acoshf_in.sound
  rw [show acoshRn.run = acInF AcoshData.tab Inst.acoshFn.run from funext (acInRnFn_run _ _ _ _)]
  have e := fun x h => acInF_else AcoshData.tab Inst.acoshFn.run (x := x) h
  refine ⟨fun x hx hd => acInF_spec AcoshData.ok (h1 x hx hd),
    (e _ fun h => absurd h.1 (by decide)).trans h2, fun x hx hi => ?_⟩
  rw [e x fun h => hx ⟨h.1, h.2.le⟩]; exact h3 x hx hi

/-- The program. -/
def acoshFn : Fn1I := F32.dualInFn "mathri_acoshf_in" acoshRn (rest Inst.acoshFn "acoshf_in_full")

theorem acoshf_spec (m : Mode) : AcoshSpec32In (acoshFn.runM m) :=
  F32.dualInFn_spec (g := rest Inst.acoshFn "acoshf_in_full") _ _ acoshRn_spec (fun m _ => Inst.acoshf_spec m) m

/-- The enclosure of `arcosh x`. -/
def acoshf_in : CertifiedAcoshfIn where
  fn := acoshFn
  theorem_ := "Mathri.Asinh.F32.IN.Gen.acoshf_in"
  sound := acoshFn.runM_nearest ▸ acoshf_spec .nearest

/-- `mathri_acoshf_in` with FMA in every rounding mode. -/
def acoshAny : AnyModeIn where
  F := acoshfIn
  onRun f := AcoshSpec32In f
  promise_iff f := by
    show AcoshSpec32In f.run ↔ AcoshSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := acoshFn
  implThm := "Mathri.Asinh.F32.IN.Gen.acoshf_in"
  anyMode := acoshf_spec
  theorem_ := "Mathri.Asinh.F32.IN.Gen.acoshf_spec"

/-! ## `atanhf_in` -/

/-- The program in round-to-nearest-even. -/
def atanhRn : Fn1I := atInRnFn CR.LK.Data.W Inst.atanhFn "atanhf_in_full" "mathri_atanhf_in"

private theorem val_one : Mathri.F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 ∧
    Mathri.F32.val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = -1 := by
  have a := (Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2
  have b := (Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2
  exact ⟨a.trans (by norm_num), b.trans (by norm_num)⟩

theorem atanhRn_spec : AtanhSpec32In atanhRn.run := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Inst.atanhf_in.sound
  rw [show atanhRn.run = atInF CR.LK.Data.W Inst.atanhFn.run from funext (atInRnFn_run _ _ _ _)]
  have e := fun x h => atInF_else CR.LK.Data.W Inst.atanhFn.run (x := x) h
  refine ⟨fun x hx hd => atInF_spec CR.LK.Data.ok hx (h1 x hx hd),
    (e _ fun h => ?_).trans h2, (e _ fun h => ?_).trans h3, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have := h.2.1; rw [val_one.1] at this; norm_num at this
  · have := h.2.1; rw [val_one.2] at this; norm_num at this
  · rw [e x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h4 x hx
  · rw [e x fun h => h.2.2 h0]; exact h5 x hx h0

/-- The program. -/
def atanhFn : Fn1I := F32.dualInFn "mathri_atanhf_in" atanhRn (rest Inst.atanhFn "atanhf_in_full")

theorem atanhf_spec (m : Mode) : AtanhSpec32In (atanhFn.runM m) :=
  F32.dualInFn_spec (g := rest Inst.atanhFn "atanhf_in_full") _ _ atanhRn_spec (fun m _ => Inst.atanhf_spec m) m

/-- The enclosure of `artanh x`. -/
def atanhf_in : CertifiedAtanhfIn where
  fn := atanhFn
  theorem_ := "Mathri.Asinh.F32.IN.Gen.atanhf_in"
  sound := atanhFn.runM_nearest ▸ atanhf_spec .nearest

/-- `mathri_atanhf_in` with FMA in every rounding mode. -/
def atanhAny : AnyModeIn where
  F := atanhfIn
  onRun f := AtanhSpec32In f
  promise_iff f := by
    show AtanhSpec32In f.run ↔ AtanhSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := atanhFn
  implThm := "Mathri.Asinh.F32.IN.Gen.atanhf_in"
  anyMode := atanhf_spec
  theorem_ := "Mathri.Asinh.F32.IN.Gen.atanhf_spec"

end Mathri.Asinh.F32.IN.Gen
