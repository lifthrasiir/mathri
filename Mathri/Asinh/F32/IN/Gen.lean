/-
`mathri_asinhf_in`, `mathri_acoshf_in` and `mathri_atanhf_in` with FMA, the strict enclosures of `arsinh x`,
`arcosh x` and `artanh x` in every rounding mode: the kernels of `mathri_<f>f_cr`, whose ends are cut from the
word of their value (`Mathri.Asinh.F32.IN.Arm`, `AsinhTab`, `AcoshTab`, `AtanhTab`), in front of the CellPoly
programs of `Mathri.Asinh.F32.IN.Inst`, which are the variants without FMA. The SPMD versions of `asinhf_in` and `atanhf_in`
run the programs of `Mathri.Asinh.F32.IN.Lanes`. The fast paths need no axiom, those
programs `Mathri.TMD.asinhf_cell`, `acoshf_cell` and `atanhf_cell`.
-/
module

public import Mathri.Asinh.F32.CR.Tab.AsinhData
public import Mathri.Asinh.F32.CR.Tab.AcoshData
public import Mathri.Asinh.F32.CR.LK.Data
public import Mathri.Asinh.F32.IN.Inst
public import Mathri.Asinh.F32.IN.AcoshTab
public import Mathri.Asinh.F32.IN.AsinhTab
public import Mathri.Asinh.F32.IN.AtanhTab
public import Mathri.Asinh.F32.IN.Lanes
public import Mathri.Log.F32.CR.LK.Data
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

/-! ## `asinhf_in` -/

/-- The program. -/
def asinhFn : Fn1I := asInFn AsinhData.tab Inst.asinhFn "asinhf_in_full" "mathri_asinhf_in"

/-- The slow program's ends on the tiny inputs. -/
theorem asinh_tiny (m : Mode) : Tiny32 F32.tinyBelowF (Inst.asinhFn.runM m) := fun x h => by
  refine (cpAsInFn_runM m _ CR.CellPoly.Inst.asinhf_hashOK _ x).trans ?_
  unfold cpAsInF
  simp only []
  rw [ite_eq_left (by rw [show (BitVec.ofNat 32 wCPLo).toNat = 0x39800000 from rfl]; exact h)]

theorem asinhf_spec (m : Mode) : AsinhSpec32In (asinhFn.runM m) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Inst.asinhf_spec m
  rw [show asinhFn.runM m = asInM m AsinhData.tab (Inst.asinhFn.runM m) from
    funext (asInFn_runM m _ (asinh_tiny m) _ _)]
  have e := fun x h => asInM_else m AsinhData.tab (Inst.asinhFn.runM m) (x := x) h
  refine ⟨fun x hx => asInM_spec m AsinhData.ok hx (h1 x hx),
    (e _ fun h => absurd h.1 (by decide)).trans h2, (e _ fun h => absurd h.1 (by decide)).trans h3,
    fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [e x fun h => not_fin_nan hx h.1]; exact h4 x hx
  · rw [e x fun h => h.2 h0]; exact h5 x hx h0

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

/-- The program. -/
def acoshFn : Fn1I := acInFn AcoshData.tab Inst.acoshFn "acoshf_in_full" "mathri_acoshf_in"

theorem acoshf_spec (m : Mode) : AcoshSpec32In (acoshFn.runM m) := by
  obtain ⟨h1, h2, h3⟩ := Inst.acoshf_spec m
  rw [show acoshFn.runM m = acInM m AcoshData.tab (Inst.acoshFn.runM m) from funext (acInFn_runM m _ _ _ _)]
  have e := fun x h => acInM_else m AcoshData.tab (Inst.acoshFn.runM m) (x := x) h
  refine ⟨fun x hx hd => acInM_spec m AcoshData.ok (h1 x hx hd),
    (e _ fun h => absurd h.1 (by decide)).trans h2, fun x hx hi => ?_⟩
  rw [e x fun h => hx ⟨h.1, h.2.le⟩]; exact h3 x hx hi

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

/-- The program. -/
def atanhFn : Fn1I := atInFn CR.LK.Data.W Inst.atanhFn "atanhf_in_full" "mathri_atanhf_in"

private theorem val_one : Mathri.F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 ∧
    Mathri.F32.val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = -1 := by
  have a := (Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2
  have b := (Mathri.F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)).2
  exact ⟨a.trans (by norm_num), b.trans (by norm_num)⟩

/-- The slow program's ends on the tiny inputs. -/
theorem atanh_tiny (m : Mode) : Tiny32 F32.tinyAboveF (Inst.atanhFn.runM m) := fun x h => by
  refine (cpAtInFn_runM m _ CR.CellPoly.Inst.atanhf_hashOK _ x).trans ?_
  unfold cpAtInF
  simp only []
  rw [ite_eq_left (by rw [show (BitVec.ofNat 32 wCPLo).toNat = 0x39800000 from rfl]; exact h)]

theorem atanhf_spec (m : Mode) : AtanhSpec32In (atanhFn.runM m) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Inst.atanhf_spec m
  rw [show atanhFn.runM m = atInM m CR.LK.Data.W (Inst.atanhFn.runM m) from
    funext (atInFn_runM m _ (atanh_tiny m) _ _)]
  have e := fun x h => atInM_else m CR.LK.Data.W (Inst.atanhFn.runM m) (x := x) h
  refine ⟨fun x hx hd => atInM_spec m CR.LK.Data.ok hx (h1 x hx hd),
    (e _ fun h => ?_).trans h2, (e _ fun h => ?_).trans h3, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have := h.2.1; rw [val_one.1] at this; norm_num at this
  · have := h.2.1; rw [val_one.2] at this; norm_num at this
  · rw [e x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h4 x hx
  · rw [e x fun h => h.2.2 h0]; exact h5 x hx h0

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

/-! ## The SPMD versions -/

/-- The program of `asinhf_in` with lanes. -/
def asinhVFn : Fn1I := asInVFn AsinhData.tab Inst.asinhFn "asinhf_in_full" "mathri_asinhf_in"

theorem asinhfV_spec (m : Mode) : AsinhSpec32In (asinhVFn.runM m) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Inst.asinhf_spec m
  rw [show asinhVFn.runM m = asInVM m AsinhData.tab (Inst.asinhFn.runM m) from
    funext (asInVFn_runM m _ (asinh_tiny m) _ _)]
  have e := fun x h => asInVM_else m AsinhData.tab (Inst.asinhFn.runM m) (x := x) h
  refine ⟨fun x hx => asInVM_spec m AsinhData.ok hx (h1 x hx),
    (e _ fun h => absurd h.1 (by decide)).trans h2, (e _ fun h => absurd h.1 (by decide)).trans h3,
    fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [e x fun h => not_fin_nan hx h.1]; exact h4 x hx
  · rw [e x fun h => h.2 h0]; exact h5 x hx h0

/-- The enclosure of `arsinh x`. -/
def asinhf_inV : CertifiedAsinhfIn where
  fn := asinhVFn
  theorem_ := "Mathri.Asinh.F32.IN.Gen.asinhf_inV"
  sound := asinhVFn.runM_nearest ▸ asinhfV_spec .nearest

/-- `mathri_asinhf_in` with FMA and lanes in every rounding mode. -/
def asinhVAny : AnyModeIn where
  F := asinhfIn
  onRun f := AsinhSpec32In f
  promise_iff f := by
    show AsinhSpec32In f.run ↔ AsinhSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := asinhVFn
  implThm := "Mathri.Asinh.F32.IN.Gen.asinhf_inV"
  anyMode := asinhfV_spec
  theorem_ := "Mathri.Asinh.F32.IN.Gen.asinhfV_spec"

/-- The program of `atanhf_in` with lanes. -/
def atanhVFn : Fn1I := atInVFn CR.LK.Data.W Inst.atanhFn "atanhf_in_full" "mathri_atanhf_in"

theorem atanhfV_spec (m : Mode) : AtanhSpec32In (atanhVFn.runM m) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := Inst.atanhf_spec m
  rw [show atanhVFn.runM m = atInVM m CR.LK.Data.W (Inst.atanhFn.runM m) from
    funext (atInVFn_runM m _ (atanh_tiny m) _ _)]
  have e := fun x h => atInVM_else m CR.LK.Data.W (Inst.atanhFn.runM m) (x := x) h
  refine ⟨fun x hx hd => atInVM_spec m CR.LK.Data.ok hx (h1 x hx hd),
    (e _ fun h => ?_).trans h2, (e _ fun h => ?_).trans h3, fun x hx => ?_, fun x hx h0 => ?_⟩
  · have := h.2.1; rw [val_one.1] at this; norm_num at this
  · have := h.2.1; rw [val_one.2] at this; norm_num at this
  · rw [e x fun h => hx ⟨h.1, h.2.1.le⟩]; exact h4 x hx
  · rw [e x fun h => h.2.2 h0]; exact h5 x hx h0

/-- The enclosure of `artanh x`. -/
def atanhf_inV : CertifiedAtanhfIn where
  fn := atanhVFn
  theorem_ := "Mathri.Asinh.F32.IN.Gen.atanhf_inV"
  sound := atanhVFn.runM_nearest ▸ atanhfV_spec .nearest

/-- `mathri_atanhf_in` with FMA and lanes in every rounding mode. -/
def atanhVAny : AnyModeIn where
  F := atanhfIn
  onRun f := AtanhSpec32In f
  promise_iff f := by
    show AtanhSpec32In f.run ↔ AtanhSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := atanhVFn
  implThm := "Mathri.Asinh.F32.IN.Gen.atanhf_inV"
  anyMode := atanhfV_spec
  theorem_ := "Mathri.Asinh.F32.IN.Gen.atanhfV_spec"

end Mathri.Asinh.F32.IN.Gen
