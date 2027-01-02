/-
The certified `mathri_sincosf_cr`: `Mathri.Special.Sincos.F32.CR.Fn` with FMA (`rowFn`, and `laneFn` in the SPMD
versions and for the inputs outside the kernel of `rowFn`), `Mathri.Special.Sincos.F32.CR.Full` without. All are correctly rounded in every rounding mode, under the axioms of `mathri_sinf_cr` and `mathri_cosf_cr`.
-/
module

public import Mathri.Special.Sincos.Promise
public import Mathri.Special.Sincos.F32.CR.Fn
public import Mathri.Sin.F32.CR.CellPoly.Inst
public import Mathri.Cos.F32.CR.CellPoly.Inst
import Mathri.Special.Sincos.F32.CR.RowCert
import Mathri.Special.Sincos.F32.CR.LaneCert.Sin
import Mathri.Special.Sincos.F32.CR.LaneCert.Cos
import Mathri.Sin.F32.CR.RowCert
import Mathri.Cos.F32.CR.RowCert

@[expose] public section

namespace Mathri.Special.Sincos.F32.CR.Gen

open Mathri.IR Mathri.Sin Mathri.Sin.Row Mathri.Cos FloatLib.Floats

/-- The words of the CellPoly kernel of the cosine, on the tables of the sine. -/
private theorem words : { Sin.F32.CR.CellPoly.Data.W with cs := Cos.F32.CR.CellPoly.Data.W.cs } = Cos.F32.CR.CellPoly.Data.W := rfl

/-- The program without FMA, on every input. -/
def full : Fn1I := fullFn Sin.F32.CR.Gen.W Cos.F32.CR.Gen.W.ex Sin.F32.CR.CellPoly.Data.W Cos.F32.CR.CellPoly.Data.W.cs
  Sin.F32.CR.CellPoly.Data.H Sin.F32.CR.CellPoly.Data.E Cos.F32.CR.CellPoly.Data.H Cos.F32.CR.CellPoly.Data.E "mathri_sincosf_cr"

/-- The program of the SPMD versions with FMA, on every input. -/
def lanes : Fn1I := laneFn Sin.F32.CR.Gen.W Cos.F32.CR.Gen.W.ex Sin.F32.CR.CellPoly.Data.W Sin.F32.CR.CellPoly.Data.H
  Sin.F32.CR.CellPoly.Data.E Cos.F32.CR.CellPoly.Data.H Cos.F32.CR.CellPoly.Data.E "mathri_sincosf_cr"

/-- The program with FMA. -/
def fn : Fn1I := rowFn Sin.F32.CR.CellPoly.Data.H Sin.F32.CR.CellPoly.Data.E Cos.F32.CR.CellPoly.Data.H
  Cos.F32.CR.CellPoly.Data.E lanes "mathri_sincosf_cr"

/-- From the promise of each result in every mode. -/
private theorem crm {m : Mode} {f : Binary32 → Binary32 × Binary32} (hs : SinSpec32RM m fun x => (f x).1)
    (hc : CosSpec32RM m fun x => (f x).2) : Spec32CRM m f :=
  ⟨fun h => by subst h; exact ⟨sinSpecCR_of_RM hs, cosSpecCR_of_RM hc⟩, fun _ => ⟨hs, hc⟩⟩

private theorem full_sin (m : Mode) : SinSpec32RM m fun x => (full.runM m x).1 := by
  unfold full
  rw [fullFn_runM _ _ _ _ Sin.F32.CR.CellPoly.Gen.hashOK Cos.F32.CR.CellPoly.Gen.hashOK]
  by_cases h : m = .nearest
  · subst h
    simp only [ite_true]
    have := sinSpecRM_of_CR Sin.F32.CR.CellPoly.Gen.ok Sin.F32.CR.Gen.certified.sound
    rwa [show Sin.F32.CR.Gen.certified.fn.run = crSinF Sin.F32.CR.Gen.W from funext fun x => crFn_run _ _ x] at this
  · simp only [h, ite_false]
    exact scpF_sin Sin.F32.CR.CellPoly.Gen.ok Sin.F32.CR.CellPoly.Gen.cell m

private theorem full_cos (m : Mode) : CosSpec32RM m fun x => (full.runM m x).2 := by
  unfold full
  rw [fullFn_runM _ _ _ _ Sin.F32.CR.CellPoly.Gen.hashOK Cos.F32.CR.CellPoly.Gen.hashOK]
  by_cases h : m = .nearest
  · subst h
    simp only [ite_true]
    have := cosSpecRM_of_CR Cos.F32.CR.CellPoly.Gen.ok Cos.F32.CR.Gen.certified.sound
    rwa [show Cos.F32.CR.Gen.certified.fn.run = crCosF Cos.F32.CR.Gen.W from funext fun x => crCosFn_run _ _ x] at this
  · simp only [h, ite_false]
    rw [words]
    exact scpF_cos Cos.F32.CR.CellPoly.Gen.ok Cos.F32.CR.CellPoly.Gen.cell m

theorem full_spec (m : Mode) : Spec32CRM m (full.runM m) := crm (full_sin m) (full_cos m)

/-- The tables are those of the sine. -/
private theorem laneF_words (m : Mode) (E : List (ℕ × ℕ)) :
    laneF m true Sin.F32.CR.CellPoly.Data.W E = laneF m true Cos.F32.CR.CellPoly.Data.W E := rfl

private theorem lanes_nearest : lanes.runM .nearest = full.runM .nearest := laneFn_nearest ..

private theorem lanes_sin (m : Mode) : SinSpec32RM m fun x => (lanes.runM m x).1 := by
  by_cases h : m = .nearest
  · subst h; rw [lanes_nearest]; exact full_sin .nearest
  · unfold lanes
    rw [laneFn_runM _ _ _ Sin.F32.CR.CellPoly.Gen.hashOK Cos.F32.CR.CellPoly.Gen.hashOK _ h]
    exact laneF_sin Sin.F32.CR.CellPoly.Gen.ok Sin.F32.CR.CellPoly.Gen.cell m (Sin.F32.CR.RowCert.ok h) (LaneCert.Sin.ok h)

private theorem lanes_cos (m : Mode) : CosSpec32RM m fun x => (lanes.runM m x).2 := by
  by_cases h : m = .nearest
  · subst h; rw [lanes_nearest]; exact full_cos .nearest
  · unfold lanes
    rw [laneFn_runM _ _ _ Sin.F32.CR.CellPoly.Gen.hashOK Cos.F32.CR.CellPoly.Gen.hashOK _ h]
    simp only [laneF_words]
    exact laneF_cos Cos.F32.CR.CellPoly.Gen.ok Cos.F32.CR.CellPoly.Gen.cell m (Cos.F32.CR.RowCert.ok h) (LaneCert.Cos.ok h)

theorem lanes_spec (m : Mode) : Spec32CRM m (lanes.runM m) := crm (lanes_sin m) (lanes_cos m)

private theorem rn_sin {g : Binary32 → Binary32} (hg : SinSpec32RM .nearest g) : SinSpec32RM .nearest (rnF false g) := by
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold rnF <;> split_ifs with h
  · exact rnK_isRound Sin.F32.CR.CellPoly.Gen.ok Sin.F32.CR.CellPoly.Gen.cell RowCert.sin h
  · exact hg.1 x hx h0
  · exact absurd (dirIn_spec h).1 hx
  · exact hg.2.1 x hx
  · have := (dirIn_spec h).2.2.2.1; rw [h0, abs_zero] at this; norm_num at this
  · exact hg.2.2 x hx h0

private theorem rn_cos {g : Binary32 → Binary32} (hg : CosSpec32RM .nearest g) : CosSpec32RM .nearest (rnF true g) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> unfold rnF <;> split_ifs with h
  · exact rnK_isRound Cos.F32.CR.CellPoly.Gen.ok Cos.F32.CR.CellPoly.Gen.cell RowCert.cos h
  · exact hg.1 x hx
  · exact absurd (dirIn_spec h).1 hx
  · exact hg.2 x hx

/-- **`mathri_sincosf_cr` is correctly rounded in every rounding mode.** -/
theorem fn_spec (m : Mode) : Spec32CRM m (fn.runM m) := by
  unfold fn
  by_cases h : m = .nearest
  · subst h
    rw [rowFn_nearest]
    exact crm (rn_sin (lanes_sin .nearest)) (rn_cos (lanes_cos .nearest))
  · rw [rowFn_runM Sin.F32.CR.CellPoly.Gen.hashOK Cos.F32.CR.CellPoly.Gen.hashOK _ _ h]
    exact crm (dirF_sin Sin.F32.CR.CellPoly.Gen.ok Sin.F32.CR.CellPoly.Gen.cell m (Sin.F32.CR.RowCert.ok h) (lanes_sin m))
      (dirF_cos Cos.F32.CR.CellPoly.Gen.ok Cos.F32.CR.CellPoly.Gen.cell m (Cos.F32.CR.RowCert.ok h) (lanes_cos m))

/-! ## The registration -/

def any : CRModeIn := anySincosf fn "Mathri.Special.Sincos.F32.CR.Gen.fn_spec" fn_spec

def anyNoFma : CRModeIn := anySincosf full "Mathri.Special.Sincos.F32.CR.Gen.full_spec" full_spec

def anySpmd : CRModeIn := anySincosf lanes "Mathri.Special.Sincos.F32.CR.Gen.lanes_spec" lanes_spec

def crSpmd : InNf sincosfCR := ⟨lanes, "Mathri.Special.Sincos.F32.CR.Gen.lanes_spec", anySpmd.sound⟩

def cr : InImpl sincosfCR :=
  ⟨fn, "Mathri.Special.Sincos.F32.CR.Gen.fn_spec",
    some "Mathri.TMD.sinf_tmd, Mathri.TMD.cosf_tmd, Mathri.TMD.sinf_cell, Mathri.TMD.cosf_cell", any.sound,
    some ⟨full, "Mathri.Special.Sincos.F32.CR.Gen.full_spec", anyNoFma.sound⟩⟩

end Mathri.Special.Sincos.F32.CR.Gen
