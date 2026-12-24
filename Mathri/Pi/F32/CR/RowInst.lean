/-
`mathri_sinpif_cr` and `mathri_cospif_cr` on targets with FMA, for every rounding mode
(docs/pif.md): the row kernel (`Mathri.Pi.F32.CR.Row`) in round-to-nearest-even, and the programs of
`Mathri.Pi.F32.CR.CellPoly.Inst` in its slow path and in the other modes. Each keeps
`SinPiSpec32RM m` (`CosPiSpec32RM m`) in every mode `m`, under the axioms of those programs,
`Mathri.TMD.sinpif_tmd` and `Mathri.TMD.sinpif_cell` (`cospif_tmd`, `cospif_cell`).
-/
module

public import Mathri.Pi.F32.CR.Row
public import Mathri.Pi.F32.CR.CellPoly.Inst

@[expose] public section

namespace Mathri.Pi.F32.CR.RowInst

open Mathri.Pi Mathri.TMD Mathri.IR

set_option maxRecDepth 100000 in
private theorem sin_hard : rowHardOK .sin sinpifHard = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem cos_hard : rowHardOK .cos cospifHard = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem cos_zero : rowZeroOK = true := by decide +kernel

/-- `mathri_sinpif_cr`: the row kernel to nearest-even. -/
def sinpif_fn : Fn1 :=
  Fn1.fastRn "mathri_sinpif_cr" "sinpif_cr_slow" (rowIR .sin CellPoly.Inst.sinpif_fn "sinpif_cr_slow")
    CellPoly.Inst.sinpif_fn

/-- **`mathri_sinpif_cr` is correctly rounded in every rounding mode.** -/
theorem sinpif_spec (m : Mode) : SinPiSpec32RM m (sinpif_fn.runM m) := by
  by_cases h : m = .nearest
  · subst h
    have e : sinpif_fn.runM .nearest = rowFn .sin CellPoly.Inst.sinpif_fn.run :=
      funext fun x => (sinpif_fn.runM_nearest x).trans (rowIR_eval _ _ _ x)
    rw [e]
    exact sinPiSpec32RM_of_cr (rowFn_sin CellPoly.Inst.sinpif_cr.sound sinpif_tmd sin_hard)
  · have e : sinpif_fn.runM m = CellPoly.Inst.sinpif_fn.runM m :=
      funext fun x => Fn1.fastRn_runM _ _ h _ _ x
    rw [e]
    exact CellPoly.Inst.sinpif_spec m

/-- `mathri_sinpif_cr` in round-to-nearest, as the family promises. -/
def sinpif_cr : CertifiedPi32 where
  which := .sin
  fn := sinpif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.RowInst.sinpif_spec"
  axiom_ := some "Mathri.TMD.sinpif_tmd, Mathri.TMD.sinpif_cell"
  sound := (funext sinpif_fn.runM_nearest : sinpif_fn.runM .nearest = sinpif_fn.run) ▸
    sinPiSpec32_of_RM (sinpif_spec .nearest)

/-- `mathri_cospif_cr`: the row kernel to nearest-even. -/
def cospif_fn : Fn1 :=
  Fn1.fastRn "mathri_cospif_cr" "cospif_cr_slow" (rowIR .cos CellPoly.Inst.cospif_fn "cospif_cr_slow")
    CellPoly.Inst.cospif_fn

/-- **`mathri_cospif_cr` is correctly rounded in every rounding mode.** -/
theorem cospif_spec (m : Mode) : CosPiSpec32RM m (cospif_fn.runM m) := by
  by_cases h : m = .nearest
  · subst h
    have e : cospif_fn.runM .nearest = rowFn .cos CellPoly.Inst.cospif_fn.run :=
      funext fun x => (cospif_fn.runM_nearest x).trans (rowIR_eval _ _ _ x)
    rw [e]
    exact cosPiSpec32RM_of_cr
      (rowFn_cos CellPoly.Inst.cospif_cr.sound cospif_tmd cos_hard cos_zero)
  · have e : cospif_fn.runM m = CellPoly.Inst.cospif_fn.runM m :=
      funext fun x => Fn1.fastRn_runM _ _ h _ _ x
    rw [e]
    exact CellPoly.Inst.cospif_spec m

/-- `mathri_cospif_cr` in round-to-nearest, as the family promises. -/
def cospif_cr : CertifiedPi32 where
  which := .cos
  fn := cospif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.RowInst.cospif_spec"
  axiom_ := some "Mathri.TMD.cospif_tmd, Mathri.TMD.cospif_cell"
  sound := (funext cospif_fn.runM_nearest : cospif_fn.runM .nearest = cospif_fn.run) ▸
    cosPiSpec32_of_RM (cospif_spec .nearest)

end Mathri.Pi.F32.CR.RowInst
