/-
`mathri_tanpif_cr` on targets with FMA, for every rounding mode (docs/pif.md): the row kernel
(`Mathri.Pi.F32.CR.TanRow`) in round-to-nearest-even, and the program of
`Mathri.Pi.F32.CR.CellPoly.Inst` in its slow path and in the other modes. It keeps
`TanPiSpec32RM m` in every mode `m`, under the axioms of that program, `Mathri.TMD.tanpif_tmd` and
`Mathri.TMD.tanpif_cell`.
-/
module

public import Mathri.Pi.F32.CR.TanRow
public import Mathri.Pi.F32.CR.CellPoly.Inst

@[expose] public section

namespace Mathri.Pi.F32.CR.TanRowInst

open Mathri.Pi Mathri.TMD Mathri.IR

set_option maxRecDepth 100000 in
private theorem hard : trHardOK tanpifHard = true := by decide +kernel

/-- `mathri_tanpif_cr`: the row kernel to nearest-even. -/
def tanpif_fn : Fn1 :=
  Fn1.fastRn "mathri_tanpif_cr" "tanpif_cr_slow" (trIR CellPoly.Inst.tanpif_fn "tanpif_cr_slow")
    CellPoly.Inst.tanpif_fn

/-- **`mathri_tanpif_cr` is correctly rounded in every rounding mode.** -/
theorem tanpif_spec (m : Mode) : TanPiSpec32RM m (tanpif_fn.runM m) := by
  by_cases h : m = .nearest
  · subst h
    have e : tanpif_fn.runM .nearest = trFn CellPoly.Inst.tanpif_fn.run :=
      funext fun x => (tanpif_fn.runM_nearest x).trans (trIR_eval _ _ x)
    rw [e]
    exact tanPiSpec32RM_of_cr (trFn_tan CellPoly.Inst.tanpif_cr.sound tanpif_tmd hard)
  · have e : tanpif_fn.runM m = CellPoly.Inst.tanpif_fn.runM m :=
      funext fun x => Fn1.fastRn_runM _ _ h _ _ x
    rw [e]
    exact CellPoly.Inst.tanpif_spec m

/-- `mathri_tanpif_cr` in round-to-nearest, as the family promises. -/
def tanpif_cr : CertifiedPi32 where
  which := .tan
  fn := tanpif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.TanRowInst.tanpif_spec"
  axiom_ := some "Mathri.TMD.tanpif_tmd, Mathri.TMD.tanpif_cell"
  sound := (funext tanpif_fn.runM_nearest : tanpif_fn.runM .nearest = tanpif_fn.run) ▸
    tanPiSpec32_of_RM (tanpif_spec .nearest)

end Mathri.Pi.F32.CR.TanRowInst
