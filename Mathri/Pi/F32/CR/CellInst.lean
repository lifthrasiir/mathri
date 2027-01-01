/-
What the SPMD versions of `mathri_{sin,cos,tan}pif_cr` run on targets with FMA other than the Apple M4: the cell
polynomials (`Mathri.Pi.F32.CR.CellPoly.Inst`) in every mode. There the gathers and the branches of the row kernels
(`LaneInst`) cost more than they save on 8 and 16 lanes.
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Inst

@[expose] public section

namespace Mathri.Pi.F32.CR.CellInst

open Mathri.Pi Mathri.IR

/-- `mathri_sinpif_cr_v`: `CellPoly.Inst.sinpif_fn` under this name. -/
def sinpif_fn : Fn1 := { CellPoly.Inst.sinpif_fn with name := "mathri_sinpif_cr_v" }

theorem sinpif_spec (m : Mode) : SinPiSpec32RM m (sinpif_fn.runM m) := CellPoly.Inst.sinpif_spec m

def sinpif_cr : CertifiedPi32 where
  which := .sin
  fn := sinpif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.CellInst.sinpif_spec"
  axiom_ := some "Mathri.TMD.sinpif_tmd, Mathri.TMD.sinpif_cell"
  sound := CellPoly.Inst.sinpif_cr.sound

/-- `mathri_cospif_cr_v`: `CellPoly.Inst.cospif_fn` under this name. -/
def cospif_fn : Fn1 := { CellPoly.Inst.cospif_fn with name := "mathri_cospif_cr_v" }

theorem cospif_spec (m : Mode) : CosPiSpec32RM m (cospif_fn.runM m) := CellPoly.Inst.cospif_spec m

def cospif_cr : CertifiedPi32 where
  which := .cos
  fn := cospif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.CellInst.cospif_spec"
  axiom_ := some "Mathri.TMD.cospif_tmd, Mathri.TMD.cospif_cell"
  sound := CellPoly.Inst.cospif_cr.sound

/-- `mathri_tanpif_cr_v`: `CellPoly.Inst.tanpif_fn` under this name. -/
def tanpif_fn : Fn1 := { CellPoly.Inst.tanpif_fn with name := "mathri_tanpif_cr_v" }

theorem tanpif_spec (m : Mode) : TanPiSpec32RM m (tanpif_fn.runM m) := CellPoly.Inst.tanpif_spec m

def tanpif_cr : CertifiedPi32 where
  which := .tan
  fn := tanpif_fn
  p := none
  theorem_ := "Mathri.Pi.F32.CR.CellInst.tanpif_spec"
  axiom_ := some "Mathri.TMD.tanpif_tmd, Mathri.TMD.tanpif_cell"
  sound := CellPoly.Inst.tanpif_cr.sound

end Mathri.Pi.F32.CR.CellInst
