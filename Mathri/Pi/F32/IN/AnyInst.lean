/-
`mathri_sinpif_in`, `mathri_cospif_in` and `mathri_tanpif_in` in every rounding mode (`sinSpec`,
`cosSpec`, `tanSpec`): in round-to-nearest-even the programs of `Mathri.Pi.F32.IN.Inst` (under
`Mathri.TMD.{sin,cos,tan}pif_in_tmd`), which are faster there; in the other modes the CellPoly
kernels of `mathri_{sin,cos,tan}pif_cr` (`Mathri.Pi.F32.CR.CellPoly.Gen{Sin,Cos,Tan}`) inside the
interval programs of `Mathri.Pi.F32.IN.CellFn` and `Mathri.Pi.F32.IN.CellTanFn` (under
`Mathri.TMD.{sin,cos,tan}pif_cell`; `Mathri.Pi.pcInSinFn_spec`, `Mathri.Pi.pcInCosFn_spec`,
`Mathri.Pi.ptInTanFn_spec`), on the test of the mode `Mathri.F32.dualInFn`.

The exceptions of the interval CellPoly `sinpif` and `cospif` are those of the correctly rounded
ones and their hard inputs, each with its binary64 in round-to-nearest-even, which lies strictly
inside the cell (`PCExcIn`); `tanpif`'s are those of `tanpif_cr`.
-/
module

public import Mathri.Pi.F32.IN.CellSpec
public import Mathri.Pi.F32.IN.Inst
public import Mathri.Pi.F32.CR.CellPoly.GenSin
public import Mathri.Pi.F32.CR.CellPoly.GenCos
public import Mathri.Pi.F32.CR.CellPoly.GenTan
public import Mathri.Pi.F32.IN.CellTanSpec
public import Mathri.F32.DualIn
public import Mathri.Promise.AnyModeIn
public import Mathri.Pi.Promise

@[expose] public section

namespace Mathri.Pi.F32.IN.AnyInst

open Mathri.Pi Mathri.F64 Mathri.CellPoly

/-- The exceptions with the hard inputs, at their round-to-nearest-even binary64. -/
def withHard (E : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : List (ℕ × ℕ) :=
  E ++ hard.map fun p => (p.1, p.2.getD 0 0)

/-! ## `sinpif` -/

def sinE : List (ℕ × ℕ) := withHard Mathri.Pi.F32.CR.CellPoly.GenSin.E
  Mathri.Pi.F32.CR.CellPoly.GenSin.hard
def sinH : Mathri.IR.ExHash := ⟨0x0d034f87#32, 5⟩

set_option maxRecDepth 100000 in
theorem sinOK : PCExcIn false 0x31000000 Mathri.Pi.F32.CR.CellPoly.GenSin.E
    Mathri.Pi.F32.CR.CellPoly.GenSin.hard sinE Mathri.TMD.sinpifCellNear sinH where
  excOK := by decide +kernel
  excSgnOK m := by
    cases m <;> float_decide [pcExcSgn, pcSg, pcSgC, pcSgS, pcPar, pcU, pcV, pcS, pcA, pcAbs, extM,
      add64M, sub64M, f64w, wPCSH, wPCHalf, sinE, withHard, Mathri.Pi.F32.CR.CellPoly.GenSin.E,
      Mathri.Pi.F32.CR.CellPoly.GenSin.hard]
  hashOK := by decide +kernel
  cover := by decide +kernel

/-- The CellPoly program. -/
def sinCell : Mathri.IR.Fn1I :=
  pcInSinFn Mathri.Pi.F32.CR.CellPoly.GenSin.P sinE sinH "mathri_sinpif_in"

/-- The earlier program in round-to-nearest-even, the CellPoly program in the other modes. -/
def sinFn : Mathri.IR.Fn1I := F32.dualInFn "mathri_sinpif_in" Mathri.Pi.F32.IN.Inst.sinpif_in.fn sinCell

theorem sinSpec (m : Mathri.IR.Mode) : SinPiSpec32In (sinFn.runM m) :=
  F32.dualInFn_spec _ _ Mathri.Pi.F32.IN.Inst.sinpif_in.sound
    (fun m _ => pcInSinFn_spec Mathri.Pi.F32.CR.CellPoly.GenSin.ok Mathri.TMD.sinpif_cell sinOK _ m) m

/-- The enclosure of `sin(πx)`. -/
def sinpif_in : CertifiedPi32In where
  which := .sin
  fn := sinFn
  theorem_ := "Mathri.Pi.F32.IN.AnyInst.sinpif_in"
  axiom_ := "Mathri.TMD.sinpif_in_tmd, Mathri.TMD.sinpif_cell"
  sound := sinFn.runM_nearest ▸ sinSpec .nearest

/-- `mathri_sinpif_in` in every rounding mode. -/
def sinAny : AnyModeIn where
  F := pi32In .sin
  onRun f := SinPiSpec32In f
  promise_iff f := by
    show SinPiSpec32In f.run ↔ SinPiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := sinFn
  implThm := "Mathri.Pi.F32.IN.AnyInst.sinpif_in"
  anyMode := sinSpec
  theorem_ := "Mathri.Pi.F32.IN.AnyInst.sinSpec"

/-! ## `cospif` -/

def cosE : List (ℕ × ℕ) := withHard Mathri.Pi.F32.CR.CellPoly.GenCos.E
  Mathri.Pi.F32.CR.CellPoly.GenCos.hard
def cosH : Mathri.IR.ExHash := ⟨0x9910d179#32, 5⟩

set_option maxRecDepth 100000 in
theorem cosOK : PCExcIn true 0x38800000 Mathri.Pi.F32.CR.CellPoly.GenCos.E
    Mathri.Pi.F32.CR.CellPoly.GenCos.hard cosE Mathri.TMD.cospifCellNear cosH where
  excOK := by decide +kernel
  excSgnOK m := by
    cases m <;> float_decide [pcExcSgn, pcSg, pcSgC, pcSgS, pcPar, pcU, pcV, pcS, pcA, pcAbs, extM,
      add64M, sub64M, f64w, wPCSH, wPCHalf, cosE, withHard, Mathri.Pi.F32.CR.CellPoly.GenCos.E,
      Mathri.Pi.F32.CR.CellPoly.GenCos.hard]
  hashOK := by decide +kernel
  cover := by decide +kernel

/-- The CellPoly program. -/
def cosCell : Mathri.IR.Fn1I :=
  pcInCosFn Mathri.Pi.F32.CR.CellPoly.GenCos.P cosE cosH "mathri_cospif_in"

/-- The earlier program in round-to-nearest-even, the CellPoly program in the other modes. -/
def cosFn : Mathri.IR.Fn1I := F32.dualInFn "mathri_cospif_in" Mathri.Pi.F32.IN.Inst.cospif_in.fn cosCell

theorem cosSpec (m : Mathri.IR.Mode) : CosPiSpec32In (cosFn.runM m) :=
  F32.dualInFn_spec _ _ Mathri.Pi.F32.IN.Inst.cospif_in.sound
    (fun m _ => pcInCosFn_spec Mathri.Pi.F32.CR.CellPoly.GenCos.ok Mathri.TMD.cospif_cell cosOK _ m) m

/-- The enclosure of `cos(πx)`. -/
def cospif_in : CertifiedPi32In where
  which := .cos
  fn := cosFn
  theorem_ := "Mathri.Pi.F32.IN.AnyInst.cospif_in"
  axiom_ := "Mathri.TMD.cospif_in_tmd, Mathri.TMD.cospif_cell"
  sound := cosFn.runM_nearest ▸ cosSpec .nearest

/-- `mathri_cospif_in` in every rounding mode. -/
def cosAny : AnyModeIn where
  F := pi32In .cos
  onRun f := CosPiSpec32In f
  promise_iff f := by
    show CosPiSpec32In f.run ↔ CosPiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := cosFn
  implThm := "Mathri.Pi.F32.IN.AnyInst.cospif_in"
  anyMode := cosSpec
  theorem_ := "Mathri.Pi.F32.IN.AnyInst.cosSpec"

/-! ## `tanpif` -/

set_option maxRecDepth 100000 in
theorem tanLo : ptExcLo Mathri.TMD.tanpifCellNear Mathri.Pi.F32.CR.CellPoly.GenTan.E = true := by
  decide +kernel

/-- The CellPoly program. -/
def tanCell : Mathri.IR.Fn1I :=
  ptInTanFn Mathri.Pi.F32.CR.CellPoly.GenSin.P Mathri.Pi.F32.CR.CellPoly.GenTan.E
    Mathri.Pi.F32.CR.CellPoly.GenTan.H "mathri_tanpif_in"

/-- The earlier program in round-to-nearest-even, the CellPoly program in the other modes. -/
def tanFn : Mathri.IR.Fn1I := F32.dualInFn "mathri_tanpif_in" Mathri.Pi.F32.IN.Inst.tanpif_in.fn tanCell

theorem tanSpec (m : Mathri.IR.Mode) : TanPiSpec32In (tanFn.runM m) :=
  F32.dualInFn_spec _ _ Mathri.Pi.F32.IN.Inst.tanpif_in.sound
    (fun m _ => ptInTanFn_spec Mathri.Pi.F32.CR.CellPoly.GenTan.ok tanLo
      Mathri.Pi.F32.CR.CellPoly.GenTan.hashOK Mathri.TMD.tanpif_cell _ m) m

/-- The enclosure of `tan(πx)`. -/
def tanpif_in : CertifiedPi32In where
  which := .tan
  fn := tanFn
  theorem_ := "Mathri.Pi.F32.IN.AnyInst.tanpif_in"
  axiom_ := "Mathri.TMD.tanpif_in_tmd, Mathri.TMD.tanpif_cell"
  sound := tanFn.runM_nearest ▸ tanSpec .nearest

/-- `mathri_tanpif_in` in every rounding mode. -/
def tanAny : AnyModeIn where
  F := pi32In .tan
  onRun f := TanPiSpec32In f
  promise_iff f := by
    show TanPiSpec32In f.run ↔ TanPiSpec32In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := tanFn
  implThm := "Mathri.Pi.F32.IN.AnyInst.tanpif_in"
  anyMode := tanSpec
  theorem_ := "Mathri.Pi.F32.IN.AnyInst.tanSpec"

end Mathri.Pi.F32.IN.AnyInst
