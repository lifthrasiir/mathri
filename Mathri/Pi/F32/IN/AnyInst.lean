/-
The CellPoly programs of `mathri_sinpif_in`, `mathri_cospif_in` and `mathri_tanpif_in`, which they run
outside round-to-nearest-even (`Mathri.Pi.F32.IN.WideInst`): the kernels of `mathri_{sin,cos,tan}pif_cr`
(`Mathri.Pi.F32.CR.CellPoly.Gen{Sin,Cos,Tan}`) inside the interval programs of
`Mathri.Pi.F32.IN.CellFn` and `Mathri.Pi.F32.IN.CellTanFn` (under `Mathri.TMD.{sin,cos,tan}pif_cell`).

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

/-! ## `tanpif` -/

set_option maxRecDepth 100000 in
theorem tanLo : ptExcLo Mathri.TMD.tanpifCellNear Mathri.Pi.F32.CR.CellPoly.GenTan.E = true := by
  decide +kernel

/-- The CellPoly program. -/
def tanCell : Mathri.IR.Fn1I :=
  ptInTanFn Mathri.Pi.F32.CR.CellPoly.GenSin.P Mathri.Pi.F32.CR.CellPoly.GenTan.E
    Mathri.Pi.F32.CR.CellPoly.GenTan.H "mathri_tanpif_in"

end Mathri.Pi.F32.IN.AnyInst
