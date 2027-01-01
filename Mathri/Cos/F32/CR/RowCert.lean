/-
The row kernel of `cosf` in every mode but round-to-nearest-even at the inputs that `Mathri.TMD.cosf_cell` lists
(`Mathri.Sin.Row.dirNearOK`), by evaluation.
-/
module

public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.Cos.F32.CR.CellPoly.TMD
public import Mathri.Cos.F32.CR.CellPoly.Data
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Cos.F32.CR.RowCert

open Mathri.IR Mathri.IR.Prim Mathri.Sin Mathri.Sin.Row Mathri.F64

set_option maxRecDepth 100000 in
private theorem nearestAway : dirNearOK .nearestAway true Mathri.Cos.F32.CR.CellPoly.Data.W Mathri.Cos.F32.CR.CellPoly.Data.E
    Mathri.TMD.cosfCellNear = true := by
  float_decide [dirNearOK, dirSame, kerD, kerI, rdM, ksinM, cf, rintdS, rintwS, rintK, wRdQ, TS,
    scpHasExc, scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Cos.F32.CR.CellPoly.Data.W, Mathri.Cos.F32.CR.CellPoly.Data.E,
    Mathri.TMD.cosfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem down : dirNearOK .down true Mathri.Cos.F32.CR.CellPoly.Data.W Mathri.Cos.F32.CR.CellPoly.Data.E
    Mathri.TMD.cosfCellNear = true := by
  float_decide [dirNearOK, dirSame, kerD, kerI, rdM, ksinM, cf, rintdS, rintwS, rintK, wRdQ, TS,
    scpHasExc, scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Cos.F32.CR.CellPoly.Data.W, Mathri.Cos.F32.CR.CellPoly.Data.E,
    Mathri.TMD.cosfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem up : dirNearOK .up true Mathri.Cos.F32.CR.CellPoly.Data.W Mathri.Cos.F32.CR.CellPoly.Data.E
    Mathri.TMD.cosfCellNear = true := by
  float_decide [dirNearOK, dirSame, kerD, kerI, rdM, ksinM, cf, rintdS, rintwS, rintK, wRdQ, TS,
    scpHasExc, scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Cos.F32.CR.CellPoly.Data.W, Mathri.Cos.F32.CR.CellPoly.Data.E,
    Mathri.TMD.cosfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem towardZero : dirNearOK .towardZero true Mathri.Cos.F32.CR.CellPoly.Data.W Mathri.Cos.F32.CR.CellPoly.Data.E
    Mathri.TMD.cosfCellNear = true := by
  float_decide [dirNearOK, dirSame, kerD, kerI, rdM, ksinM, cf, rintdS, rintwS, rintK, wRdQ, TS,
    scpHasExc, scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Cos.F32.CR.CellPoly.Data.W, Mathri.Cos.F32.CR.CellPoly.Data.E,
    Mathri.TMD.cosfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem away : dirNearOK .away true Mathri.Cos.F32.CR.CellPoly.Data.W Mathri.Cos.F32.CR.CellPoly.Data.E
    Mathri.TMD.cosfCellNear = true := by
  float_decide [dirNearOK, dirSame, kerD, kerI, rdM, ksinM, cf, rintdS, rintwS, rintK, wRdQ, TS,
    scpHasExc, scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Cos.F32.CR.CellPoly.Data.W, Mathri.Cos.F32.CR.CellPoly.Data.E,
    Mathri.TMD.cosfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

theorem ok {m : Mode} (h : m ≠ .nearest) : dirNearOK m true Mathri.Cos.F32.CR.CellPoly.Data.W Mathri.Cos.F32.CR.CellPoly.Data.E
    Mathri.TMD.cosfCellNear = true := by
  match m with
  | .nearest => exact absurd rfl h
  | .nearestAway => exact nearestAway
  | .down => exact down
  | .up => exact up
  | .towardZero => exact towardZero
  | .away => exact away

end Mathri.Cos.F32.CR.RowCert
