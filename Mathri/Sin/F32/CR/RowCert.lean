/-
The row kernel of `sinf` in every mode but round-to-nearest-even at the inputs that `Mathri.TMD.sinf_cell` lists
(`Mathri.Sin.Row.dirNearOK`), by evaluation.
-/
module

public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.Sin.F32.CR.CellPoly.TMD
public import Mathri.Sin.F32.CR.CellPoly.Data
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Sin.F32.CR.RowCert

open Mathri.IR Mathri.IR.Prim Mathri.Sin Mathri.Sin.Row Mathri.F64

set_option maxRecDepth 100000 in
private theorem nearestAway : dirNearOK .nearestAway false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [dirNearOK, dirSame, kerD, kerI, rdM, ksinM, cf, rintdS, rintwS, rintK, wRdQ, TS,
    scpHasExc, scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W, Mathri.Sin.F32.CR.CellPoly.Data.E,
    Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem down : dirNearOK .down false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [dirNearOK, dirSame, kerD, kerI, rdM, ksinM, cf, rintdS, rintwS, rintK, wRdQ, TS,
    scpHasExc, scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W, Mathri.Sin.F32.CR.CellPoly.Data.E,
    Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem up : dirNearOK .up false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [dirNearOK, dirSame, kerD, kerI, rdM, ksinM, cf, rintdS, rintwS, rintK, wRdQ, TS,
    scpHasExc, scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W, Mathri.Sin.F32.CR.CellPoly.Data.E,
    Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem towardZero : dirNearOK .towardZero false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [dirNearOK, dirSame, kerD, kerI, rdM, ksinM, cf, rintdS, rintwS, rintK, wRdQ, TS,
    scpHasExc, scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W, Mathri.Sin.F32.CR.CellPoly.Data.E,
    Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem away : dirNearOK .away false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [dirNearOK, dirSame, kerD, kerI, rdM, ksinM, cf, rintdS, rintwS, rintK, wRdQ, TS,
    scpHasExc, scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W, Mathri.Sin.F32.CR.CellPoly.Data.E,
    Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

theorem ok {m : Mode} (h : m ≠ .nearest) : dirNearOK m false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  match m with
  | .nearest => exact absurd rfl h
  | .nearestAway => exact nearestAway
  | .down => exact down
  | .up => exact up
  | .towardZero => exact towardZero
  | .away => exact away

end Mathri.Sin.F32.CR.RowCert
