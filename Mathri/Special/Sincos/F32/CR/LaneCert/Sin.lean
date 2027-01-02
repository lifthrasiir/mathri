/-
The sine of `mathri_sincosf_cr` after the Payne–Hanek reduction, in every mode but round-to-nearest-even, at the inputs
from `2^20` up that `Mathri.TMD.sinf_cell` lists (`Mathri.Special.Sincos.farNearOK`), by evaluation.
-/
module

public import Mathri.Special.Sincos.F32.CR.Lane
public import Mathri.Sin.F32.CR.CellPoly.TMD
public import Mathri.Sin.F32.CR.CellPoly.Data
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Special.Sincos.F32.CR.LaneCert.Sin

open Mathri.IR Mathri.Sin Mathri.Sin.Row Mathri.F64 Mathri.CellPoly

set_option maxRecDepth 100000 in
private theorem nearestAway : farNearOK .nearestAway false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [farNearOK, farSame, farK, farRed, rowPHM, w2m63, w2m108, kerI, ksinM, cf, TS, scpHasExc, scpKerM, scpTailM, scpEstM,
    scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W, Mathri.Sin.F32.CR.CellPoly.Data.E,
    Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem down : farNearOK .down false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [farNearOK, farSame, farK, farRed, rowPHM, w2m63, w2m108, kerI, ksinM, cf, TS, scpHasExc, scpKerM, scpTailM, scpEstM,
    scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W, Mathri.Sin.F32.CR.CellPoly.Data.E,
    Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem up : farNearOK .up false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [farNearOK, farSame, farK, farRed, rowPHM, w2m63, w2m108, kerI, ksinM, cf, TS, scpHasExc, scpKerM, scpTailM, scpEstM,
    scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W, Mathri.Sin.F32.CR.CellPoly.Data.E,
    Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem towardZero : farNearOK .towardZero false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [farNearOK, farSame, farK, farRed, rowPHM, w2m63, w2m108, kerI, ksinM, cf, TS, scpHasExc, scpKerM, scpTailM, scpEstM,
    scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W, Mathri.Sin.F32.CR.CellPoly.Data.E,
    Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem away : farNearOK .away false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [farNearOK, farSame, farK, farRed, rowPHM, w2m63, w2m108, kerI, ksinM, cf, TS, scpHasExc, scpKerM, scpTailM, scpEstM,
    scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W, Mathri.Sin.F32.CR.CellPoly.Data.E,
    Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

theorem ok {m : Mode} (h : m ≠ .nearest) : farNearOK m false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  match m with
  | .nearest => exact absurd rfl h
  | .nearestAway => exact nearestAway
  | .down => exact down
  | .up => exact up
  | .towardZero => exact towardZero
  | .away => exact away

end Mathri.Special.Sincos.F32.CR.LaneCert.Sin
