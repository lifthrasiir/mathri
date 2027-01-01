/-
The row kernel of `tanf` in the mode `.towardZero` at the inputs that `Mathri.TMD.tanf_cell` lists
(`Mathri.Tan.Row.dirNearOK`), by evaluation, in the five parts of the list that the certificates of CellPoly have.
-/
module

public import Mathri.Tan.F32.AnyMode.RowDir
public import Mathri.Tan.F32.CR.CellPoly.TMD
public import Mathri.Tan.F32.CR.CellPoly.Data
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Tan.F32.CR.RowCert

open Mathri.IR Mathri.IR.Prim Mathri.Sin Mathri.Tan Mathri.Tan.Row Mathri.F64 Mathri.CellPoly
open Mathri.Sin.Row (rdM wRdQ)

set_option maxRecDepth 100000 in
private theorem towardZero0 : dirNearOK .towardZero Mathri.Tan.F32.CR.CellPoly.Data.W tanW0 Mathri.Tan.F32.CR.CellPoly.Data.E Mathri.Tan.F32.CR.CellPoly.Data.N0 = true := by
  float_decide [dirNearOK, dirSame, tanW0, kerT, rdM, ktanM, cubM, ct, TT, rintdS, rintwS, rintK, wRdQ, Mathri.Tan.F32.CR.CellPoly.Data.N0,
    scpHasExc, tcpKerM, tcpTailM, scpEstM, tcpRedM, scpRedA, tcpPHU, crPHFM, crPHW, Mathri.Tan.F32.CR.CellPoly.Data.W, Mathri.Tan.F32.CR.CellPoly.Data.E,
    wcpBig, wcp2m6, tcpPC, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem towardZero1 : dirNearOK .towardZero Mathri.Tan.F32.CR.CellPoly.Data.W tanW0 Mathri.Tan.F32.CR.CellPoly.Data.E Mathri.Tan.F32.CR.CellPoly.Data.N1 = true := by
  float_decide [dirNearOK, dirSame, tanW0, kerT, rdM, ktanM, cubM, ct, TT, rintdS, rintwS, rintK, wRdQ, Mathri.Tan.F32.CR.CellPoly.Data.N1,
    scpHasExc, tcpKerM, tcpTailM, scpEstM, tcpRedM, scpRedA, tcpPHU, crPHFM, crPHW, Mathri.Tan.F32.CR.CellPoly.Data.W, Mathri.Tan.F32.CR.CellPoly.Data.E,
    wcpBig, wcp2m6, tcpPC, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem towardZero2 : dirNearOK .towardZero Mathri.Tan.F32.CR.CellPoly.Data.W tanW0 Mathri.Tan.F32.CR.CellPoly.Data.E Mathri.Tan.F32.CR.CellPoly.Data.N2 = true := by
  float_decide [dirNearOK, dirSame, tanW0, kerT, rdM, ktanM, cubM, ct, TT, rintdS, rintwS, rintK, wRdQ, Mathri.Tan.F32.CR.CellPoly.Data.N2,
    scpHasExc, tcpKerM, tcpTailM, scpEstM, tcpRedM, scpRedA, tcpPHU, crPHFM, crPHW, Mathri.Tan.F32.CR.CellPoly.Data.W, Mathri.Tan.F32.CR.CellPoly.Data.E,
    wcpBig, wcp2m6, tcpPC, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem towardZero3 : dirNearOK .towardZero Mathri.Tan.F32.CR.CellPoly.Data.W tanW0 Mathri.Tan.F32.CR.CellPoly.Data.E Mathri.Tan.F32.CR.CellPoly.Data.N3 = true := by
  float_decide [dirNearOK, dirSame, tanW0, kerT, rdM, ktanM, cubM, ct, TT, rintdS, rintwS, rintK, wRdQ, Mathri.Tan.F32.CR.CellPoly.Data.N3,
    scpHasExc, tcpKerM, tcpTailM, scpEstM, tcpRedM, scpRedA, tcpPHU, crPHFM, crPHW, Mathri.Tan.F32.CR.CellPoly.Data.W, Mathri.Tan.F32.CR.CellPoly.Data.E,
    wcpBig, wcp2m6, tcpPC, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
private theorem towardZero4 : dirNearOK .towardZero Mathri.Tan.F32.CR.CellPoly.Data.W tanW0 Mathri.Tan.F32.CR.CellPoly.Data.E Mathri.Tan.F32.CR.CellPoly.Data.N4 = true := by
  float_decide [dirNearOK, dirSame, tanW0, kerT, rdM, ktanM, cubM, ct, TT, rintdS, rintwS, rintK, wRdQ, Mathri.Tan.F32.CR.CellPoly.Data.N4,
    scpHasExc, tcpKerM, tcpTailM, scpEstM, tcpRedM, scpRedA, tcpPHU, crPHFM, crPHW, Mathri.Tan.F32.CR.CellPoly.Data.W, Mathri.Tan.F32.CR.CellPoly.Data.E,
    wcpBig, wcp2m6, tcpPC, scpC, wcpMK, wcpM1, wcpM2, wcpM3, wcpC30h, wcpHalf, Mathri.Tan.wC30]

theorem towardZero : dirNearOK .towardZero Mathri.Tan.F32.CR.CellPoly.Data.W tanW0 Mathri.Tan.F32.CR.CellPoly.Data.E
    (Mathri.Tan.F32.CR.CellPoly.Data.N0 ++ Mathri.Tan.F32.CR.CellPoly.Data.N1 ++ Mathri.Tan.F32.CR.CellPoly.Data.N2 ++ Mathri.Tan.F32.CR.CellPoly.Data.N3 ++
    Mathri.Tan.F32.CR.CellPoly.Data.N4) = true :=
  (dirNearOK_append (dirNearOK_append (dirNearOK_append (dirNearOK_append towardZero0 towardZero1) towardZero2) towardZero3) towardZero4)

end Mathri.Tan.F32.CR.RowCert
