/-
The row kernel of `mathri_sincosf_cr` in round-to-nearest-even at the inputs that `Mathri.TMD.sinf_cell` and
`cosf_cell` list (`Mathri.Special.Sincos.rnNearOK`), by evaluation.
-/
module

public import Mathri.Special.Sincos.F32.CR.RowRn
public import Mathri.Sin.F32.CR.CellPoly.TMD
public import Mathri.Sin.F32.CR.CellPoly.Data
public import Mathri.Cos.F32.CR.CellPoly.TMD
public import Mathri.Cos.F32.CR.CellPoly.Data
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Special.Sincos.F32.CR.RowCert

open Mathri.IR Mathri.IR.Prim Mathri.Sin Mathri.Sin.Row Mathri.F64 Mathri.CellPoly

set_option maxRecDepth 100000 in
theorem sin : rnNearOK false Mathri.Sin.F32.CR.CellPoly.Data.W Mathri.Sin.F32.CR.CellPoly.Data.E
    Mathri.TMD.sinfCellNear = true := by
  float_decide [rnNearOK, rnSame, rnK, kerI, r20, r20K, r20R, rwC, extF, rndF, ksin, cf, cpExc, TS,
    scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Sin.F32.CR.CellPoly.Data.W,
    Mathri.Sin.F32.CR.CellPoly.Data.E, Mathri.TMD.sinfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3,
    wcpC30h, wcpHalf, Mathri.Tan.wC30]

set_option maxRecDepth 100000 in
theorem cos : rnNearOK true Mathri.Cos.F32.CR.CellPoly.Data.W Mathri.Cos.F32.CR.CellPoly.Data.E
    Mathri.TMD.cosfCellNear = true := by
  float_decide [rnNearOK, rnSame, rnK, kerI, r20, r20K, r20R, rwC, extF, rndF, ksin, cf, cpExc, TS,
    scpKerM, scpTailM, scpEstM, scpRedM, scpRedA, scpPHU, crPHFM, crPHW, scpSgn, Mathri.Cos.F32.CR.CellPoly.Data.W,
    Mathri.Cos.F32.CR.CellPoly.Data.E, Mathri.TMD.cosfCellNear, wcpBig, wcp2m7, scpC, wcpMK, wcpM1, wcpM2, wcpM3,
    wcpC30h, wcpHalf, Mathri.Tan.wC30]

end Mathri.Special.Sincos.F32.CR.RowCert
