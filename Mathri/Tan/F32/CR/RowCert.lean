/-
The row kernel of `tanf` in every mode but round-to-nearest-even at the inputs that `Mathri.TMD.tanf_cell` lists
(`Mathri.Tan.Row.dirNearOK`): the certificates of the modes together.
-/
module

public import Mathri.Tan.F32.AnyMode.RowDir
public import Mathri.Tan.F32.CR.CellPoly.TMD
public import Mathri.Tan.F32.CR.CellPoly.Data
import Mathri.Tan.F32.CR.RowCert.AW
import Mathri.Tan.F32.CR.RowCert.RA
import Mathri.Tan.F32.CR.RowCert.RD
import Mathri.Tan.F32.CR.RowCert.RU
import Mathri.Tan.F32.CR.RowCert.RZ

@[expose] public section

namespace Mathri.Tan.F32.CR.RowCert

open Mathri.IR Mathri.Tan.Row

theorem ok {m : Mode} (h : m ≠ .nearest) : dirNearOK m Mathri.Tan.F32.CR.CellPoly.Data.W tanW0 Mathri.Tan.F32.CR.CellPoly.Data.E
    (Mathri.Tan.F32.CR.CellPoly.Data.N0 ++ Mathri.Tan.F32.CR.CellPoly.Data.N1 ++ Mathri.Tan.F32.CR.CellPoly.Data.N2 ++ Mathri.Tan.F32.CR.CellPoly.Data.N3 ++
    Mathri.Tan.F32.CR.CellPoly.Data.N4) = true := by
  match m with
  | .nearest => exact absurd rfl h
  | .nearestAway => exact nearestAway
  | .down => exact down
  | .up => exact up
  | .towardZero => exact towardZero
  | .away => exact away

end Mathri.Tan.F32.CR.RowCert
