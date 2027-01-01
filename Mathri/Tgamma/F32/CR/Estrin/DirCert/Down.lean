/-
The inputs that `Mathri.TMD.tgammaf_cell` lists, in the mode `down` (`Mathri.Tgamma.tgdSameOK`).
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.DirX

@[expose] public section

namespace Mathri.Tgamma.F32.CR.Estrin.DirCert

open Mathri.Tgamma

set_option maxRecDepth 100000 in
theorem down : (Mathri.TMD.tgammafCellNear.all fun p =>
    tgdSameOK Data.T DirGen.X GenFma.fn p.1 .down) = true := by decide +kernel

end Mathri.Tgamma.F32.CR.Estrin.DirCert
