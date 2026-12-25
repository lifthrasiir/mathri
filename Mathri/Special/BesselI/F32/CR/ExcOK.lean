/-
The checks of the exceptions of `i0f` and `i1f` (`Mathri.Special.BesselI.F32.CR.Data`): each is a listed input or its
negative with a binary64 in the listed cell, none is missing, and no two keys share a slot of the hash.
-/
module

public import Mathri.Special.BesselI.F32.CR.TMD
public import Mathri.Special.BesselI.F32.CR.Data
public import Mathri.Special.Sech.F32.Kernel
import Mathri.Special.F32.CellPolyNodup

@[expose] public section

namespace Mathri.Special.BesselI.F32.CR.ExcOK

open Mathri.Special.BesselI.F32.CR.Data Mathri.TMD

set_option maxRecDepth 100000

/-- The range of the exceptions of `i0f`. -/
def i0K : Sech.Ker := ⟨0x39800000#32, 0x42b7cd32#32, .f64 0, .f64 0⟩

theorem i0_exc : Sech.RecipOK false i0K i0X i0fCellNear := ⟨by decide +kernel, by decide +kernel⟩

theorem i0_hash : CellPoly.cpHashOK i0H i0X = true :=
  CellPoly.cpHashOK_of_nodup (by decide +kernel)

/-- The range of the exceptions of `i1f`. -/
def i1K : Sech.Ker := ⟨0x39800000#32, 0x42b7d002#32, .f64 0, .f64 0⟩

theorem i1_exc : Sech.RecipOK true i1K i1X i1fCellNear := ⟨by decide +kernel, by decide +kernel⟩

theorem i1_hash : CellPoly.cpHashOK i1H i1X = true :=
  CellPoly.cpHashOK_of_nodup (by decide +kernel)

end Mathri.Special.BesselI.F32.CR.ExcOK
