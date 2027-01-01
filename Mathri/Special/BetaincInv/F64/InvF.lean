/-
The inverse of the program (`invT_ok`), from its parts.
-/
module

public import Mathri.Special.BetaincInv.F64.Asm
import Mathri.Special.BetaincInv.F64.AbvL
import Mathri.Special.BetaincInv.F64.LstepF
import Mathri.Special.BetaincInv.F64.IstepF
import Mathri.Special.BetaincInv.F64.TinyF

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

/-- **The inverse** in `x` or `1 - x`. -/
theorem invT_ok (f : Bool) : InvOk f := inv_of {
  ab := ab_ok f
  is := fun G fz z0 _ br hc => istep_ok f G fz z0 br hc
  ls := fun G fz z0 z2 a1 hr _ _ _ _ hp _ hc => lstep_ok f G fz z0 z2 a1 hr hp hc
  ti := fun G a1 R0 R1 l0 l1 hp hc => tiny_ok f G a1 R0 R1 l0 l1 hp hc }

end Mathri.Special.BetaincInv.F64
