/-
The test and the result of the fast path of the binary64 `erfc_cr` with FMA
(`Mathri.Erfc.cfFastF_spec`, the statement of `cfFast_spec` for `cfBigFM`).
-/
module

public import Mathri.Erfc.F64.CR.FastOut
public import Mathri.Erfc.F64.CR.Fma.Big

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Erf (zivLb zivUb)
open Mathri.Erfc.F64.CR.FastData (words)

/-- **The fast path's result**: when the test passes, `r·2^-K` is `erfc x` rounded in the mode. -/
theorem cfFastF_spec (m : Mode) {x : Binary64} (fx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : w716 ≤ A) (h2 : A < wFast)
    (heq : let B := cfBigFM m words x (BitVec.ofNat 64 A)
      zivLb m B.2.1 B.2.2 (cfEb m B.2.1 (BitVec.ofNat 64 A)) =
        zivUb m B.2.1 B.2.2 (cfEb m B.2.1 (BitVec.ofNat 64 A))) :
    let B := cfBigFM m words x (BitVec.ofNat 64 A)
    let r := c64Scale m (B.1 >>> 8) (zivLb m B.2.1 B.2.2 (cfEb m B.2.1 (BitVec.ofNat 64 A)))
    Fin64 r ∧ val r = Model.roundAt fmt (erfc (val x)) m :=
  cfFast_specG cfBigFM_specS m fx hA hpos h1 h2 heq

end Mathri.Erfc
