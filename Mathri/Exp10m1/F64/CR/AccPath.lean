/-
**The accurate path of the correctly rounded binary64 `exp10m1` keeps its promise** on every finite
`x ≠ 0` with `-0x1.041704c068efp4 < x < 0x1.34413509f79ffp8` (axiom `Mathri.TMD.exp10m1_tmd`):
the series below `1/32` in magnitude (`accPath_S`), the differences of `2^X` above (`accPath_P`,
`accPath_N`), and `x = 16` (`accPath_16`).
-/
module

public import Mathri.Exp10m1.F64.CR.AccSPath
public import Mathri.Exp10m1.F64.CR.AccPN

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 100000 in
/-- **The accurate path.** -/
theorem accPath {I : ℕ} (hI : Mathri.Exp10.AE10Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (hhi : ExecFloat.Binary.toNatBits x < 0x40734413509f79ff ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403041704c068ef0)) :
    Fin64 (accF I D (Mathri.Expm1.wordOf x)) ∧
      val (accF I D (Mathri.Expm1.wordOf x)) = Model.roundAt fmt (e10m1 (val x)) := by
  by_cases ha : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fa0000000000000
  · exact accPath_S I D hx h0 ha
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x := Nat.mod_eq_of_lt hs
    by_cases h16 : ExecFloat.Binary.toNatBits x = 0x4030000000000000
    · exact accPath_16 I D h16
    · exact accPath_P hI hD hL hx (by omega) (by omega) h16
  · exact accPath_N hI hD hL hx (by omega) (by omega) (by omega)

end Mathri.Exp10m1
