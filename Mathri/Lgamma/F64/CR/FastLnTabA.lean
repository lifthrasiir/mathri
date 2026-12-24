/-
The checks of the logarithm table of the fast paths (`Mathri.Lgamma.lnEntOK`), and those of its
first 128 entries. The other half is in `Mathri.Lgamma.F64.CR.FastLnTab`.
-/
module

public import Mathri.Lgamma.F64.CR.FastData
public import Mathri.Lgamma.F64.CR.FastDD

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Lgamma.F64.CR.FastData

/-- The checks of the entry `i`. -/
def lnEntOK (i : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (fw (lnR.getD i 0)),
      ExecFloat.Binary.toRat? (fw (lnTh.getD i 0)),
      ExecFloat.Binary.toRat? (fw (lnTl.getD i 0)) with
  | some r, some h, some l =>
    let I := Enclosure.logSeries r⁻¹ 68
    decide (1 / 2 ≤ r) && decide (r ≤ 1) && decide (511 / 512 ≤ r * (1 + i / 256)) &&
      decide (r * (1 + (i + 1) / 256) ≤ 513 / 512) && decide (|h| ≤ 1) &&
      decide (|l| ≤ 1 / 2 ^ 53) && decide (I.lo - 1 / 2 ^ 101 ≤ h + l) &&
      decide (h + l ≤ I.hi + 1 / 2 ^ 101) && decide (I.hi - I.lo ≤ 1 / 2 ^ 101)
  | _, _, _ => false

def lnChunk (k : ℕ) : Bool := (List.range 32).all fun j => lnEntOK (32 * k + j)

theorem lnChunk_ok0 : lnChunk 0 = true := by decide +kernel
theorem lnChunk_ok1 : lnChunk 1 = true := by decide +kernel
theorem lnChunk_ok2 : lnChunk 2 = true := by decide +kernel
theorem lnChunk_ok3 : lnChunk 3 = true := by decide +kernel

end Mathri.Lgamma
