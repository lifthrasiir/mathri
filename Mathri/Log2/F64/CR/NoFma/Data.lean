/-
The constants of the kernel without FMA (`Mathri.Log.F64.CR.NoFma.Ker`) of the binary64 `log2`, besides the
tables and the polynomial of the kernel with FMA (`Mathri.Log2.F64.CR.FastData`), and the checks of them.
-/
module

public import Mathri.Log.F64.CR.NoFma.Fn
public import Mathri.Log2.F64.CR.FastData
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log2.F64.CR.NoFma.Data

open Mathri.Log Mathri.Log.LFN Mathri.F64 Mathri.Log2.F64.CR

def N : LFWordsN where
  c0h := 0x3ff7154768000000
  c0l := 0xbe46a3e80f444178
  cE := 0x3cca800000000000

set_option maxRecDepth 100000 in
/-- The kernel gives `+0` at `1`. -/
theorem one : lfOneOKN false FastData.P N = true := by decide +kernel

/-- The checks. -/
theorem all : LFAllN FastData.P N (Real.log 2) where
  all := FastData.all
  c0 := ⟨Mathri.Real.ln2Lo, Mathri.Real.ln2Hi, (48408813 / 33554432)
   , (-796583321438255 / 75557863725914323419136), 25, by decide +kernel, Mathri.Real.ln2_mem.1, Mathri.Real.ln2_mem.2⟩
  poly := ⟨_, _, _, _, _, _, _, _, _, _, FastData.poly.noFma (11 / 10 * (180337 / 250000)) (53 / 8) (by decide +kernel),
    le_rfl⟩
  width := ⟨(53 / 8), by decide +kernel, by
    have := Mathri.Real.log2_lt; push_cast; linarith only [this]⟩

end Mathri.Log2.F64.CR.NoFma.Data
