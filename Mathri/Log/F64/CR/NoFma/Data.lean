/-
The constants of the kernel without FMA (`Mathri.Log.F64.CR.NoFma.Ker`) of the binary64 `log`, besides the
tables and the polynomial of the kernel with FMA (`Mathri.Log.F64.CR.FastData`), and the checks of them.
-/
module

public import Mathri.Log.F64.CR.NoFma.Fn
public import Mathri.Log.F64.CR.FastData
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log.F64.CR.NoFma.Data

open Mathri.Log Mathri.Log.LFN Mathri.F64 Mathri.Log.F64.CR

def N : LFWordsN where
  c0h := 0x3ff0000000000000
  c0l := 0x0000000000000000
  cE := 0x3cc2800000000000

set_option maxRecDepth 100000 in
/-- The kernel gives `+0` at `1`. -/
theorem one : lfOneOKN true FastData.P N = true := by decide +kernel

/-- The checks. -/
theorem all : LFAllN FastData.P N 1 where
  all := FastData.all
  c0 := ⟨1, 1, 1, 0, 0, by decide +kernel, ⟨by norm_num, by norm_num⟩⟩
  poly := ⟨_, _, _, _, _, _, _, _, _, _, FastData.poly.noFma (11 / 10 * (500001 / 1000000)) (37 / 8) (by decide +kernel),
    le_rfl⟩
  width := ⟨(37 / 8), by decide +kernel, by push_cast; norm_num⟩

end Mathri.Log.F64.CR.NoFma.Data
