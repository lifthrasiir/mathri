/-
The constants of the kernel without FMA (`Mathri.Log.F64.CR.NoFma.Ker`) of the binary64 `log10`, besides the
tables and the polynomial of the kernel with FMA (`Mathri.Log10.F64.CR.FastData`), and the checks of them.
-/
module

public import Mathri.Log.F64.CR.NoFma.Fn
public import Mathri.Log10.F64.CR.FastData
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Log10.F64.CR.NoFma.Data

open Mathri.Log Mathri.Log.LFN Mathri.F64 Mathri.Log10.F64.CR

def N : LFWordsN where
  c0h := 0x3fdbcb7b18000000
  c0l := 0xbe26c8d78e6acaa4
  cE := 0x3cb0000000000000

set_option maxRecDepth 100000 in
/-- The kernel gives `+0` at `1`. -/
theorem one : lfOneOKN false FastData.P N = true := by decide +kernel

/-- The checks. -/
theorem all : LFAllN FastData.P N (Real.log 10) where
  all := FastData.all
  c0 := ⟨Mathri.Exp10m1.ln10Lo, Mathri.Exp10m1.ln10Hi
   , (58290019 / 134217728), (-1603319405130409 / 604462909807314587353088), 27, by decide +kernel, Mathri.Exp10m1.ln10_mem.1, Mathri.Exp10m1.ln10_mem.2⟩
  poly := ⟨_, _, _, _, _, _, _, _, _, _, FastData.poly.noFma (11 / 10 * (54287 / 250000)) 2 (by decide +kernel),
    le_rfl⟩
  width := ⟨2, by decide +kernel, by
    have := Mathri.Exp10m1.ln10_mem.2; have h : ((Mathri.Exp10m1.ln10Hi : ℚ) : ℝ) ≤ 23026 / 10000 := by
      have : Mathri.Exp10m1.ln10Hi ≤ (23026 / 10000 : ℚ) := by decide +kernel
      have := (Rat.cast_le (K := ℝ)).2 this; push_cast at this; exact this
    push_cast; linarith only [this, h]⟩

end Mathri.Log10.F64.CR.NoFma.Data
