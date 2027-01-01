/-
The fast path of the directed roundings of `mathri_exp10_cr` with FMA on every finite `x` (`altDir`): the kernels of
`Mathri.Exp10.F64.AnyMode.QuickInst.quickDir` on `2^-57 ≤ |x| < 307`, and elsewhere one `fma` in the caller's mode
(`Mathri.Exp2.DirEnds.withFar`): `1 + x` below, overflow from `309` up, underflow from `-324` down, and NaN
between.
-/
module

public import Mathri.Exp2.F64.AnyMode.DirEnds
public import Mathri.Exp10.F64.AnyMode.QuickInst
import Mathri.F64.Word
import Mathri.Exp10.Real
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp10.F64.AnyMode.Dir

open Mathri.Exp10 Mathri.IR Mathri.F64 Mathri.Exp2.DirEnds Mathri.Exp10.F64.AnyMode.QuickInst FloatLib.Floats

private theorem wordLo : wordAbs 0x3c60000000000000 = 1 / 2 ^ 57 := by unfold wordAbs; norm_num

private theorem wordP : wordAbs 0x4073500000000000 = 309 := by unfold wordAbs; norm_num

private theorem wordN : wordAbs 0x4074400000000000 = 324 := by unfold wordAbs; norm_num

/-- `mathri_exp10_cr` in the directed modes on every finite `x`. -/
def altDir : AltDir64 :=
  widenFar quickDir 0x4073500000000000#64 0x4074400000000000#64 (.mk (Real.log 10))
    (by rw [Erased.out_mk]; exact log10_pos)
    (fun v => by
      change (Erased.mk (fun x => (10 : ℝ) ^ x)).out v = _
      rw [Erased.out_mk, Erased.out_mk]
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm])
    (by decide)
    (by
      rw [Erased.out_mk]
      change wordAbs 0x3c60000000000000 ≤ _ ∧ wordAbs 0x3c60000000000000 * _ ≤ _
      rw [wordLo]
      have h1 := ln10_mem.2
      have h3 : (ln10Hi : ℝ) ≤ 4 := by unfold ln10Hi; norm_num
      have h2 : Real.log 10 ≤ 4 := h1.trans h3
      constructor
      · norm_num
      · linarith only [h2])
    (by
      rw [Erased.out_mk]
      change _ ≤ wordAbs 0x4073500000000000 * _
      rw [wordP]
      have h1 := (lt_div_iff₀ Mathri.Real.log2_pos).1 log2_10_mem.1
      have h2 := Mathri.Real.log2_pos
      linarith only [h1, h2])
    (by
      rw [Erased.out_mk]
      change _ < wordAbs 0x4074400000000000 * _
      rw [wordN]
      have h1 := (lt_div_iff₀ Mathri.Real.log2_pos).1 log2_10_mem.1
      have h2 := Mathri.Real.log2_pos
      linarith only [h1, h2])
    "Mathri.Exp10.F64.AnyMode.Dir.altDir"

end Mathri.Exp10.F64.AnyMode.Dir
