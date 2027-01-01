/-
The fast path of the directed roundings of `mathri_exp2_cr` with FMA on every finite `x` (`altDir`): the kernels of
`Mathri.Exp2.F64.AnyMode.QuickInst.quickDir` on `2^-55 ≤ |x| < 1021`, and elsewhere one `fma` in the caller's mode
(`Mathri.Exp2.DirEnds.withFar`): `1 + x` below, overflow from `1024` up, underflow from `-1075` down, and NaN
between.
-/
module

public import Mathri.Exp2.F64.AnyMode.DirEnds
public import Mathri.Exp2.F64.AnyMode.QuickInst
import Mathri.F64.Word
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F64.AnyMode.Dir

open Mathri.IR Mathri.F64 Mathri.Exp2.DirEnds Mathri.Exp2.F64.AnyMode.QuickInst FloatLib.Floats

private theorem wordLo : wordAbs 0x3c80000000000000 = 1 / 2 ^ 55 := by unfold wordAbs; norm_num

private theorem wordP : wordAbs 0x4090000000000000 = 1024 := by unfold wordAbs; norm_num

private theorem wordN : wordAbs 0x4090cc0000000000 = 1075 := by unfold wordAbs; norm_num

/-- `mathri_exp2_cr` in the directed modes on every finite `x`. -/
def altDir : AltDir64 :=
  widenFar quickDir 0x4090000000000000#64 0x4090cc0000000000#64 (.mk (Real.log 2))
    (by rw [Erased.out_mk]; exact Mathri.Real.log2_pos)
    (fun v => by
      change (Erased.mk (fun x => (2 : ℝ) ^ x)).out v = _
      rw [Erased.out_mk, Erased.out_mk]
      exact Mathri.Real.two_rpow_eq _)
    (by decide)
    (by
      rw [Erased.out_mk]
      change wordAbs 0x3c80000000000000 ≤ _ ∧ wordAbs 0x3c80000000000000 * _ ≤ _
      rw [wordLo]
      have h2 := Real.log_two_lt_d9
      constructor
      · norm_num
      · linarith only [h2])
    (by
      rw [Erased.out_mk]
      change _ ≤ wordAbs 0x4090000000000000 * _
      rw [wordP])
    (by
      rw [Erased.out_mk]
      change _ < wordAbs 0x4090cc0000000000 * _
      rw [wordN]
      have h2 := Mathri.Real.log2_pos
      linarith only [h2])
    "Mathri.Exp2.F64.AnyMode.Dir.altDir"

end Mathri.Exp2.F64.AnyMode.Dir
