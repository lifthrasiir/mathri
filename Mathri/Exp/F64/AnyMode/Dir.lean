/-
The fast path of the directed roundings of `mathri_exp_cr` with FMA on every finite `x` (`altDir`): the kernels of
`Mathri.Exp.F64.AnyMode.QuickInst.quickDir` on `2^-55 ≤ |x| < 708`, and elsewhere one `fma` in the caller's mode
(`Mathri.Exp2.DirEnds.withFar`): `1 + x` below, overflow from `710` up, underflow from `-745` down, and NaN
between.
-/
module

public import Mathri.Exp2.F64.AnyMode.DirEnds
public import Mathri.Exp.F64.AnyMode.QuickInst
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp.F64.AnyMode.Dir

open Mathri.IR Mathri.F64 Mathri.Exp2.DirEnds Mathri.Exp.F64.AnyMode.QuickInst FloatLib.Floats

private theorem wordLo : wordAbs 0x3c80000000000000 = 1 / 2 ^ 55 := by unfold wordAbs; norm_num

private theorem wordP : wordAbs 0x4086300000000000 = 710 := by unfold wordAbs; norm_num

private theorem wordN : wordAbs 0x4087480000000000 = 745 := by unfold wordAbs; norm_num

/-- `mathri_exp_cr` in the directed modes on every finite `x`. -/
def altDir : AltDir64 :=
  widenFar quickDir 0x4086300000000000#64 0x4087480000000000#64 (.mk 1)
    (by rw [Erased.out_mk]; exact one_pos)
    (fun v => by
      change (Erased.mk Real.exp).out v = _
      rw [Erased.out_mk, Erased.out_mk, mul_one])
    (by decide)
    (by
      rw [Erased.out_mk]
      change wordAbs 0x3c80000000000000 ≤ _ ∧ wordAbs 0x3c80000000000000 * _ ≤ _
      rw [wordLo]
      have h2 : (1 : ℝ) / 2 ^ 55 * 1 ≤ 1 / 2 ^ 55 := by norm_num
      constructor
      · norm_num
      · linarith only [h2])
    (by
      rw [Erased.out_mk]
      change _ ≤ wordAbs 0x4086300000000000 * _
      rw [wordP]
      have h2 := Real.log_two_lt_d9
      linarith only [h2])
    (by
      rw [Erased.out_mk]
      change _ < wordAbs 0x4087480000000000 * _
      rw [wordN]
      have h2 := Real.log_two_lt_d9
      linarith only [h2])
    "Mathri.Exp.F64.AnyMode.Dir.altDir"

end Mathri.Exp.F64.AnyMode.Dir
