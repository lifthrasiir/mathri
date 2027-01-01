/-
The directed roundings of `mathri_exp2_cr` on `2^-55 ≤ |x| < 1021` by the fast path in the
caller's mode (`Mathri.AltDir64`): NaN, or `2^x` rounded in the mode (`Mathri.Exp2.a2F_isRound`).
-/
module

public import Mathri.Exp2.F64.CR.AnyFn
public import Mathri.Exp2.F64.Inst
public import Mathri.Promise.AltDir64
public import Mathri.Exp2.F64.CR.AnyErr
import Mathri.Exp2.F64.CR.AnyKer
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2.F64.CR.AnyInst

open Mathri.Exp2 Mathri.IR Mathri.F64 FloatLib.Floats

private theorem wordAbs_any2CR : wordAbs 0x408fe80000000000 = 1021 := by unfold wordAbs; norm_num

theorem any2CR_cond {x : Binary64} (h : alt64Cond wAny2CR x) : Fin64 x ∧ |val x| < 1021 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAny2CR.toNat = 0x408fe80000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x408fe80000000000) (by norm_num)).1 h
  rwa [wordAbs_any2CR] at this

/-- The coefficients of `exp2`'s polynomial on `|z| ≤ 1/4095`. -/
theorem polyOK : a2PolyOK (6243314768165359 / 9007199254740992) (8655072057804175 / 36028797018963968)
    (124984141550211 / 2251799813685248) (5544473941134967 / 576460752303423488) = true := by
  decide +kernel

/-- `mathri_exp2_cr` in the directed modes on `|x| < 1021`. -/
def exp2AltDir : AltDir64 where
  func := "exp2"
  F := .mk fun x => (2 : ℝ) ^ x
  alt := a2Fn Mathri.Exp2.F64.Data.W "mathri_exp2_cr_any"
  -- `2^-55`: below it `1 + x` rounds as the value (`Mathri.Exp2.DirEnds.widenFar`)
  lo := 0x3c80000000000000#64
  bound := wAny2CR
  anyMode := fun m _ x _ _ hc => by
    obtain ⟨hf, hxa⟩ := any2CR_cond hc
    rw [a2Fn_runM, Erased.out_mk]
    exact a2F_isRound Mathri.Exp2.F64.Inst.inst polyOK m hf hxa
  theorem_ := "Mathri.Exp2.F64.CR.AnyInst.exp2AltDir"

end Mathri.Exp2.F64.CR.AnyInst
