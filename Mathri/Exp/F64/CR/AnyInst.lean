/-
The directed roundings of `mathri_exp_cr` on `2^-54 ≤ |x| < 708` by the fast path in the caller's mode
(`Mathri.AltDir64`): NaN, or `e^x` rounded in the mode (`Mathri.Exp.acF_isRound`).
-/
module

public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.Exp.F64.Inst
public import Mathri.Promise.AltDir64
import Mathri.Exp.F64.CR.AnySpec
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp.F64.CR.AnyInst

open Mathri.Exp Mathri.IR Mathri.F64 FloatLib.Floats

private theorem wordAbs_anyCR : wordAbs 0x4086200000000000 = 708 := by unfold wordAbs; norm_num

theorem anyCR_cond {x : Binary64} (h : alt64Cond wAnyCR x) : Fin64 x ∧ |val x| < 708 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAnyCR.toNat = 0x4086200000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x4086200000000000) (by norm_num)).1 h
  rwa [wordAbs_anyCR] at this

/-- `mathri_exp_cr` in the directed modes on `|x| < 708`. -/
def expAltDir : AltDir64 where
  func := "exp"
  F := .mk Real.exp
  alt := acFn Mathri.Exp.F64.Inst.E "mathri_exp_cr_any"
  -- `2^-54`: below it `z` can be subnormal (spurious underflow), and `0` (exact) never passes
  lo := 0x3c90000000000000#64
  bound := wAnyCR
  anyMode := fun m _ x _ hc => by
    obtain ⟨hf, hxa⟩ := anyCR_cond hc
    rw [acFn_runM, Erased.out_mk]
    exact acF_isRound Mathri.Exp.F64.Inst.inst m hf hxa
  theorem_ := "Mathri.Exp.F64.CR.AnyInst.expAltDir"

end Mathri.Exp.F64.CR.AnyInst
