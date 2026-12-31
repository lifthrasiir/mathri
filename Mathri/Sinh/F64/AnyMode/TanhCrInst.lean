/-
The entry of `Mathri.Registry.dirs64` of `tanh` (`Mathri.AltDir64`): in the directed modes its `cr`
program adds a step toward zero on `2^-1020 ≤ |x| < 2^-26` and first tries `Mathri.Sinh.thCRFn`
on `2^-26 ≤ |x| < ∞`. Inputs outside these ranges and undecided results take the cold path.
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhCrSpec
public import Mathri.Exp.F64.Inst
public import Mathri.Promise.AltDir64
public import Mathri.Promise.Tiny64
import Mathri.Sinh.F64.AnyMode.NoFma.TanhSpec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh.F64.AnyMode.TanhCrInst
set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 Mathri.Sinh FloatLib.Floats

/-- `2^-26`: the step toward zero suffices below this point. -/
def wLo : BitVec 64 := 0x3e50000000000000#64
/-- Infinity: every finite input above `wLo`. -/
def wBnd : BitVec 64 := 0x7ff0000000000000#64

private theorem cond {x : Binary64} (hl : ¬ alt64Cond wLo x) (hc : alt64Cond wBnd x) :
    Fin64 x ∧ 1 / 2 ^ 26 ≤ |val x| := by
  unfold alt64Cond at hl hc
  rw [word64_abs_toNat, show wLo.toNat = 0x3e50000000000000 from rfl] at hl
  rw [word64_abs_toNat, show wBnd.toNat = 0x7ff0000000000000 from rfl] at hc
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  exact ⟨hf, (Mathri.Expm1.abs_cmp hf (c := 0x3e50000000000000) (by norm_num)
    (show wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 by unfold wordAbs; norm_num)).2 hl⟩

/-- `mathri_tanh_cr` in the directed modes. -/
def tanh_cr : AltDir64 where
  func := "tanh"
  F := .mk Real.tanh
  alt := withTiny wLo false (thCRFn Mathri.Exp.F64.Inst.E "mathri_tanh_cr_any")
  lo := 0x0030000000000000#64
  bound := wBnd
  anyMode := fun m hm x hx hl hc => by
    rw [withTiny_runM, Erased.out_mk]
    split_ifs with h
    · unfold alt64Cond at hl h
      rw [word64_abs_toNat] at hl h
      refine .inr (th_tiny hm hx ?_ ?_)
      · exact (Mathri.Expm1.abs_cmp hx (c := 0x0030000000000000) (by norm_num)
          (show wordAbs 0x0030000000000000 = 2 ^ (-1020 : ℤ) by unfold wordAbs; norm_num)).2 hl
      · exact (Mathri.Expm1.abs_cmp hx (c := 0x3e50000000000000) (by norm_num)
          (show wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 by unfold wordAbs; norm_num)).1 h
    · obtain ⟨hf, h0⟩ := cond h hc
      rw [thCRFn_runM]
      exact thCR_spec Mathri.Exp.F64.Inst.inst m hf h0
  theorem_ := "Mathri.Sinh.F64.AnyMode.TanhCrInst.tanh_cr"

end Mathri.Sinh.F64.AnyMode.TanhCrInst
