/-
The directed roundings of `mathri_exp10_cr` on `2^-57 ≤ |x| < 307` by the fast path in the
caller's mode (`Mathri.AltDir64`): NaN, or `10^x` rounded in the mode (`a10F_isRound`, from the
kernel's error by the test of `exp_cr`'s fast path, `Mathri.Exp.acTest_spec`).
-/
module

public import Mathri.Exp10.F64.CR.AnyFn
public import Mathri.Exp10.F64.Inst
public import Mathri.Promise.AltDir64
import Mathri.Exp10.F64.CR.AnyKer
import Mathri.Exp.F64.CR.AnySpec
import Mathri.Real.Exp2
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp10.F64.CR.AnyInst

open Mathri.Exp10 Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp (acTest_spec isRound_of_normal)

set_option maxHeartbeats 1000000 in
/-- **The fast path in any mode**, as `Mathri.Mathri.F64.IsRound`: NaN, or `10^x` rounded in the mode
`m`. -/
theorem a10F_isRound {E : E10Words} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ}
    (hI : E10Inst64 E inv M l2l c1 c2 c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 307) :
    a10F E m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      Mathri.F64.IsRound m ((10 : ℝ) ^ val x) (a10F E m x) := by
  obtain ⟨ie, -, hie2, hsc, fth, ffl, h1, h2, hfl, hv⟩ := a10Ker_spec hI m hx hxa
  have hVe : (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2) - ie) * (2 : ℝ) ^ ie =
      (10 : ℝ) ^ val x := by
    rw [← Real.rpow_intCast, ← Mathri.Real.two_rpow_add, exp10_eq_two_rpow]; congr 1; ring
  obtain ⟨g1, g2⟩ := log2_10_mem
  have hexp : (2 : ℝ) ^ (-1022 : ℤ) ≤ (10 : ℝ) ^ val x := by
    rw [exp10_eq_two_rpow, ← Real.rpow_intCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    have h := (abs_lt.1 hxa).1
    have : -(307 : ℝ) * (Real.log 10 / Real.log 2) < val x * (Real.log 10 / Real.log 2) :=
      mul_lt_mul_of_pos_right h (by linarith only [g1])
    push_cast; linarith only [this, g2]
  rcases acTest_spec m hie2 hsc fth ffl h1 h2 hfl hv hVe hexp with h | ⟨hf, hv', hb1, hb2⟩
  · exact Or.inl h
  · exact Or.inr (isRound_of_normal hf hv' hb1 hb2)


private theorem wordAbs_any10CR : wordAbs 0x4073300000000000 = 307 := by unfold wordAbs; norm_num

theorem any10CR_cond {x : Binary64} (h : alt64Cond wAny10CR x) : Fin64 x ∧ |val x| < 307 := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show wAny10CR.toNat = 0x4073300000000000 from rfl] at h
  have hw := toNatBits_lt64 x
  have hf : Fin64 x := (fin_iff_word64 x).2 (by omega)
  refine ⟨hf, ?_⟩
  have := (word_cmp hf (c := 0x4073300000000000) (by norm_num)).1 h
  rwa [wordAbs_any10CR] at this

/-- `mathri_exp10_cr` in the directed modes on `|x| < 307`. -/
def exp10AltDir : AltDir64 where
  func := "exp10"
  F := .mk fun x => (10 : ℝ) ^ x
  alt := a10Fn Mathri.Exp10.F64.Inst.E "mathri_exp10_cr_any"
  -- `2^-57`: below it `1 + x` rounds as the value (`Mathri.Exp2.DirEnds.widenFar`)
  lo := 0x3c60000000000000#64
  bound := wAny10CR
  anyMode := fun m _ x _ _ hc => by
    obtain ⟨hf, hxa⟩ := any10CR_cond hc
    rw [a10Fn_runM, Erased.out_mk]
    exact a10F_isRound Mathri.Exp10.F64.Inst.inst m hf hxa
  theorem_ := "Mathri.Exp10.F64.CR.AnyInst.exp10AltDir"

end Mathri.Exp10.F64.CR.AnyInst
