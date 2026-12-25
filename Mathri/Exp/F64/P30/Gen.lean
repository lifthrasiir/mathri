/-
`mathri_exp_p30`, within `2^30` ulp with no axiom: a degree-5 polynomial and no table
(`Mathri.Exp2.F64.P30.Fn`) on `|x| < 620`, `mathri_exp_p0` elsewhere. For vectors: scalar code
runs `mathri_exp_p4`, as fast there. `p30NoFma` without FMA.
-/
module

public import Mathri.Exp.F64.Inst
public import Mathri.Exp.F64.PnErr
public import Mathri.Exp2.F64.P30.Err
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.F64.P30.Gen

open Mathri.F64 Mathri.IR Mathri.Exp2 Mathri.Exp

/-- The words. -/
def V : P30Words :=
  ⟨0x3ff71547652b82fe, 0x3fe62e42fefa39ef, 0x3fefffff62ba105b, 0x3fdfffdc51647534, 0x3fc555a6b020516b,
    0x3fa573a665abdfde, 0x3f80fa8254500d91⟩

theorem inst : P30Inst V (Real.log 2) 1 620 (3248660424278399/2251799813685248) (6243314768165359/9007199254740992)
    (9007196616134747/9007199254740992) (2251761500364109/4503599627370496)
    (6005148918763883/36028797018963968) (3019066509225967/72057594037927936)
    (4779037294595473/576460752303423488) := by
  have l1 : (235865763225513294137944142764154484399 / 2 ^ 128 : ℝ) ≤ Real.log 2 := by
    have := Mathri.Real.ln2_mem.1; unfold Mathri.Real.ln2Lo at this; push_cast at this; exact this
  have l2 : Real.log 2 ≤ (235865763225513294137944142764154484401 / 2 ^ 128 : ℝ) := by
    have := Mathri.Real.ln2_mem.2; unfold Mathri.Real.ln2Hi at this; push_cast at this; exact this
  have hL0 : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) l1
  exact
  { dec := by decide +kernel
    bnd := by norm_num [abs_le]
    Λ0 := hL0
    Λ1 := by norm_num at l2 ⊢; linarith only [l2]
    prod := mul_one _
    hl := by rw [abs_le]; norm_num at l1 l2 ⊢; constructor <;> linarith only [l1, l2]
    hinv := by
      have h1 : 1 / Real.log 2 ≤ 3248660424278399/2251799813685248 + 1 / 2 ^ 42 := by
        rw [div_le_iff₀ hL0]; norm_num at l1 ⊢; linarith only [l1]
      have h2 : 3248660424278399/2251799813685248 - 1 / 2 ^ 42 ≤ 1 / Real.log 2 := by
        rw [le_div_iff₀ hL0]; norm_num at l2 ⊢; linarith only [l2]
      rw [abs_le]; push_cast; constructor <;> linarith only [h1, h2]
    hH := by norm_num
    hN := by norm_num [abs_of_pos]
    h1 := by unfold p30b1; norm_num
    h2 := by unfold p30b2; norm_num
    h3 := by unfold p30b3; norm_num
    h4 := by unfold p30b4; norm_num
    h5 := by unfold p30b5; norm_num }

/-- Within `2^30` ulp around a faithful `slow`. -/
theorem spec (f : Bool) {slow : Fn1D} (hS : ExpSpec64 slow.run 0) (slowName name : String) :
    ExpSpec64 (p30Fn wQuickHiE f V slow slowName name).run 30 := by
  rw [show (p30Fn wQuickHiE f V slow slowName name).run = _ from
    funext (p30Fn_run _ f V slow slowName name)]
  refine pnE_shell (p := 30) hS fun x hx hxa => ?_
  · have h := p30F_spec f inst hx hxa.le
    rwa [mul_one] at h

/-- With FMA. -/
def p30 : CertifiedExp where
  fn := p30Fn wQuickHiE true V Mathri.Exp.F64.Inst.p0.fn "exp_p0_full" "mathri_exp_p30"
  p := 30
  theorem_ := "Mathri.Exp.F64.P30.Gen.p30"
  sound := spec true Mathri.Exp.F64.Inst.p0.sound _ _

/-- Without FMA. -/
def p30NoFma : CertifiedExp where
  fn := p30Fn wQuickHiE false V Mathri.Exp.F64.Inst.p0NoFma.fn "exp_p0_nofma_full" "mathri_exp_p30"
  p := 30
  theorem_ := "Mathri.Exp.F64.P30.Gen.p30NoFma"
  sound := spec false Mathri.Exp.F64.Inst.p0NoFma.sound _ _

end Mathri.Exp.F64.P30.Gen
