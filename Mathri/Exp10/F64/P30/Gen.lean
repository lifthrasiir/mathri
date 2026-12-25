/-
`mathri_exp10_p30`, within `2^30` ulp with no axiom: a degree-5 polynomial and no table
(`Mathri.Exp2.F64.P30.Fn`) on `|x| < 270`, `mathri_exp10_p0` elsewhere. For vectors: scalar code
runs `mathri_exp10_p4`, as fast there. `p30NoFma` without FMA.
-/
module

public import Mathri.Exp10.F64.P0.Gen
public import Mathri.Exp10.F64.PnErr
public import Mathri.Exp2.F64.P30.Err
import Mathri.F64.Err
import Mathri.Real.Exp2
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10.F64.P30.Gen

open Mathri.F64 Mathri.IR Mathri.Exp2 Mathri.Exp Mathri.Exp10

/-- The words. -/
def V : P30Words :=
  ⟨0x400a934f0979a371, 0x3fd34413509f79ff, 0x40026bb1612cb2ea, 0x4005350d2164a31c, 0x40004743a4cdd2d0,
    0x3ff2d817adb1f14f, 0x3fe12bcfbfa4bf59⟩

theorem inst : P30Inst V (Real.log 2 / Real.log 10) (Real.log 10) 270 (7480317065143153/2251799813685248) (5422874305198591/18014398509481984)
    (2592479582247285/1125899906842624) (1492326255503559/562949953421312)
    (286372217543981/140737488355328) (5304145790759247/4503599627370496)
    (4833245877550937/9007199254740992) := by
  have l1 : (235865763225513294137944142764154484399 / 2 ^ 128 : ℝ) ≤ Real.log 2 := by
    have := Mathri.Real.ln2_mem.1; unfold Mathri.Real.ln2Lo at this; push_cast at this; exact this
  have l2 : Real.log 2 ≤ (235865763225513294137944142764154484401 / 2 ^ 128 : ℝ) := by
    have := Mathri.Real.ln2_mem.2; unfold Mathri.Real.ln2Hi at this; push_cast at this; exact this
  obtain ⟨t1, t2⟩ := ln10_mem
  have t1' : (2302585092 / 10 ^ 9 : ℝ) ≤ Real.log 10 := le_trans (by unfold ln10Lo; norm_num) t1
  have hL0 : 0 < Real.log 2 := lt_of_lt_of_le (by norm_num) l1
  have hT0 : 0 < Real.log 10 := lt_of_lt_of_le (by norm_num) t1'
  have u1 := t1
  have u2 := t2
  unfold ln10Lo at u1
  unfold ln10Hi at u2
  exact
  { dec := by decide +kernel
    bnd := by norm_num [abs_le]
    Λ0 := div_pos hL0 hT0
    Λ1 := by rw [div_le_one hT0]; norm_num at l2 t1' ⊢; linarith only [l2, t1']
    prod := div_mul_cancel₀ _ hT0.ne'
    hl := by
      have h1 : Real.log 2 / Real.log 10 ≤ 5422874305198591/18014398509481984 + 1 / 2 ^ 53 := by
        rw [div_le_iff₀ hT0]; norm_num at l2 u1 ⊢; linarith only [l2, u1]
      have h2 : 5422874305198591/18014398509481984 - 1 / 2 ^ 53 ≤ Real.log 2 / Real.log 10 := by
        rw [le_div_iff₀ hT0]; norm_num at l1 u2 ⊢; linarith only [l1, u2]
      rw [abs_le]; push_cast; constructor <;> linarith only [h1, h2]
    hinv := by
      rw [one_div_div]
      have h1 : Real.log 10 / Real.log 2 ≤ 7480317065143153/2251799813685248 + 1 / 2 ^ 42 := by
        rw [div_le_iff₀ hL0]; norm_num at l1 u2 ⊢; linarith only [l1, u2]
      have h2 : 7480317065143153/2251799813685248 - 1 / 2 ^ 42 ≤ Real.log 10 / Real.log 2 := by
        rw [le_div_iff₀ hL0]; norm_num at l2 u1 ⊢; linarith only [l2, u1]
      rw [abs_le]; push_cast; constructor <;> linarith only [h1, h2]
    hH := by norm_num
    hN := by norm_num [abs_of_pos]
    h1 := by have := p30_coef (i := 1) (c := 2592479582247285/1125899906842624) (b := p30b1) (by decide +kernel) t1 t2; rwa [pow_one] at this
    h2 := p30_coef (by decide +kernel) t1 t2
    h3 := p30_coef (by decide +kernel) t1 t2
    h4 := p30_coef (by decide +kernel) t1 t2
    h5 := p30_coef (by decide +kernel) t1 t2 }

/-- Within `2^30` ulp around a faithful `slow`. -/
theorem spec (f : Bool) {slow : Fn1D} (hS : Exp10Spec64 slow.run 0) (slowName name : String) :
    Exp10Spec64 (p30Fn wQuickHi10 f V slow slowName name).run 30 := by
  rw [show (p30Fn wQuickHi10 f V slow slowName name).run = _ from
    funext (p30Fn_run _ f V slow slowName name)]
  refine pnT_shell (p := 30) hS fun x hx hxa => ?_
  · have h := p30F_spec f inst hx hxa.le
    rwa [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)] at h

/-- With FMA. -/
def p30 : CertifiedExp10 where
  fn := p30Fn wQuickHi10 true V Mathri.Exp10.F64.P0.Gen.certified.fn "exp10_p0_full" "mathri_exp10_p30"
  p := 30
  theorem_ := "Mathri.Exp10.F64.P30.Gen.p30"
  sound := spec true Mathri.Exp10.F64.P0.Gen.certified.sound _ _

/-- Without FMA. -/
def p30NoFma : CertifiedExp10 where
  fn := p30Fn wQuickHi10 false V Mathri.Exp10.F64.P0.Gen.noFma.fn "exp10_p0_nofma_full" "mathri_exp10_p30"
  p := 30
  theorem_ := "Mathri.Exp10.F64.P30.Gen.p30NoFma"
  sound := spec false Mathri.Exp10.F64.P0.Gen.noFma.sound _ _

end Mathri.Exp10.F64.P30.Gen
