/-
`mathri_exp2_p30`, within `2^30` ulp with no axiom: a degree-5 polynomial and no table
(`Mathri.Exp2.F64.P30.Fn`) on `|x| < 989`, `mathri_exp2_p0` elsewhere. For vectors: scalar code
runs `mathri_exp2_p4`, as fast there. Without FMA `p4` is as good in vectors too: here `x·INV` and
`k·Λ` are products by `1`, which only an FMA hides.
-/
module

public import Mathri.Exp2.F64.Inst
public import Mathri.Exp2.F64.PnSpec
public import Mathri.Exp2.F64.P30.Err
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F64.P30.Gen

open Mathri.F64 Mathri.IR Mathri.Exp2

/-- The words. -/
def V : P30Words :=
  ⟨0x3ff0000000000000, 0x3ff0000000000000, 0x3fe62e4291f6c760, 0x3fcebf9bb602e6db, 0x3fac6b75365c23b9,
    0x3f83cea98a48416e, 0x3f55bba01db5c98f⟩

theorem inst : P30Inst V 1 (Real.log 2) 989 (1) (1)
    (195103529350715/281474976710656) (8654924795799259/36028797018963968)
    (7999450515252153/144115188075855872) (2787626061144247/288230376151711744)
    (6117270878538127/4611686018427387904) := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  exact
  { dec := by decide +kernel
    bnd := by norm_num [abs_le]
    Λ0 := one_pos
    Λ1 := le_refl _
    prod := one_mul _
    hl := by norm_num
    hinv := by norm_num
    hH := by norm_num
    hN := by norm_num
    h1 := by have := p30_coef (i := 1) (c := 195103529350715/281474976710656) (b := p30b1) (by decide +kernel) l1 l2; rwa [pow_one] at this
    h2 := p30_coef (by decide +kernel) l1 l2
    h3 := p30_coef (by decide +kernel) l1 l2
    h4 := p30_coef (by decide +kernel) l1 l2
    h5 := p30_coef (by decide +kernel) l1 l2 }

/-- Within `2^30` ulp around a faithful `slow`. -/
theorem spec (f : Bool) {slow : Fn1D} (hS : Exp2Spec64 slow.run 0) (slowName name : String) :
    Exp2Spec64 (p30Fn wQuickHi f V slow slowName name).run 30 := by
  rw [show (p30Fn wQuickHi f V slow slowName name).run = _ from
    funext (p30Fn_run _ f V slow slowName name)]
  refine pn2_shell (p := 30) hS fun x hx hxa => ?_
  · have h := p30F_spec f inst hx hxa.le
    rwa [← Mathri.Real.two_rpow_eq] at h

/-- With FMA. -/
def p30 : CertifiedExp2 where
  fn := p30Fn wQuickHi true V Mathri.Exp2.F64.Inst.p0.fn "exp2_p0_full" "mathri_exp2_p30"
  p := 30
  theorem_ := "Mathri.Exp2.F64.P30.Gen.p30"
  sound := spec true Mathri.Exp2.F64.Inst.p0.sound _ _

end Mathri.Exp2.F64.P30.Gen
