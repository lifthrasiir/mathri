/-
`mathri_asinh_p3` and `mathri_acosh_p3`: `asinh` and `acosh` within 8 ulp on the half-angle kernel
(`Mathri.Asinh.F64.HalfRootFn`) with the polynomial of degree 8, and `Mathri.Asinh.F64.Inst` elsewhere.
No axiom, no table.
-/
module

public import Mathri.Asinh.F64.HalfRootFn
public import Mathri.Asinh.F64.Inst

@[expose] public section

namespace Mathri.Asinh.F64.P3.Gen

open Mathri.Asinh Mathri.F64

theorem bound : 101 / 100 * (1 / 2 ^ 57) + 785 / 100 * hU ≤ 2 ^ (3 : ℤ) * 2 ^ (-53 : ℤ) := by
  unfold hU; norm_num

def asinh_p3 : CertifiedAsinh where
  fn := asHalfFn hp9 Inst.asinh_p0.fn "asinh_p0_full" "mathri_asinh_p3"
  p := 3
  theorem_ := "Mathri.Asinh.F64.P3.Gen.asinh_p3"
  sound := asHalfFn_spec (H := hp9) (ε := 1 / 2 ^ 57) hq9_ok (by norm_num) (by norm_num) bound
    (asinh_mono (p := 0) (by norm_num) Inst.asinh_p0.sound) _ _

def acosh_p3 : CertifiedAcosh where
  fn := acHalfFn hp9 Inst.acosh_p0.fn "acosh_p0_full" "mathri_acosh_p3"
  p := 3
  theorem_ := "Mathri.Asinh.F64.P3.Gen.acosh_p3"
  sound := acHalfFn_spec (H := hp9) (ε := 1 / 2 ^ 57) hq9_ok (by norm_num) (by norm_num) bound
    (acosh_mono (p := 0) (by norm_num) Inst.acosh_p0.sound) _ _

end Mathri.Asinh.F64.P3.Gen
