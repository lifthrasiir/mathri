/-
`mathri_asinh_p3` and `mathri_acosh_p3`: `asinh` and `acosh` within 8 ulp on the half-angle kernel
(`Mathri.Asinh.F64.HalfRootFn`) with the polynomial of degree 8, and in line elsewhere: for
`asinh` `x` itself below `2^-26` and the kernel of `asinh_p0`, for `acosh` the program of `acosh_p1`.
No axiom; no table on the half-angle kernel.
-/
module

public import Mathri.Asinh.F64.HalfRootFn
public import Mathri.Asinh.F64.Inst
public import Mathri.Asinh.F64.P0.Fn
public import Mathri.Asinh.F64.P1.Inst

@[expose] public section

namespace Mathri.Asinh.F64.P3.Gen

open Mathri.Asinh Mathri.F64

theorem bound : 101 / 100 * (1 / 2 ^ 57) + 785 / 100 * hU ≤ 2 ^ (3 : ℤ) * 2 ^ (-53 : ℤ) := by
  unfold hU; norm_num

def asinh_p3 : CertifiedAsinh where
  fn := tinyFn wT26 (asHalfFn hp9 (asinhNearFn (coldFn Inst.asinh_p0.fn "asinh_p0_full") "") "") "mathri_asinh_p3"
  p := 3
  theorem_ := "Mathri.Asinh.F64.P3.Gen.asinh_p3"
  sound := tiny26_asinh (by norm_num) (asHalfFn_spec (H := hp9) (ε := 1 / 2 ^ 57) hq9_ok (by norm_num) (by norm_num) bound
    (asinh_mono (p := 0) (by norm_num) (asinhNearFn_spec (coldFn_asinh Inst.asinh_p0.sound _) _)) _) _

def acosh_p3 : CertifiedAcosh where
  fn := acHalfFn hp9 P1.Inst.acosh_p1.fn "mathri_acosh_p3"
  p := 3
  theorem_ := "Mathri.Asinh.F64.P3.Gen.acosh_p3"
  sound := acHalfFn_spec (H := hp9) (ε := 1 / 2 ^ 57) hq9_ok (by norm_num) (by norm_num) bound
    (acosh_mono (p := 1) (by norm_num) P1.Inst.acosh_p1.sound) _

end Mathri.Asinh.F64.P3.Gen
