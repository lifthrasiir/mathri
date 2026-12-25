/-
`mathri_atanh_p26`: `atanh` within 2^26 ulp on the half-angle kernel (`Mathri.Asinh.F64.HalfAtanh`) with the
polynomial of degree 3, and `Mathri.Asinh.F64.Inst.atanh_p0` elsewhere. No axiom, no table.
-/
module

public import Mathri.Asinh.F64.HalfAtanh
public import Mathri.Asinh.F64.Inst

@[expose] public section

namespace Mathri.Asinh.F64.P26.Gen

open Mathri.Asinh Mathri.F64

theorem bound : 101 / 100 * (1 / 2 ^ 28) + 39 / 10 * hU ≤ 2 ^ (26 : ℤ) * 2 ^ (-53 : ℤ) := by
  unfold hU; norm_num

def atanh_p26 : CertifiedAtanh where
  fn := atHalfFn hp4 Inst.atanh_p0.fn "atanh_p0_full" "mathri_atanh_p26"
  p := 26
  theorem_ := "Mathri.Asinh.F64.P26.Gen.atanh_p26"
  sound := atHalfFn_spec (H := hp4) (ε := 1 / 2 ^ 28) hq4_ok (by norm_num) (by norm_num) bound
    (atanh_mono (p := 0) (by norm_num) Inst.atanh_p0.sound) _ _

end Mathri.Asinh.F64.P26.Gen
