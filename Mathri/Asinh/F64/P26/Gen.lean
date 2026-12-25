/-
`mathri_atanh_p26`: `atanh` within 2^26 ulp on the half-angle kernel (`Mathri.Asinh.F64.HalfAtanh`) with the
polynomial of degree 3, `x` itself below `2^-13` and constants on the last two numbers below `1`; the slow path is
`Mathri.Asinh.F64.Inst.atanh_p0`. No axiom, no table.
-/
module

public import Mathri.Asinh.F64.AtanhLast
public import Mathri.Asinh.F64.HalfAtanh
public import Mathri.Asinh.F64.Inst

@[expose] public section

namespace Mathri.Asinh.F64.P26.Gen

open Mathri.Asinh Mathri.F64

theorem bound : 101 / 100 * (1 / 2 ^ 28) + 39 / 10 * hU ≤ 2 ^ (26 : ℤ) * 2 ^ (-53 : ℤ) := by
  unfold hU; norm_num

def atanh_p26 : CertifiedAtanh where
  fn := tinyFn wT13 (atHalfFn hp4 wT13 0x00cffffffffffffe#64
    (lastFn (coldFn Inst.atanh_p0.fn "atanh_p0_full") "") "") "mathri_atanh_p26"
  p := 26
  theorem_ := "Mathri.Asinh.F64.P26.Gen.atanh_p26"
  sound := tiny13_atanh (atHalfFn_spec (H := hp4) (ε := 1 / 2 ^ 28) hq4_ok (by norm_num) (by norm_num)
    bound ⟨by decide, by decide⟩ (lastFn_spec (by norm_num) (coldFn_atanh
      (atanh_mono (p := 0) (by norm_num) Inst.atanh_p0.sound) _) _) _) _

end Mathri.Asinh.F64.P26.Gen
