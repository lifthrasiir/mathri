/-
`mathri_atanh_p2`: `atanh` within 4 ulp on the half-angle kernel (`Mathri.Asinh.F64.HalfAtanh`) with the
polynomial of degree 8, `x` itself below `2^-26` and constants on the last two numbers below `1`; the slow path is
`Mathri.Asinh.F64.Inst.atanh_p0`. No axiom, no table.
-/
module

public import Mathri.Asinh.F64.AtanhLast
public import Mathri.Asinh.F64.HalfAtanh
public import Mathri.Asinh.F64.Inst

@[expose] public section

namespace Mathri.Asinh.F64.P2.Gen

open Mathri.Asinh Mathri.F64

theorem bound : 101 / 100 * (1 / 2 ^ 57) + 39 / 10 * hU ≤ 2 ^ (2 : ℤ) * 2 ^ (-53 : ℤ) := by
  unfold hU; norm_num

def atanh_p2 : CertifiedAtanh where
  fn := tinyFn wT26 (atHalfFn hp9 wT26 0x019ffffffffffffe#64
    (lastFn (coldFn Inst.atanh_p0.fn "atanh_p0_full") "") "") "mathri_atanh_p2"
  p := 2
  theorem_ := "Mathri.Asinh.F64.P2.Gen.atanh_p2"
  sound := tiny26_atanh (by norm_num) (atHalfFn_spec (H := hp9) (ε := 1 / 2 ^ 57) hq9_ok (by norm_num) (by norm_num)
    bound ⟨by decide, by decide⟩ (lastFn_spec (by norm_num) (coldFn_atanh
      (atanh_mono (p := 0) (by norm_num) Inst.atanh_p0.sound) _) _) _) _

end Mathri.Asinh.F64.P2.Gen
