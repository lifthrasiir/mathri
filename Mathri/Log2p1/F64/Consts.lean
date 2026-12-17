/-
The constants of the binary64 `log2p1` programs: `K = RN(1/log 2)`, `Kl` with `K + Kl` within
`2^-106` of `1/log 2`, and `K2 = -K/2` (`kConsts`), from the 300-bit enclosure of `log 2`
(`Mathri.Log2.ln2_mem3`).
-/
module

public import Mathri.Log2p1.F64.P0.Fn
public import Mathri.Log2p1.Spec
import Mathri.Log2.F64.CR.AccKernel
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 FloatLib.Floats

set_option maxRecDepth 8000
set_option exponentiation.threshold 2000

/-- `1/log 2`, kept as an atom for `linarith` and `ring`. -/
noncomputable def iL2 : ℝ := 1 / Real.log 2

/-- `log2p1` as `log(1 + x)/log 2`. -/
theorem lp_eq (x : ℝ) : log2p1R x = Real.log (1 + x) * iL2 := by
  unfold log2p1R Real.logb iL2; ring

/-- The values and the accuracy of the constants. -/
theorem kConsts :
    Fin64 (d64 wKh) ∧ val (d64 wKh) = 6497320848556798 / 2 ^ 52 ∧
    Fin64 (d64 wKl) ∧ val (d64 wKl) = 6605663993728292 / 2 ^ 108 ∧
    Fin64 (d64 wK2) ∧ val (d64 wK2) = -(6497320848556798 / 2 ^ 53) ∧
    |6497320848556798 / 2 ^ 52 + 6605663993728292 / 2 ^ 108 - iL2| ≤ 1 / 2 ^ 106 ∧
    |6497320848556798 / 2 ^ 52 - iL2| ≤ 1 / 2 ^ 55 ∧
    (1442 / 1000 : ℝ) ≤ iL2 ∧ iL2 ≤ 1443 / 1000 := by
  unfold iL2
  obtain ⟨f1, v1⟩ := of_decodes (w := wKh) (q := 6497320848556798 / 2 ^ 52) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wKl) (q := 6605663993728292 / 2 ^ 108) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := wK2) (q := -(6497320848556798 / 2 ^ 53))
    (by decide +kernel)
  obtain ⟨l1, l2⟩ := Mathri.Log2.ln2_mem3
  have hp : (0 : ℝ) < Mathri.Log2.ln2L3 := by unfold Mathri.Log2.ln2L3; norm_num
  have i1 : 1 / (Mathri.Log2.ln2H3 : ℝ) ≤ 1 / Real.log 2 :=
    one_div_le_one_div_of_le (hp.trans_le l1) l2
  have i2 : 1 / Real.log 2 ≤ 1 / (Mathri.Log2.ln2L3 : ℝ) := one_div_le_one_div_of_le hp l1
  refine ⟨f1, by rw [v1]; push_cast; ring, f2, by rw [v2]; push_cast; ring, f3,
    by rw [v3]; push_cast; ring, ?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor
    · refine le_trans ?_ (sub_le_sub_left i2 _)
      unfold Mathri.Log2.ln2L3; norm_num
    · refine le_trans (sub_le_sub_left i1 _) ?_
      unfold Mathri.Log2.ln2H3; norm_num
  · rw [abs_le]; constructor
    · refine le_trans ?_ (sub_le_sub_left i2 _)
      unfold Mathri.Log2.ln2L3; norm_num
    · refine le_trans (sub_le_sub_left i1 _) ?_
      unfold Mathri.Log2.ln2H3; norm_num
  · refine le_trans ?_ i1
    unfold Mathri.Log2.ln2H3; norm_num
  · refine i2.trans ?_
    unfold Mathri.Log2.ln2L3; norm_num

/-- `±0·K = ±0`. -/
theorem zero_mulK {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) : x * d64 wKh = x := by
  have hz := sp64_zero hx h0
  have hw := toNatBits_lt64 x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63)
    with h | h
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; decide
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; decide

end Mathri.Log2p1
