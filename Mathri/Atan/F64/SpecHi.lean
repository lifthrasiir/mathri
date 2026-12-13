/-
`K(√(1 - a²)/a)` of the binary64 `asin` and `acos` (`Mathri.Atan.a64KHi`), for
`A1 ≤ a < 1`, `A1 = RN(1/√2)`: within `2^-55` relative of `arctan (√(1 - a²)/a)` (`sp64_khi`).

The one step that is not a contract is `sh = RN(√wh) ≤ a`, which `a64DivS` asks: at `a ≥ A1`,
`a² - (1 - a²)` is `2^-52.7` at least, more than the low part of `wh + wl`.
-/
module

public import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.RedWHi
import Mathri.Atan.F64.RedSqrt
import Mathri.Atan.F64.RedDivS
import Mathri.Atan.F64.SpecReal
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `wh ≤ A1²`, for `a ≥ A1`. -/
theorem sp64_hi_wh {a wh wl : ℝ} (ha1 : 6369051672525773 / 2 ^ 53 ≤ a)
    (hwl : |wl| ≤ wh / 2 ^ 52) (hW : |wh + wl - (1 - a ^ 2)| ≤ (1 - a ^ 2) / 2 ^ 65) :
    wh ≤ (6369051672525773 / 2 ^ 53 : ℝ) ^ 2 := by
  have hA := pow_le_pow_left₀ (by norm_num) ha1 2
  have h1 := (abs_le.1 hwl).1
  have h2 := (abs_le.1 hW).2
  linarith only [hA, h1, h2]

/-- `RN(√wh) ≤ a`. -/
theorem sp64_hi_le {a : ℝ} {wh : ℝ} (ha1 : 6369051672525773 / 2 ^ 53 ≤ a)
    (hw : wh ≤ (6369051672525773 / 2 ^ 53 : ℝ) ^ 2) : Model.roundAt fmt (√wh) ≤ a := by
  have hg : OnGrid (6369051672525773 / 2 ^ 53 : ℝ) := by
    have := onGrid_of_int 6369051672525773 (-53) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have hs : √wh ≤ 6369051672525773 / 2 ^ 53 := by
    have := Real.sqrt_le_sqrt hw
    rwa [Real.sqrt_sq (by norm_num)] at this
  exact (rn_le hg hs).trans ha1

/-- **`K(√(1 - a²)/a)`**, within `2^-55` relative of `arctan (√(1 - a²)/a)`. -/
theorem sp64_khi {W : A64Words} (hK : A64KerOK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 6369051672525773 / 2 ^ 53 ≤ val a) (ha1 : val a < 1) :
    KNear (a64KHi fm W a) (Real.arctan (√(1 - val a ^ 2) / val a)) := by
  simp only [a64KHi]
  have hA2 : 1 / 2 ≤ val a := le_trans (by norm_num) ha0
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) hA2
  obtain ⟨fwh, fwl, hw0, hw1, hwl, hW⟩ := a64WHi_spec (fm := fm) fa hA2 ha1
  generalize (a64WHi fm a).1 = wh at fwh hw0 hw1 hwl hW
  generalize (a64WHi fm a).2 = wl at fwl hwl hW
  obtain ⟨fsh, fsl, vsh, hs0, hs1, hsl, hS⟩ := a64Sqrt_spec (fm := fm) fwh fwl hw0 hw1 hwl
  have hle : val (a64Sqrt fm wh wl).1 ≤ val a := by
    rw [vsh]; exact sp64_hi_le ha0 (sp64_hi_wh ha0 hwl hW)
  generalize (a64Sqrt fm wh wl).1 = sh at fsh hle hs0 hs1 hsl hS
  generalize (a64Sqrt fm wh wl).2 = sl at fsl hsl hS
  have hq0 : 1 / 2 ^ 55 ≤ val sh / val a := by
    rw [le_div_iff₀ hA]
    have := mul_le_mul_of_nonneg_left ha1.le (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 55)
    linarith only [this, hs0]
  obtain ⟨fqh, fql, hq0', hq1, hql, hQ⟩ := a64DivS_spec (fm := fm) fsh fsl fa hs1 hsl hA2
    (by linarith only [ha1]) hq0 hle
  have hw : 0 < 1 - val a ^ 2 := by nlinarith
  have hs := sp64_sqrt_rel hw hW hS
  have hq := sp64_divS_rel hA (Real.sqrt_pos.2 hw) hs hQ
  exact sp64_ker hK fqh fql hq0' hq1 hql (div_pos (Real.sqrt_pos.2 hw) hA) hq

end Mathri.Atan
