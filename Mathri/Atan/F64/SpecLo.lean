/-
`K(a/√(1 - a²))` of the binary64 `asin` and `acos` (`Mathri.Atan.a64KLo`), for
`2^-56 ≤ a ≤ A0`, `A0` the binary64 below `RN(1/√2)`: within `2^-55` relative of
`arctan (a/√(1 - a²))` (`sp64_klo`).

The one step that is not a contract is `a ≤ sh = RN(√wh)`, which `a64DivA` asks: at `a ≤ A0`,
`1 - a² - a²` is `2^-52.3` at least, more than the low part of `wh + wl`.
-/
module

public import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.RedWLo
import Mathri.Atan.F64.RedSqrt
import Mathri.Atan.F64.RedDivA
import Mathri.Atan.F64.SpecReal
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `wh ≥ A0²`, for `a ≤ A0`. -/
theorem sp64_lo_wh {a wh wl : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1592262918131443 / 2 ^ 51)
    (hwl : |wl| ≤ wh / 2 ^ 52) (hW : |wh + wl - (1 - a ^ 2)| ≤ (1 - a ^ 2) / 2 ^ 65) :
    (1592262918131443 / 2 ^ 51 : ℝ) ^ 2 ≤ wh := by
  have hA := pow_le_pow_left₀ ha0 ha1 2
  have h1 := (abs_le.1 hwl).2
  have h2 := (abs_le.1 hW).1
  linarith only [hA, h1, h2]

/-- `a ≤ RN(√wh)`. -/
theorem sp64_lo_le {a : ℝ} {wh : ℝ} (ha1 : a ≤ 1592262918131443 / 2 ^ 51)
    (hw : (1592262918131443 / 2 ^ 51 : ℝ) ^ 2 ≤ wh) : a ≤ Model.roundAt fmt (√wh) := by
  have hg : OnGrid (1592262918131443 / 2 ^ 51 : ℝ) := by
    have := onGrid_of_int 1592262918131443 (-51) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have hs : (1592262918131443 / 2 ^ 51 : ℝ) ≤ √wh :=
    (Real.le_sqrt (by norm_num) (le_trans (by positivity) hw)).2 hw
  exact ha1.trans (rn_ge hg hs)

/-- **`K(a/√(1 - a²))`**, within `2^-55` relative of `arctan (a/√(1 - a²))`. -/
theorem sp64_klo {W : A64Words} (hK : A64KerOK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 56 ≤ val a) (ha1 : val a ≤ 1592262918131443 / 2 ^ 51) :
    KNear (a64KLo fm W a) (Real.arctan (val a / √(1 - val a ^ 2))) := by
  simp only [a64KLo]
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨fwh, fwl, hw0, hw1, hwl, hW⟩ := a64WLo_spec (fm := fm) fa ha0 (by linarith only [ha1])
  generalize (a64WLo fm a).1 = wh at fwh hw0 hw1 hwl hW
  generalize (a64WLo fm a).2 = wl at fwl hwl hW
  obtain ⟨fsh, fsl, vsh, hs0, hs1, hsl, hS⟩ :=
    a64Sqrt_spec (fm := fm) fwh fwl (by linarith only [hw0]) hw1 hwl
  have hle : val a ≤ val (a64Sqrt fm wh wl).1 := by
    rw [vsh]; exact sp64_lo_le ha1 (sp64_lo_wh hA.le ha1 hwl hW)
  have hsh : 1 / 2 ≤ val (a64Sqrt fm wh wl).1 := by
    rw [vsh]
    have hg : OnGrid (1 / 2 : ℝ) := by simpa using onGrid_pow 1 (by norm_num)
    refine rn_ge hg ((Real.le_sqrt (by norm_num) (by linarith only [hw0])).2 ?_)
    linarith only [hw0]
  generalize (a64Sqrt fm wh wl).1 = sh at fsh hle hsh hs1 hsl hS
  generalize (a64Sqrt fm wh wl).2 = sl at fsl hsl hS
  obtain ⟨fqh, fql, hq0, hq1, hql, hQ⟩ := a64DivA_spec (fm := fm) fa fsh fsl ha0 hle hsh hs1 hsl
  have hw : 0 < 1 - val a ^ 2 := by
    have := pow_le_pow_left₀ hA.le ha1 2; nlinarith
  have hs := sp64_sqrt_rel hw hW hS
  have hq := sp64_divA_rel hA (Real.sqrt_pos.2 hw) hs hQ
  exact sp64_ker hK fqh fql hq0 hq1 hql (div_pos hA (Real.sqrt_pos.2 hw)) hq

end Mathri.Atan
