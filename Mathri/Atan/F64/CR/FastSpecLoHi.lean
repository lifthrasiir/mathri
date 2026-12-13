/-
`K2(a/√(1 - a²))` and `K2(√(1 - a²)/a)` of the binary64 `asin` and `acos` fast path
(`Mathri.Atan.a64K2Lo`, `a64K2Hi`): within `2^-65` relative of `arctan (a/√(1 - a²))` for
`2^-56 ≤ a ≤ A0` (`fk_klo`) and of `arctan (√(1 - a²)/a)` for `A1 ≤ a < 1` (`fk_khi`), with
`A1 = RN(1/√2)` and `A0` the binary64 below it. The steps are those of the `p0` proofs
(`Mathri.Atan.sp64_klo`, `sp64_khi`) with the `2^-67` reductions.
-/
module

public import Mathri.Atan.F64.CR.FastSpecKer
public import Mathri.Atan.F64.RedDivA
public import Mathri.Atan.F64.RedDivS
public import Mathri.Atan.F64.RedSqrt
public import Mathri.Atan.F64.RedWHi
public import Mathri.Atan.F64.RedWLo
public import Mathri.Atan.F64.SpecLo
public import Mathri.Atan.F64.SpecHi

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem fk_rel6567 {x y : ℝ} (hy : 0 ≤ y) (h : |x - y| ≤ y / 2 ^ 67) : |x - y| ≤ y / 2 ^ 65 :=
  h.trans (by linarith only [hy])

/-- **`K2(a/√(1 - a²))`**, within `2^-65` relative of `arctan (a/√(1 - a²))`. -/
theorem fk_klo {W : A64CRWords} (hK : A64K2OK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 56 ≤ val a) (ha1 : val a ≤ 1592262918131443 / 2 ^ 51) :
    KNear2 (a64K2Lo fm W a) (Real.arctan (val a / √(1 - val a ^ 2))) := by
  simp only [a64K2Lo]
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  have hw : 0 < 1 - val a ^ 2 := by
    have := pow_le_pow_left₀ hA.le ha1 2; nlinarith
  obtain ⟨fwh, fwl, hw0, hw1, hwl, hW⟩ := a64WLo_spec67 (fm := fm) fa ha0 (by linarith only [ha1])
  generalize (a64WLo fm a).1 = wh at fwh hw0 hw1 hwl hW
  generalize (a64WLo fm a).2 = wl at fwl hwl hW
  obtain ⟨fsh, fsl, vsh, hs0, hs1, hsl, hS⟩ :=
    a64Sqrt_spec67 (fm := fm) fwh fwl (by linarith only [hw0]) hw1 hwl
  have hle : val a ≤ val (a64Sqrt fm wh wl).1 := by
    rw [vsh]; exact sp64_lo_le ha1 (sp64_lo_wh hA.le ha1 hwl (fk_rel6567 hw.le hW))
  have hsh : 1 / 2 ≤ val (a64Sqrt fm wh wl).1 := by
    rw [vsh]
    have hg : OnGrid (1 / 2 : ℝ) := by simpa using onGrid_pow 1 (by norm_num)
    refine rn_ge hg ((Real.le_sqrt (by norm_num) (by linarith only [hw0])).2 ?_)
    linarith only [hw0]
  generalize (a64Sqrt fm wh wl).1 = sh at fsh hle hsh hs1 hsl hS
  generalize (a64Sqrt fm wh wl).2 = sl at fsl hsl hS
  obtain ⟨fqh, fql, hq0, hq1, hql, hQ⟩ := a64DivA_spec67 (fm := fm) fa fsh fsl ha0 hle hsh hs1 hsl
  have hs := fk_sqrt_rel hw hW hS
  have hq := fk_divA_rel hA (Real.sqrt_pos.2 hw) hs hQ
  exact fk_ker hK fqh fql hq0 hq1 hql (div_pos hA (Real.sqrt_pos.2 hw)) hq

/-- **`K2(√(1 - a²)/a)`**, within `2^-65` relative of `arctan (√(1 - a²)/a)`. -/
theorem fk_khi {W : A64CRWords} (hK : A64K2OK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 6369051672525773 / 2 ^ 53 ≤ val a) (ha1 : val a < 1) :
    KNear2 (a64K2Hi fm W a) (Real.arctan (√(1 - val a ^ 2) / val a)) := by
  simp only [a64K2Hi]
  have hA2 : 1 / 2 ≤ val a := le_trans (by norm_num) ha0
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) hA2
  have hw : 0 < 1 - val a ^ 2 := by nlinarith
  obtain ⟨fwh, fwl, hw0, hw1, hwl, hW⟩ := a64WHi_spec67 (fm := fm) fa hA2 ha1
  generalize (a64WHi fm a).1 = wh at fwh hw0 hw1 hwl hW
  generalize (a64WHi fm a).2 = wl at fwl hwl hW
  obtain ⟨fsh, fsl, vsh, hs0, hs1, hsl, hS⟩ := a64Sqrt_spec67 (fm := fm) fwh fwl hw0 hw1 hwl
  have hle : val (a64Sqrt fm wh wl).1 ≤ val a := by
    rw [vsh]; exact sp64_hi_le ha0 (sp64_hi_wh ha0 hwl (fk_rel6567 hw.le hW))
  generalize (a64Sqrt fm wh wl).1 = sh at fsh hle hs0 hs1 hsl hS
  generalize (a64Sqrt fm wh wl).2 = sl at fsl hsl hS
  have hq0 : 1 / 2 ^ 55 ≤ val sh / val a := by
    rw [le_div_iff₀ hA]
    have := mul_le_mul_of_nonneg_left ha1.le (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 55)
    linarith only [this, hs0]
  obtain ⟨fqh, fql, hq0', hq1, hql, hQ⟩ := a64DivS_spec67 (fm := fm) fsh fsl fa hs1 hsl hA2
    (by linarith only [ha1]) hq0 hle
  have hs := fk_sqrt_rel hw hW hS
  have hq := fk_divS_rel hA (Real.sqrt_pos.2 hw) hs hQ
  exact fk_ker hK fqh fql hq0' hq1 hql (div_pos (Real.sqrt_pos.2 hw) hA) hq

end Mathri.Atan
