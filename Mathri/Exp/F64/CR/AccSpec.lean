/-
**The accurate path of the correctly rounded binary64 `exp` rounds right** (axiom
`Mathri.TMD.exp_tmd`): on a finite `x` with `-1075·log 2 < x ≤ (1024 - 2^-45)·log 2` and
`|x| ≥ 2^-56`, the word `a64AccY D Y` of the binary64 `exp2`'s accurate path, run on the `Y` of
`ae64Red`, is the word of `RN(e^x)`.

`Y` lies at most `2` below `(x/log 2 + 2048)·2^128` (`ae64Red_spec`), which `a64AccY_spec` allows,
with `e^x = 2^(x/log 2)`. Its integer part `ie'` stays in `[973, 3071]`: the binary64 values above
`-1075·log 2` are at least `(1075 - 2^-100)·log 2` above it in `x/log 2` (`exp_lo_margin`).
-/
module

public import Mathri.Exp.F64.CR.AccRed
import Mathri.Exp.F64.CR.TMD
import Mathri.Exp.F64.Spec
public import Mathri.Exp2.F64.CR.AccSpec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem loE_margin : (6554261109157969 : ℝ) / 2 ^ 43 ≤ (1075 - 1 / 2 ^ 100) * Real.log 2 := by
  have h : (6554261109157969 / 2 ^ 43 : ℚ) ≤ (1075 - 1 / 2 ^ 100) * Mathri.Real.ln2Lo := by
    unfold Mathri.Real.ln2Lo; norm_num
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this
  have hL := ln2_lo_le
  nlinarith only [this, hL]

/-- A binary64 above `-1075·log 2` is at least `-(1075 - 2^-100)·log 2`. -/
private theorem exp_lo_margin {x : Binary64} (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x) :
    -(1075 - 1 / 2 ^ 100) * Real.log 2 ≤ val x := by
  have hL := Mathri.Real.log2_pos
  rcases le_or_gt 0 (val x) with h0 | h0
  · nlinarith only [h0, hL]
  have hw := toNatBits_lt64 x
  rcases lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 63) 0x40874910d52d3052 with h | h
  · have hb := word_le hx (c := 0x40874910d52d3051) (by norm_num) (by omega)
    rw [wordAbs_loE', abs_of_neg h0] at hb
    linarith only [hb, loE_margin]
  · have hb := word_ge hx (c := 0x40874910d52d3052) (by norm_num) (by omega)
    rw [wordAbs_loE, abs_of_neg h0] at hb
    linarith only [hb, loE_ge, hlo]

/-- **The accurate path**: `ie'` of `Y = ae64Red I w` lies in `[973, 3071]`, and the word
`a64AccY D Y` of a finite `x` in the domain is finite and holds `RN(e^x)`. -/
theorem ae64Acc_spec {D : A64Data} (hD : A64DataOK D = true) {I : ℕ} (hI : AE64Inst I) {x : Binary64}
    (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x) (hhi : val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2)
    (htiny : 1 / 2 ^ 56 ≤ |val x|) :
    967 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1032 ∧
      973 ≤ ae64Red I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 ∧
      ae64Red I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 ≤ 3071 ∧
      a64AccY D (ae64Red I (ExecFloat.Binary.toNatBits x)) < 2 ^ 64 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (a64AccY D (ae64Red I (ExecFloat.Binary.toNatBits x))) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (a64AccY D (ae64Red I (ExecFloat.Binary.toNatBits x))) : Binary64) =
        Model.roundAt fmt (Real.exp (val x)) := by
  have hL := Mathri.Real.log2_pos
  have hhi' : val x < 1024 * Real.log 2 := by nlinarith only [hhi, hL]
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae64Red_spec hI hx hlo hhi' htiny
  set Y := ae64Red I (ExecFloat.Binary.toNatBits x)
  set X := val x / Real.log 2 with hXd
  have hX1 : -(1075 - 1 / 2 ^ 100) ≤ X := by
    rw [hXd, le_div_iff₀ hL]; exact exp_lo_margin hx hlo
  have hX2 : X ≤ 1024 - 1 / 2 ^ 45 := by rw [hXd, div_le_iff₀ hL]; exact hhi
  have hie1 : 973 ≤ Y / 2 ^ 128 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : ((973 * 2 ^ 128 : ℕ) : ℝ) ≤ Y := by push_cast; nlinarith only [hY2, hX1]
    exact_mod_cast this
  have hie2 : Y / 2 ^ 128 ≤ 3071 := by
    have : (Y : ℝ) < ((3072 * 2 ^ 128 : ℕ) : ℝ) := by push_cast; nlinarith only [hY1, hX2]
    have : Y < 3072 * 2 ^ 128 := by exact_mod_cast this
    omega
  have htmd := Mathri.TMD.exp_tmd x hx hlo hhi' htiny
  unfold Mathri.TMD.expB at htmd
  rw [Mathri.Real.exp_eq_two_rpow] at htmd ⊢
  exact ⟨hE1, hE2, hie1, hie2, a64AccY_spec hD hY1 hY2 hie1 hie2 hX2 htmd⟩

end Mathri.Exp
