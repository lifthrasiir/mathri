/-
**The accurate path of the correctly rounded binary64 `exp10` rounds right** (axiom
`Mathri.TMD.exp10_tmd`): on a finite `x` with `-1075 < x·log2 10 ≤ 1024 - 2^-45` and `|x| ≥ 2^-56`,
the word `a64AccY D Y` of the binary64 `exp2`'s accurate path, run on the `Y` of `ae64Red` with
`I ≈ 2^148·log2 10`, is the word of `RN(10^x)`, but at `x = 23`, where `10^x` is a midpoint
(`Mathri.Exp10.accE10` returns the product `RN(10^11·10^12)` there).

`Y` lies at most `2` below `(x·log2 10 + 2048)·2^128` (`ae10Red_spec`), which `a64AccY_spec`
allows, with `10^x = 2^(x·log2 10)`. Its integer part `ie'` stays in `[973, 3071]`.
-/
module

public import Mathri.Exp10.F64.CR.AccRed
import Mathri.Exp10.F64.CR.TMD
import Mathri.Exp10.F64.Spec
public import Mathri.Exp2.F64.CR.AccSpec

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The accurate path**: `ie'` of `Y = ae64Red I w` lies in `[973, 3071]`, and the word
`a64AccY D Y` of a finite `x` in the domain is finite and holds `RN(10^x)`. -/
theorem ae10Acc_spec {D : A64Data} (hD : A64DataOK D = true) {I : ℕ} (hI : AE10Inst I)
    {x : Binary64} (hx : Fin64 x) (hlo : -1075 < val x * (Real.log 10 / Real.log 2))
    (hhi : val x * (Real.log 10 / Real.log 2) ≤ 1024 - 1 / 2 ^ 45) (htiny : 1 / 2 ^ 56 ≤ |val x|)
    (h23 : ExecFloat.Binary.toNatBits x ≠ 0x4037000000000000) :
    967 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ∧
      ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≤ 1031 ∧
      973 ≤ Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 ∧
      Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x) / 2 ^ 128 ≤ 3071 ∧
      Fin64 (ExecFloat.Binary.ofNatBits
        (a64AccY D (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x))) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits
        (a64AccY D (Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x))) : Binary64) =
        Model.roundAt fmt ((10 : ℝ) ^ val x) := by
  have hlo' := e10_lo_margin hx hlo
  set X := val x * (Real.log 10 / Real.log 2) with hXd
  have hab : |X| < 1075 := abs_lt.2 ⟨by linarith only [hlo], by linarith only [hhi]⟩
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae10Red_spec hI hx hab htiny
  set Y := Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x)
  have hie1 : 973 ≤ Y / 2 ^ 128 := by
    rw [Nat.le_div_iff_mul_le (by positivity)]
    have : ((973 * 2 ^ 128 : ℕ) : ℝ) ≤ Y := by push_cast; nlinarith only [hY2, hlo']
    exact_mod_cast this
  have hie2 : Y / 2 ^ 128 ≤ 3071 := by
    have : (Y : ℝ) < ((3072 * 2 ^ 128 : ℕ) : ℝ) := by push_cast; nlinarith only [hY1, hhi]
    have : Y < 3072 * 2 ^ 128 := by exact_mod_cast this
    omega
  have htmd := Mathri.TMD.exp10_tmd x hx hlo (by linarith only [hhi]) htiny h23
  unfold Mathri.TMD.exp10B at htmd
  rw [exp10_eq_two_rpow] at htmd ⊢
  obtain ⟨-, hf, hv⟩ := a64AccY_spec hD hY1 hY2 hie1 hie2 hhi htmd
  exact ⟨hE1, hE2, hie1, hie2, hf, hv⟩

end Mathri.Exp10
