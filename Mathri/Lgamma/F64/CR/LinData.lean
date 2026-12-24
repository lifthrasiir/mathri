/-
The logarithm's data of the accurate `lgamma` (`Mathri.Lgamma.LgData`), for `pow`'s accurate
path (`Mathri.Pow.F64.CR.AccData.D`) on the kernel of `log2_cr` (`Mathri.Log2.F64.Inst`).
-/
module

public import Mathri.Lgamma.F64.CR.LinEngBase
public import Mathri.Pow.F64.CR.AccData
public import Mathri.Log2.F64.Inst

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem lin : paLinOK Mathri.Pow.F64.CR.AccData.D = true := by decide +kernel

theorem lgData : LgData Mathri.Pow.F64.CR.AccData.D := by
  refine ⟨lin, fun u h0 hu => ?_⟩
  have hfin := Mathri.F64.fin_of_word hu
  have hrn : Mathri.Pow.F64.CR.AccData.D.Rn = Mathri.Log2.F64.Data.D.Rn := rfl
  have h := lnW_spec Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK
    Mathri.Pow.F64.CR.AccData.ok hrn h0 hu
  refine ⟨⟨?_, ?_⟩, h⟩
  · exact BitVec.isLt _
  · have hbits : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits u : Binary64) = u :=
      Mathri.F64.bits_lt64 u (by omega)
    have hpos : 0 < Mathri.F64.val (ExecFloat.Binary.ofNatBits u : Binary64) := by
      rw [Mathri.F64.val_eq_wordVal hfin (by rw [hbits]; omega), hbits, ← wval_eq_wordVal hu]
      unfold wval
      rw [wME_eq, Nat.mod_eq_of_lt (show u < 2 ^ 63 by omega)]
      have : 0 < wM u := by unfold wM; split_ifs <;> omega
      have : (0 : ℝ) < wM u := by exact_mod_cast this
      positivity
    rw [hrn]
    exact (Mathri.Log2.l64AccLin_pre Mathri.Log2.F64.Inst.inst Mathri.Log2.F64.Inst.accOK hfin
      hpos).1

end Mathri.Lgamma
