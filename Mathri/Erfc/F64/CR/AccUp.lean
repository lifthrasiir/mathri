/-
`erfc_cr`'s accurate path above `7/16` on its data: the binary64 `exp2`'s table
(`Mathri.Exp2.F64.Data.D`), the binary64 `exp`'s `I` (`Mathri.Exp.F64.Inst.I`) and the cells of
`erfcx` (`Mathri.Erfc.F64.CR.AccData.cells`). For `7/16 ≤ x < 27.25`:

* `gEcu_out`: the word program `gEcu` computes `ecuN` (`ecuW` is that word);
* `ecuW_spec`: a result other than `2^64 - 1` is the cell of `erfc x` on the grid;
* `ecuW_ne`: under the table-maker's-dilemma bound of `erfc x` the result is not `2^64 - 1`.
-/
module

public import Mathri.Erfc.F64.CR.LinAcc
public import Mathri.Erfc.F64.CR.AccSpec
public import Mathri.Erfc.F64.CR.AccCert
public import Mathri.Exp2.F64.Inst
public import Mathri.Exp.F64.Inst

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.IR.Lin Mathri.F64 FloatLib.Floats FloatLib.Numerics

/-- The result word of the path. -/
def ecuW (w : ℕ) : ℕ := ecuN Exp2.F64.Data.D Exp.F64.Inst.I F64.CR.AccData.cells w

/-- The program on its data. -/
def gEcuD (wb : ℕ) : Gen ℕ :=
  gEcu Exp.F64.Inst.I Exp2.F64.Data.D (ecTab F64.CR.AccData.cells) wb

/-- **The word program computes the path.** -/
theorem gEcu_out {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x403b400000000000) (wb : ℕ) :
    Spec ρ₀ (gEcuD wb) (fun vs => Has vs wb (ow (ExecFloat.Binary.toNatBits x)))
      (fun o vs => Has vs o (ow (ecuW (ExecFloat.Binary.toNatBits x)))) := by
  have hC := F64.CR.AccCert.cells_ok
  obtain ⟨hJ1, hJ2, -, hV, -⟩ := ecExp_spec Exp2.F64.Inst.dataOK Exp.F64.Inst.instI hC.1 fx h1 h2
  obtain ⟨-, -, hQ⟩ := ecQ_spec hC fx h1 (by omega)
  obtain ⟨-, hM, -⟩ := ec_word hC.1 fx h1 (by omega)
  exact gEcu_spec ρ₀ (by have := Exp.F64.Inst.instI.lt; omega) Exp2.F64.Inst.linOK hC.1 h1 h2 hM hJ1 hJ2
    hV hQ

/-- **The decided cell.** -/
theorem ecuW_spec {x : Binary64} (fx : Fin64 x) (h1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x403b400000000000)
    (hn : ecuW (ExecFloat.Binary.toNatBits x) ≠ 2 ^ 64 - 1) :
    ecuW (ExecFloat.Binary.toNatBits x) < 2 ^ 63 ∧ g54 (ecuW (ExecFloat.Binary.toNatBits x)) < erfc (val x) ∧
      erfc (val x) < g54 (ecuW (ExecFloat.Binary.toNatBits x) + 1) :=
  ecu_spec Exp2.F64.Inst.dataOK Exp.F64.Inst.instI F64.CR.AccCert.cells_ok fx h1 h2 hn

/-- **The path decides** away from the grid. -/
theorem ecuW_ne {x : Binary64} (fx : Fin64 x) (h1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x403b400000000000)
    (ht : ∀ k, erfc (val x) / 2 ^ 116 < |g54 k - erfc (val x)|) :
    ecuW (ExecFloat.Binary.toNatBits x) ≠ 2 ^ 64 - 1 :=
  ecu_ne Exp2.F64.Inst.dataOK Exp.F64.Inst.instI F64.CR.AccCert.cells_ok fx h1 h2 ht

end Mathri.Erfc
