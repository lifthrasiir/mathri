/-
The accurate path of the correctly rounded binary64 `exp` as one straight-line word program: the
binary64 `exp2`'s (`Mathri.Exp2.accCallG`) after the reduction `gRedEY`, printed as the cold C
function `exp_accurate`. `accE_spec`: it keeps the promise `ExpAccSpec64`.
-/
module

public import Mathri.Exp.F64.CR.AccSpec
public import Mathri.Exp.F64.CR.LinRed
public import Mathri.Exp.F64.CR.Spec
public import Mathri.Exp2.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.IR.Lin Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The accurate path of `exp` as a cold C function. -/
abbrev accCallE (I : ℕ) (D : A64Data) : (Γ : List Ty) → Exp (.u64 :: Γ) .f64 :=
  accCallG "exp_accurate" (gRedEY I) D

/-- The accurate path, as a function of the word. -/
def accFE (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  (accCallE I D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem accCallE_ir (I : ℕ) (D : A64Data) : AccIR (accCallE I D) (accFE I D) :=
  accCallG_ir _ _ D

/-- **The accurate path keeps its promise.** -/
theorem accE_spec {I : ℕ} {D : A64Data} (hI : AE64Inst I) (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) : ExpAccSpec64 (accFE I D) := by
  intro x hx hlo hhi htiny
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  obtain ⟨hE1, hE2, hie1, hie2, -, hf, hv⟩ := ae64Acc_spec hD hI hx hlo hhi htiny
  have hm := accCallG_model "exp_accurate" hL (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (YV := ae64Red I (ExecFloat.Binary.toNatBits x))
    (fun ρ₀ xb => by
      have := gRedEY_spec ρ₀ (xb := xb) (W := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) hI
        (by rw [hw]; exact hE1) (by rw [hw]; exact hE2)
      rwa [hw] at this) hie1 hie2
  unfold accFE
  rw [hm]
  exact ⟨hf, hv⟩

end Mathri.Exp
