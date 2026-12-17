/-
The accurate path of the correctly rounded binary64 `exp10`: one straight-line word program, the
binary64 `exp2`'s (`Mathri.Exp2.accCallG`) after the reduction `Mathri.Exp.gRedEY` with
`I ≈ 2^148·log2 10`, printed as the cold C function `exp10_accurate`, behind one test: at `x = 23`,
where `10^x` is a midpoint and the axiom says nothing, it returns `10^11·10^12`, rounded to nearest
(`accE10`). `accE10_spec`: it keeps the promise `Exp10AccSpec64`.
-/
module

public import Mathri.Exp10.F64.CR.AccSpec
public import Mathri.Exp10.F64.CR.LinRed
public import Mathri.Exp10.F64.CR.Spec
public import Mathri.Exp2.F64.CR.LinAcc

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.IR.Lin Mathri.F64 Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The accurate path of `exp10` as a cold C function. -/
abbrev accCallE10 (I : ℕ) (D : A64Data) : (Γ : List Ty) → Exp (.u64 :: Γ) .f64 :=
  accCallG "exp10_accurate" (Mathri.Exp.gRedEY I) D

/-- The accurate path, as a function of the word. -/
def accFE10 (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  (accCallE10 I D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem accCallE10_ir (I : ℕ) (D : A64Data) : AccIR (accCallE10 I D) (accFE10 I D) :=
  accCallG_ir _ _ D

/-- The word of `23`. -/
def w1e23 : BitVec 64 := 0x4037000000000000#64
/-- The words of `10^11` and `10^12`. -/
def wE11 : Nat := 0x42374876e8000000
def wE12 : Nat := 0x426d1a94a2000000

/-- The accurate path behind the test of `x = 23`. -/
abbrev accE10 (I : ℕ) (D : A64Data) : (Γ : List Ty) → Exp (.u64 :: Γ) .f64 := fun Γ =>
  .ite (.eq (v# 0) (.word w1e23)) (.mul64 (.f64 wE11) (.f64 wE12)) (accCallE10 I D Γ)

/-- `accE10` as a function of the word. -/
def accFE10' (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  if w = w1e23 then d64 wE11 * d64 wE12 else accFE10 I D w

theorem accE10_ir (I : ℕ) (D : A64Data) : AccIR (accE10 I D) (accFE10' I D) := by
  intro Γ ρ w
  have h := accCallE10_ir I D Γ ρ w
  by_cases hw : w = w1e23
  · simp only [accFE10', Exp.evalP, Env.get, hw, decide_true, ite_true]
  · simp only [accFE10', Exp.evalP, Env.get, hw, decide_false, ite_false] at h ⊢
    exact h

/-- `RN(10^23) = RN(10^11·10^12)`. -/
private theorem e23_spec : Fin64 (d64 wE11 * d64 wE12) ∧
    val (d64 wE11 * d64 wE12) = Model.roundAt fmt ((10 : ℝ) ^ (23 : ℝ)) := by
  obtain ⟨f11, v11⟩ := of_decodes (w := wE11) (q := 10 ^ 11) (by decide +kernel)
  obtain ⟨f12, v12⟩ := of_decodes (w := wE12) (q := 10 ^ 12) (by decide +kernel)
  have hp : d64 wE11 * d64 wE12 = ExecFloat.Binary.ofNatBits 0x44b52d02c7e14af6 := by
    decide +kernel
  obtain ⟨fp, -⟩ := of_decodes (w := 0x44b52d02c7e14af6) (q := 99999999999999991611392)
    (by decide +kernel)
  have fp' : Fin64 (d64 wE11 * d64 wE12) := by rw [hp]; exact fp
  refine ⟨fp', ?_⟩
  rw [mul_val fp']
  rw [v11, v12, show ((10 : ℝ) ^ (23 : ℝ)) = 10 ^ (23 : ℕ) by norm_cast]
  push_cast; norm_num

/-- **The accurate path keeps its promise.** -/
theorem accE10_spec {I : ℕ} {D : A64Data} (hI : AE10Inst I) (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) : Exp10AccSpec64 (accFE10' I D) := by
  intro x hx hlo hhi htiny
  unfold accFE10'
  by_cases h23 : ExecFloat.Binary.toNatBits x = 0x4037000000000000
  · have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = w1e23 := by rw [h23]; rfl
    simp only [hw, ite_true]
    have hx23 : x = ExecFloat.Binary.ofNatBits 0x4037000000000000 := by
      rw [← h23, ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨-, v23⟩ := of_decodes (w := 0x4037000000000000) (q := 23) (by decide +kernel)
    rw [hx23, v23]; push_cast
    exact e23_spec
  have hw : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = w1e23 := by
    intro h; apply h23
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)] at this
  simp only [hw, ite_false]
  have hw : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat =
      ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  obtain ⟨hE1, hE2, hie1, hie2, hf, hv⟩ := ae10Acc_spec hD hI hx hlo hhi htiny h23
  have hm := accCallG_model "exp10_accurate" hL (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (YV := Mathri.Exp.ae64Red I (ExecFloat.Binary.toNatBits x))
    (fun ρ₀ xb => by
      have := gRedE10Y_spec ρ₀ (xb := xb) (W := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) hI
        (by rw [hw]; exact hE1) (by rw [hw]; exact hE2)
      rwa [hw] at this) hie1 hie2
  unfold accFE10
  rw [hm]
  exact ⟨hf, hv⟩

end Mathri.Exp10
