/-
The accurate path of the binary64 `cos_in` as the cold C function `c64_cos_in_accurate`, on the
word of `x`: the exceptions of `Mathri.TMD.cos_in_tmd` first (each the word toward zero of
`cos |x|`, the same for either sign of `x`: `cos` is even), else the truncating accurate path
(`accCZIR`). Its result is a strict truncation of `cos x` (`accCInCall_eval`).
-/
module

public import Mathri.Cos.F64.IN.LinAcc
public import Mathri.Sin.F64.IN.Acc
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

/-- The exceptions: the word of `x > 0` and the word of `RZ(cos x)`. -/
def cosInZ : List (ℕ × ℕ) := Mathri.TMD.cosInHard.map fun h => (h.1, zW h.2.1 h.2.2)

private theorem cosInHard_adj : ∀ h ∈ Mathri.TMD.cosInHard,
    adjW h.2.1 h.2.2 = true ∧ h.1 < 2 ^ 63 ∧ zW h.2.1 h.2.2 < 2 ^ 64 := by
  decide +kernel

private theorem cosInZ_ok : ∀ p ∈ cosInZ, p.1 < 2 ^ 63 ∧ p.2 < 2 ^ 64 ∧
    TruncOK (ExecFloat.Binary.ofNatBits p.2 : Binary64)
      (Real.cos (val (ExecFloat.Binary.ofNatBits p.1 : Binary64))) := by
  intro p hp
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
  obtain ⟨hadj, hb1, hb2⟩ := cosInHard_adj h hh
  obtain ⟨a1, a2⟩ := (Mathri.TMD.cos_in_tmd).2 h hh
  exact ⟨hb1, hb2, truncOK_of_adjW hadj a1 a2⟩

/-- The body of the cold function on `[ux]`, for an accurate path `acc` on `[ux, ax, ux]`. -/
def accCInIRG (acc : Exp [.u64, .u64, .u64] .f64) : Exp [.u64] .f64 :=
  .note (.rem
      "Accurate path of cos(x), truncated. The listed hard inputs have their result in the \
          table;\nthe others run the integer path. cos is even.") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (excIR (.word 0#64) cosInZ (.let_ "ux" (v# 1) acc))

set_option maxRecDepth 10000 in
/-- **The cold function is a strict truncation of `cos x`** (axiom `Mathri.TMD.cos_in_tmd`), for an
accurate path that is one off the exceptions. -/
theorem accCInIRG_eval (pool : ℕ → FloatLib.Floats.Binary32) {acc : Exp [.u64, .u64, .u64] .f64}
    (hacc : ∀ (ρ : Env [.u64, .u64, .u64]) {x : Binary64},
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
      (∀ h ∈ Mathri.TMD.cosInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) →
      TruncOK (acc.evalP pool ρ) (Real.cos (val x)))
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    TruncOK ((accCInIRG acc).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil))
      (Real.cos (val x)) := by
  set ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hax : (ux &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]
  have va : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      |val x| := by rw [← abs_eq_word, val_abs hx]
  have hZ := cosInZ_ok
  have hZm : ∀ h ∈ Mathri.TMD.cosInHard, (h.1, zW h.2.1 h.2.2) ∈ cosInZ :=
    fun h hh => List.mem_map.2 ⟨h, hh, rfl⟩
  unfold accCInIRG
  generalize cosInZ = L at hZ hZm
  simp only [Exp.evalP, Env.get]
  refine excIR_eval pool (fun r => TruncOK r (Real.cos (val x))) _ ux .nil _ _ L
    (fun p hp _ he => ?_) (fun hne => ?_) (fun p hp => (hZ p hp).1.trans (by norm_num))
  · -- an exception
    simp only [Exp.evalP]
    obtain ⟨-, hp2, htr⟩ := hZ p hp
    rw [hax] at he
    rw [← he, va, Real.cos_abs] at htr
    have hz : (BitVec.ofNat 64 p.2).toNat = p.2 := by rw [BitVec.toNat_ofNat]; omega
    rw [show BitVec.ofNat 64 p.2 ^^^ 0#64 = BitVec.ofNat 64 p.2 from BitVec.xor_zero, hz]
    exact htr
  · -- the accurate path
    refine hacc _ rfl hx hlo fun h hh he => ?_
    refine hne (h.1, zW h.2.1 h.2.2) (hZm h hh) ?_
    rw [hax]; exact he

set_option compiler.extract_closed false in
/-- The accurate path of `cos_in` as the C function `c64_cos_in_accurate`, on the word on top of
the context. It is cold, as `c64_cos_accurate`. -/
def accCInCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "c64_cos_in_accurate" .cold
    (accCInIRG (accCZIR _)) (.tcons (v# 0) .tnil)

/-- **The accurate path of `cos_in` is a strict truncation of `cos x`** (axiom
`Mathri.TMD.cos_in_tmd`), on the word of a finite `x` with `|x| ≥ 2^-27` on top of the context. -/
theorem accCInCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env (.u64 :: Γ))
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    TruncOK ((accCInCall Γ).evalP pool ρ) (Real.cos (val x)) := by
  cases ρ with
  | cons w ρ =>
  rw [word_cons_zero] at hw
  subst hw
  rw [accCInCall, call_top]
  exact accCInIRG_eval pool (fun ρ _ hw hx hlo hne => accCZIR_eval pool ρ hw hx hlo hne) hx hlo

end Mathri.Cos
