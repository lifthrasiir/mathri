/-
The accurate path of the binary64 `sin_in` as the cold C function `c64_sin_in_accurate`, on the
word of `x`: the exceptions of `Mathri.TMD.sin_in_tmd` first (each the word toward zero of
`sin |x|`, its sign flipped for a negative `x`), else the truncating accurate path (`accZIR`). Its
result is a strict truncation of `sin x` (`accInCall_eval`).
-/
module

public import Mathri.Sin.F64.IN.LinAcc
public import Mathri.F64.ExcIR
import Mathri.F64.Sign
import Mathri.F64.SignBit
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

/-- The exceptions: the word of `x > 0` and the word of `RZ(sin x)`. -/
def sinInZ : List (ℕ × ℕ) := Mathri.TMD.sinInHard.map fun h => (h.1, zW h.2.1 h.2.2)

private theorem sinInHard_adj : ∀ h ∈ Mathri.TMD.sinInHard,
    adjW h.2.1 h.2.2 = true ∧ h.1 < 2 ^ 63 ∧ zW h.2.1 h.2.2 < 2 ^ 64 := by
  decide +kernel

private theorem sinInZ_ok : ∀ p ∈ sinInZ, p.1 < 2 ^ 63 ∧ p.2 < 2 ^ 64 ∧
    TruncOK (ExecFloat.Binary.ofNatBits p.2 : Binary64)
      (Real.sin (val (ExecFloat.Binary.ofNatBits p.1 : Binary64))) := by
  intro p hp
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
  obtain ⟨hadj, hb1, hb2⟩ := sinInHard_adj h hh
  obtain ⟨a1, a2⟩ := (Mathri.TMD.sin_in_tmd).2 h hh
  exact ⟨hb1, hb2, truncOK_of_adjW hadj a1 a2⟩

/-- The body of the cold function on `[ux]`, for an accurate path `acc` on `[ux, ax, ux]`. -/
def accInIRG (acc : Exp [.u64, .u64, .u64] .f64) : Exp [.u64] .f64 :=
  .note (.rem "Accurate path of sin_in: sin x rounded toward zero, never exact.") <|
    .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (.note (.rem "Inputs whose sine is too close to a double for the integer path have their \
        results listed.") <|
     excIR (.and (v# 1) (.word 0x8000000000000000#64)) sinInZ (.let_ "ux" (v# 1) acc))

set_option maxRecDepth 10000 in
/-- **The cold function is a strict truncation of `sin x`** (axiom `Mathri.TMD.sin_in_tmd`), for an
accurate path that is one off the exceptions. -/
theorem accInIRG_eval (pool : ℕ → FloatLib.Floats.Binary32) {acc : Exp [.u64, .u64, .u64] .f64}
    (hacc : ∀ (ρ : Env [.u64, .u64, .u64]) {x : Binary64},
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → Fin64 x → 1 / 2 ^ 26 ≤ |val x| →
      (∀ h ∈ Mathri.TMD.sinInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) →
      TruncOK (acc.evalP pool ρ) (Real.sin (val x)))
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    TruncOK ((accInIRG acc).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil))
      (Real.sin (val x)) := by
  set ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hax : (ux &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : ux.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  -- `|x|` is the binary64 of the magnitude word
  have va : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      |val x| := by rw [← abs_eq_word, val_abs hx]
  have hsx := val_word_sign x hx
  have hZ := sinInZ_ok
  have hZm : ∀ h ∈ Mathri.TMD.sinInHard, (h.1, zW h.2.1 h.2.2) ∈ sinInZ :=
    fun h hh => List.mem_map.2 ⟨h, hh, rfl⟩
  unfold accInIRG
  generalize sinInZ = L at hZ hZm
  simp only [Exp.evalP, Env.get]
  refine excIR_eval pool (fun r => TruncOK r (Real.sin (val x))) _ ux .nil _ _ L
    (fun p hp _ he => ?_) (fun hne => ?_) (fun p hp => (hZ p hp).1.trans (by norm_num))
  · -- an exception
    simp only [Exp.evalP, Env.get]
    obtain ⟨-, hp2, htr⟩ := hZ p hp
    rw [hax] at he
    rw [← he, va] at htr
    have fz := htr.1
    have hz : (BitVec.ofNat 64 p.2).toNat = p.2 := by rw [BitVec.toNat_ofNat]; omega
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · have hsg : ux &&& 0x8000000000000000#64 = 0 :=
        and_sign_lt ux (by rw [BitVec.lt_def, hux]; exact hs)
      rw [hsg, show BitVec.ofNat 64 p.2 ^^^ 0 = BitVec.ofNat 64 p.2 from BitVec.xor_zero, hz,
        ← abs_of_nonneg (hsx.1 hs)]
      exact htr
    · have hsg : ux &&& 0x8000000000000000#64 = 0x8000000000000000#64 :=
        and_sign_ge ux (by rw [BitVec.lt_def, hux]; exact hs)
      rw [hsg]
      obtain ⟨f', v'⟩ := val_xor_sign (BitVec.ofNat 64 p.2) (by rw [hz]; exact fz)
      have hn := truncOK_neg htr
      rw [abs_of_nonpos (hsx.2.1 (by omega)), Real.sin_neg, neg_neg] at hn
      exact truncOK_congr hn f' (by rw [v', hz, val_neg fz])
  · -- the accurate path
    refine hacc _ rfl hx hlo fun h hh he => ?_
    refine hne (h.1, zW h.2.1 h.2.2) (hZm h hh) ?_
    rw [hax]; exact he

set_option compiler.extract_closed false in
/-- The accurate path of `sin_in` as the C function `c64_sin_in_accurate`, on the word on top of
the context. It is cold, as `c64_accurate`. -/
def accInCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "c64_sin_in_accurate" .cold (accInIRG (accZIR _)) (.tcons (v# 0) .tnil)

/-- **The accurate path of `sin_in` is a strict truncation of `sin x`** (axiom
`Mathri.TMD.sin_in_tmd`), on the word of a finite `x` with `|x| ≥ 2^-26` on top of the context. -/
theorem accInCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env (.u64 :: Γ))
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    TruncOK ((accInCall Γ).evalP pool ρ) (Real.sin (val x)) := by
  cases ρ with
  | cons w ρ =>
  rw [word_cons_zero] at hw
  subst hw
  rw [accInCall, call_top]
  exact accInIRG_eval pool (fun ρ _ hw hx hlo hne => accZIR_eval pool ρ hw hx hlo hne) hx hlo

end Mathri.Sin
