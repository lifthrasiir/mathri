/-
The accurate path of the binary64 `tan_in` as the cold C function `c64_tan_in_accurate`, on the
word of `x`: the exceptions of `Mathri.TMD.tan_in_tmd` first (each the word toward zero of
`tan |x|`, its sign flipped for a negative `x`: `tan` is odd), else the truncating accurate path
(`accTZIR`). Its result is a strict truncation of `tan x` (`accTInCall_eval`).
-/
module

public import Mathri.Tan.F64.IN.LinAcc
public import Mathri.Sin.F64.IN.Acc
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.SignBit

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.IR.Lin FloatLib.Floats Formats.BinaryInterchange

/-- The exceptions: the word of `x > 0` and the word of `RZ(tan x)`. -/
def tanInZ : List (ℕ × ℕ) := Mathri.TMD.tanInHard.map fun h => (h.1, zW h.2.1 h.2.2)

private theorem tanInHard_adj : ∀ h ∈ Mathri.TMD.tanInHard,
    adjW h.2.1 h.2.2 = true ∧ h.1 < 2 ^ 63 ∧ zW h.2.1 h.2.2 < 2 ^ 64 := by
  decide +kernel

private theorem tanInZ_ok : ∀ p ∈ tanInZ, p.1 < 2 ^ 63 ∧ p.2 < 2 ^ 64 ∧
    TruncOK (ExecFloat.Binary.ofNatBits p.2 : Binary64)
      (Real.tan (val (ExecFloat.Binary.ofNatBits p.1 : Binary64))) := by
  intro p hp
  obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
  obtain ⟨hadj, hb1, hb2⟩ := tanInHard_adj h hh
  obtain ⟨a1, a2⟩ := (Mathri.TMD.tan_in_tmd).2 h hh
  exact ⟨hb1, hb2, truncOK_of_adjW hadj a1 a2⟩

/-- The body of the cold function on `[ux]`, for an accurate path `acc` on `[ux, ax, ux]`. -/
def accTInIRG (acc : Exp [.u64, .u64, .u64] .f64) : Exp [.u64] .f64 :=
  .note (.rem "Accurate path of the interval tan, on the bits ux of x: the listed exceptions") <|
  .note (.rem "first,") <|
  .note (.rem "else the truncating accurate path. ax is the bits of |x|; tan is odd, so the") <|
  .note (.rem "result word of") <|
  .note (.rem "an exception takes the sign of x.") <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (excIR (.and (v# 1) (.word 0x8000000000000000#64)) tanInZ (.let_ "ux" (v# 1) acc))

set_option maxRecDepth 10000 in
/-- **The cold function is a strict truncation of `tan x`** (axiom `Mathri.TMD.tan_in_tmd`), for an
accurate path that is one off the exceptions. -/
theorem accTInIRG_eval (pool : ℕ → FloatLib.Floats.Binary32) {acc : Exp [.u64, .u64, .u64] .f64}
    (hacc : ∀ (ρ : Env [.u64, .u64, .u64]) {x : Binary64},
      ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) → Fin64 x → 1 / 2 ^ 27 ≤ |val x| →
      (∀ h ∈ Mathri.TMD.tanInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) →
      TruncOK (acc.evalP pool ρ) (Real.tan (val x)))
    {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    TruncOK ((accTInIRG acc).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil))
      (Real.tan (val x)) := by
  set ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  have hax : (ux &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [and_mask, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by norm_num)]
  have hux : ux.toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  -- `|x|` is the binary64 of the magnitude word
  have va : val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      |val x| := by rw [← abs_eq_word, val_abs hx]
  have hsx := val_word_sign x hx
  have hZ := tanInZ_ok
  have hZm : ∀ h ∈ Mathri.TMD.tanInHard, (h.1, zW h.2.1 h.2.2) ∈ tanInZ :=
    fun h hh => List.mem_map.2 ⟨h, hh, rfl⟩
  unfold accTInIRG
  generalize tanInZ = L at hZ hZm
  simp only [Exp.evalP, Env.get]
  refine excIR_eval pool (fun r => TruncOK r (Real.tan (val x))) _ ux .nil _ _ L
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
      rw [abs_of_nonpos (hsx.2.1 (by omega)), Real.tan_neg, neg_neg] at hn
      exact truncOK_congr hn f' (by rw [v', hz, val_neg fz])
  · -- the accurate path
    refine hacc _ rfl hx hlo fun h hh he => ?_
    refine hne (h.1, zW h.2.1 h.2.2) (hZm h hh) ?_
    rw [hax]; exact he

set_option compiler.extract_closed false in
/-- The accurate path of `tan_in` as the C function `c64_tan_in_accurate`, on the word on top of
the context. It is cold, as `c64_tan_accurate`. -/
def accTInCall (Γ : List Ty) : Exp (.u64 :: Γ) .f64 :=
  .call (ps := [.u64]) (params := ["ux"]) "c64_tan_in_accurate" .cold (accTInIRG (accTZIR _))
    (.tcons (v# 0) .tnil)

/-- **The accurate path of `tan_in` is a strict truncation of `tan x`** (axiom
`Mathri.TMD.tan_in_tmd`), on the word of a finite `x` with `|x| ≥ 2^-27` on top of the context. -/
theorem accTInCall_eval (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env (.u64 :: Γ))
    {x : Binary64} (hw : ρ.word 0 = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (hx : Fin64 x)
    (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    TruncOK ((accTInCall Γ).evalP pool ρ) (Real.tan (val x)) := by
  cases ρ with
  | cons w ρ =>
  rw [word_cons_zero] at hw
  subst hw
  rw [accTInCall, call_top]
  exact accTInIRG_eval pool (fun ρ _ hw hx hlo hne => accTZIR_eval pool ρ hw hx hlo hne) hx hlo

end Mathri.Tan
