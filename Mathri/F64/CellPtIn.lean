/-
The ends of the binary64 interval versions of `cbrt` and `rsqrt` from the grid point
`b·2^(Eb - 1076)` (`b ∈ [2^53, 2^54]`) and the side `s ∈ {-1, 0, 1}` of the exact value against it,
as the cr programs leave them before their last rounded addition (`Mathri.F64.cellOut_spec`): the
cell of the 54-bit grid (`Mathri.F64.g54`) that holds the value is `n = (Eb - 1)·2^53 + b`
(`s = 0, 1`) or `n - 1` (`s = -1`), and `Mathri.F64.cellInW` gives its end words; the value
`b·2^(Eb - 1076)` itself when `s = 0` (then `b` is even for both functions, a hypothesis here),
`Mathri.F64.cellExW`.
-/
module

public import Mathri.F64.CellIn
public import Mathri.IR.Mode
import Mathri.F64.CellRound
import Mathri.F64.Bits
import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.F64

open Mathri.IR FloatLib.Floats
open Mathri.IR.Lin (ow ow_toNat ow_add ow_shr ow_sub ow_shl)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- The ends from the sign word `sg`, the point `b`, its side `side` and `Eb`: `[w, w]` when the
side is `0`, else the cell below or above the point. -/
def cellPtIn (sg b side Eb : BitVec 64) : Binary64 × Binary64 :=
  let n := ((Eb - 1#64) <<< 53) + b - (side >>> 63)
  (ExecFloat.Binary.ofNatBits (if side = 0#64 then cellExW sg n else (cellInW sg n).1).toNat,
    ExecFloat.Binary.ofNatBits (if side = 0#64 then cellExW sg n else (cellInW sg n).2).toNat)

/-- The ends as a program, in the context `[Eb, side, b, …]`, with the sign word `sgE` (an
expression in that context). -/
def cellPtInIR {Δ : List Ty} (sgE : Exp (.u64 :: .u64 :: .u64 :: Δ) .u64) :
    Exp (.u64 :: .u64 :: .u64 :: Δ) (.tup [.f64, .f64]) :=
  -- sg: [sg, Eb, side, b, …]
  .note (.rem "Ends around the exact value beside the point b*2^(Eb - 1076); side (-1, 0, 1)") <|
  .note (.rem "says where it lies. n: index of its cell on the grid of 54-bit points.") <|
  .let_ "sg" sgE
  -- n: [n, sg, Eb, side, b, …]
  (.let_ "n" (.isub (.iadd (.shl (.isub (v# 1) (.word 1#64)) 53) (v# 3)) (.shr (v# 2) 63))
  -- [sg', n, sg, Eb, side, b, …]
  (.let_ "" (v# 1)
    (.note (.rem "side = 0: the value is the point itself.") <|
     .ite (.eq (v# 4) (.word 0#64)) cellExIR cellInIR)))

theorem cellPtInIR_evalM {Δ : List Ty} (m : Mode) (pool : Nat → Binary32)
    (sgE : Exp (.u64 :: .u64 :: .u64 :: Δ) .u64) (Eb side b : BitVec 64) (ρ : Env Δ) :
    (cellPtInIR sgE).evalM m pool (.cons Eb (.cons side (.cons b ρ))) =
      ((cellPtIn (sgE.evalM m pool (.cons Eb (.cons side (.cons b ρ)))) b side Eb).1,
        (cellPtIn (sgE.evalM m pool (.cons Eb (.cons side (.cons b ρ)))) b side Eb).2, ()) := by
  by_cases h : side = 0#64
  · simp only [cellPtInIR, cellPtIn, Exp.evalM, Env.get, h, decide_true, ite_true, cellExIR_evalM]
  · simp only [cellPtInIR, cellPtIn, Exp.evalM, Env.get, h, decide_false, Bool.false_eq_true,
      ite_false, cellInIR_evalM]

/-- `n = (Eb - 1)·2^53 + b`, the index of the point `b·2^(Eb - 1076)` in the grid. -/
private theorem word_n {Eb b : ℕ} (hE : 1 ≤ Eb) (hE2 : Eb < 2 ^ 20) :
    (ow Eb - 1#64) <<< 53 + ow b = ow ((Eb - 1) * 2 ^ 53 + b) := by
  rw [show (1#64) = ow 1 from rfl, ow_sub hE (by omega), ow_shl, ow_add]

private theorem g54_idx {Eb b : ℕ} (hE : 1 ≤ Eb) (hb1 : 2 ^ 53 ≤ b) (hb2 : b ≤ 2 ^ 54) :
    g54 ((Eb - 1) * 2 ^ 53 + b) = (b : ℝ) * 2 ^ ((Eb : ℤ) - 1076) := by
  rw [show (Eb - 1) * 2 ^ 53 + b = Eb * 2 ^ 53 + (b - 2 ^ 53) by omega]
  exact g54_pt hE hb1 hb2

/-- **The ends enclose the value** `±F·2^(Eb - 1076)` when `F` lies in the cell that the point
`b` and the side `s` name (`b = F` with `b` even for `s = 0`). -/
theorem cellPtIn_enclX (sg : Bool) {b Eb : ℕ} {s : BitVec 64} {F : ℝ}
    (hb1 : 2 ^ 53 ≤ b) (hb2 : b ≤ 2 ^ 54) (hE1 : 511 ≤ Eb) (hE2 : Eb ≤ 1560)
    (hF1 : 2 ^ 53 ≤ F) (hF2 : F ≤ 2 ^ 54)
    (hc : (s = 0#64 ∧ (b : ℝ) = F) ∨ (s = 1#64 ∧ (b : ℝ) < F ∧ F < b + 1) ∨
      (s = 0xffffffffffffffff#64 ∧ (b : ℝ) - 1 < F ∧ F < b))
    (hpar : s = 0#64 → b % 2 = 0) :
    EnclX (cellPtIn (sgw sg) (ow b) s (ow Eb)).1 (cellPtIn (sgw sg) (ow b) s (ow Eb)).2
      (sgr sg * (F * 2 ^ ((Eb : ℤ) - 1076))) := by
  have hu : 0 < (2 : ℝ) ^ ((Eb : ℤ) - 1076) := two_zpow_pos _
  set u := (2 : ℝ) ^ ((Eb : ℤ) - 1076) with hu_def
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1
  have hv : |sgr sg * (F * u)| = F * u := by
    rw [abs_mul, abs_of_pos (mul_pos hF0 hu)]
    unfold sgr; cases sg <;> simp
  have hs : sgr sg * (F * u) < 0 ↔ sg = true := by
    have := mul_pos hF0 hu
    unfold sgr
    cases sg
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
      exact ⟨fun h => absurd h (not_lt.2 this.le), False.elim⟩
    · simp only [↓reduceIte, neg_mul, one_mul, Left.neg_neg_iff, this]
  have wn := word_n (Eb := Eb) (b := b) (by omega) (by omega)
  have hn : ((Eb - 1) * 2 ^ 53 + b) / 2 + 1 < 0x7fd0000000000000 := by omega
  have gN := g54_idx (Eb := Eb) (b := b) (by omega) hb1 hb2
  rcases hc with ⟨rfl, hbF⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, h2⟩
  · have he := hpar rfl
    unfold cellPtIn
    rw [wn]
    simp only [show (0#64 >>> 63) = 0#64 from rfl, BitVec.sub_zero, ite_true]
    refine cellEx_enclX sg (n := (Eb - 1) * 2 ^ 53 + b) (by omega) (by omega) ?_ hs
    rw [hv, gN, ← hbF]
  · have hb3 : b + 1 ≤ 2 ^ 54 := by
      have : (b : ℝ) < 2 ^ 54 := lt_of_lt_of_le h1 hF2
      have : b < 2 ^ 54 := by exact_mod_cast this
      omega
    have gN1 := g54_idx (Eb := Eb) (b := b + 1) (by omega) (by omega) hb3
    rw [show (Eb - 1) * 2 ^ 53 + (b + 1) = ((Eb - 1) * 2 ^ 53 + b) + 1 by omega] at gN1
    unfold cellPtIn
    rw [wn]
    simp only [show (1#64 >>> 63) = 0#64 from rfl, BitVec.sub_zero,
      show ¬ (1#64 = 0#64) from by decide, ite_false]
    refine cellIn_enclX sg (n := (Eb - 1) * 2 ^ 53 + b) hn ?_ ?_ hs
    · rw [hv, gN]; exact mul_lt_mul_of_pos_right h1 hu
    · rw [hv, gN1]; push_cast; exact mul_lt_mul_of_pos_right h2 hu
  · have hb3 : 2 ^ 53 + 1 ≤ b := by
      have : (2 : ℝ) ^ 53 < b := lt_of_le_of_lt hF1 h2
      have : 2 ^ 53 < b := by exact_mod_cast this
      omega
    have gN1 := g54_idx (Eb := Eb) (b := b - 1) (by omega) (by omega) (by omega)
    rw [show (Eb - 1) * 2 ^ 53 + (b - 1) = ((Eb - 1) * 2 ^ 53 + b) - 1 by omega] at gN1
    have e1 : (ow ((Eb - 1) * 2 ^ 53 + b)) - (0xffffffffffffffff#64 >>> 63) =
        ow (((Eb - 1) * 2 ^ 53 + b) - 1) := by
      rw [show (0xffffffffffffffff#64 >>> 63) = ow 1 from rfl, ow_sub (by omega) (by omega)]
    unfold cellPtIn
    rw [wn, e1]
    simp only [show ¬ (0xffffffffffffffff#64 = 0#64) from by decide, ite_false]
    have hb1' : ((b - 1 : ℕ) : ℝ) = b - 1 := by push_cast [show 1 ≤ b by omega]; ring
    refine cellIn_enclX sg (n := ((Eb - 1) * 2 ^ 53 + b) - 1) (by omega) ?_ ?_ hs
    · rw [hv, gN1, hb1']; exact mul_lt_mul_of_pos_right h1 hu
    · rw [hv, show ((Eb - 1) * 2 ^ 53 + b - 1 + 1) = (Eb - 1) * 2 ^ 53 + b by omega, gN]
      exact mul_lt_mul_of_pos_right h2 hu

end Mathri.F64
