/-
The ends of a binary32 interval version from a binary64 value, where a test of its word says that no
binary32 and no midpoint of two is near (`marginIR`): the low 28 bits are the position inside a cell of the 25-bit
grid (`Mathri.F32.g25`), and a distance of 128 units or more from both ends of the cell is more than the error
`65·2^-53` of the value, so the exact value lies in the same cell and the ends are `tail2FM` in any rounding
mode (`tail2_margin`). No axiom; the test fails on about one input in `2^20`.
-/
module

public import Mathri.F32.EndsSel
import Mathri.F64.Interval
import Mathri.F64.Abs
import Mathri.F64.Class
import Mathri.F64.Bits
import Mathri.F64.Ops

@[expose] public section

set_option exponentiation.threshold 2000

namespace Mathri.F32

open Mathri.IR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The word of `y` is 128 units or more off the 25-bit grid. -/
def marginB (y : Binary64) : Bool :=
  decide ((255#32).toNat < (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).setWidth 32 + 128#32) &&& 0x0fffffff#32).toNat)

/-- `marginB` of the first variable. -/
def marginIR {Γ : List Ty} : Exp (.f64 :: Γ) .bool :=
  .ult (.word 255#32) (.and (.iadd (.trunc (.bits64 (v# 0))) (.word 128#32)) (.word 0x0fffffff#32))

theorem marginIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (y : Binary64) (ρ : Env Γ) :
    (marginIR (Γ := Γ)).evalM m pool (.cons y ρ) = marginB y := rfl

private theorem marginB_iff {y : Binary64} (h : marginB y = true) :
    128 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 28 ∧ ExecFloat.Binary.toNatBits y % 2 ^ 28 ≤ 2 ^ 28 - 128 := by
  have h1 := of_decide_eq_true h
  have hy := F64.toNatBits_lt64 y
  rw [BitVec.toNat_and, show (0x0fffffff#32).toNat = 2 ^ 28 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
  simp only [BitVec.toNat_ofNat] at h1
  omega

/-- The value of a word in a binade, its end included. -/
private theorem lin {e C : ℕ} (he : 1 ≤ e) (h1 : e * 2 ^ 52 ≤ C) (h2 : C ≤ (e + 1) * 2 ^ 52) :
    F64.wordVal C = ((C - e * 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 1075) := by
  unfold F64.wordVal F64.wordAbs
  rw [ite_eq_right (by omega)]
  rcases h2.lt_or_eq with h | h
  · rw [show C / 2 ^ 52 = e by omega, show C % 2 ^ 52 = C - e * 2 ^ 52 by omega, add_comm]
  · rw [show C / 2 ^ 52 = e + 1 by omega, show C % 2 ^ 52 = 0 by omega, show C - e * 2 ^ 52 = 2 ^ 52 by omega]
    push_cast
    rw [show (e : ℤ) + 1 - 1075 = (e - 1075) + 1 by ring, zpow_add_one₀ (by norm_num)]
    ring

/-- The 25-bit grid on the words. -/
private theorem g25_word {B : ℕ} (hB : 897 * 2 ^ 24 ≤ B) : F64.wordVal (B * 2 ^ 28) = g25 (B - 896 * 2 ^ 24) := by
  unfold F64.wordVal F64.wordAbs g25
  rw [ite_eq_right (by omega), ite_eq_right (by omega), show B * 2 ^ 28 / 2 ^ 52 = B / 2 ^ 24 by omega,
    show B * 2 ^ 28 % 2 ^ 52 = B % 2 ^ 24 * 2 ^ 28 by omega, show (B - 896 * 2 ^ 24) % 2 ^ 24 = B % 2 ^ 24 by omega,
    show (B - 896 * 2 ^ 24) / 2 ^ 24 = B / 2 ^ 24 - 896 by omega, Nat.cast_sub (by omega)]
  rw [show ((B / 2 ^ 24 : ℕ) : ℤ) - ((896 : ℕ) : ℤ) - 151 = ((B / 2 ^ 24 : ℕ) : ℤ) - 1075 + 28 by push_cast; ring,
    zpow_add₀ (by norm_num)]
  push_cast
  norm_num
  ring

private theorem cells {A e : ℕ} (h : e = A / 4503599627370496) :
    e * 4503599627370496 ≤ A / 268435456 * 268435456 ∧
      A / 268435456 * 268435456 ≤ (e + 1) * 4503599627370496 ∧
      e * 4503599627370496 ≤ (A / 268435456 + 1) * 268435456 ∧
      (A / 268435456 + 1) * 268435456 ≤ (e + 1) * 4503599627370496 ∧
      e * 4503599627370496 ≤ A ∧ A ≤ (e + 1) * 4503599627370496 := by
  omega

/-- **The ends from a value with a margin** enclose what it is near. -/
theorem tail2_margin (m : Mode) {y : Binary64} {v : ℝ} (fy : F64.Fin64 y) (h0 : 1 / 2 ^ 125 ≤ |F64.val y|)
    (hM : |F64.val y| ≤ maxR) (hm : marginB y = true) (he : |F64.val y - v| ≤ 65 / 2 ^ 53 * |F64.val y|) :
    EnclX (tail2FM m y).1 (tail2FM m y).2.1 v := by
  obtain ⟨m1, m2⟩ := marginB_iff hm
  obtain ⟨A, hA⟩ : ∃ A, A = ExecFloat.Binary.toNatBits y % 2 ^ 63 := ⟨_, rfl⟩
  have hy : |F64.val y| = F64.wordVal A := by
    rw [hA, ← F64.val_abs fy, F64.val_eq_wordVal (F64.abs_fin fy), F64.toNatBits_abs64]
    rw [F64.toNatBits_abs64]; omega
  have hE : 897 ≤ A / 2 ^ 52 := by
    by_contra h
    have h2 := F64.wordVal_lt (show A < 897 * 2 ^ 52 by omega)
    rw [← hy, lin (e := 897) (by norm_num) le_rfl (by norm_num)] at h2
    norm_num at h2 h0
    linarith only [h2, h0]
  obtain ⟨e, hed⟩ : ∃ e, e = A / 2 ^ 52 := ⟨_, rfl⟩
  have hB : 897 * 2 ^ 24 ≤ A / 2 ^ 28 := by omega
  have v0 := g25_word hB
  have v1 := g25_word (B := A / 2 ^ 28 + 1) (by omega)
  rw [show A / 2 ^ 28 + 1 - 896 * 2 ^ 24 = A / 2 ^ 28 - 896 * 2 ^ 24 + 1 by omega] at v1
  have e1 : 1 ≤ e := by omega
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := cells hed
  rw [lin (C := A / 2 ^ 28 * 2 ^ 28) e1 c0 c1] at v0
  rw [lin (C := (A / 2 ^ 28 + 1) * 2 ^ 28) e1 c2 c3] at v1
  rw [lin (C := A) e1 c4 c5] at hy
  set U : ℝ := 2 ^ ((e : ℤ) - 1075)
  have hU : 0 < U := by positivity
  have n0 : A / 2 ^ 28 * 2 ^ 28 - e * 2 ^ 52 + 2 ^ 52 + 128 ≤ A - e * 2 ^ 52 + 2 ^ 52 := by omega
  have n1 : A - e * 2 ^ 52 + 2 ^ 52 + 128 ≤ (A / 2 ^ 28 + 1) * 2 ^ 28 - e * 2 ^ 52 + 2 ^ 52 := by omega
  have n2 : A - e * 2 ^ 52 + 2 ^ 52 ≤ 2 ^ 53 := by omega
  have r0 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 n0) hU.le
  have r1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 n1) hU.le
  have r2 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 n2) hU.le
  rw [Nat.cast_add _ 128, add_mul, v0, ← hy] at r0
  rw [Nat.cast_add _ 128, add_mul, v1, ← hy] at r1
  rw [← hy] at r2
  push_cast at r0 r1 r2
  have he' : |F64.val y - v| ≤ 65 * U := by
    refine he.trans ?_
    have := mul_le_mul_of_nonneg_left r2 (by positivity : (0 : ℝ) ≤ 65 / 2 ^ 53)
    have e2 : (65 : ℝ) / 2 ^ 53 * (2 ^ 53 * U) = 65 * U := by ring
    norm_num at this e2 ⊢
    linarith only [this, e2]
  have a1 := abs_sub_abs_le_abs_sub (F64.val y) v
  have a2 := abs_sub_abs_le_abs_sub v (F64.val y)
  rw [abs_sub_comm v] at a2
  have hp : 0 < |F64.val y| := lt_of_lt_of_le (by positivity) h0
  have hhalf : |F64.val y - v| ≤ 1 / 2 * |F64.val y| :=
    he.trans (mul_le_mul_of_nonneg_right (by norm_num) hp.le)
  have hs : F64.val y < 0 ↔ v < 0 := by
    obtain ⟨b1, b2⟩ := abs_le.1 hhalf
    rcases lt_trichotomy (F64.val y) 0 with c | c | c
    · rw [abs_of_neg c] at b1
      exact ⟨fun _ => by linarith only [b1, c], fun _ => c⟩
    · rw [c, abs_zero] at hp; exact absurd hp (lt_irrefl _)
    · rw [abs_of_pos c] at b2
      exact ⟨fun h => absurd h (not_lt.2 c.le), fun h => by linarith only [b2, h, c]⟩
  refine tail2M_enclX_cell_signed m (n := A / 2 ^ 28 - 896 * 2 ^ 24) fy hM ?_ hs (by linarith only [r0, hU])
    (by linarith only [r1, hU]) (by linarith only [r0, hU, he', a1]) (by linarith only [r1, hU, he', a2])
  have : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 * (1 / 2 ^ 125) := by norm_num
  refine this.trans ?_
  linarith only [h0, a1, hhalf]

end Mathri.F32
