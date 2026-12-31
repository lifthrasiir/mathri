/-
The rounding test of the binary32 kernel of `erf⁻¹`: a binary64 `y` within `2^-39` relatively of `F` whose
word is not within `2^15` of a multiple of `2^28` (a binary32 value or a midpoint) lies in the cell of `F`,
`Mathri.Special.Erfinv.InCell`: rounding `y`, to nearest or to the ends of an interval, rounds `F`.
-/
module

public import Mathri.Special.Erfinv.F32.Cell
import Mathri.Cbrt.F32.Word
import Mathri.F64.Word
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.Special.Erfinv.F32.Row

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word of `y` is too near a multiple of `2^28`. -/
def tie (y : Binary64) : Bool := decide (((bits64 y + 0x8000#64) &&& 0xfffffff#64).toNat < 0x10000)

private theorem tie_eq (y : Binary64) : tie y =
    decide ((ExecFloat.Binary.toNatBits y + 2 ^ 15) % 2 ^ 28 < 2 ^ 16) := by
  have h : ((bits64 y + 0x8000#64) &&& 0xfffffff#64).toNat = (ExecFloat.Binary.toNatBits y + 2 ^ 15) % 2 ^ 28 := by
    rw [BitVec.toNat_and, show (0xfffffff#64 : BitVec 64).toNat = 2 ^ 28 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      BitVec.toNat_add, sp64_bits, show (0x8000#64 : BitVec 64).toNat = 2 ^ 15 from rfl]
    omega
  unfold tie; rw [h, show (0x10000 : ℕ) = 2 ^ 16 from rfl]

private theorem abs_val_wordAbs {x : Binary64} (hx : Fin64 x)
    (h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    |val x| = wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
  rw [val_word hx h0, abs_mul, abs_of_pos (wordAbs_pos _)]
  split_ifs <;> simp

/-- **The test**: `y` lies in the cell of `F`. -/
theorem inCell_of_tie {y : Binary64} {F : ℝ} (fy : Fin64 y) (h : tie y = false)
    (hF : |val y - F| ≤ 1 / 2 ^ 39 * |F|) (h0 : (2 : ℝ) ^ (-125 : ℤ) ≤ |F|) (h1 : |F| ≤ 100) :
    InCell y F := by
  rw [tie_eq] at h
  have hw := toNatBits_lt64 y
  obtain ⟨W, hW⟩ : ∃ W, W = ExecFloat.Binary.toNatBits y % 2 ^ 63 := ⟨_, rfl⟩
  have hF0 : 0 < |F| := lt_of_lt_of_le (by positivity) h0
  obtain ⟨d1, d2⟩ := abs_le.1 hF
  have a1 := abs_sub_abs_le_abs_sub (val y) F
  have a2 := abs_sub_abs_le_abs_sub F (val y)
  rw [abs_sub_comm F] at a2
  have ylo : (1 - 1 / 2 ^ 39) * |F| ≤ |val y| := by linarith only [a2, hF]
  have yhi : |val y| ≤ (1 + 1 / 2 ^ 39) * |F| := by linarith only [a1, hF]
  have hsgn : val y < 0 ↔ F < 0 := by
    have e : (1 : ℝ) / 2 ^ 39 * |F| < |F| := by
      rw [mul_lt_iff_lt_one_left hF0]; norm_num
    rcases lt_or_ge F 0 with hn | hp
    · rw [abs_of_neg hn] at d2 e
      rw [abs_of_neg hn] at d1
      exact ⟨fun _ => hn, fun _ => by linarith only [d2, e]⟩
    · rw [abs_of_nonneg hp] at d1 e
      exact ⟨fun k => absurd k (not_lt.2 (by linarith only [d1, e])), fun k => absurd k (not_lt.2 hp)⟩
  have hmin : (2 : ℝ) ^ (-126 : ℤ) ≤ |val y| := by
    have e : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by rw [← zpow_one_add₀ (by norm_num)]; norm_num
    have p : (0 : ℝ) < 2 ^ (-126 : ℤ) := by positivity
    generalize (2 : ℝ) ^ (-126 : ℤ) = q at *
    linarith only [ylo, h0, e, p]
  have hn : 897 * 2 ^ 52 ≤ W := by
    by_contra k
    have := (word_cmp fy (c := 897 * 2 ^ 52) (by norm_num)).1 (by omega)
    have e : wordAbs (897 * 2 ^ 52) = 2 ^ (-126 : ℤ) := by unfold wordAbs; norm_num
    rw [e] at this; exact absurd this (not_lt.2 hmin)
  have hv : |val y| = wordAbs W := by rw [hW]; exact abs_val_wordAbs fy (by omega)
  obtain ⟨c, hc⟩ : ∃ c, c = W / 2 ^ 28 := ⟨_, rfl⟩
  have hlow : 2 ^ 15 ≤ W % 2 ^ 28 ∧ W % 2 ^ 28 + 2 ^ 15 ≤ 2 ^ 28 := by
    have k := of_decide_eq_false h
    omega
  obtain ⟨m, hm⟩ : ∃ m, m = W % 2 ^ 28 := ⟨_, rfl⟩
  rw [← hm] at hlow
  have hWc : W = c * 2 ^ 28 + m := by omega
  have hin : c * 2 ^ 28 % 2 ^ 52 + m < 2 ^ 52 := by omega
  obtain ⟨v1, u1⟩ := Cbrt.F32.wordAbs_add (c * 2 ^ 28) m hin
  have v3 := Cbrt.F32.wordAbs_lt_ulp W
  rw [← hWc] at v1 u1
  rw [u1, ← hv] at v3
  rw [← hv] at v1
  have v2 := Cbrt.F32.wordAbs_next c
  have hU := Cbrt.F32.ulpW_pos (c * 2 ^ 28)
  have g1 := Cbrt.F32.g25_word (c := c) (by omega)
  have g2 := Cbrt.F32.g25_word (c := c + 1) (by omega)
  rw [show c + 1 - 896 * 2 ^ 24 = c - 896 * 2 ^ 24 + 1 by omega] at g2
  generalize Cbrt.F32.ulpW (c * 2 ^ 28) = U at *
  have m1 := mul_le_mul_of_nonneg_right (by exact_mod_cast hlow.1 : (2 : ℝ) ^ 15 ≤ m) hU.le
  have m2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hlow.2 : (m : ℝ) + 2 ^ 15 ≤ 2 ^ 28) hU.le
  have hmax : (200 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fy, hsgn, by linarith only [yhi, h1, hmax], c - 896 * 2 ^ 24, ?_, ?_, ?_, ?_⟩
  · rw [g1]; linarith only [v1, m1, hU]
  · rw [g2, v2]; linarith only [v1, m2, hU]
  · rw [g1]; linarith only [v1, m1, hU, a1, hF, ylo, v3]
  · rw [g2, v2]; linarith only [v1, m2, hU, a2, hF, ylo, v3]

end Mathri.Special.Erfinv.F32.Row
