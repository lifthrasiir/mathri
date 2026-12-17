/-
The word tests of the binary32 `log1p` programs: `|x|` against a constant through the word without
its sign (`ax_lt_iff`), the domain `-1 < x` below the word of `-1` (`dom_lt`), the inputs off the
domain (`off_dom`) and the zeros (`zero_ax`).
-/
module

public import Mathri.F32.Cmp
public import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Log1p

open FloatLib.Floats
open Mathri.F32 (wordOf)

/-- `|x|` below a positive normal constant, through the word. -/
theorem ax_lt_iff {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < c ↔ |F32.val x| < F32.wordAbs32 c := by
  obtain ⟨h1, h2, h3⟩ := F32.word_cmp32 hx hc
  constructor
  · exact h1
  · intro h
    by_contra hn
    rcases Nat.lt_or_ge c (ExecFloat.Binary.toNatBits x % 2 ^ 31) with k | k
    · linarith only [h3 k, h]
    · linarith only [h2 (by omega), h]

/-- On the domain `-1 < x`, the word is below that of `-1`. -/
theorem dom_lt {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x) :
    ExecFloat.Binary.toNatBits x < 0xbf800000 := by
  obtain ⟨-, hs1, -, -⟩ := F32.val_word_sign x hx
  have hb := F32.bits32_lt x
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
  · omega
  · have hn := hs1 h
    have w1 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
    have := (ax_lt_iff hx (c := 0x3f800000) (by norm_num)).2 (by
      rw [w1, abs_of_nonpos hn]; linarith only [h1])
    omega

/-- Off the domain, and not `+∞`: a NaN, `-∞`, or a finite `x < -1`. -/
theorem off_dom {x : Binary32} (h : ¬ (F32.Fin32 x ∧ -1 ≤ F32.val x))
    (hi : x ≠ ExecFloat.Binary.ofNatBits 0x7f800000) :
    0x39000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ((ExecFloat.Binary.toNatBits x < 0xbf800000 ∧
          0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
          ExecFloat.Binary.toNatBits x ≠ 0x7f800000) ∨
        0xbf800000 < ExecFloat.Binary.toNatBits x) := by
  have hb := F32.bits32_lt x
  have hne : ExecFloat.Binary.toNatBits x ≠ 0x7f800000 := by
    intro e; apply hi
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, e]
  by_cases hx : F32.Fin32 x
  · have hlt : F32.val x < -1 := by
      by_contra k; exact h ⟨hx, not_lt.1 k⟩
    obtain ⟨hs0, -, -, -⟩ := F32.val_word_sign x hx
    have hneg : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra k; have := hs0 (by omega); linarith only [this, hlt]
    have w1 : F32.wordAbs32 0x3f800001 = 1 + 1 / 2 ^ 23 := by unfold F32.wordAbs32; norm_num
    have hm := F32.word_cmp32 hx (c := 0x3f800001) (by norm_num)
    rw [w1] at hm
    have ha : 0x3f800001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra k
      have hle := F32.word_lt_le32 hx (c := 0x3f800001) (by norm_num) (by omega)
      have w2 : F32.wordAbs32 (0x3f800001 - 1) = 1 := by unfold F32.wordAbs32; norm_num
      rw [w2, abs_of_neg (by linarith only [hlt])] at hle
      linarith only [hle, hlt]
    constructor
    · omega
    · right; omega
  · have hf := (F32.fin_iff_word x).not.1 hx
    push Not at hf
    constructor
    · omega
    · rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with k | k
      · left; omega
      · right; omega

/-- A zero's word without its sign is `0`. -/
theorem zero_ax {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
  obtain ⟨-, -, hs2, -⟩ := F32.val_word_sign x hx
  by_contra k; exact hs2 k h0

/-- `wordOf x` is the constant `c` exactly when the word of `x` is. -/
theorem wordOf_eq_iff (x : Binary32) (c : ℕ) (hc : c < 2 ^ 32) :
    wordOf x = BitVec.ofNat 32 c ↔ ExecFloat.Binary.toNatBits x = c := by
  rw [← BitVec.toNat_inj, F32.wordOf_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

end Mathri.Log1p
