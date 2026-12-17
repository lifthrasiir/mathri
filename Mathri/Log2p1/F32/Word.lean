/-
The word tests of the binary32 `log2p1` programs (`Mathri.Log2p1.lpShell`, `lpVh`):
`-1 < x < +∞` (`lpDom_iff`), `|x| < 2^-13` (`lpSmall_eq`) and `x ≥ 2^24` (`lpBig_eq`).
-/
module

public import Mathri.Log2p1.F32.Fn
public import Mathri.F32.Cmp
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F32 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem wordAbs_big : wordAbs32 0x4b800000 = 2 ^ 24 := by unfold wordAbs32; norm_num

private theorem wordAbs_small : wordAbs32 0x39000000 = 1 / 2 ^ 13 := by unfold wordAbs32; norm_num

private theorem wordAbs_one : wordAbs32 0x3f800000 = 1 := by unfold wordAbs32; norm_num

/-- **`x ≥ 2^24`**, for a finite `x`. -/
theorem lpBig_eq {x : Binary32} (hx : Fin32 x) : lpBig (wordOf x) = decide ((2 : ℝ) ^ 24 ≤ val x) := by
  have hw := bits32_lt x
  have hf := (fin_iff_word x).1 hx
  obtain ⟨hs0, hs1, -⟩ := val_word_sign x hx
  obtain ⟨hc1, hc2, hc3⟩ := word_cmp32 hx (c := 0x4b800000) (by norm_num)
  rw [wordAbs_big] at hc1 hc2 hc3
  have e : (wordOf x - 0x4b800000#32).toNat =
      (2 ^ 32 - 0x4b800000 + ExecFloat.Binary.toNatBits x) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, wordOf_toNat]; rfl
  unfold lpBig
  rw [e, show (0x34000000#32).toNat = 0x34000000 from rfl, Bool.eq_iff_iff, decide_eq_true_eq,
    decide_eq_true_eq]
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
  · have hx0 := hs0 h
    rw [abs_of_nonneg hx0] at hc1 hc2 hc3
    have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
      Nat.mod_eq_of_lt h
    rw [hm] at hc1 hc2 hc3
    constructor
    · intro h1
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) 0x4b800000 with h2 | h2
      · omega
      · rcases h2.lt_or_eq with h3 | h3
        · exact (hc3 h3).le
        · exact (hc2 h3.symm).ge
    · intro h1
      have : ¬ ExecFloat.Binary.toNatBits x < 0x4b800000 := fun h2 => absurd (hc1 h2) (not_lt.2 h1)
      omega
  · have hx0 := hs1 h
    constructor
    · intro h1; omega
    · intro h1; linarith only [hx0, h1]

/-- **`|x| < 2^-13`**, for a finite `x`. -/
theorem lpSmall_eq {x : Binary32} (hx : Fin32 x) :
    lpSmall (wordOf x) = decide (|val x| < 1 / 2 ^ 13) := by
  obtain ⟨hc1, hc2, hc3⟩ := word_cmp32 hx (c := 0x39000000) (by norm_num)
  rw [wordAbs_small] at hc1 hc2 hc3
  unfold lpSmall
  rw [ax_toNat, show (0x39000000#32).toNat = 0x39000000 from rfl, Bool.eq_iff_iff,
    decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · exact hc1
  · intro h1
    by_contra h2
    rcases (not_lt.1 h2).lt_or_eq with h3 | h3
    · exact absurd (hc3 h3) (not_lt.2 h1.le)
    · exact absurd (hc2 h3.symm) h1.ne

/-- The domain test, on the word. -/
theorem lpDom_toNat (w : ℕ) (hw : w < 2 ^ 32) :
    lpDom (BitVec.ofNat 32 w) = decide (w < 0x7f800000 + w / 2 ^ 31 * 2 ^ 30) := by
  unfold lpDom
  congr 1
  have e : (0x7f800000#32 + ((BitVec.ofNat 32 w >>> 31) <<< 30)).toNat =
      0x7f800000 + w / 2 ^ 31 * 2 ^ 30 := by
    rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    have : w / 2 ^ 31 ≤ 1 := by omega
    omega
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]

/-- **The domain `-1 < x < +∞`**. -/
theorem lpDom_iff (x : Binary32) : lpDom (wordOf x) = true ↔ Fin32 x ∧ -1 < val x := by
  have hw := bits32_lt x
  rw [lpDom_toNat _ hw, decide_eq_true_eq]
  constructor
  · intro h
    have hf : Fin32 x := (fin_iff_word x).2 (by omega)
    refine ⟨hf, ?_⟩
    obtain ⟨hs0, -, -⟩ := val_word_sign x hf
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h1 | h1
    · linarith [hs0 h1]
    · have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by omega
      have := (word_cmp32 hf (c := 0x3f800000) (by norm_num)).1 hlt
      rw [wordAbs_one] at this
      linarith [neg_abs_le (val x)]
  · rintro ⟨hf, hl⟩
    have hfw := (fin_iff_word x).1 hf
    obtain ⟨-, hs1, -⟩ := val_word_sign x hf
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h1 | h1
    · omega
    · have hx0 := hs1 h1
      have ha : |val x| < 1 := by rw [abs_of_nonpos hx0]; linarith only [hl]
      have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
        by_contra h2
        obtain ⟨-, hc2, hc3⟩ := word_cmp32 hf (c := 0x3f800000) (by norm_num)
        rw [wordAbs_one] at hc2 hc3
        rcases (not_lt.1 h2).lt_or_eq with h3 | h3
        · linarith [hc3 h3]
        · linarith [hc2 h3.symm]
      omega

end Mathri.Log2p1
