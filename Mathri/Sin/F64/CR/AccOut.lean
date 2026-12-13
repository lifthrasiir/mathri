/-
The output of the accurate path of the correctly rounded binary64 `sin`: the binary64 word of
`±RN(N/2^224)`, built from the top 64 bits of `N` (jammed: the discarded bits leave a sticky bit),
rounded by 11 bits to nearest-even, and the exponent `log₂N + 799`.
-/
module

public import Mathri.Sin.F64.CR.AccRound
import Mathri.F64.Bits
import Mathri.Sin.F64.PHR

@[expose] public section

set_option maxRecDepth 20000

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-- **The accurate path, from the word of `x`**: on a finite `x` with `|x| ≥ 2^-26`, with the
biased exponent `E` and the fraction `F` of its word and `(N, s) = c64Acc E (F + 2^52)`, the word
`c64Bits N (s xor sign x)` is finite and is `RN(v)` for a `v` within `2^-126·|sin x|` of `sin x`;
`N` lies in `[2^162, 2^225)`. No axiom: `c64_acc_word` adds the rounding. -/
theorem c64_acc_word_near {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    let A := c64Acc E (w % 2 ^ 52 + 2 ^ 52)
    996 ≤ E ∧ E ≤ 2046 ∧ 2 ^ 162 ≤ A.1 ∧ A.1 < 2 ^ 225 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (c64Bits A.1 (A.2 ^^ decide (w / 2 ^ 63 = 1))) : Binary64) ∧
      ∃ v : ℝ, |v - Real.sin (val x)| ≤ |Real.sin (val x)| / 2 ^ 126 ∧
        val (ExecFloat.Binary.ofNatBits (c64Bits A.1 (A.2 ^^ decide (w / 2 ^ 63 = 1))) : Binary64) =
          Model.roundAt fmt v := by
  intro w E A
  obtain ⟨hE996, hE2046, hX, hsgn⟩ := acc_word_input hx (le_trans (by norm_num) hlo)
  have hmlt : w % 2 ^ 52 + 2 ^ 52 < 2 ^ 53 := by have := Nat.mod_lt w (show 0 < 2 ^ 52 by positivity); omega
  set sx := decide (w / 2 ^ 63 = 1) with hsx
  have hsin : Real.sin (val x) = (if sx then -1 else 1) * Real.sin (|val x|) := by
    split_ifs at hsgn with hs
    · have : sx = true := by rw [hsx]; exact decide_eq_true hs
      rw [ite_eq_left this]
      conv_lhs => rw [hsgn]
      rw [neg_one_mul, Real.sin_neg, neg_one_mul]
    · have : sx = false := by rw [hsx]; exact decide_eq_false hs
      rw [ite_eq_right (by simp [this])]
      conv_lhs => rw [hsgn]
      rw [one_mul, one_mul]
  have h1 : |(if sx then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hsa : |Real.sin (|val x|)| = |Real.sin (val x)| := by rw [hsin, abs_mul, h1, one_mul]
  have hsl := d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx)
  rw [← hsa] at hsl
  have hacc : |c64Val A - Real.sin (|val x|)| ≤ |Real.sin (|val x|)| / 2 ^ 126 := c64Acc_spec hmlt hX hsl
  obtain ⟨hN1, hN2⟩ := acc_N_bounds hsl (Real.abs_sin_le_one _) hacc
  obtain ⟨hfin, hval⟩ := c64Bits_spec hN1 hN2 (A.2 ^^ sx)
  refine ⟨hE996, hE2046, hN1, hN2, hfin, (if sx then -1 else 1) * c64Val A, ?_, ?_⟩
  · rw [hsin, ← mul_sub, abs_mul, abs_mul, h1, one_mul, one_mul]
    exact hacc
  · rw [hval]
    have hr : Model.roundAt fmt ((if sx then -1 else 1) * c64Val A) =
        (if sx then -1 else 1) * Model.roundAt fmt (c64Val A) := by
      by_cases hs : sx = true <;> simp [hs]
    rw [hr, roundAt_c64Val]
    cases A.2 <;> cases sx <;> simp

/-- **The accurate path, from the word of `x`, rounds right** (axiom `Mathri.TMD.sin_tmd`): as
`c64_acc_word_near`, and the word is `RN(sin x)`. -/
private theorem c64_acc_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    let A := c64Acc E (w % 2 ^ 52 + 2 ^ 52)
    996 ≤ E ∧ E ≤ 2046 ∧ 2 ^ 162 ≤ A.1 ∧ A.1 < 2 ^ 225 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (c64Bits A.1 (A.2 ^^ decide (w / 2 ^ 63 = 1))) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64Bits A.1 (A.2 ^^ decide (w / 2 ^ 63 = 1))) : Binary64) =
        Model.roundAt fmt (Real.sin (val x)) := by
  obtain ⟨h1, h2, h3, h4, h5, v, hv, he⟩ := c64_acc_word_near hx hlo
  exact ⟨h1, h2, h3, h4, h5, he.trans (rn_of_near hx hlo hv)⟩

end Mathri.Sin
