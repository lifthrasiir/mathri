/-
The reduction of the first stage of the correctly rounded binary64 `tanh`: for a finite `x` with
`1/16 ≤ |x| < 4`, the row `i < 192` read off the word of `|x|`, whose interval has the midpoint
`c = tqM i/1024`, and `r = x - c·sign(x)`, exact, with `|r| ≤ 1/32` (`tqRed`).

With `a` the word of `|x|`, `a = (0x7f60 + i)·2^47 + f`, `f < 2^47`: in the binade of exponent field
`E = a/2^52`, `|x| = (2^52 + a mod 2^52)·2^(E - 1075)` and `c` is the same with `f = 2^46`.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickFn
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Clearing the low 47 bits of a word and setting bit 46. -/
private theorem mid_word (b : BitVec 64) :
    ((b &&& 0xffff800000000000#64) ||| 0x0000400000000000#64).toNat =
      b.toNat / 2 ^ 47 * 2 ^ 47 + 2 ^ 46 := by
  have e : (b &&& 0xffff800000000000#64) ||| 0x0000400000000000#64 =
      ((b >>> 47) <<< 47) ||| 0x0000400000000000#64 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_ushiftRight]
    rcases lt_or_ge i 47 with h | h
    · have : (0xffff800000000000#64).getLsbD i = false := by interval_cases i <;> rfl
      simp [this, h]
    · have : (0xffff800000000000#64).getLsbD i = true := by interval_cases i <;> rfl
      rw [this, Bool.and_true, Nat.add_sub_cancel' h]
      simp [hi, not_lt.2 h]
  rw [e, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  have hb := b.isLt
  have h1 : b.toNat / 2 ^ 47 * 2 ^ 47 % 2 ^ 64 = 2 ^ 47 * (b.toNat / 2 ^ 47) := by omega
  rw [h1, show (0x0000400000000000#64).toNat = 2 ^ 46 from rfl,
    ← Nat.two_pow_add_eq_or_of_lt (by norm_num : 2 ^ 46 < 2 ^ 47)]
  ring

/-- `c ≥ 65·2^p/1024` in the octave `p`. -/
theorem tqM_ge (i : ℕ) : (65 : ℝ) * 2 ^ (i / 32) ≤ (tqM i : ℝ) := by
  unfold tqM; push_cast
  exact mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α := ℝ) (i % 32)])
    (by positivity)

set_option maxRecDepth 20000 in
/-- The reduction, with the midpoint and the exact difference, for any rounding mode. -/
theorem tqRedG {x : Binary64} (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 20) :
    ∃ i : ℕ, ∃ σ : ℝ, (Fin64 (tqMid x) ∧ OnGrid (val x - val (tqMid x)) ∧
        val (x - tqMid x) = val x - val (tqMid x)) ∧ i < 264 ∧ (|val x| < 4 ↔ i < 192) ∧
      ((absW x >>> 47) - 0x7f60#64).toNat = i ∧
      (σ = 1 ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63 ∨ σ = -1 ∧ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) ∧
      Fin64 (x - tqMid x) ∧ |val (x - tqMid x)| ≤ 2 ^ (i / 32) / 1024 ∧
      val x = σ * ((tqM i : ℝ) / 1024) + val (x - tqMid x) := by
  have hw := toNatBits_lt64 x
  have hW : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have hA := sp64_absW x
  set W := ExecFloat.Binary.toNatBits x
  -- the word of `|x|`
  have wlo : wordAbs 0x3fb0000000000000 = 1 / 16 := by unfold wordAbs; norm_num
  have whi : wordAbs 0x4034000000000000 = 20 := by unfold wordAbs; norm_num
  have wmi : wordAbs 0x4010000000000000 = 4 := by unfold wordAbs; norm_num
  have a1 : 0x3fb0000000000000 ≤ W % 2 ^ 63 := by
    by_contra hc
    have := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 (not_le.1 hc)
    rw [wlo] at this; linarith only [this, h1]
  have a2 : W % 2 ^ 63 < 0x4034000000000000 := by
    by_contra hc
    have := word_ge hx (c := 0x4034000000000000) (by norm_num) hc
    rw [whi] at this; linarith only [this, h2]
  set i := W % 2 ^ 63 / 2 ^ 47 - 0x7f60 with hi
  have i1 : i < 264 := by omega
  have i4 : |val x| < 4 ↔ i < 192 := by
    rw [← wmi]
    constructor
    · intro h
      have : W % 2 ^ 63 < 0x4010000000000000 := by
        by_contra hc
        exact absurd h (not_lt.2 (word_ge hx (c := 0x4010000000000000) (by norm_num) hc))
      omega
    · intro h
      exact (word_cmp hx (c := 0x4010000000000000) (by norm_num)).1 (by omega)
  set f := W % 2 ^ 47 with hf
  have f1 : f < 2 ^ 47 := Nat.mod_lt _ (by norm_num)
  -- the fields
  have hE : W % 2 ^ 63 / 2 ^ 52 = 1019 + i / 32 := by omega
  have hF : W % 2 ^ 63 % 2 ^ 52 = i % 32 * 2 ^ 47 + f := by omega
  have hvx := val_word hx (by omega)
  -- the midpoint
  set s : Bool := decide (¬ W < 2 ^ 63) with hs
  have hcw : ((bits64 x &&& 0xffff800000000000#64) ||| 0x0000400000000000#64).toNat =
      (if s then 2 ^ 63 else 0) + (1019 + i / 32) * 2 ^ 52 + (i % 32 * 2 ^ 47 + 2 ^ 46) := by
    rw [mid_word, hW, hs]
    by_cases h : W < 2 ^ 63
    · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false]; omega
    · simp only [h, not_false_eq_true, decide_true, ite_true]; omega
  obtain ⟨fc, vc⟩ := val_ofNatBits_normal s (1019 + i / 32) (i % 32 * 2 ^ 47 + 2 ^ 46) (by omega)
    (by omega) (by omega)
  rw [← hcw] at fc vc
  change Fin64 (tqMid x) at fc
  change val (tqMid x) = _ at vc
  have hz : (2 : ℝ) ^ (((1019 + i / 32 : ℕ) : ℤ) - 1075) = 2 ^ (i / 32) / 2 ^ 56 := by
    rw [show ((1019 + i / 32 : ℕ) : ℤ) - 1075 = ((i / 32 : ℕ) : ℤ) - 56 by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  rw [hz] at vc
  have hX : wordAbs (W % 2 ^ 63) =
      ((2 ^ 52 + (i % 32 * 2 ^ 47 + f) : ℕ) : ℝ) * (2 ^ (i / 32) / 2 ^ 56) := by
    unfold wordAbs; rw [hE, hF, hz]
  rw [hX] at hvx
  -- the difference
  set σ : ℝ := if s then -1 else 1 with hσ
  have hσx : (if W < 2 ^ 63 then (1 : ℝ) else -1) = σ := by
    rw [hσ, hs]
    by_cases h : W < 2 ^ 63
    · rw [ite_eq_left h, ite_eq_right (by simpa using h)]
    · rw [ite_eq_right h, ite_eq_left (by simpa using h)]
  rw [hσx] at hvx
  set p : ℕ := i / 32 with hp
  have hp5 : p ≤ 8 := by omega
  have hpb : (2 : ℝ) ^ p ≤ 256 := by
    have : (2 : ℝ) ^ p ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) hp5
    linarith only [this]
  have hpp : (0 : ℝ) < 2 ^ p := by positivity
  have hσ1 : σ = 1 ∨ σ = -1 := by rw [hσ]; split_ifs <;> simp
  have hd : val x - val (tqMid x) = σ * (((f : ℤ) - 2 ^ 46 : ℤ) : ℝ) * (2 ^ p / 2 ^ 56) := by
    rw [hvx, vc]; push_cast; ring
  have hfa : |(((f : ℤ) - 2 ^ 46 : ℤ) : ℝ)| ≤ 2 ^ 46 := by
    have : |(f : ℤ) - 2 ^ 46| ≤ 2 ^ 46 := by rw [abs_le]; omega
    rw [← Int.cast_abs]; exact_mod_cast this
  have hσa : |σ| = 1 := by rcases hσ1 with h | h <;> rw [h] <;> norm_num
  have hda : |val x - val (tqMid x)| ≤ 1 / 4 := by
    rw [hd, abs_mul, abs_mul, hσa, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p / 2 ^ 56)]
    have := mul_le_mul hfa (div_le_div_of_nonneg_right hpb (by positivity : (0 : ℝ) ≤ 2 ^ 56))
      (by positivity) (by positivity)
    exact this.trans (by norm_num)
  have hdc : |val x - val (tqMid x)| ≤ 2 ^ (i / 32) / 1024 := by
    rw [hd, abs_mul, abs_mul, hσa, one_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ p / 2 ^ 56)]
    have h3 := mul_le_mul_of_nonneg_right hfa (by positivity : (0 : ℝ) ≤ 2 ^ p / 2 ^ 56)
    rw [← hp]
    exact h3.trans (le_of_eq (by ring))
  have hg : OnGrid (val x - val (tqMid x)) := by
    have e : ∃ N : ℤ, |N| < 2 ^ 53 ∧
        val x - val (tqMid x) = (N : ℝ) * 2 ^ ((p : ℤ) - 56) := by
      have hz2 : (2 : ℝ) ^ ((p : ℤ) - 56) = 2 ^ p / 2 ^ 56 := by
        rw [zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
      rcases hσ1 with h | h
      · exact ⟨(f : ℤ) - 2 ^ 46, by rw [abs_lt]; omega, by rw [hd, h, hz2, one_mul]⟩
      · exact ⟨-((f : ℤ) - 2 ^ 46), by rw [abs_lt]; omega, by rw [hd, h, hz2]; push_cast; ring⟩
    obtain ⟨N, hN, e⟩ := e
    rw [e]; exact onGrid_of_int _ _ hN (by omega)
  have fr : Fin64 (x - tqMid x) := sub_fin hx fc (hda.trans (by
    have : (2 : ℝ) ^ (0 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [zpow_zero] at this; linarith only [this]))
  have vr : val (x - tqMid x) = val x - val (tqMid x) := sub_exact fr hg
  refine ⟨i, σ, ⟨fc, hg, vr⟩, i1, i4, ?_, ?_, fr, by rw [vr]; exact hdc, ?_⟩
  · rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, hA, Nat.shiftRight_eq_div_pow,
      show (0x7f60#64).toNat = 0x7f60 from rfl]
    omega
  · rw [← hσx]
    by_cases h : W < 2 ^ 63
    · exact Or.inl ⟨ite_eq_left h, h⟩
    · exact Or.inr ⟨ite_eq_right h, h⟩
  · have hc : val (tqMid x) = σ * ((tqM i : ℝ) / 1024) := by
      rw [vc]; unfold tqM; rw [← hp]; push_cast; ring
    rw [vr, ← hc]; ring

/-- **The reduction.** `σ` is the sign of `x`. -/
theorem tqRedW {x : Binary64} (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 20) :
    ∃ i : ℕ, ∃ σ : ℝ, i < 264 ∧ (|val x| < 4 ↔ i < 192) ∧
      ((absW x >>> 47) - 0x7f60#64).toNat = i ∧
      (σ = 1 ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63 ∨ σ = -1 ∧ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) ∧
      Fin64 (x - tqMid x) ∧ |val (x - tqMid x)| ≤ 2 ^ (i / 32) / 1024 ∧
      val x = σ * ((tqM i : ℝ) / 1024) + val (x - tqMid x) := by
  obtain ⟨i, σ, -, h⟩ := tqRedG hx h1 h2
  exact ⟨i, σ, h⟩

/-- The reduction below 4. -/
theorem tqRed {x : Binary64} (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 4) :
    ∃ i : ℕ, ∃ σ : ℝ, i < 192 ∧
      ((absW x >>> 47) - 0x7f60#64).toNat = i ∧
      (σ = 1 ∧ ExecFloat.Binary.toNatBits x < 2 ^ 63 ∨ σ = -1 ∧ ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63) ∧
      Fin64 (x - tqMid x) ∧ |val (x - tqMid x)| ≤ 1 / 32 ∧
      |val (x - tqMid x)| ≤ 2 ^ (i / 32) / 1024 ∧
      val x = σ * ((tqM i : ℝ) / 1024) + val (x - tqMid x) := by
  obtain ⟨i, σ, -, hi, a, b, c, d, e⟩ := tqRedW hx h1 (h2.trans (by norm_num))
  have hi' := hi.1 h2
  have : (2 : ℝ) ^ (i / 32) ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) (by omega)
  exact ⟨i, σ, hi', a, b, c, d.trans (by linarith only [this]), d, e⟩

end Mathri.Sinh
