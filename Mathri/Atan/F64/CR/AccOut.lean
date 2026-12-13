/-
The output of the binary64 `atan`/`asin`/`acos` accurate path: `arcOut V s` is the word of
`±RN(V/2^190)` for `2^134 ≤ V < 2^192`. Below `2^191` it is `c64Bits (V·2^34) s`; from `2^191` up
`V·2^34` would pass `2^225`, so it is `c64Bits (V·2^33) s` (the word of `±RN(V/2^191)`) with the
exponent raised by one.
-/
module

public import Mathri.Atan.F64.CR.Acc
import Mathri.F64.Scale
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `c64Bits` with the exponent raised by `1`: the word of `±RN(N/2^223)`. -/
private theorem c64Bits1_spec {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) :
    Fin64 (ExecFloat.Binary.ofNatBits (c64Bits N s + 2 ^ 52) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64Bits N s + 2 ^ 52) : Binary64) =
        (if s then -1 else 1) * Model.roundAt fmt ((N : ℝ) / 2 ^ 223) := by
  have hN0 : N ≠ 0 := by positivity
  set L := N.log2 with hL
  have hL1 : 162 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have hH : roundShiftRightEven (shiftRightJam N (L - 63)) 11 =
      Model.roundMantissaToLeadingBitEven N 52 := by
    rw [show 11 = (L - 52) - (L - 63) by omega, roundShiftRightEven_shiftRightJam _ _ _ (by omega),
      Model.roundMantissaToLeadingBitEven]
    simp only [show (52 ≤ N.log2) = True from eq_true (by omega), ite_true]
    rfl
  set H := Model.roundMantissaToLeadingBitEven N 52 with hHdef
  have hH1 : 2 ^ 52 ≤ H := by
    have := Model.pow2_le_roundMantissaToLeadingBitEven N 52 hN0; simpa [Model.pow2] using this
  have hH2 : H ≤ 2 ^ 53 := by
    have := Model.roundMantissaToLeadingBitEven_le_pow2_succ N 52; simpa [Model.pow2] using this
  have hsc : Model.roundAt fmt ((N : ℝ) / 2 ^ 223) = Model.roundAt fmt ((N : ℝ) / 2 ^ 224) * 2 ^ (1 : ℤ) := by
    have hN : (2 : ℝ) ^ 162 ≤ N := by exact_mod_cast hlo
    have hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |(N : ℝ) / 2 ^ 224| := by
      rw [abs_of_nonneg (by positivity), le_div_iff₀ (by positivity)]
      have : (2 : ℝ) ^ (-1022 : ℤ) * 2 ^ 224 ≤ 2 ^ 162 := by norm_num
      linarith only [this, hN]
    have e : (N : ℝ) / 2 ^ 223 = (N : ℝ) / 2 ^ 224 * 2 ^ (1 : ℤ) := by
      rw [show (2 : ℝ) ^ (1 : ℤ) = 2 by norm_num]; ring
    rw [e]
    refine roundAt_mul_two_zpow 1 hv (hv.trans ?_)
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (1 : ℤ))]
    exact le_mul_of_one_le_right (abs_nonneg _) (by norm_num)
  rw [hsc, c64_round_fixed, ← hL]
  unfold c64Bits
  rw [← hL, hH]
  rcases Nat.lt_or_ge H (2 ^ 53) with h | h
  · obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 800) (H - 2 ^ 52) (by omega) (by omega) (by omega)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H + 2 ^ 52 =
      (if s then 2 ^ 63 else 0) + (L + 800) * 2 ^ 52 + (H - 2 ^ 52) by omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 800 : ℕ) : ℤ) - 1075 = ((L : ℤ) - 276) + 1 := by push_cast; ring
    rw [hv, show 2 ^ 52 + (H - 2 ^ 52) = H by omega, mul_assoc, he, zpow_add₀ (by norm_num)]
    ring
  · have hH53 : H = 2 ^ 53 := by omega
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 801) 0 (by omega) (by omega) (by norm_num)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H + 2 ^ 52 =
      (if s then 2 ^ 63 else 0) + (L + 801) * 2 ^ 52 + 0 by omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 801 : ℕ) : ℤ) - 1075 = ((L : ℤ) - 276) + 1 + 1 := by push_cast; ring
    rw [hv, ← hHdef, hH53, mul_assoc, he, zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]
    rw [show ((2 ^ 52 + 0 : ℕ) : ℝ) = 2 ^ 52 by norm_num, show ((2 ^ 53 : ℕ) : ℝ) = 2 ^ 53 by norm_num]
    ring

/-- **The output**: for `2^134 ≤ V < 2^192`, `arcOut V s` is the word of `±RN(V/2^190)`. -/
theorem arcOut_spec {V : ℕ} (hlo : 2 ^ 134 ≤ V) (hhi : V < 2 ^ 192) (s : Bool) :
    Fin64 (ExecFloat.Binary.ofNatBits (arcOut V s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut V s) : Binary64) =
        (if s then -1 else 1) * Model.roundAt fmt ((V : ℝ) / 2 ^ 190) := by
  unfold arcOut
  by_cases h : 2 * aF ≤ V
  · rw [ite_eq_left h]
    have e : ((V * 2 ^ 33 : ℕ) : ℝ) / 2 ^ 223 = (V : ℝ) / 2 ^ 190 := by
      push_cast; field_simp; norm_num
    rw [← e]
    have h1 : 2 ^ 191 ≤ V := by unfold aF at h; omega
    exact c64Bits1_spec (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 33) h1))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi (by norm_num)) (by norm_num)) s
  · rw [ite_eq_right h]
    have e : ((V * 2 ^ 34 : ℕ) : ℝ) / 2 ^ 224 = (V : ℝ) / 2 ^ 190 := by
      push_cast; field_simp; norm_num
    rw [← e]
    have h1 : V < 2 ^ 191 := by unfold aF at h; omega
    exact c64Bits_spec (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 34) hlo))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by norm_num)) (by norm_num)) s

/-- `±RN(u)` with the sign as a factor. -/
private theorem arc_roundAt_sgn (s : Bool) (u : ℝ) :
    (if s then -1 else 1) * Model.roundAt fmt u = Model.roundAt fmt ((if s then -1 else 1) * u) := by
  cases s
  · simp
  · simp only [ite_true, neg_one_mul, Model.roundAt_neg_nearest]

/-- **The output rounds right**: if `V` is within `2^-130·f·F` of `f·F`, `2^-50 ≤ f ≤ 3.9`, and
`g = ±f` satisfies the table-maker's-dilemma bound `2^-k`, `k ≤ 130`, then `arcOut V s` is the
word of `RN(g)`. -/
theorem arcOut_round {V : ℕ} {f g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 130) (hf0 : 1 / 2 ^ 50 ≤ f)
    (hf1 : f ≤ 39 / 10) (hV : |(V : ℝ) - f * 2 ^ 190| ≤ f * 2 ^ 190 / 2 ^ 130)
    (hg : g = (if s then -1 else 1) * f)
    (hT : Model.roundAt fmt (g - |g| / 2 ^ k) = Model.roundAt fmt (g + |g| / 2 ^ k)) :
    Fin64 (ExecFloat.Binary.ofNatBits (arcOut V s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut V s) : Binary64) = Model.roundAt fmt g := by
  have hV' := abs_le.1 hV
  have hlo : 2 ^ 134 ≤ V := by
    have : (2 : ℝ) ^ 134 ≤ V := by linarith only [hV'.1, hf0]
    exact_mod_cast this
  have hhi : V < 2 ^ 192 := by
    have : (V : ℝ) < 2 ^ 192 := by linarith only [hV'.2, hf1]
    exact_mod_cast this
  obtain ⟨hfin, hval⟩ := arcOut_spec hlo hhi s
  refine ⟨hfin, ?_⟩
  rw [hval, arc_roundAt_sgn]
  have h1 : |(if s then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hga : |g| = f := by rw [hg, abs_mul, h1, one_mul, abs_of_pos (by linarith only [hf0])]
  refine round_eq_of_tmd64 (by positivity) hT ?_
  rw [hga, hg, ← mul_sub, abs_mul, h1, one_mul]
  have e : (V : ℝ) / 2 ^ 190 - f = ((V : ℝ) - f * 2 ^ 190) / 2 ^ 190 := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190), div_le_iff₀ (by positivity)]
  have hk' : f / 2 ^ 130 ≤ f / 2 ^ k :=
    div_le_div_of_nonneg_left (by linarith only [hf0]) (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
  have : f * 2 ^ 190 / 2 ^ 130 = f / 2 ^ 130 * 2 ^ 190 := by ring
  rw [this] at hV
  exact hV.trans (mul_le_mul_of_nonneg_right hk' (by positivity))

end Mathri.Atan
