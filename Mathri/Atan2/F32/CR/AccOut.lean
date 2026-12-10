/-
The output of the accurate path of the correctly rounded `atan2f`: the binary32 word of
`±RN(V/2^190)` for `2^130 ≤ V < 2^192`, rounded once from the fixed-point `V` (rounding through
binary64 could round twice).

`c32Bits N k s` is the word of `±RN(N/2^k)`: the top 64 bits of `N` (jammed: the discarded bits
leave a sticky bit), rounded by 40 bits to nearest-even, and the exponent field `log₂N + 127 - k`
(the carry of a rounding up to `2^24` raises it by one). `arcOut32` takes `N = V·2^34`, `k = 224`
below `2^191` and `N = V·2^33`, `k = 223` above, so that `N < 2^225` as the word program needs.
-/
import Mathri.Atan.F64.CR.AccOut
import Mathri.F32.Bits

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

namespace Mathri.Atan2

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

theorem toNatBits_ofNatBits32 (w : ℕ) (hw : w < 2 ^ 32) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary32) = w :=
  ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) w hw

/-- The value of a normal word `s·2^31 + E·2^23 + F` (`0 < E < 255`, `F < 2^23`). -/
theorem val32_ofNatBits_normal (s : Bool) (E F : ℕ) (hE0 : 0 < E) (hE : E < 255) (hF : F < 2 ^ 23) :
    Fin32 (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 31 else 0) + E * 2 ^ 23 + F) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 31 else 0) + E * 2 ^ 23 + F) : Binary32) =
        (if s then -1 else 1) * ((2 ^ 23 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 150) := by
  set w := (if s then 2 ^ 31 else 0) + E * 2 ^ 23 + F with hw
  have hlt : w < 2 ^ 32 := by rw [hw]; split_ifs <;> omega
  have e : w = F + 2 ^ 23 * ((if s then 256 else 0) + E) := by rw [hw]; split_ifs <;> ring
  have hexp : w / 2 ^ 23 % 256 = E := by
    rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hF, Nat.zero_add]
    split_ifs <;> omega
  have hfrac : w % 2 ^ 23 = F := by rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hF]
  have hsgn : (w / 2 ^ 31 = 1) ↔ s = true := by rw [hw]; cases s <;> simp <;> omega
  have hb := toNatBits_ofNatBits32 w hlt
  have hfin : Fin32 (ExecFloat.Binary.ofNatBits w : Binary32) :=
    (fin_iff_word _).2 (by rw [hb, hexp]; omega)
  refine ⟨hfin, ?_⟩
  rw [val_of_word _ hfin (by rw [hb, hexp]; omega), hb, hexp, hfrac]
  simp only [show (w / 2 ^ 31 = 1) = (s = true) from propext hsgn]

/-- Rounding a fixed-point magnitude to binary32: `RN(N/2^k) = roundMantissaToLeadingBitEven N 23 ·
2^(log₂N - k - 23)`, in the normal range. -/
theorem c32_round_fixed (N k : ℕ) (h : (k : ℤ) - 126 ≤ N.log2) :
    Model.roundAt fmt ((N : ℝ) / 2 ^ k) =
      (Model.roundMantissaToLeadingBitEven N 23 : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - k - 23) := by
  have h := Model.roundAt_dyadic_normal fmt (FloatLib.Numerics.Dyadic.mk false N (-(k : ℤ))) (by
    change (-126 : ℤ) ≤ _; simp only; omega)
  simp only [FloatLib.Numerics.Dyadic.toReal_mk_false, ite_false, Bool.false_eq_true, one_mul] at h
  rw [show (N : ℝ) / 2 ^ k = (N : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) by
    rw [zpow_neg, div_eq_mul_inv, zpow_natCast]]
  rw [h]
  congr 1

/-- The binary32 word of `±RN(N/2^k)`. -/
def c32Bits (N k : ℕ) (s : Bool) : ℕ :=
  (if s then 2 ^ 31 else 0) + (N.log2 + 126 - k) * 2 ^ 23 +
    roundShiftRightEven (shiftRightJam N (N.log2 - 63)) 40

theorem c32Bits_spec {N k : ℕ} (hk : k ≤ 224) (hlo : 2 ^ 160 ≤ N) (hhi : N < 2 ^ 225)
    (hk2 : 223 ≤ k) (s : Bool) :
    Fin32 (ExecFloat.Binary.ofNatBits (c32Bits N k s) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (c32Bits N k s) : Binary32) =
        (if s then -1 else 1) * Model.roundAt fmt ((N : ℝ) / 2 ^ k) := by
  have hN0 : N ≠ 0 := by positivity
  set L := N.log2 with hL
  have hL1 : 160 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have hH : roundShiftRightEven (shiftRightJam N (L - 63)) 40 =
      Model.roundMantissaToLeadingBitEven N 23 := by
    rw [show 40 = (L - 23) - (L - 63) by omega, roundShiftRightEven_shiftRightJam _ _ _ (by omega),
      Model.roundMantissaToLeadingBitEven]
    simp only [show (23 ≤ N.log2) = True from eq_true (by omega), ite_true]
    rfl
  set H := Model.roundMantissaToLeadingBitEven N 23 with hHdef
  have hH1 : 2 ^ 23 ≤ H := by
    have := Model.pow2_le_roundMantissaToLeadingBitEven N 23 hN0; simpa [Model.pow2] using this
  have hH2 : H ≤ 2 ^ 24 := by
    have := Model.roundMantissaToLeadingBitEven_le_pow2_succ N 23; simpa [Model.pow2] using this
  rw [c32_round_fixed N k (by omega), ← hL]
  unfold c32Bits
  rw [← hL, hH]
  rcases Nat.lt_or_ge H (2 ^ 24) with h | h
  · obtain ⟨hf, hv⟩ := val32_ofNatBits_normal s (L + 127 - k) (H - 2 ^ 23) (by omega) (by omega)
      (by omega)
    rw [show (if s then 2 ^ 31 else 0) + (L + 126 - k) * 2 ^ 23 + H =
      (if s then 2 ^ 31 else 0) + (L + 127 - k) * 2 ^ 23 + (H - 2 ^ 23) by omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 127 - k : ℕ) : ℤ) - 150 = (L : ℤ) - k - 23 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hv, show 2 ^ 23 + (H - 2 ^ 23) = H by omega, mul_assoc, he]
  · have hH24 : H = 2 ^ 24 := by omega
    obtain ⟨hf, hv⟩ := val32_ofNatBits_normal s (L + 128 - k) 0 (by omega) (by omega) (by norm_num)
    rw [show (if s then 2 ^ 31 else 0) + (L + 126 - k) * 2 ^ 23 + H =
      (if s then 2 ^ 31 else 0) + (L + 128 - k) * 2 ^ 23 + 0 by omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 128 - k : ℕ) : ℤ) - 150 = ((L : ℤ) - k - 23) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hv, ← hHdef, hH24, mul_assoc, he, zpow_add₀ (by norm_num)]
    rw [show ((2 ^ 23 + 0 : ℕ) : ℝ) = 2 ^ 23 by norm_num, show ((2 ^ 24 : ℕ) : ℝ) = 2 ^ 24 by norm_num]
    ring

/-- The word fits in 32 bits. -/
theorem c32Bits_lt {N k : ℕ} (hk : k ≤ 224) (hlo : 2 ^ 160 ≤ N) (hhi : N < 2 ^ 225)
    (hk2 : 223 ≤ k) (s : Bool) : c32Bits N k s < 2 ^ 32 := by
  have hN0 : N ≠ 0 := by positivity
  set L := N.log2 with hL
  have hL1 : 160 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have hH : roundShiftRightEven (shiftRightJam N (L - 63)) 40 =
      Model.roundMantissaToLeadingBitEven N 23 := by
    rw [show 40 = (L - 23) - (L - 63) by omega, roundShiftRightEven_shiftRightJam _ _ _ (by omega),
      Model.roundMantissaToLeadingBitEven]
    simp only [show (23 ≤ N.log2) = True from eq_true (by omega), ite_true]
    rfl
  have hH2 : Model.roundMantissaToLeadingBitEven N 23 ≤ 2 ^ 24 := by
    have := Model.roundMantissaToLeadingBitEven_le_pow2_succ N 23; simpa [Model.pow2] using this
  unfold c32Bits
  rw [← hL, hH]
  split <;> omega

/-! ## The output of the path -/

open Mathri.Atan (aF)

/-- The binary32 word of `±RN(V/2^190)`, for `2^130 ≤ V < 2^192`. -/
def arcOut32 (V : ℕ) (s : Bool) : ℕ :=
  if 2 * aF ≤ V then c32Bits (V * 2 ^ 33) 223 s else c32Bits (V * 2 ^ 34) 224 s

theorem arcOut32_spec {V : ℕ} (hlo : 2 ^ 130 ≤ V) (hhi : V < 2 ^ 192) (s : Bool) :
    Fin32 (ExecFloat.Binary.ofNatBits (arcOut32 V s) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut32 V s) : Binary32) =
        (if s then -1 else 1) * Model.roundAt fmt ((V : ℝ) / 2 ^ 190) := by
  unfold arcOut32
  by_cases h : 2 * aF ≤ V
  · rw [ite_eq_left h]
    have e : ((V * 2 ^ 33 : ℕ) : ℝ) / 2 ^ 223 = (V : ℝ) / 2 ^ 190 := by
      push_cast; field_simp; norm_num
    rw [← e]
    exact c32Bits_spec (by norm_num) (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 33) hlo))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi (by norm_num)) (by norm_num)) le_rfl s
  · rw [ite_eq_right h]
    have e : ((V * 2 ^ 34 : ℕ) : ℝ) / 2 ^ 224 = (V : ℝ) / 2 ^ 190 := by
      push_cast; field_simp; norm_num
    rw [← e]
    have h1 : V < 2 ^ 191 := by unfold aF at h; omega
    exact c32Bits_spec le_rfl (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 34) hlo))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by norm_num)) (by norm_num)) (by norm_num) s

theorem arcOut32_lt {V : ℕ} (hlo : 2 ^ 130 ≤ V) (hhi : V < 2 ^ 192) (s : Bool) :
    arcOut32 V s < 2 ^ 32 := by
  unfold arcOut32
  split_ifs with h
  · exact c32Bits_lt (by norm_num) (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 33) hlo))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hhi (by norm_num)) (by norm_num)) le_rfl s
  · have h1 : V < 2 ^ 191 := by unfold aF at h; omega
    exact c32Bits_lt le_rfl (le_trans (by norm_num) (Nat.mul_le_mul_right (2 ^ 34) hlo))
      (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 (by norm_num)) (by norm_num)) (by norm_num) s

/-- If `a ± B` round the same way, so does everything within `B` of `a`. -/
theorem round_eq_of_tmd32 {a B v : ℝ} (hB : 0 ≤ B)
    (h : Model.roundAt fmt (a - B) = Model.roundAt fmt (a + B)) (hv : |v - a| ≤ B) :
    Model.roundAt fmt v = Model.roundAt fmt a := by
  have h1 := Model.roundAt_mono fmt (show a - B ≤ v by linarith only [(abs_le.1 hv).1])
  have h2 := Model.roundAt_mono fmt (show v ≤ a + B by linarith only [(abs_le.1 hv).2])
  have h3 := Model.roundAt_mono fmt (show a - B ≤ a by linarith only [hB])
  have h4 := Model.roundAt_mono fmt (show a ≤ a + B by linarith only [hB])
  rw [h] at h1 h3
  linarith only [h1, h2, h3, h4]

/-- **The output rounds right**: if `V` is within `2^-130·f·F` of `f·F`, `2^-50 ≤ f ≤ 3.9`, and
`g = ±f` satisfies the table-maker's-dilemma bound `2^-k`, `k ≤ 130`, then `arcOut32 V s` is the
word of `RN(g)` in binary32. -/
theorem arcOut32_round {V : ℕ} {f g : ℝ} {s : Bool} {k : ℕ} (hk : k ≤ 130) (hf0 : 1 / 2 ^ 50 ≤ f)
    (hf1 : f ≤ 39 / 10) (hV : |(V : ℝ) - f * 2 ^ 190| ≤ f * 2 ^ 190 / 2 ^ 130)
    (hg : g = (if s then -1 else 1) * f)
    (hT : Model.roundAt fmt (g - |g| / 2 ^ k) = Model.roundAt fmt (g + |g| / 2 ^ k)) :
    Fin32 (ExecFloat.Binary.ofNatBits (arcOut32 V s) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut32 V s) : Binary32) = Model.roundAt fmt g := by
  have hV' := abs_le.1 hV
  have hlo : 2 ^ 130 ≤ V := by
    have : (2 : ℝ) ^ 130 ≤ V := by linarith only [hV'.1, hf0]
    exact_mod_cast this
  have hhi : V < 2 ^ 192 := by
    have : (V : ℝ) < 2 ^ 192 := by linarith only [hV'.2, hf1]
    exact_mod_cast this
  obtain ⟨hfin, hval⟩ := arcOut32_spec hlo hhi s
  refine ⟨hfin, ?_⟩
  have hsg : (if s then -1 else 1) * Model.roundAt fmt ((V : ℝ) / 2 ^ 190) =
      Model.roundAt fmt ((if s then -1 else 1) * ((V : ℝ) / 2 ^ 190)) := by
    cases s
    · simp
    · simp only [ite_true, neg_one_mul, Model.roundAt_neg_nearest]
  rw [hval, hsg]
  have h1 : |(if s then (-1 : ℝ) else 1)| = 1 := by split_ifs <;> simp
  have hga : |g| = f := by rw [hg, abs_mul, h1, one_mul, abs_of_pos (by linarith only [hf0])]
  refine round_eq_of_tmd32 (by positivity) hT ?_
  rw [hga, hg, ← mul_sub, abs_mul, h1, one_mul]
  have e : (V : ℝ) / 2 ^ 190 - f = ((V : ℝ) - f * 2 ^ 190) / 2 ^ 190 := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190), div_le_iff₀ (by positivity)]
  have hk' : f / 2 ^ 130 ≤ f / 2 ^ k :=
    div_le_div_of_nonneg_left (by linarith only [hf0]) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hk)
  have : f * 2 ^ 190 / 2 ^ 130 = f / 2 ^ 130 * 2 ^ 190 := by ring
  rw [this] at hV
  exact hV.trans (mul_le_mul_of_nonneg_right hk' (by positivity))

end Mathri.Atan2
