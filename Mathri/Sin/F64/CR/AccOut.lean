/-
The output of the accurate path of the correctly rounded binary64 `sin`: the binary64 word of
`±RN(N/2^224)`, built from the top 64 bits of `N` (jammed: the discarded bits leave a sticky bit),
rounded by 11 bits to nearest-even, and the exponent `log₂N + 799`.
-/
import Mathri.Sin.F64.CR.AccRound
import Mathri.F64.Bits

set_option maxRecDepth 20000

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

theorem toNatBits_ofNatBits64 (w : ℕ) (hw : w < 2 ^ 64) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w :=
  ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) w hw

/-- A word whose exponent field is not all ones is finite. -/
theorem fin_ofNatBits (w : ℕ) (hw : w < 2 ^ 64) (he : w / 2 ^ 52 % 2048 ≠ 2047) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) := by
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits w : Binary64) = m :=
    ⟨_, rfl⟩
  have hb : m.bits.toNat = w := by
    rw [← toNatBits_ofNatBits64 w hw, ← hm]; rfl
  obtain ⟨-, hE, -⟩ := fields_of_word m
  rw [hb] at hE
  change Model.isFinite (ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits w : Binary64)) = true
  rw [hm]
  simp [Model.isFinite, Model.IEEE.isFinite, FloatFormat.expAllOnesNat]
  exact fun h => he (hE.symm.trans h)

/-- The value of a normal word `s·2^63 + E·2^52 + F` (`0 < E < 2047`, `F < 2^52`). -/
theorem val_ofNatBits_normal (s : Bool) (E F : ℕ) (hE0 : 0 < E) (hE : E < 2047) (hF : F < 2 ^ 52) :
    Fin64 (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits ((if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F) : Binary64) =
        (if s then -1 else 1) * ((2 ^ 52 + F : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) := by
  set w := (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F with hw
  have hlt : w < 2 ^ 64 := by rw [hw]; split_ifs <;> omega
  have hexp : w / 2 ^ 52 % 2048 = E := by
    rw [hw, show (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F = F + 2 ^ 52 * ((if s then 2048 else 0) + E) by
      split_ifs <;> ring, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hF, Nat.zero_add]
    split_ifs <;> omega
  have hfrac : w % 2 ^ 52 = F := by
    rw [hw, show (if s then 2 ^ 63 else 0) + E * 2 ^ 52 + F = F + 2 ^ 52 * ((if s then 2048 else 0) + E) by
      split_ifs <;> ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hF]
  have hsgn : (w / 2 ^ 63 = 1) ↔ s = true := by rw [hw]; cases s <;> simp <;> omega
  have hfin := fin_ofNatBits w hlt (by omega)
  refine ⟨hfin, ?_⟩
  rw [val_of_word _ hfin (by rw [toNatBits_ofNatBits64 w hlt]; omega), toNatBits_ofNatBits64 w hlt,
    hexp, hfrac]
  simp only [show (w / 2 ^ 63 = 1) = (s = true) from propext hsgn]

end Mathri.F64

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics

/-- The binary64 word of `±RN(N/2^224)` for `2^162 ≤ N < 2^225`. -/
def c64Bits (N : ℕ) (s : Bool) : ℕ :=
  (if s then 2 ^ 63 else 0) + (N.log2 + 798) * 2 ^ 52 + roundShiftRightEven (shiftRightJam N (N.log2 - 63)) 11

theorem c64Bits_spec {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) :
    Fin64 (ExecFloat.Binary.ofNatBits (c64Bits N s) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (c64Bits N s) : Binary64) =
        (if s then -1 else 1) * Model.roundAt fmt ((N : ℝ) / 2 ^ 224) := by
  have hN0 : N ≠ 0 := by positivity
  set L := N.log2 with hL
  have hL1 : 162 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have hH : roundShiftRightEven (shiftRightJam N (L - 63)) 11 = Model.roundMantissaToLeadingBitEven N 52 := by
    rw [show 11 = (L - 52) - (L - 63) by omega, roundShiftRightEven_shiftRightJam _ _ _ (by omega),
      Model.roundMantissaToLeadingBitEven]
    simp only [show (52 ≤ N.log2) = True from eq_true (by omega), ite_true]
    rfl
  set H := Model.roundMantissaToLeadingBitEven N 52 with hHdef
  have hH1 : 2 ^ 52 ≤ H := by
    have := Model.pow2_le_roundMantissaToLeadingBitEven N 52 hN0; simpa [Model.pow2] using this
  have hH2 : H ≤ 2 ^ 53 := by
    have := Model.roundMantissaToLeadingBitEven_le_pow2_succ N 52; simpa [Model.pow2] using this
  rw [c64_round_fixed, ← hL]
  unfold c64Bits
  rw [← hL, hH]
  rcases Nat.lt_or_ge H (2 ^ 53) with h | h
  · obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 799) (H - 2 ^ 52) (by omega) (by omega) (by omega)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H =
      (if s then 2 ^ 63 else 0) + (L + 799) * 2 ^ 52 + (H - 2 ^ 52) by omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 799 : ℕ) : ℤ) - 1075 = (L : ℤ) - 276 := by push_cast; ring
    rw [hv, show 2 ^ 52 + (H - 2 ^ 52) = H by omega, mul_assoc, he]
  · have hH53 : H = 2 ^ 53 := by omega
    obtain ⟨hf, hv⟩ := val_ofNatBits_normal s (L + 800) 0 (by omega) (by omega) (by norm_num)
    rw [show (if s then 2 ^ 63 else 0) + (L + 798) * 2 ^ 52 + H =
      (if s then 2 ^ 63 else 0) + (L + 800) * 2 ^ 52 + 0 by omega]
    refine ⟨hf, ?_⟩
    have he : ((L + 800 : ℕ) : ℤ) - 1075 = ((L : ℤ) - 276) + 1 := by push_cast; ring
    rw [hv, ← hHdef, hH53, mul_assoc, he, zpow_add₀ (by norm_num)]
    rw [show ((2 ^ 52 + 0 : ℕ) : ℝ) = 2 ^ 52 by norm_num, show ((2 ^ 53 : ℕ) : ℝ) = 2 ^ 53 by norm_num]
    ring

/-- The word is at most that of `-2`. -/
theorem c64Bits_le {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) :
    c64Bits N s ≤ 2 ^ 63 + 1024 * 2 ^ 52 := by
  have hN0 : N ≠ 0 := by positivity
  set L := N.log2 with hL
  have hL2 : L < 225 := (Nat.log2_lt hN0).2 hhi
  have hL1 : 162 ≤ L := (Nat.le_log2 hN0).2 hlo
  have hH : roundShiftRightEven (shiftRightJam N (L - 63)) 11 = Model.roundMantissaToLeadingBitEven N 52 := by
    rw [show 11 = (L - 52) - (L - 63) by omega, roundShiftRightEven_shiftRightJam _ _ _ (by omega),
      Model.roundMantissaToLeadingBitEven]
    simp only [show (52 ≤ N.log2) = True from eq_true (by omega), ite_true]
    rfl
  have hH2 : Model.roundMantissaToLeadingBitEven N 52 ≤ 2 ^ 53 := by
    have := Model.roundMantissaToLeadingBitEven_le_pow2_succ N 52; simpa [Model.pow2] using this
  unfold c64Bits
  rw [← hL, hH]
  split <;> omega

/-- The word fits in 64 bits. -/
theorem c64Bits_lt {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (s : Bool) : c64Bits N s < 2 ^ 64 :=
  lt_of_le_of_lt (c64Bits_le hlo hhi s) (by norm_num)

/-- `±RN` of a fixed-point magnitude with a sign. -/
theorem roundAt_c64Val (R : ℕ × Bool) :
    Model.roundAt fmt (c64Val R) = (if R.2 then -1 else 1) * Model.roundAt fmt ((R.1 : ℝ) / 2 ^ 224) := by
  unfold c64Val
  by_cases h : R.2 = true
  · rw [ite_eq_left h, ite_eq_left h, neg_div, Model.roundAt_neg_nearest]; ring
  · rw [ite_eq_right h, ite_eq_right h]; ring

/-- **The input of an accurate path**: on a finite `x` with `|x| ≥ 2^-k`, the biased exponent
`E` of its word lies in `[1023 - k, 2046]`, `|x| = (F + 2^52)·2^(E-1075)` for the fraction `F`, and
the sign bit gives the sign of `x`. -/
theorem acc_word_input_k {k : ℕ} (hk : k ≤ 1022) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ k ≤ |val x|) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    1023 - k ≤ E ∧ E ≤ 2046 ∧
      |val x| * 128 * 2 ^ (2046 - E) * 2 ^ 280 = ((w % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) * 2 ^ 1258 ∧
      val x = (if w / 2 ^ 63 = 1 then -1 else 1) * |val x| := by
  intro w E
  -- the exponent field is neither 0 nor all ones
  obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : w = m.bits.toNat := by rw [← hm]; rfl
  obtain ⟨-, hEf, -⟩ := fields_of_word m
  rw [← hb] at hEf
  have hfin' : m.isFinite = true := by rw [← hm]; exact hx
  have hE0 : E ≠ 0 := by
    intro h0
    have := model_abs_toReal_lt_of_expField_eq_zero m (by rw [hEf]; exact h0)
    have hv : val x = m.toReal := by rw [← hm]; rfl
    rw [← hv] at this
    have : (1 : ℝ) / 2 ^ k < 2 ^ (-1022 : ℤ) := lt_of_le_of_lt hlo this
    have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ k := by
      rw [zpow_neg, one_div, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ (1022 : ℕ) from zpow_natCast 2 1022]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk)
    linarith
  have hE2047 : E ≠ 2047 := by
    have henc : fmt.encoding = .ieee := by decide
    have h2047 : (2 : ℕ) ^ fmt.expWidth - 1 = 2047 := by decide
    have : m.expField ≠ 2047 := by
      simpa [Model.isFinite, henc, Model.IEEE.isFinite, FloatFormat.expAllOnesNat, h2047] using hfin'
    exact fun h => this (hEf.trans h)
  have hE2046 : E ≤ 2046 := by have := Nat.mod_lt (w / 2 ^ 52) (show 0 < 2048 by norm_num); omega
  -- the value of `x`
  have hv := val_of_word x hx hE0
  set M := ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) * (2 : ℝ) ^ ((E : ℤ) - 1075) with hMdef
  have hM0 : 0 < M := by positivity
  have habs : |val x| = M := by
    change val x = _ at hv
    rw [hv, mul_assoc]
    by_cases hs : w / 2 ^ 63 = 1
    · rw [ite_eq_left hs, neg_one_mul, abs_neg, abs_of_pos hM0]
    · rw [ite_eq_right hs, one_mul, abs_of_pos hM0]
  -- `E ≥ 1023 - k`
  have hE996 : 1023 - k ≤ E := by
    by_contra hlt
    have hM53 : M < 2 ^ ((E : ℤ) - 1022) := by
      rw [hMdef, show ((E : ℤ) - 1022) = 53 + ((E : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]
      gcongr
      exact_mod_cast (show 2 ^ 52 + w % 2 ^ 52 < 2 ^ 53 by omega)
    have h27 : (2 : ℝ) ^ ((E : ℤ) - 1022) ≤ 1 / 2 ^ k :=
      le_trans (zpow_le_zpow_right₀ (by norm_num) (by omega : (E : ℤ) - 1022 ≤ -(k : ℤ)))
        (le_of_eq (by rw [zpow_neg, one_div]; norm_cast))
    rw [← habs] at hM53
    linarith
  refine ⟨hE996, hE2046, ?_, ?_⟩
  · rw [habs, hMdef]
    have e1 : ((2 : ℝ) ^ (2046 - E) : ℝ) = (2 : ℝ) ^ ((2046 : ℤ) - E) := by
      rw [← zpow_natCast]; congr 1; push_cast [show E ≤ 2046 from hE2046]; ring
    rw [e1, show (128 : ℝ) = 2 ^ (7 : ℤ) by norm_num, show (2 : ℝ) ^ 280 = 2 ^ (280 : ℤ) by norm_num,
      show (2 : ℝ) ^ 1258 = 2 ^ (1258 : ℤ) by norm_num]
    rw [show ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) = ((w % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) by push_cast; ring]
    rw [mul_assoc, mul_assoc, mul_assoc, ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]
    congr 2; ring
  · rw [habs]
    change val x = _ at hv
    rw [hv, mul_assoc]

/-- **The input of the accurate path**: on a finite `x` with `|x| ≥ 2^-27`, the biased exponent
`E` of its word lies in `[996, 2046]`, `|x| = (F + 2^52)·2^(E-1075)` for the fraction `F`, and the
sign bit gives the sign of `x`. -/
theorem acc_word_input {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|) :
    let w := ExecFloat.Binary.toNatBits x
    let E := w / 2 ^ 52 % 2048
    996 ≤ E ∧ E ≤ 2046 ∧
      |val x| * 128 * 2 ^ (2046 - E) * 2 ^ 280 = ((w % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) * 2 ^ 1258 ∧
      val x = (if w / 2 ^ 63 = 1 then -1 else 1) * |val x| :=
  acc_word_input_k (k := 27) (by norm_num) hx hlo

/-- **The range of the accurate magnitude**: a kernel result within `2^-126·|s|` of an `s` with
`2^-61 ≤ |s| ≤ 1` has its magnitude `N` in `[2^162, 2^225)`. -/
theorem acc_N_bounds {s : ℝ} {A : ℕ × Bool} (hsl : 1 / 2 ^ 61 ≤ |s|) (hs1 : |s| ≤ 1)
    (hacc : |c64Val A - s| ≤ |s| / 2 ^ 126) : 2 ^ 162 ≤ A.1 ∧ A.1 < 2 ^ 225 := by
  have hNv : |c64Val A| = (A.1 : ℝ) / 2 ^ 224 := by
    unfold c64Val; split_ifs <;> simp [abs_div, abs_neg]
  have hNlo : (A.1 : ℝ) / 2 ^ 224 ≥ |s| - |s| / 2 ^ 126 := by
    rw [← hNv]; have := abs_sub_abs_le_abs_sub s (c64Val A)
    rw [abs_sub_comm] at hacc; linarith
  have hNhi : (A.1 : ℝ) / 2 ^ 224 ≤ |s| + |s| / 2 ^ 126 := by
    rw [← hNv]; have := abs_sub_abs_le_abs_sub (c64Val A) s; linarith
  constructor
  · have : ((2 : ℝ) ^ 162) / 2 ^ 224 < (A.1 : ℝ) / 2 ^ 224 := by
      have : (2 : ℝ) ^ 162 / 2 ^ 224 = 1 / 2 ^ 62 := by norm_num
      rw [this]
      have : (1 : ℝ) / 2 ^ 62 < |s| - |s| / 2 ^ 126 := by
        have hd : |s| / 2 ^ 126 ≤ 1 / 2 ^ 126 := by gcongr
        have hn : (1 : ℝ) / 2 ^ 62 + 1 / 2 ^ 126 < 1 / 2 ^ 61 := by norm_num
        linarith
      linarith
    have := (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 224)).1 this
    exact_mod_cast this.le
  · have : (A.1 : ℝ) / 2 ^ 224 < 2 ^ 225 / 2 ^ 224 := by
      have : (2 : ℝ) ^ 225 / 2 ^ 224 = 2 := by norm_num
      rw [this]
      have : |s| / 2 ^ 126 ≤ 1 / 2 ^ 126 := by gcongr
      have : (1 : ℝ) / 2 ^ 126 < 1 := by norm_num
      linarith
    exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity : (0 : ℝ) < 2 ^ 224)).1 this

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
theorem c64_acc_word {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) :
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
