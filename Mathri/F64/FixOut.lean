/-
Rounding a fixed-point magnitude `N / 2^224` (the end of the accurate paths) to binary64: the word
`c64Bits N s` of `±RN(N/2^224)`, built from the top 64 bits of `N` (jammed: the discarded bits
leave a sticky bit), rounded by 11 bits to nearest-even, with the exponent `log₂N + 799`; and the
straight-line word program `gFixOut` that computes it from the 32-bit limbs of `N`.
-/
module

public import Mathri.F64.Bits
import Mathri.F64.Scale
public import Mathri.IR.LinLong

@[expose] public section

namespace Mathri.F64

open Mathri.IR Mathri.IR.Lin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The fixed-point value and its rounding -/

/-- The signed value of a kernel result. -/
noncomputable def c64Val (R : ℕ × Bool) : ℝ := (if R.2 then -(R.1 : ℝ) else R.1) / 2 ^ 224

/-- Rounding a fixed-point magnitude: `RN(N/2^224) = `roundMantissaToLeadingBitEven N 52 · 2^(log₂N - 276)`. -/
theorem c64_round_fixed (N : ℕ) :
    Model.roundAt fmt ((N : ℝ) / 2 ^ 224) =
      (Model.roundMantissaToLeadingBitEven N 52 : ℝ) * (2 : ℝ) ^ ((N.log2 : ℤ) - 276) := by
  have h := Model.roundAt_dyadic_normal fmt (FloatLib.Numerics.Dyadic.mk false N (-224)) (by
    change (-1022 : ℤ) ≤ _; simp only; omega)
  simp only [FloatLib.Numerics.Dyadic.toReal_mk_false, ite_false, Bool.false_eq_true, one_mul] at h
  rw [show (N : ℝ) / 2 ^ 224 = (N : ℝ) * (2 : ℝ) ^ (-224 : ℤ) by
    rw [zpow_neg, div_eq_mul_inv]; norm_num]
  rw [h]
  congr 1
  change (2 : ℝ) ^ ((N.log2 : ℤ) + -224 - 52) = _
  congr 1; ring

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

/-! ## The arithmetic -/

private theorem log2_eq_of {n m : ℕ} (h1 : 2 ^ m ≤ n) (h2 : n < 2 ^ (m + 1)) : n.log2 = m := by
  have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := m); omega
  have a := (Nat.le_log2 hn).2 h1
  have b := (Nat.log2_lt hn).2 h2
  omega

/-- The quotient and the remainder of `low + 2^K·X` (`low < 2^K`) by `2^(K+r)`. -/
private theorem win_split {low X K r : ℕ} (hl : low < 2 ^ K) :
    (low + 2 ^ K * X) / 2 ^ (K + r) = X / 2 ^ r ∧
      ((low + 2 ^ K * X) % 2 ^ (K + r) = 0 ↔ low = 0 ∧ X % 2 ^ r = 0) := by
  constructor
  · rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hl, Nat.zero_add]
  · rw [Nat.pow_add, Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl,
      Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, Nat.zero_add]
    constructor
    · intro h
      have h1 : low = 0 := by omega
      subst h1
      refine ⟨rfl, ?_⟩
      have : 2 ^ K * (X % 2 ^ r) = 0 := by omega
      exact (Nat.mul_eq_zero.1 this).resolve_left (by positivity)
    · rintro ⟨rfl, h⟩; rw [h]; simp

theorem jam_eq (N s : ℕ) : shiftRightJam N s = if N % 2 ^ s = 0 then N / 2 ^ s else N / 2 ^ s ||| 1 := by
  unfold shiftRightJam
  by_cases h : N % 2 ^ s = 0 <;> simp [h]

/-- Rounding by 11 bits to nearest-even: the quotient, plus one when the guard bit is set and the
sticky bits or the last kept bit are. -/
private theorem round11 (M : ℕ) : roundShiftRightEven M 11 = M / 2 ^ 11 +
    if M / 2 ^ 10 % 2 = 1 ∧ (M % 2 ^ 10 ≠ 0 ∨ M / 2 ^ 11 % 2 = 1) then 1 else 0 := by
  rw [← roundShiftRight_nearestEven, roundShiftRight_eq_guard_sticky _ _ _ (by norm_num)]
  simp only [MagnitudeRounding.increment, Nat.testBit_eq_decide_div_mod_eq, show 11 - 1 = 10 from rfl]
  congr 1
  by_cases h1 : M / 2 ^ 10 % 2 = 1 <;> by_cases h2 : M % 2 ^ 10 = 0 <;> by_cases h3 : M / 2 ^ 11 % 2 = 1 <;>
    simp_all

theorem log2_shift {C k : ℕ} (h : 2 ^ k ≤ C) : (C / 2 ^ k).log2 + k = C.log2 := by
  have hC : C ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
  have hq : C / 2 ^ k ≠ 0 := (Nat.div_pos h (Nat.two_pow_pos k)).ne'
  set m := (C / 2 ^ k).log2
  have h1 : 2 ^ m ≤ C / 2 ^ k := (Nat.le_log2 hq).1 le_rfl
  have h2 : C / 2 ^ k < 2 ^ (m + 1) := (Nat.log2_lt hq).1 (by omega)
  symm; refine log2_eq_of ?_ ?_
  · rw [Nat.pow_add]; exact (Nat.le_div_iff_mul_le (by positivity)).1 h1
  · rw [show m + k + 1 = (m + 1) + k by omega, Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).1 h2

/-- The digit `i` of `N` in base `2^32`. -/
def dg (N i : ℕ) : ℕ := N / 2 ^ (32 * i) % 2 ^ 32

theorem dg_lt (N i : ℕ) : dg N i < 2 ^ 32 := Nat.mod_lt _ (by positivity)

theorem div_digit (N k : ℕ) : N / 2 ^ (32 * k) = dg N k + 2 ^ 32 * (N / 2 ^ (32 * (k + 1))) := by
  rw [dg, show 32 * (k + 1) = 32 * k + 32 by ring, Nat.pow_add, ← Nat.div_div_eq_div_mul]
  exact (Nat.mod_add_div _ _).symm

private theorem mod_digit (N k : ℕ) : N % 2 ^ (32 * (k + 1)) = N % 2 ^ (32 * k) + 2 ^ (32 * k) * dg N k := by
  rw [dg, show 32 * (k + 1) = 32 * k + 32 by ring, Nat.pow_add, Nat.mod_mul]

/-- The window of the top three digits: `N = low + 2^(32(t-2))·X`, and `log₂ N = 32t + log₂ dₜ`. -/
private theorem top_window {N t : ℕ} (ht : 2 ≤ t) (hd : dg N t ≠ 0) (hN : N < 2 ^ (32 * (t + 1))) :
    N = N % 2 ^ (32 * (t - 2)) +
        2 ^ (32 * (t - 2)) * (dg N (t - 2) + 2 ^ 32 * (dg N (t - 1) + 2 ^ 32 * dg N t)) ∧
      N.log2 = 32 * t + (dg N t).log2 := by
  have htop : N / 2 ^ (32 * (t + 1)) = 0 := Nat.div_eq_of_lt hN
  have e2 := div_digit N (t - 2)
  have e1 := div_digit N (t - 1)
  have e0 := div_digit N t
  rw [show t - 2 + 1 = t - 1 by omega] at e2
  rw [show t - 1 + 1 = t by omega] at e1
  rw [htop, Nat.mul_zero, Nat.add_zero] at e0
  have hsplit : N = N % 2 ^ (32 * (t - 2)) + 2 ^ (32 * (t - 2)) * (N / 2 ^ (32 * (t - 2))) :=
    (Nat.mod_add_div _ _).symm
  refine ⟨by rw [← e0, ← e1, ← e2]; exact hsplit, ?_⟩
  set g := (dg N t).log2
  have hg1 : 2 ^ g ≤ dg N t := (Nat.le_log2 hd).1 le_rfl
  have hg2 : dg N t < 2 ^ (g + 1) := (Nat.log2_lt hd).1 (by omega)
  have hNt : N / 2 ^ (32 * t) = dg N t := by rw [e0]
  refine log2_eq_of ?_ ?_
  · rw [Nat.pow_add, Nat.mul_comm]
    have := (Nat.le_div_iff_mul_le (by positivity)).1 (hNt ▸ hg1 : 2 ^ g ≤ N / 2 ^ (32 * t))
    exact this
  · rw [show 32 * t + g + 1 = (g + 1) + 32 * t by ring, Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).1 (hNt ▸ hg2)

private theorem mod_zero_succ (N k : ℕ) : N % 2 ^ (32 * (k + 1)) = 0 ↔ N % 2 ^ (32 * k) = 0 ∧ dg N k = 0 := by
  rw [mod_digit]
  constructor
  · intro h
    have h1 : N % 2 ^ (32 * k) = 0 := by omega
    refine ⟨h1, ?_⟩
    rw [h1, Nat.zero_add] at h
    exact (Nat.mul_eq_zero.1 h).resolve_left (by positivity)
  · rintro ⟨h1, h2⟩; rw [h1, h2]; simp

/-- Choose by the position of the top digit of `N`: `a` if it is digit 7, `b` if 6, `c` if 5. -/
def dgPick (N : ℕ) {α : Type} (a b c : α) : α := if dg N 7 ≠ 0 then a else if dg N 6 ≠ 0 then b else c

private theorem dgPick_cases (N : ℕ) {α : Type} (a b c : α) :
    (dg N 7 ≠ 0 ∧ dgPick N a b c = a) ∨ (dg N 7 = 0 ∧ dg N 6 ≠ 0 ∧ dgPick N a b c = b) ∨
      (dg N 7 = 0 ∧ dg N 6 = 0 ∧ dgPick N a b c = c) := by
  unfold dgPick
  by_cases h7 : dg N 7 = 0 <;> by_cases h6 : dg N 6 = 0 <;> simp [h7, h6]

/-- The output arithmetic: where the top digit of `N` is, the exponent and the jammed top 64 bits. -/
theorem c64_out_nat {N : ℕ} (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) :
    let t := dgPick N 7 6 5
    let G := dg N t
    1 ≤ G ∧ N.log2 = 32 * (t - 2) + G.log2 + 64 ∧ 5 ≤ t ∧ t ≤ 7 ∧
      shiftRightJam N (N.log2 - 63) =
        (dg N (t - 2) + 2 ^ 32 * (dg N (t - 1) + 2 ^ 32 * G)) / 2 ^ (G.log2 + 1) |||
          (if dgPick N (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3 ||| dg N 4) (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3)
              (dg N 0 ||| dg N 1 ||| dg N 2) = 0 ∧ dg N (t - 2) % 2 ^ (G.log2 + 1) = 0 then 0 else 1) := by
  intro t G
  -- the cases
  have hlow3 : N % 2 ^ (32 * 3) = 0 ↔ (dg N 0 ||| dg N 1 ||| dg N 2) = 0 := by
    rw [mod_zero_succ, mod_zero_succ, show 32 * 1 = 32 * (0 + 1) from rfl, mod_zero_succ]
    simp [Nat.or_eq_zero_iff, and_assoc, Nat.mod_one]
  have hlow4 : N % 2 ^ (32 * 4) = 0 ↔ (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3) = 0 := by
    rw [mod_zero_succ, hlow3]; simp [Nat.or_eq_zero_iff, and_assoc]
  have hlow5 : N % 2 ^ (32 * 5) = 0 ↔ (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3 ||| dg N 4) = 0 := by
    rw [mod_zero_succ, hlow4]; simp [Nat.or_eq_zero_iff, and_assoc]
  have main : ∀ t' : ℕ, 5 ≤ t' → t' ≤ 7 → dg N t' ≠ 0 → N < 2 ^ (32 * (t' + 1)) → t = t' →
      (N % 2 ^ (32 * (t' - 2)) = 0 ↔ dgPick N (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3 ||| dg N 4)
        (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3) (dg N 0 ||| dg N 1 ||| dg N 2) = 0) →
      1 ≤ G ∧ N.log2 = 32 * (t - 2) + G.log2 + 64 ∧ 5 ≤ t ∧ t ≤ 7 ∧
        shiftRightJam N (N.log2 - 63) =
          (dg N (t - 2) + 2 ^ 32 * (dg N (t - 1) + 2 ^ 32 * G)) / 2 ^ (G.log2 + 1) |||
            (if dgPick N (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3 ||| dg N 4) (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3)
                (dg N 0 ||| dg N 1 ||| dg N 2) = 0 ∧ dg N (t - 2) % 2 ^ (G.log2 + 1) = 0 then 0 else 1) := by
    intro t' h5 h7 hd hN htt hlow
    have hG : G = dg N t' := by rw [show G = dg N t from rfl, htt]
    obtain ⟨hw, hlog⟩ := top_window (by omega : 2 ≤ t') hd hN
    rw [htt, hG]
    refine ⟨Nat.one_le_iff_ne_zero.2 hd, by rw [hlog]; omega, h5, h7, ?_⟩
    rw [jam_eq, hlog, show 32 * t' + (dg N t').log2 - 63 = 32 * (t' - 2) + ((dg N t').log2 + 1) by omega]
    obtain ⟨hq, hr⟩ := win_split (low := N % 2 ^ (32 * (t' - 2)))
      (X := dg N (t' - 2) + 2 ^ 32 * (dg N (t' - 1) + 2 ^ 32 * dg N t')) (r := (dg N t').log2 + 1)
      (Nat.mod_lt _ (by positivity))
    rw [← hw] at hq hr
    have hX : (dg N (t' - 2) + 2 ^ 32 * (dg N (t' - 1) + 2 ^ 32 * dg N t')) % 2 ^ ((dg N t').log2 + 1) =
        dg N (t' - 2) % 2 ^ ((dg N t').log2 + 1) := by
      have hg : (dg N t').log2 + 1 ≤ 32 := by
        have := (Nat.log2_lt hd).2 (dg_lt N t'); omega
      obtain ⟨c, hc⟩ : 2 ^ ((dg N t').log2 + 1) ∣ 2 ^ 32 := Nat.pow_dvd_pow 2 hg
      rw [hc, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [hX] at hr
    rw [hq]
    by_cases hz : N % 2 ^ (32 * (t' - 2) + ((dg N t').log2 + 1)) = 0
    · rw [ite_t hz, ite_t ⟨hlow.1 (hr.1 hz).1, (hr.1 hz).2⟩]
      simp
    · rw [ite_f hz, ite_f (fun h => hz (hr.2 ⟨hlow.2 h.1, h.2⟩))]
  have h256 : N < 2 ^ (32 * 7) * 2 ^ 32 := lt_of_lt_of_le hhi (by norm_num)
  have d7 : dg N 7 = N / 2 ^ 224 := by
    rw [dg, Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul h256)]
  have e6 : N / 2 ^ 192 = dg N 6 + 2 ^ 32 * (N / 2 ^ 224) := div_digit N 6
  have e5 : N / 2 ^ 160 = dg N 5 + 2 ^ 32 * (N / 2 ^ 192) := div_digit N 5
  rcases dgPick_cases N (7 : ℕ) 6 5 with ⟨h7, ht⟩ | ⟨h7, h6, ht⟩ | ⟨h7, h6, ht⟩
  · exact main 7 (by norm_num) le_rfl h7 (lt_of_lt_of_le hhi (by norm_num)) ht (by rw [show 32 * (7 - 2) = 32 * 5 from rfl, hlow5]; simp [dgPick, h7])
  · have hN : N < 2 ^ 224 := by
      have : N / 2 ^ 224 = 0 := by rw [← d7]; exact h7
      exact (Nat.div_eq_zero_iff_lt (by positivity)).1 this
    exact main 6 (by norm_num) (by norm_num) h6 hN ht
      (by rw [show 32 * (6 - 2) = 32 * 4 from rfl, hlow4]; simp [dgPick, h7, h6])
  · have h224 : N / 2 ^ 224 = 0 := by rw [← d7]; exact h7
    have hN : N < 2 ^ 192 := by
      have : N / 2 ^ 192 = 0 := by rw [e6, h6, h224]; rfl
      exact (Nat.div_eq_zero_iff_lt (by positivity)).1 this
    have h5 : dg N 5 ≠ 0 := by
      have hq : N / 2 ^ 160 = dg N 5 := by rw [e5, Nat.div_eq_of_lt hN]; simp
      rw [← hq]
      exact (Nat.div_pos (le_trans (Nat.pow_le_pow_right (by norm_num) (by norm_num)) hlo)
        (by positivity)).ne'
    exact main 5 le_rfl (by norm_num) h5 hN ht
      (by rw [show 32 * (5 - 2) = 32 * 3 from rfl, hlow3]; simp [dgPick, h7, h6])

variable {Γ₀ : List Ty}

/-- One step of the binary search for `log₂`: if `cur ≥ 2^k`, shift it down by `k` and add `k`
to `acc`. `zr` holds `0`. -/
def gLogStep (zr k cur acc : ℕ) : Gen (ℕ × ℕ) := do
  let x ⇐ Gen.emit (.shr cur k)
  let c ⇐ Gen.emit (.ltu zr x)
  let cur' ⇐ Gen.emit (.sel c x cur)
  let kw ⇐ Gen.emit (.const (BitVec.ofNat 64 k))
  let ka ⇐ Gen.emit (.sel c kw zr)
  let acc' ⇐ Gen.emit (.add acc ka)
  return (cur', acc')

private theorem gLogStep_spec (ρ₀ : Env Γ₀) {zr k cur acc : ℕ} {C A : BitVec 64} (hk : k ≤ 16)
    (hC1 : 1 ≤ C.toNat) (hC2 : C.toNat < 2 ^ (2 * k)) (hA : A.toNat < 64) :
    Spec ρ₀ (gLogStep zr k cur acc) (fun vs => Has vs zr 0 ∧ Has vs cur C ∧ Has vs acc A)
      (fun o vs => ∃ C' A' : BitVec 64, Has vs o.1 C' ∧ Has vs o.2 A' ∧ 1 ≤ C'.toNat ∧
        C'.toNat < 2 ^ k ∧ A'.toNat ≤ A.toNat + k ∧ A'.toNat + C'.toNat.log2 = A.toNat + C.toNat.log2) := by
  unfold gLogStep
  refine Spec.start fun vs0 ⟨hz, hc, ha⟩ => ?_
  refine Spec.emit_step (w := C >>> k) (fun vs hv => sem_shr (hc.mono hv) k) fun x vs1 e1 hx => ?_
  refine Spec.emit_step (w := if 2 ^ k ≤ C.toNat then 1 else 0) (fun vs hv => by
      rw [sem_ltu (hz.mono (by ext_tac)) (hx.mono (by ext_tac)), bv_shr]
      have : (0 : BitVec 64).toNat = 0 := rfl
      rw [this]
      by_cases h : 2 ^ k ≤ C.toNat
      · rw [ite_t (Nat.div_pos h (Nat.two_pow_pos k)), ite_t h]
      · rw [ite_f (by rw [Nat.div_eq_of_lt (by omega)]; omega), ite_f h]) fun c vs2 e2 hcw => ?_
  have vc : 0 < (if 2 ^ k ≤ C.toNat then (1 : BitVec 64) else 0).toNat ↔ 2 ^ k ≤ C.toNat := by
    by_cases h : 2 ^ k ≤ C.toNat <;> simp [h]
  refine Spec.emit_step (w := if 2 ^ k ≤ C.toNat then C >>> k else C) (fun vs hv => by
      rw [sem_sel (hcw.mono hv) (hx.mono (by ext_tac)) (hc.mono (by ext_tac))]
      by_cases h : 2 ^ k ≤ C.toNat
      · rw [ite_t (vc.2 h), ite_t h]
      · rw [ite_f (mt vc.1 h), ite_f h]) fun cur' vs3 e3 hcur' => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 k) (fun _ _ => rfl) fun kw vs4 e4 hkw => ?_
  refine Spec.emit_step (w := if 2 ^ k ≤ C.toNat then BitVec.ofNat 64 k else 0) (fun vs hv => by
      rw [sem_sel (hcw.mono (by ext_tac)) (hkw.mono hv) (hz.mono (by ext_tac))]
      by_cases h : 2 ^ k ≤ C.toNat
      · rw [ite_t (vc.2 h), ite_t h]
      · rw [ite_f (mt vc.1 h), ite_f h]) fun ka vs5 e5 hka => ?_
  refine Spec.emit_step (w := A + if 2 ^ k ≤ C.toNat then BitVec.ofNat 64 k else 0)
    (fun vs hv => sem_add (ha.mono (by ext_tac)) (hka.mono hv)) fun acc' vs6 e6 hacc' => ?_
  refine Spec.ret fun vs hv => ⟨_, _, hcur'.mono (by ext_tac), hacc'.mono hv, ?_⟩
  have hkk : (BitVec.ofNat 64 k).toNat = k := by rw [BitVec.toNat_ofNat]; omega
  by_cases h : 2 ^ k ≤ C.toNat
  · rw [ite_t h, ite_t h, BitVec.toNat_add, hkk, Nat.mod_eq_of_lt (by omega), bv_shr]
    have h1 : 1 ≤ C.toNat / 2 ^ k := Nat.div_pos h (Nat.two_pow_pos k)
    have h2 : C.toNat / 2 ^ k < 2 ^ k := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by
      rw [← Nat.pow_add, show k + k = 2 * k by omega]; exact hC2)
    have := log2_shift h
    refine ⟨h1, h2, by omega, by omega⟩
  · rw [ite_f h, ite_f h]
    simp only [add_zero]
    exact ⟨hC1, by omega, by omega, trivial⟩

/-- `log₂` of a word in `[1, 2^32)`, by binary search. -/
def gLog (zr cur : ℕ) : Gen ℕ := do
  let o1 ⇐ Gen.noted "log2 of the top limb, by binary search."
      (gLogStep zr 16 cur zr)
  let o2 ⇐ gLogStep zr 8 o1.1 o1.2
  let o3 ⇐ gLogStep zr 4 o2.1 o2.2
  let o4 ⇐ gLogStep zr 2 o3.1 o3.2
  let o5 ⇐ gLogStep zr 1 o4.1 o4.2
  return o5.2

theorem gLog_spec (ρ₀ : Env Γ₀) {zr cur : ℕ} {C : BitVec 64} (hC1 : 1 ≤ C.toNat) (hC2 : C.toNat < 2 ^ 32) :
    Spec ρ₀ (gLog zr cur) (fun vs => Has vs zr 0 ∧ Has vs cur C)
      (fun a vs => Has vs a (BitVec.ofNat 64 C.toNat.log2)) := by
  unfold gLog
  refine Spec.start fun vs0 ⟨hz, hc⟩ => ?_
  refine Spec.gen_step (gLogStep_spec ρ₀ (zr := zr) (cur := cur) (acc := zr) (C := C) (A := 0) (k := 16)
    (by norm_num) hC1 (by simpa using hC2) (by decide)) (fun vs hv => ⟨hz.mono hv, hc.mono hv, hz.mono hv⟩)
    fun o1 vs1 e1 ⟨C1, A1, h1c, h1a, h1l, h1u, h1b, h1e⟩ => ?_
  have h0 : (0 : BitVec 64).toNat = 0 := rfl
  rw [h0] at h1b h1e
  refine Spec.gen_step (gLogStep_spec ρ₀ (zr := zr) (cur := o1.1) (acc := o1.2) (C := C1) (A := A1) (k := 8)
    (by norm_num) h1l h1u (by omega)) (fun vs hv => ⟨hz.mono (by ext_tac), h1c.mono hv, h1a.mono hv⟩)
    fun o2 vs2 e2 ⟨C2, A2, h2c, h2a, h2l, h2u, h2b, h2e⟩ => ?_
  refine Spec.gen_step (gLogStep_spec ρ₀ (zr := zr) (cur := o2.1) (acc := o2.2) (C := C2) (A := A2) (k := 4)
    (by norm_num) h2l h2u (by omega)) (fun vs hv => ⟨hz.mono (by ext_tac), h2c.mono hv, h2a.mono hv⟩)
    fun o3 vs3 e3 ⟨C3, A3, h3c, h3a, h3l, h3u, h3b, h3e⟩ => ?_
  refine Spec.gen_step (gLogStep_spec ρ₀ (zr := zr) (cur := o3.1) (acc := o3.2) (C := C3) (A := A3) (k := 2)
    (by norm_num) h3l h3u (by omega)) (fun vs hv => ⟨hz.mono (by ext_tac), h3c.mono hv, h3a.mono hv⟩)
    fun o4 vs4 e4 ⟨C4, A4, h4c, h4a, h4l, h4u, h4b, h4e⟩ => ?_
  refine Spec.gen_step (gLogStep_spec ρ₀ (zr := zr) (cur := o4.1) (acc := o4.2) (C := C4) (A := A4) (k := 1)
    (by norm_num) h4l h4u (by omega)) (fun vs hv => ⟨hz.mono (by ext_tac), h4c.mono hv, h4a.mono hv⟩)
    fun o5 vs5 e5 ⟨C5, A5, h5c, h5a, h5l, h5u, h5b, h5e⟩ => ?_
  refine Spec.ret fun vs hv => ?_
  have hc5 : C5.toNat = 1 := by omega
  have hl5 : C5.toNat.log2 = 0 := by rw [hc5]; rfl
  have h := h5a.mono hv
  refine ⟨h.1, h.2.trans (BitVec.eq_of_toNat_eq ?_)⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show C.toNat.log2 < 2 ^ 64 by
    have := (Nat.log2_lt (by omega : C.toNat ≠ 0)).2 hC2; omega)]
  omega


set_option maxRecDepth 20000

variable {Γ₀ : List Ty}

private theorem or_ofNat {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a ||| b) := by
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (Nat.or_lt_two_pow ha hb)]

theorem sel_ofNat {c : ℕ} (hc : c < 2 ^ 64) (x y : BitVec 64) :
    (if 0 < (BitVec.ofNat 64 c).toNat then x else y) = if c ≠ 0 then x else y := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  by_cases h : c = 0 <;> simp [h]

theorem inc_val {a o : ℕ} (s : ℕ) (ha : a < 2) (ho : o < 2) :
    BitVec.ofNat 64 a &&& (BitVec.ofNat 64 (if s = 0 then 0 else 1) ||| BitVec.ofNat 64 o) =
      BitVec.ofNat 64 (if a = 1 ∧ (s ≠ 0 ∨ o = 1) then 1 else 0) := by
  interval_cases a <;> interval_cases o <;> by_cases hs : s = 0 <;> simp [hs]

/-- The top of the output: from the 8 limbs of `N`, the jammed top 64 bits `M` of `N`, the word
`log₂N - 64`, and the words `0` and `1`. -/
def gTop (Nl : List ℕ) : Gen (ℕ × ℕ × ℕ × ℕ) := do
  let mask ⇐ Gen.emit (.const 0xffffffff)
  let zr ⇐ Gen.emit (.const 0)
  let one ⇐ Gen.emit (.const 1)
  let x2 ⇐ Gen.noted "N (8 limbs, 2^162 <= N < 2^225): a2, a1, a0 are its top nonzero limb (7,6"
      (Gen.noted "or 5) and the two below it."
      (Gen.emit (.sel (Nl.getD 6 0) (Nl.getD 6 0) (Nl.getD 5 0))))
  let a2 ⇐ Gen.emit (.sel (Nl.getD 7 0) (Nl.getD 7 0) x2)
  let x1 ⇐ Gen.emit (.sel (Nl.getD 6 0) (Nl.getD 5 0) (Nl.getD 4 0))
  let a1 ⇐ Gen.emit (.sel (Nl.getD 7 0) (Nl.getD 6 0) x1)
  let x0 ⇐ Gen.emit (.sel (Nl.getD 6 0) (Nl.getD 4 0) (Nl.getD 3 0))
  let a0 ⇐ Gen.emit (.sel (Nl.getD 7 0) (Nl.getD 5 0) x0)
  let s1 ⇐ Gen.noted "ls: OR of all limbs below a0 (sticky bits)."
      (Gen.emit (.or (Nl.getD 0 0) (Nl.getD 1 0)))
  let s5 ⇐ Gen.emit (.or s1 (Nl.getD 2 0))
  let s6 ⇐ Gen.emit (.or s5 (Nl.getD 3 0))
  let s7 ⇐ Gen.emit (.or s6 (Nl.getD 4 0))
  let y ⇐ Gen.emit (.sel (Nl.getD 6 0) s6 s5)
  let ls ⇐ Gen.emit (.sel (Nl.getD 7 0) s7 y)
  let c96 ⇐ Gen.noted "bw = 32*(index of a0): bit position of a0 in N."
      (Gen.emit (.const 96))
  let c128 ⇐ Gen.emit (.const 128)
  let c160 ⇐ Gen.emit (.const 160)
  let yb ⇐ Gen.emit (.sel (Nl.getD 6 0) c128 c96)
  let bw ⇐ Gen.emit (.sel (Nl.getD 7 0) c160 yb)
  let lg ⇐ Gen.noted "M = top 64 bits of N, its lowest bit set if anything below is nonzero."
      (gLog zr a2)
  let k ⇐ Gen.emit (.add lg one)
  let W ⇐ shrWin mask k [a0, a1, a2]
  let c31 ⇐ Gen.emit (.const 31)
  let j ⇐ Gen.emit (.sub c31 lg)
  let m0 ⇐ Gen.emit (.shlv a0 j)
  let lowA ⇐ Gen.emit (.and m0 mask)
  let st ⇐ Gen.emit (.or ls lowA)
  let stb ⇐ Gen.emit (.ltu zr st)
  let hiW ⇐ Gen.emit (.shl (W.getD 1 0) 32)
  let m1 ⇐ Gen.emit (.add (W.getD 0 0) hiW)
  let M ⇐ Gen.emit (.or m1 stb)
  let e1 ⇐ Gen.noted "e1 = log2(N) - 64."
      (Gen.emit (.add bw lg))
  return (M, e1, zr, one)

/-- The output: from the 8 limbs of `N` and a word that is `1` for a negative result, the word of
`±RN(N/2^224)`. -/
def gFixOut (Nl : List ℕ) (sg : ℕ) : Gen ℕ := do
  let o ⇐ gTop Nl
  let q ⇐ Gen.noted "Round M to 53 bits, ties to even: q = M >> 11 plus the increment inc."
      (Gen.emit (.shr o.1 11))
  let g1 ⇐ Gen.emit (.shr o.1 10)
  let g ⇐ Gen.emit (.and g1 o.2.2.2)
  let c3ff ⇐ Gen.emit (.const 0x3ff)
  let lw ⇐ Gen.emit (.and o.1 c3ff)
  let sl ⇐ Gen.emit (.ltu o.2.2.1 lw)
  let od ⇐ Gen.emit (.and q o.2.2.2)
  let t1 ⇐ Gen.emit (.or sl od)
  let inc ⇐ Gen.emit (.and g t1)
  let H ⇐ Gen.emit (.add q inc)
  let c862 ⇐ Gen.noted "Pack: the hidden bit of H adds 1 to the exponent field e1 + 862, so"
      (Gen.noted "does a carry of the rounding; sg gives the sign."
      (Gen.emit (.const 862)))
  let E ⇐ Gen.emit (.add o.2.1 c862)
  let es ⇐ Gen.emit (.shl E 52)
  let ss ⇐ Gen.emit (.shl sg 63)
  let b1 ⇐ Gen.emit (.add ss es)
  Gen.emit (.add b1 H)

theorem gTop_spec (ρ₀ : Env Γ₀) {Nl : List ℕ} {N : ℕ} (hl : Nl.length = 8)
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) :
    Spec ρ₀ (gTop Nl) (fun vs => Limbs vs Nl ∧ lval vs Nl = N)
      (fun o vs => Has vs o.1 (BitVec.ofNat 64 (shiftRightJam N (N.log2 - 63))) ∧
        Has vs o.2.1 (BitVec.ofNat 64 (N.log2 - 64)) ∧ Has vs o.2.2.1 0 ∧ Has vs o.2.2.2 1 ∧
        shiftRightJam N (N.log2 - 63) < 2 ^ 64) := by
  unfold gTop
  refine Spec.start fun vs0 ⟨hN1, hN2⟩ => ?_
  have hD : ∀ i < 8, Has vs0 (Nl.getD i 0) (BitVec.ofNat 64 (dg N i)) := fun i hi => by
    refine ⟨(limbs_has hN1 (by omega)).1, BitVec.eq_of_toNat_eq ?_⟩
    rw [lval_limb hN1 (by omega), hN2, BitVec.toNat_ofNat, dg]
    exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))).symm
  have hDl : ∀ i, dg N i < 2 ^ 64 := fun i => lt_of_lt_of_le (dg_lt N i) (by norm_num)
  obtain ⟨hG1, hL, ht5, ht7, hjam⟩ := c64_out_nat hlo hhi
  set t := dgPick N 7 6 5 with ht
  set G := dg N t with hGdef
  refine Spec.emit_step (w := 0xffffffff) (fun _ _ => rfl) fun mask vs1 e1 hmask => ?_
  refine Spec.emit_step (w := 0) (fun _ _ => rfl) fun zr vs2 e2 hzr => ?_
  refine Spec.emit_step (w := 1) (fun _ _ => rfl) fun one vs3 e3 hone => ?_
  -- the top three digits, the low digits, the base exponent
  refine Spec.emit_step (w := BitVec.ofNat 64 (if dg N 6 ≠ 0 then dg N 6 else dg N 5)) (fun vs hv => by
      rw [sem_sel ((hD 6 (by norm_num)).mono (by ext_tac)) ((hD 6 (by norm_num)).mono (by ext_tac))
        ((hD 5 (by norm_num)).mono (by ext_tac)), sel_ofNat (hDl 6)]
      split_ifs <;> rfl) fun x2 vs4 e4 hx2 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 G) (fun vs hv => by
      rw [sem_sel ((hD 7 (by norm_num)).mono (by ext_tac)) ((hD 7 (by norm_num)).mono (by ext_tac))
        (hx2.mono hv), sel_ofNat (hDl 7), hGdef, ht, dgPick]
      split_ifs <;> rfl) fun a2 vs5 e5 ha2 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if dg N 6 ≠ 0 then dg N 5 else dg N 4)) (fun vs hv => by
      rw [sem_sel ((hD 6 (by norm_num)).mono (by ext_tac)) ((hD 5 (by norm_num)).mono (by ext_tac))
        ((hD 4 (by norm_num)).mono (by ext_tac)), sel_ofNat (hDl 6)]
      split_ifs <;> rfl) fun x1 vs6 e6 hx1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (dg N (t - 1))) (fun vs hv => by
      rw [sem_sel ((hD 7 (by norm_num)).mono (by ext_tac)) ((hD 6 (by norm_num)).mono (by ext_tac))
        (hx1.mono hv), sel_ofNat (hDl 7), ht, dgPick]
      split_ifs <;> rfl) fun a1 vs7 e7 ha1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if dg N 6 ≠ 0 then dg N 4 else dg N 3)) (fun vs hv => by
      rw [sem_sel ((hD 6 (by norm_num)).mono (by ext_tac)) ((hD 4 (by norm_num)).mono (by ext_tac))
        ((hD 3 (by norm_num)).mono (by ext_tac)), sel_ofNat (hDl 6)]
      split_ifs <;> rfl) fun x0 vs8 e8 hx0 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (dg N (t - 2))) (fun vs hv => by
      rw [sem_sel ((hD 7 (by norm_num)).mono (by ext_tac)) ((hD 5 (by norm_num)).mono (by ext_tac))
        (hx0.mono hv), sel_ofNat (hDl 7), ht, dgPick]
      split_ifs <;> rfl) fun a0 vs9 e9 ha0 => ?_
  have hor : ∀ a b : ℕ, a < 2 ^ 32 → b < 2 ^ 32 → (a ||| b) < 2 ^ 32 := fun a b ha hb => Nat.or_lt_two_pow ha hb
  have l01 := hor _ _ (dg_lt N 0) (dg_lt N 1)
  have l2 := hor _ _ l01 (dg_lt N 2)
  have l3 := hor _ _ l2 (dg_lt N 3)
  have l4 := hor _ _ l3 (dg_lt N 4)
  have w64 : ∀ a, a < 2 ^ 32 → a < 2 ^ 64 := fun a h => lt_of_lt_of_le h (by norm_num)
  refine Spec.emit_step (w := BitVec.ofNat 64 (dg N 0 ||| dg N 1)) (fun vs hv => by
      rw [sem_or ((hD 0 (by norm_num)).mono (by ext_tac)) ((hD 1 (by norm_num)).mono (by ext_tac)),
        or_ofNat (hDl 0) (hDl 1)]) fun s1 vs10 e10 hs1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (dg N 0 ||| dg N 1 ||| dg N 2)) (fun vs hv => by
      rw [sem_or (hs1.mono hv) ((hD 2 (by norm_num)).mono (by ext_tac)),
        or_ofNat (w64 _ l01) (hDl 2)]) fun s5 vs11 e11 hs5 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3)) (fun vs hv => by
      rw [sem_or (hs5.mono hv) ((hD 3 (by norm_num)).mono (by ext_tac)),
        or_ofNat (w64 _ l2) (hDl 3)]) fun s6 vs12 e12 hs6 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3 ||| dg N 4))
    (fun vs hv => by
      rw [sem_or (hs6.mono hv) ((hD 4 (by norm_num)).mono (by ext_tac)),
        or_ofNat (w64 _ l3) (hDl 4)]) fun s7 vs13 e13 hs7 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if dg N 6 ≠ 0 then dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3
      else dg N 0 ||| dg N 1 ||| dg N 2)) (fun vs hv => by
      rw [sem_sel ((hD 6 (by norm_num)).mono (by ext_tac)) (hs6.mono (by ext_tac)) (hs5.mono (by ext_tac)),
        sel_ofNat (hDl 6)]
      split_ifs <;> rfl) fun y vs14 e14 hy => ?_
  set LS := dgPick N (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3 ||| dg N 4) (dg N 0 ||| dg N 1 ||| dg N 2 ||| dg N 3)
    (dg N 0 ||| dg N 1 ||| dg N 2) with hLS
  have hLSb : LS < 2 ^ 32 := by rw [hLS, dgPick]; split_ifs <;> assumption
  refine Spec.emit_step (w := BitVec.ofNat 64 LS) (fun vs hv => by
      rw [sem_sel ((hD 7 (by norm_num)).mono (by ext_tac)) (hs7.mono (by ext_tac)) (hy.mono hv),
        sel_ofNat (hDl 7), hLS, dgPick]
      split_ifs <;> rfl) fun ls vs15 e15 hls => ?_
  refine Spec.emit_step (w := 96) (fun _ _ => rfl) fun c96 vs16 e16 hc96 => ?_
  refine Spec.emit_step (w := 128) (fun _ _ => rfl) fun c128 vs17 e17 hc128 => ?_
  refine Spec.emit_step (w := 160) (fun _ _ => rfl) fun c160 vs18 e18 hc160 => ?_
  refine Spec.emit_step (w := if dg N 6 ≠ 0 then 128 else 96) (fun vs hv => by
      rw [sem_sel ((hD 6 (by norm_num)).mono (by ext_tac)) (hc128.mono (by ext_tac)) (hc96.mono (by ext_tac)),
        sel_ofNat (hDl 6)]) fun yb vs19 e19 hyb => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (32 * (t - 2))) (fun vs hv => by
      rw [sem_sel ((hD 7 (by norm_num)).mono (by ext_tac)) (hc160.mono (by ext_tac)) (hyb.mono hv),
        sel_ofNat (hDl 7), ht, dgPick]
      split_ifs <;> rfl) fun bw vs20 e20 hbw => ?_
  -- `log₂` of the top digit and the shift multiplier
  have hGb : G < 2 ^ 32 := dg_lt N t
  set g := G.log2 with hg
  have hg32 : g < 32 := by have := (Nat.log2_lt (by omega : G ≠ 0)).2 hGb; omega
  have hG64 : (BitVec.ofNat 64 G).toNat = G := by rw [BitVec.toNat_ofNat]; omega
  refine Spec.gen_step (gLog_spec ρ₀ (zr := zr) (cur := a2) (C := BitVec.ofNat 64 G) (by rw [hG64]; exact hG1)
    (by rw [hG64]; exact hGb)) (fun vs hv => ⟨hzr.mono (by ext_tac), ha2.mono (by ext_tac)⟩)
    fun lg vs21 e21 hlg => ?_
  rw [hG64] at hlg
  have vlg : (BitVec.ofNat 64 g).toNat = g := by rw [BitVec.toNat_ofNat]; omega
  refine Spec.emit_step (w := BitVec.ofNat 64 (g + 1))
    (fun vs hv => by
      rw [sem_add (hlg.mono hv) (hone.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_add, vlg, BitVec.toNat_ofNat]; simp)
    fun k vs22 e22 hk => ?_
  have vk : (BitVec.ofNat 64 (g + 1)).toNat = g + 1 := by rw [BitVec.toNat_ofNat]; omega
  have vD : ∀ i, (BitVec.ofNat 64 (dg N i)).toNat = dg N i := fun i => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (hDl i)
  have hwin : Limbs vs22 [a0, a1, a2] := by
    intro ix hix
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hix
    rcases hix with rfl | rfl | rfl
    · exact ⟨(ha0.mono (by ext_tac)).1, by rw [(ha0.mono (by ext_tac)).2, vD]; exact dg_lt N _⟩
    · exact ⟨(ha1.mono (by ext_tac)).1, by rw [(ha1.mono (by ext_tac)).2, vD]; exact dg_lt N _⟩
    · exact ⟨(ha2.mono (by ext_tac)).1, by rw [(ha2.mono (by ext_tac)).2, hG64]; exact hGb⟩
  set X := dg N (t - 2) + 2 ^ 32 * (dg N (t - 1) + 2 ^ 32 * G) with hX
  have vX : lval vs22 [a0, a1, a2] = X := by
    simp only [lval]
    rw [(ha0.mono (by ext_tac)).2, (ha1.mono (by ext_tac)).2, (ha2.mono (by ext_tac)).2, vD, vD, hG64]
    simp [hX]
  refine Spec.gen_step (shrWin_spec ρ₀ (mask := mask) (k := k) (r := g + 1) vk (by omega) [a0, a1, a2])
    (fun vs hv => ⟨hmask.mono (by ext_tac), hk.mono hv, Limbs.mono hwin hv⟩)
    fun W vs23 e23 ⟨hW1, hW2, hW3⟩ => ?_
  simp only [List.length_cons, List.length_nil] at hW2 hW3
  rw [lval_mono hwin e23, vX] at hW3
  have hXg : X < 2 ^ (64 + (g + 1)) := by
    have hGg : G < 2 ^ (g + 1) := (Nat.log2_lt (by omega)).1 (by omega)
    have := dg_lt N (t - 2); have := dg_lt N (t - 1)
    rw [Nat.pow_add, hX]
    calc dg N (t - 2) + 2 ^ 32 * (dg N (t - 1) + 2 ^ 32 * G)
        < 2 ^ 64 * (G + 1) := by omega
      _ ≤ 2 ^ 64 * 2 ^ (g + 1) := Nat.mul_le_mul_left _ hGg
  have vW : lval vs23 W = X / 2 ^ (g + 1) := by
    rw [hW3, show 0 + 1 + 1 + 1 - 1 = 2 from rfl, show 32 * 2 = 64 from rfl]
    exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).2 (by rwa [← Nat.pow_add]))
  -- the bits of the lowest window digit shifted out, and the sticky bit
  set A0 := dg N (t - 2) with hA0
  have hA0b : A0 < 2 ^ 32 := dg_lt N _
  have hm0 : A0 * 2 ^ (31 - g) < 2 ^ 64 := by
    calc A0 * 2 ^ (31 - g) < 2 ^ 32 * 2 ^ 32 :=
          Nat.mul_lt_mul_of_lt_of_le hA0b (Nat.pow_le_pow_right (by norm_num) (by omega)) (by positivity)
      _ = 2 ^ 64 := by norm_num
  refine Spec.emit_step (w := 31) (fun _ _ => rfl) fun c31 vs23' e23' hc31 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (31 - g))
    (fun vs hv => by
      rw [sem_sub (hc31.mono hv) (hlg.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_sub, vlg, BitVec.toNat_ofNat]; simp; omega) fun j vs23'' e23'' hj => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (A0 * 2 ^ (31 - g))) (fun vs hv => by
      rw [sem_shlv (ha0.mono (by ext_tac)) (hj.mono hv)]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_shiftLeft, vD, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (a := 31 - g) (by omega), Nat.mod_eq_of_lt (a := 31 - g) (by omega)])
    fun m0 vs24 e24 hm0w => ?_
  have hlowb : (A0 % 2 ^ (g + 1)) * 2 ^ (31 - g) < 2 ^ 32 := by
    rw [show (2 : ℕ) ^ 32 = 2 ^ (g + 1) * 2 ^ (31 - g) by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt _ (by positivity)) (by positivity)
  have hlowv : (A0 * 2 ^ (31 - g)) % 2 ^ 32 = (A0 % 2 ^ (g + 1)) * 2 ^ (31 - g) := by
    rw [show (2 : ℕ) ^ 32 = 2 ^ (g + 1) * 2 ^ (31 - g) by rw [← Nat.pow_add]; congr 1; omega,
      Nat.mul_mod_mul_right]
  refine Spec.emit_step (w := BitVec.ofNat 64 ((A0 % 2 ^ (g + 1)) * 2 ^ (31 - g))) (fun vs hv => by
      rw [sem_and (hm0w.mono hv) (hmask.mono (by ext_tac))]
      refine BitVec.eq_of_toNat_eq ?_
      rw [show (0xffffffff : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) from rfl, bv_and_mask _ _ (by norm_num),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm0, hlowv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w64 _ hlowb)])
    fun lowA vs25 e25 hlowA => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (LS ||| (A0 % 2 ^ (g + 1)) * 2 ^ (31 - g))) (fun vs hv => by
      rw [sem_or (hls.mono (by ext_tac)) (hlowA.mono hv), or_ofNat (w64 _ hLSb) (w64 _ hlowb)])
    fun st vs26 e26 hst => ?_
  set SB := if LS = 0 ∧ A0 % 2 ^ (g + 1) = 0 then 0 else 1 with hSB
  refine Spec.emit_step (w := BitVec.ofNat 64 SB) (fun vs hv => by
      rw [sem_ltu (hzr.mono (by ext_tac)) (hst.mono hv), BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (w64 _ (Nat.or_lt_two_pow hLSb hlowb)), show (0 : BitVec 64).toNat = 0 from rfl, hSB]
      have hz : (LS ||| (A0 % 2 ^ (g + 1)) * 2 ^ (31 - g)) = 0 ↔ LS = 0 ∧ A0 % 2 ^ (g + 1) = 0 := by
        rw [Nat.or_eq_zero_iff, Nat.mul_eq_zero]
        simp
      by_cases h : LS = 0 ∧ A0 % 2 ^ (g + 1) = 0
      · rw [ite_f (by rw [hz.2 h]; omega), ite_t h]; rfl
      · rw [ite_t (Nat.pos_of_ne_zero (mt hz.1 h)), ite_f h]; rfl) fun stb vs27 e27 hstb => ?_
  -- `M`: the jammed top 64 bits
  have hW0 := limbs_has hW1 (k := 0) (by omega)
  have hW1' := limbs_has hW1 (k := 1) (by omega)
  have vW0 : (vs23.getD (W.getD 0 0) 0).toNat = lval vs23 W % 2 ^ 32 := by
    rw [lval_limb hW1 (by omega)]; simp
  have vW1 : (vs23.getD (W.getD 1 0) 0).toNat = lval vs23 W / 2 ^ 32 := by
    rw [lval_limb hW1 (by omega)]
    refine Nat.mod_eq_of_lt ?_
    have := lval_lt hW1; rw [hW2] at this
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa using this)
  set Mv := X / 2 ^ (g + 1) ||| SB with hMv
  have hMb : Mv < 2 ^ 64 := Nat.or_lt_two_pow (by rw [← vW]; have := lval_lt hW1; rw [hW2] at this; simpa using this)
    (by rw [hSB]; split_ifs <;> norm_num)
  refine Spec.emit_step (w := BitVec.ofNat 64 (lval vs23 W / 2 ^ 32 * 2 ^ 32)) (fun vs hv => by
      rw [sem_shl (hW1'.mono (by ext_tac)) 32]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_shiftLeft, vW1, Nat.shiftLeft_eq, BitVec.toNat_ofNat]) fun hiW vs28 e28 hhiW => ?_
  have hWl : lval vs23 W < 2 ^ 64 := by have := lval_lt hW1; rw [hW2] at this; simpa using this
  refine Spec.emit_step (w := BitVec.ofNat 64 (lval vs23 W)) (fun vs hv => by
      rw [sem_add (hW0.mono (by ext_tac)) (hhiW.mono hv)]
      refine BitVec.eq_of_toNat_eq ?_
      rw [BitVec.toNat_add, vW0, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hWl,
        Nat.mod_eq_of_lt (a := lval vs23 W / 2 ^ 32 * 2 ^ 32) (by
          have := Nat.div_mul_le_self (lval vs23 W) (2 ^ 32); omega)]
      have := Nat.mod_add_div (lval vs23 W) (2 ^ 32)
      rw [Nat.mod_eq_of_lt (by omega)]; ring_nf; omega) fun m1 vs29 e29 hm1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 Mv) (fun vs hv => by
      rw [sem_or (hm1.mono hv) (hstb.mono (by ext_tac)), or_ofNat hWl (by rw [hSB]; split_ifs <;> norm_num), vW])
    fun M vs30 e30 hM => ?_
  have hMjam : Mv = shiftRightJam N (N.log2 - 63) := by rw [hjam]
  refine Spec.emit_step (w := BitVec.ofNat 64 (N.log2 - 64)) (fun vs hv => by
      rw [sem_add (hbw.mono (by ext_tac)) (hlg.mono (by ext_tac)), ← BitVec.ofNat_add, hL]
      congr 1) fun e1 vs31 e31 he1 => ?_
  refine Spec.ret fun vs hv => ⟨by rw [← hMjam]; exact hM.mono (by ext_tac), he1.mono hv,
    hzr.mono (by ext_tac), hone.mono (by ext_tac), by rw [← hMjam]; exact hMb⟩

theorem gFixOut_spec (ρ₀ : Env Γ₀) {Nl : List ℕ} {sg N : ℕ} {sb : Bool} (hl : Nl.length = 8)
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) :
    Spec ρ₀ (gFixOut Nl sg) (fun vs => Limbs vs Nl ∧ lval vs Nl = N ∧ Has vs sg (if sb then 1 else 0))
      (fun o vs => Has vs o (BitVec.ofNat 64 (c64Bits N sb))) := by
  unfold gFixOut
  refine Spec.start fun vs0 ⟨hN1, hN2, hsg⟩ => ?_
  refine Spec.gen_step (gTop_spec ρ₀ hl hlo hhi) (fun vs hv => ⟨Limbs.mono hN1 hv, by rw [lval_mono hN1 hv, hN2]⟩)
    fun o vs30 e30 ⟨hM, he1, hzr, hone, hMb⟩ => ?_
  set Mv := shiftRightJam N (N.log2 - 63) with hMv
  -- rounding by 11 bits
  have vM : ∀ k, (BitVec.ofNat 64 Mv >>> k).toNat = Mv / 2 ^ k := fun k => by
    rw [bv_shr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMb]
  refine Spec.emit_step (w := BitVec.ofNat 64 (Mv / 2 ^ 11)) (fun vs hv => by
      rw [sem_shr (hM.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      rw [vM, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hMb)])
    fun q vs31 e31 hq => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 Mv >>> 10) (fun vs hv => sem_shr (hM.mono (by ext_tac)) 10)
    fun g1 vs32 e32 hg1 => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (Mv / 2 ^ 10 % 2)) (fun vs hv => by
      rw [sem_and (hg1.mono hv) (hone.mono (by ext_tac))]; refine BitVec.eq_of_toNat_eq ?_
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask _ _ (by norm_num), vM,
        BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))).symm)
    fun gb vs33 e33 hgb => ?_
  refine Spec.emit_step (w := 0x3ff) (fun _ _ => rfl) fun c3ff vs34 e34 hc3ff => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (Mv % 2 ^ 10)) (fun vs hv => by
      rw [sem_and (hM.mono (by ext_tac)) (hc3ff.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      rw [show (0x3ff : BitVec 64) = BitVec.ofNat 64 (2 ^ 10 - 1) from rfl, bv_and_mask _ _ (by norm_num),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMb, BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))).symm)
    fun lw vs35 e35 hlw => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if Mv % 2 ^ 10 = 0 then 0 else 1)) (fun vs hv => by
      rw [sem_ltu (hzr.mono (by ext_tac)) (hlw.mono hv), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
        show (0 : BitVec 64).toNat = 0 from rfl]
      by_cases h : Mv % 2 ^ 10 = 0
      · rw [ite_f (by omega), ite_t h]; rfl
      · rw [ite_t (by omega), ite_f h]; rfl) fun sl vs36 e36 hsl => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (Mv / 2 ^ 11 % 2)) (fun vs hv => by
      rw [sem_and (hq.mono (by ext_tac)) (hone.mono (by ext_tac))]; refine BitVec.eq_of_toNat_eq ?_
      rw [show (1 : BitVec 64) = BitVec.ofNat 64 (2 ^ 1 - 1) from rfl, bv_and_mask _ _ (by norm_num),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) hMb), BitVec.toNat_ofNat]
      exact (Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (by norm_num)) (by norm_num))).symm)
    fun od vs37 e37 hod => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if Mv % 2 ^ 10 = 0 then 0 else 1) ||| BitVec.ofNat 64 (Mv / 2 ^ 11 % 2))
    (fun vs hv => sem_or (hsl.mono (by ext_tac)) (hod.mono hv)) fun t1 vs38 e38 ht1 => ?_
  set INC := if Mv / 2 ^ 10 % 2 = 1 ∧ (Mv % 2 ^ 10 ≠ 0 ∨ Mv / 2 ^ 11 % 2 = 1) then 1 else 0 with hINC
  refine Spec.emit_step (w := BitVec.ofNat 64 INC) (fun vs hv => by
      rw [sem_and (hgb.mono (by ext_tac)) (ht1.mono hv), hINC]
      exact inc_val _ (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))) fun inc vs39 e39 hinc => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (roundShiftRightEven Mv 11)) (fun vs hv => by
      rw [sem_add (hq.mono (by ext_tac)) (hinc.mono hv), round11, ← hINC, BitVec.ofNat_add])
    fun H vs40 e40 hH => ?_
  -- the exponent, the sign and the word
  refine Spec.emit_step (w := 862) (fun _ _ => rfl) fun c862 vs41 e41 hc862 => ?_
  have hL225 : N.log2 < 225 := (Nat.log2_lt (by positivity)).2 hhi
  have hL162 : 162 ≤ N.log2 := (Nat.le_log2 (by positivity)).2 hlo
  refine Spec.emit_step (w := BitVec.ofNat 64 (N.log2 + 798)) (fun vs hv => by
      rw [sem_add (he1.mono (by ext_tac)) (hc862.mono hv), show (862 : BitVec 64) = BitVec.ofNat 64 862 from rfl,
        ← BitVec.ofNat_add]
      congr 1; omega) fun E vs43 e43 hE => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 ((N.log2 + 798) * 2 ^ 52)) (fun vs hv => by
      rw [sem_shl (hE.mono hv)]; refine BitVec.eq_of_toNat_eq ?_
      have h1 : N.log2 + 798 < 2 ^ 64 := by omega
      have h2 : (N.log2 + 798) * 2 ^ 52 < 2 ^ 64 :=
        lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (show N.log2 + 798 < 2 ^ 12 by omega) (by positivity))
          (by norm_num)
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]) fun es vs44 e44 hes => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if sb then 2 ^ 63 else 0)) (fun vs hv => by
      rw [sem_shl (hsg.mono (by ext_tac))]; cases sb <;> rfl) fun ss vs45 e45 hss => ?_
  refine Spec.emit_step (w := BitVec.ofNat 64 (if sb then 2 ^ 63 else 0) + BitVec.ofNat 64 ((N.log2 + 798) * 2 ^ 52))
    (fun vs hv => sem_add (hss.mono hv) (hes.mono (by ext_tac))) fun b1 vs46 e46 hb1 => ?_
  refine Spec.last (Spec.emit (w := BitVec.ofNat 64 (c64Bits N sb)) (F := fun _ => True) (fun _ _ _ => trivial))
    (fun vs hv => ⟨by
      rw [sem_add (hb1.mono hv) (hH.mono (by ext_tac)), ← BitVec.ofNat_add, ← BitVec.ofNat_add,
        c64Bits], trivial⟩) fun bits vs _ h => h.1

end Mathri.F64
