/-
Scaling binary64 values by powers of two: through the word, through rounding and through `ulp`.

* `word_cmp`: the magnitude of a finite `x` against a positive normal constant, read off the word.
* `pos_word`: a positive normal value is `wordAbs` of its word, which is below `2^63`.
* `scale_word`: adding `k·2^52` to the word of a positive normal `y` multiplies it by `2^k`, when
  the product stays normal and finite.
* `roundAt_mul_two_zpow`, `ulp_mul_two_zpow`: rounding and `ulp` commute with `2^k` when the real
  and its product are both in the normal range (the FLT exponent is then `mag - 53` on both).
* `grid_eq_pow`, `roundAt_ge_pow`: the grid near a power of two.
-/
module

public import Mathri.F64.Bits
public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

theorem toNatBits_ofNatBits_lt (w : ℕ) (hw : w < 2 ^ 64) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits w : Binary64) = w :=
  ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) w hw

/-! ## Words -/

/-- The magnitude of a normal binary64 word without its sign: `(2^52 + f)·2^(E - 1075)`. -/
noncomputable def wordAbs (a : ℕ) : ℝ :=
  ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1075)

theorem wordAbs_bounds (a : ℕ) :
    (2 : ℝ) ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1023) ≤ wordAbs a ∧
      wordAbs a < 2 ^ (((a / 2 ^ 52 : ℕ) : ℤ) - 1022) := by
  unfold wordAbs
  have hf : a % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  have h1 : (2 : ℝ) ^ 52 ≤ ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg (a % 2 ^ 52) : (0 : ℝ) ≤ _)]
  have h2 : ((2 ^ 52 + a % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
    exact_mod_cast (by omega : 2 ^ 52 + a % 2 ^ 52 < 2 ^ 53)
  generalize ((a / 2 ^ 52 : ℕ) : ℤ) = E
  have hp := two_zpow_pos (E - 1075)
  constructor
  · calc (2 : ℝ) ^ (E - 1023) = 2 ^ 52 * 2 ^ (E - 1075) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hp.le
  · calc _ < (2 : ℝ) ^ 53 * 2 ^ (E - 1075) := mul_lt_mul_of_pos_right h2 hp
      _ = 2 ^ (E - 1022) := by
          rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring

theorem wordAbs_pos (a : ℕ) : 0 < wordAbs a :=
  (two_zpow_pos _).trans_le (wordAbs_bounds a).1

theorem wordAbs_lt {a c : ℕ} (ha : 2 ^ 52 ≤ a) (h : a < c) : wordAbs a < wordAbs c := by
  have hc : 2 ^ 52 ≤ c := by omega
  by_cases hE : a / 2 ^ 52 < c / 2 ^ 52
  · refine (wordAbs_bounds a).2.trans_le (le_trans ?_ (wordAbs_bounds c).1)
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  · have hE' : a / 2 ^ 52 = c / 2 ^ 52 := by omega
    have hf : a % 2 ^ 52 < c % 2 ^ 52 := by omega
    unfold wordAbs
    rw [hE']
    apply mul_lt_mul_of_pos_right _ (two_zpow_pos _)
    exact_mod_cast (by omega : 2 ^ 52 + a % 2 ^ 52 < 2 ^ 52 + c % 2 ^ 52)

/-- The value of a finite word with a nonzero exponent field. -/
theorem val_word {x : Binary64} (hx : Fin64 x) (h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    val x = (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1) *
      wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
  have hw := toNatBits_lt64 x
  rw [val_of_word x hx (by omega)]
  unfold wordAbs
  have hE : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 / 2 ^ 52 := by omega
  have hF : ExecFloat.Binary.toNatBits x % 2 ^ 52 = ExecFloat.Binary.toNatBits x % 2 ^ 63 % 2 ^ 52 := by
    omega
  rw [hE, hF, mul_assoc]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have : ¬ ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by omega
    simp only [this, hs, ite_true, ite_false]
  · have : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by omega
    simp only [this, hs, ite_true, ite_false]

set_option maxRecDepth 8000 in
/-- A finite word with a zero exponent field is below `2^-1022`. -/
theorem abs_val_lt_of_word {x : Binary64} (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52) :
    |val x| < 2 ^ (-1022 : ℤ) := by
  have hw := toNatBits_lt64 x
  have hE := (fields_of_word (ExecFloat.Binary.toModel x)).2.1
  have h0' : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0 := by omega
  have h' := model_abs_toReal_lt_of_expField_eq_zero _ (by rw [hE]; exact h0')
  exact h'

set_option maxRecDepth 8000 in
/-- The magnitude of a finite `x` against a positive normal constant `c`, through the words. -/
theorem word_cmp {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < c → |val x| < wordAbs c) ∧
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 = c → |val x| = wordAbs c) ∧
    (c < ExecFloat.Binary.toNatBits x % 2 ^ 63 → wordAbs c < |val x|) := by
  have habs : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
      |val x| = wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := fun h0 => by
    rw [val_word hx h0, abs_mul, abs_of_pos (wordAbs_pos _)]
    split_ifs <;> simp
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
    · refine (abs_val_lt_of_word h0).trans_le (le_trans ?_ (wordAbs_bounds c).1)
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    · rw [habs (by omega)]; exact wordAbs_lt (by omega) h
  · rw [habs (by omega), h]
  · rw [habs (by omega)]; exact wordAbs_lt hc h

/-- The sign of a finite word with a nonzero exponent field. -/
theorem sign_word {x : Binary64} (hx : Fin64 x) (h0 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    (ExecFloat.Binary.toNatBits x < 2 ^ 63 → 0 < val x) ∧
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x → val x < 0) := by
  have hp := wordAbs_pos (ExecFloat.Binary.toNatBits x % 2 ^ 63)
  rw [val_word hx h0]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [h, ite_true, one_mul]; exact hp
  · simp only [show ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 by omega, ite_false]; linarith

set_option maxRecDepth 8000 in
/-- The word of a positive normal binary64. -/
theorem pos_word {a : Binary64} (fa : Fin64 a) (ha : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a) :
    ExecFloat.Binary.toNatBits a < 2 ^ 63 ∧ 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a ∧
      val a = wordAbs (ExecFloat.Binary.toNatBits a) := by
  have hpos : 0 < val a := lt_of_lt_of_le (two_zpow_pos _) ha
  have h52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits a % 2 ^ 63 := by
    by_contra h
    have := abs_val_lt_of_word (x := a) (by omega)
    rw [abs_of_pos hpos] at this
    exact absurd ha (not_le.2 this)
  have hs : ExecFloat.Binary.toNatBits a < 2 ^ 63 := by
    by_contra h
    have := (sign_word fa h52).2 (by omega)
    linarith only [this, hpos]
  rw [Nat.mod_eq_of_lt hs] at h52
  refine ⟨hs, h52, ?_⟩
  have := (word_cmp fa h52).2.1 (Nat.mod_eq_of_lt hs)
  rwa [abs_of_pos hpos] at this

/-- A finite word other than the two zeros has a nonzero value. -/
theorem val_ne_zero_of_word {x : Binary64} (hx : Fin64 x)
    (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0) : val x ≠ 0 := by
  by_cases hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
  · rw [val_word hx hn]
    have := wordAbs_pos (ExecFloat.Binary.toNatBits x % 2 ^ 63)
    split_ifs
    · rw [one_mul]; exact this.ne'
    · rw [neg_one_mul, neg_ne_zero]; exact this.ne'
  · obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
    have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
    have hv : val x = m.toReal := by rw [← hm]; rfl
    obtain ⟨-, hE, hF⟩ := fields_of_word m
    have hw := m.bits.isLt
    rw [hb] at hn h0
    rw [hv]
    exact model_toReal_ne_zero_of_subnormal _ (by rw [hE]; omega) (by rw [hF]; omega)

set_option maxRecDepth 8000 in
/-- **Scaling through the word.** Adding `k·2^52` to the word of a positive normal `y` gives
`y·2^k` when that is normal and finite. -/
theorem scale_word {y : Binary64} (hy : Fin64 y) (k : ℤ) (h1 : 2 ^ (-1022 : ℤ) ≤ val y)
    (h2 : 2 ^ (-1022 : ℤ) ≤ val y * 2 ^ k) (h3 : val y * 2 ^ k < 2 ^ (1024 : ℤ)) :
    Fin64 (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) +
        BitVec.ofInt 64 (k * 2 ^ 52)).toNat : Binary64) = val y * 2 ^ k := by
  have hw := toNatBits_lt64 y
  set w := ExecFloat.Binary.toNatBits y with hwd
  have h0 : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have := abs_val_lt_of_word (x := y) (by omega)
    rw [abs_of_pos ((two_zpow_pos _).trans_le h1)] at this
    linarith
  have hs : w < 2 ^ 63 := by
    by_contra h
    have := (sign_word hy h0).2 (by omega)
    linarith [two_zpow_pos (-1022)]
  have hv := val_word hy h0
  simp only [← hwd, hs, ite_true, one_mul] at hv
  have hwa : w % 2 ^ 63 = w := Nat.mod_eq_of_lt hs
  rw [hwa] at hv h0
  obtain ⟨b1, b2⟩ := wordAbs_bounds w
  rw [← hv] at b1 b2
  set E : ℕ := w / 2 ^ 52 with hEd
  have hE1 : 1 ≤ (E : ℤ) + k := by
    by_contra hc
    have : val y * 2 ^ k < 2 ^ (-1022 : ℤ) := by
      calc val y * 2 ^ k < 2 ^ ((E : ℤ) - 1022) * 2 ^ k := mul_lt_mul_of_pos_right b2 (two_zpow_pos k)
        _ = 2 ^ ((E : ℤ) + k - 1022) := by rw [← zpow_add₀ (by norm_num)]; ring_nf
        _ ≤ 2 ^ (-1022 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hE2 : (E : ℤ) + k ≤ 2046 := by
    by_contra hc
    have : (2 : ℝ) ^ (1024 : ℤ) ≤ val y * 2 ^ k := by
      calc (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ ((E : ℤ) + k - 1023) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        _ = 2 ^ ((E : ℤ) - 1023) * 2 ^ k := by rw [← zpow_add₀ (by norm_num)]; ring_nf
        _ ≤ val y * 2 ^ k := mul_le_mul_of_nonneg_right b1 (two_zpow_pos k).le
    linarith
  -- the new word
  set w' := (BitVec.ofNat 64 w + BitVec.ofInt 64 (k * 2 ^ 52)).toNat with hw'd
  have hw' : (w' : ℤ) = ((E : ℤ) + k) * 2 ^ 52 + (w % 2 ^ 52 : ℕ) := by
    rw [hw'd, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
    push_cast
    omega
  have hw'64 : w' < 2 ^ 64 := by omega
  have hb := toNatBits_ofNatBits_lt w' hw'64
  have hfin : Fin64 (ExecFloat.Binary.ofNatBits w' : Binary64) := by
    exact (fin_iff_word64 _).2 (by rw [hb]; omega)
  refine ⟨hfin, ?_⟩
  have hv' := val_word hfin (by rw [hb]; omega)
  rw [hb] at hv'
  rw [hv', hv]
  simp only [show w' < 2 ^ 63 by omega, ite_true, one_mul]
  unfold wordAbs
  have e1 : w' % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 52 := by omega
  have e2 : ((w' % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) = (E : ℤ) + k := by omega
  rw [e1, e2, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; ring

/-! ## Rounding and `ulp` -/

set_option maxRecDepth 8000 in
private theorem mag_ge {v : ℝ} (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) : -1021 ≤ magnitude binaryRadix v := by
  have hm := abs_lt_bpow_magnitude binaryRadix v
  rw [bpow_two] at hm
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt hm)
  omega

private theorem cexp_normal {v : ℝ} (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) :
    cexp binaryRadix (Model.fexpOf fmt) v = magnitude binaryRadix v - 53 := by
  have := mag_ge h
  unfold cexp Model.fexpOf fltExp
  rw [fmt_minSub, fmt_frac]
  push_cast
  exact max_eq_left (by omega)

private theorem cexp_mul_two_zpow {v : ℝ} (k : ℤ) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|)
    (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k|) :
    cexp binaryRadix (Model.fexpOf fmt) (v * 2 ^ k) = cexp binaryRadix (Model.fexpOf fmt) v + k := by
  have hv : v ≠ 0 := by
    intro h; rw [h, abs_zero] at h1; linarith [two_zpow_pos (-1022)]
  rw [cexp_normal h1, cexp_normal h2, ← bpow_two, magnitude_mul_bpow _ _ _ hv]
  ring

/-- **Rounding commutes with `2^k`** in the normal range. -/
theorem roundAt_mul_two_zpow {v : ℝ} (k : ℤ) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|)
    (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k|) :
    Model.roundAt fmt (v * 2 ^ k) = Model.roundAt fmt v * 2 ^ k := by
  have hc := cexp_mul_two_zpow k h1 h2
  show Formats.Flocq.round (β := binaryRadix) (fexp := Model.fexpOf fmt) nearestEven (v * 2 ^ k) =
    Formats.Flocq.round (β := binaryRadix) (fexp := Model.fexpOf fmt) nearestEven v * 2 ^ k
  unfold Formats.Flocq.round FloatLib.Floats.Formats.Flocq.toReal scaledMantissa
  simp only
  rw [hc]
  set c := cexp binaryRadix (Model.fexpOf fmt) v
  simp only [bpow_two]
  have e : v * 2 ^ k * (2 : ℝ) ^ (-(c + k)) = v * 2 ^ (-c) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  rw [e, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  ring

/-- **`ulp` commutes with `2^k`** in the normal range. -/
theorem ulp_mul_two_zpow {v : ℝ} (k : ℤ) (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|)
    (h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ k|) : ulp (v * 2 ^ k) = ulp v * 2 ^ k := by
  have hv : v ≠ 0 := by
    intro h; rw [h, abs_zero] at h1; linarith [two_zpow_pos (-1022)]
  have hv' : v * 2 ^ k ≠ 0 := mul_ne_zero hv (two_zpow_pos k).ne'
  unfold ulp Model.ulpAt
  rw [ulp.of_ne_zero _ _ _ hv, ulp.of_ne_zero _ _ _ hv', cexp_mul_two_zpow k h1 h2, bpow_two,
    bpow_two, zpow_add₀ (by norm_num)]

/-! ## The grid near a power of two -/

/-- A grid point strictly between the neighbours of `2^j` is `2^j`. -/
theorem grid_eq_pow {g : ℝ} (hg : OnGrid g) {j : ℤ}
    (h1 : (2 : ℝ) ^ j * (1 - 1 / 2 ^ 53) < g) (h2 : g < 2 ^ j * (1 + 1 / 2 ^ 52)) : g = 2 ^ j := by
  have hp := two_zpow_pos j
  have e53 : (2 : ℝ) ^ j = 2 ^ 53 * 2 ^ (j - 53) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have e52 : (2 : ℝ) ^ j = 2 ^ 52 * 2 ^ (j - 52) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hq53 := two_zpow_pos (j - 53)
  have hq52 := two_zpow_pos (j - 52)
  rcases le_or_gt (2 ^ j) g with hge | hlt
  · obtain ⟨n, hn⟩ := exists_int_of_le hg j (by rwa [abs_of_pos (hp.trans_le hge)])
    rw [hn, e52] at h2 hge ⊢
    have a1 : (n : ℝ) < 2 ^ 52 + 1 := by
      have : (n : ℝ) * 2 ^ (j - 52) < (2 ^ 52 + 1) * 2 ^ (j - 52) := by nlinarith
      exact lt_of_mul_lt_mul_right this hq52.le
    have a2 : (2 : ℝ) ^ 52 ≤ n := le_of_mul_le_mul_right hge hq52
    have : n = 2 ^ 52 := by
      have : n < 2 ^ 52 + 1 := by exact_mod_cast a1
      have : (2 : ℤ) ^ 52 ≤ n := by exact_mod_cast a2
      omega
    rw [this]; push_cast; ring
  · exfalso
    have hge : (2 : ℝ) ^ (j - 1) ≤ |g| := by
      rw [abs_of_pos (by nlinarith)]
      have : (2 : ℝ) ^ (j - 1) = 2 ^ j / 2 := by rw [zpow_sub₀ (by norm_num), zpow_one]
      rw [this]; nlinarith
    obtain ⟨n, hn⟩ := exists_int_of_le hg (j - 1) hge
    rw [show j - 1 - 52 = j - 53 by ring] at hn
    rw [hn, e53] at hlt h1
    have a1 : (n : ℝ) < 2 ^ 53 := lt_of_mul_lt_mul_right hlt hq53.le
    have a2 : (2 ^ 53 - 1 : ℝ) < n := by
      have : (2 ^ 53 - 1 : ℝ) * 2 ^ (j - 53) < n * 2 ^ (j - 53) := by nlinarith
      exact lt_of_mul_lt_mul_right this hq53.le
    have : n < 2 ^ 53 := by exact_mod_cast a1
    have : (2 : ℤ) ^ 53 - 1 < n := by exact_mod_cast a2
    omega

/-- Rounding a real less than `2^-54` relatively below `2^j` (above the midpoint under `2^j`) gives
at least `2^j`. -/
theorem roundAt_ge_pow' {w : ℝ} {j : ℤ} (hj : -1022 ≤ j) (hw : (2 : ℝ) ^ j * (1 - 1 / 2 ^ 54) < w) :
    (2 : ℝ) ^ j ≤ Model.roundAt fmt w := by
  have hp := two_zpow_pos j
  have gj : OnGrid ((2 : ℝ) ^ j) := by
    have := onGrid_of_int (2 ^ 52) (j - 52) (by norm_num) (by omega)
    rwa [show ((2 ^ 52 : ℤ) : ℝ) * 2 ^ (j - 52) = 2 ^ j by
      rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; omega] at this
  rcases le_or_gt (2 ^ j) w with hge | hlt
  · have := Model.roundAt_mono fmt hge
    rwa [roundAt_of_onGrid gj] at this
  · have d := round_nearest gj w
    rw [abs_of_pos (by linarith : 0 < (2 : ℝ) ^ j - w)] at d
    have hlo : (2 : ℝ) ^ j * (1 - 1 / 2 ^ 53) < Model.roundAt fmt w := by
      have := neg_abs_le (Model.roundAt fmt w - w); nlinarith
    by_contra hc
    push Not at hc
    have := grid_eq_pow (onGrid_roundAt w) hlo (by nlinarith)
    linarith

/-- Rounding a real at most `2^-60` relatively below `2^j` gives at least `2^j`. -/
theorem roundAt_ge_pow {w : ℝ} {j : ℤ} (hj : -1022 ≤ j) (hw : (2 : ℝ) ^ j * (1 - 1 / 2 ^ 60) ≤ w) :
    (2 : ℝ) ^ j ≤ Model.roundAt fmt w :=
  roundAt_ge_pow' hj (lt_of_lt_of_le (by have := two_zpow_pos j; nlinarith) hw)

set_option exponentiation.threshold 2000 in
/-- The largest finite binary64 value is on the grid. -/
theorem onGrid_posMax : OnGrid ((Model.posMaxFinite fmt).toReal) := by
  rw [posMax_eq]
  exact_mod_cast onGrid_of_int 9007199254740991 971 (by norm_num) (by norm_num)

/-- A real at most the largest finite value rounds to at most it. -/
theorem roundAt_le_posMax {w : ℝ} (h : w ≤ (Model.posMaxFinite fmt).toReal) :
    Model.roundAt fmt w ≤ (Model.posMaxFinite fmt).toReal := by
  have := Model.roundAt_mono fmt h
  rwa [roundAt_of_onGrid onGrid_posMax] at this

end Mathri.F64
