/-
Binary32 enclosures, the promise of the interval versions `mathri_<func>_in`: a pair `[lo, hi]` of
binary32 values around the real result `v`, `lo` finite or `-∞` and `hi` finite or `+∞`, with no
finite binary32 strictly between them (`Encl`). So `hi` is `lo` or the next binary32 after it, and
`lo = hi` says that `v` is that binary32.

- `wordVal`: the value of a nonnegative word, increasing with it (`wordVal_lt`, `val_eq_wordVal`);
- `next_spec`, `prev_spec`: the word plus or minus one is the next or the previous binary32 of a
  positive value;
- `gap`: two positive binary32 values differ by at least `2^-24` times the smaller;
- `rn_above`, `rn_below`: when `h` is within `2^-50·h` of `r`, no binary32 lies strictly between
  `h` and `RN(r)`.
-/
module

public import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-- `+∞`. -/
def pinf : Binary32 := ExecFloat.Binary.ofNatBits 0x7f800000

/-- `-∞`. -/
def ninf : Binary32 := ExecFloat.Binary.ofNatBits 0xff800000

/-- `a < v`, `a` a finite binary32 or `-∞`. -/
def LtR (a : Binary32) (v : ℝ) : Prop := a = ninf ∨ (Fin32 a ∧ val a < v)

/-- `v < a`, `a` a finite binary32 or `+∞`. -/
def GtR (a : Binary32) (v : ℝ) : Prop := a = pinf ∨ (Fin32 a ∧ v < val a)

/-- **The enclosure** of `v`: `lo ≤ v ≤ hi`, `lo` finite or `-∞`, `hi` finite or `+∞`, and no
finite binary32 strictly between `lo` and `hi`. -/
def Encl (lo hi : Binary32) (v : ℝ) : Prop :=
  (lo = ninf ∨ (Fin32 lo ∧ val lo ≤ v)) ∧ (hi = pinf ∨ (Fin32 hi ∧ v ≤ val hi)) ∧
    ∀ z : Binary32, Fin32 z → LtR lo (val z) → GtR hi (val z) → False

/-- A binary32 value encloses itself. -/
theorem encl_self {c : Binary32} (hc : Fin32 c) : Encl c c (val c) :=
  ⟨.inr ⟨hc, le_rfl⟩, .inr ⟨hc, le_rfl⟩, fun _ _ h1 h2 => by
    rcases h1 with h1 | ⟨-, h1⟩
    · exact absurd (h1 ▸ hc) (by decide)
    rcases h2 with h2 | ⟨-, h2⟩
    · exact absurd (h2 ▸ hc) (by decide)
    exact lt_asymm h1 h2⟩

/-! ## Words -/

/-- The value of a nonnegative finite word. -/
noncomputable def wordVal (a : ℕ) : ℝ :=
  if a < 2 ^ 23 then (a : ℝ) * 2 ^ (-149 : ℤ) else wordAbs32 a

set_option maxRecDepth 8000 in
theorem wordVal_lt {a c : ℕ} (h : a < c) : wordVal a < wordVal c := by
  unfold wordVal
  by_cases hc : c < 2 ^ 23
  · rw [ite_eq_left (by omega), ite_eq_left hc]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (two_zpow_pos _)
  · rw [ite_eq_right hc]
    by_cases ha : a < 2 ^ 23
    · rw [ite_eq_left ha]
      have h1 : (a : ℝ) * 2 ^ (-149 : ℤ) < 2 ^ (-126 : ℤ) := by
        have : (a : ℝ) < 2 ^ 23 := by exact_mod_cast ha
        calc (a : ℝ) * 2 ^ (-149 : ℤ) < 2 ^ 23 * 2 ^ (-149 : ℤ) :=
              mul_lt_mul_of_pos_right this (two_zpow_pos _)
          _ = 2 ^ (-126 : ℤ) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      have hE : 1 ≤ c / 2 ^ 23 := (Nat.one_le_div_iff (by norm_num)).2 (by omega)
      have h2 : (2 : ℝ) ^ (-126 : ℤ) ≤ wordAbs32 c :=
        (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (wordAbs32_bounds c).1
      exact h1.trans_le h2
    · rw [ite_eq_right ha]; exact wordAbs32_lt h

theorem wordVal_le {a c : ℕ} (h : a ≤ c) : wordVal a ≤ wordVal c := by
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · exact (wordVal_lt h).le

set_option maxRecDepth 4000 in
/-- The value of a nonnegative finite word. -/
theorem val_eq_wordVal {x : Binary32} (hx : Fin32 x) (hs : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    val x = wordVal (ExecFloat.Binary.toNatBits x) := by
  unfold wordVal
  by_cases hn : ExecFloat.Binary.toNatBits x < 2 ^ 23
  · rw [ite_eq_left hn]
    obtain ⟨m, hm⟩ : ∃ m : Model fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
    have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
    have hv : val x = m.toReal := by rw [← hm]; rfl
    obtain ⟨hsg, hE, hF⟩ := fields_of_word m
    rw [hb] at hn hs ⊢
    rw [hv]
    have he : m.expField = 0 := by rw [hE]; omega
    have hsb : m.signBit = false := by rw [hsg]; simp only [decide_eq_false_iff_not]; omega
    have hf : m.fracField = m.bits.toNat := by rw [hF]; omega
    have h255 : fmt.expAllOnesNat = 255 := by decide
    have hms : FloatFormat.ieeeMinSubnormalExponent fmt = -149 := by decide
    rw [Model.toReal_eq, Model.toDyadic?]
    simp only [fmt_ieee, ↓reduceIte]
    rw [Model.ieeeToDyadic?]
    have hc : (Model.IEEE.isNaN m || Model.IEEE.isInfinite m) = false := by
      simp only [Model.IEEE.isNaN, Model.IEEE.isInfinite, h255, he]; simp
    rw [hc]
    simp only [Bool.false_eq_true, ite_false, he, hms, beq_self_eq_true, ite_true]
    cases hz : (m.fracField == 0)
    · simp only [Bool.false_eq_true, ite_false]
      rw [Model.Dyadic.toReal_mk]
      simp only [bpow, binaryRadix, Radix.toReal, hsb, Bool.false_eq_true, ite_false, hf]
      push_cast; ring
    · simp only [ite_true]
      rw [Model.Dyadic.toReal_mk]
      have : m.fracField = 0 := by simpa using hz
      rw [← hf, this]; simp
  · rw [ite_eq_right hn]
    have h0 := (val_word_sign x hx).1 hs
    rw [← abs_of_nonneg h0, abs_val_word hx (by omega), Nat.mod_eq_of_lt hs]

theorem bits_lt32 (n : ℕ) (hn : n < 2 ^ 32) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits n : Binary32) = n :=
  ExecFloat.Binary.toNatBits_ofNatBits_of_lt (format := fmt) n hn

/-- The words of the finite values below `+∞`. -/
theorem fin_of_word {n : ℕ} (hn : n < 0x7f800000) : Fin32 (ExecFloat.Binary.ofNatBits n : Binary32) := by
  rw [Fin32, fin_iff_word, bits_lt32 n (by omega)]
  omega

/-- A positive finite value has a word below that of `+∞`, without its sign bit. -/
theorem word_pos {c : Binary32} (hc : Fin32 c) (h0 : 0 < val c) :
    0 < ExecFloat.Binary.toNatBits c ∧ ExecFloat.Binary.toNatBits c < 0x7f800000 := by
  have hw := bits32_lt c
  have hs := val_word_sign c hc
  have h31 : ExecFloat.Binary.toNatBits c < 2 ^ 31 := by
    by_contra h; exact absurd (hs.2.1 (by omega)) (not_le.2 h0)
  have hfin := (fin_iff_word c).1 hc
  refine ⟨?_, ?_⟩
  · by_contra h
    exact absurd (hs.2.2.2 (by omega)) h0.ne'
  · omega

/-- The value order of nonnegative words is their order. -/
theorem word_lt_of_val {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b)
    (sa : ExecFloat.Binary.toNatBits a < 2 ^ 31) (sb : ExecFloat.Binary.toNatBits b < 2 ^ 31)
    (h : val a < val b) : ExecFloat.Binary.toNatBits a < ExecFloat.Binary.toNatBits b := by
  rw [val_eq_wordVal ha sa, val_eq_wordVal hb sb] at h
  by_contra hc
  exact absurd (wordVal_le (not_lt.1 hc)) (not_le.2 h)

/-- **The next binary32** after a positive one: its word plus one, `+∞` after the largest. -/
theorem next_spec {c : Binary32} (hc : Fin32 c) (h0 : 0 < val c) :
    ((ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32) = pinf ∨
      (Fin32 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32) ∧
        val c < val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32))) ∧
      ∀ z : Binary32, Fin32 z → val c < val z →
        Fin32 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32) ∧
        val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary32) ≤ val z := by
  obtain ⟨w0, w1⟩ := word_pos hc h0
  set w := ExecFloat.Binary.toNatBits c with hw
  have vc := val_eq_wordVal hc (by omega)
  -- a finite value above `c` has a word above `w`, below that of `+∞`
  have above : ∀ z : Binary32, Fin32 z → val c < val z →
      w < ExecFloat.Binary.toNatBits z ∧ ExecFloat.Binary.toNatBits z < 0x7f800000 := by
    intro z hz hcz
    obtain ⟨-, z1⟩ := word_pos hz (h0.trans hcz)
    exact ⟨word_lt_of_val hc hz (by omega) (by omega) hcz, z1⟩
  rcases Nat.lt_or_ge (w + 1) 0x7f800000 with hl | hl
  · have fn := fin_of_word hl
    have bn := bits_lt32 (w + 1) (by omega)
    have vn := val_eq_wordVal fn (by rw [bn]; omega)
    rw [bn] at vn
    refine ⟨.inr ⟨fn, ?_⟩, fun z hz hcz => ⟨fn, ?_⟩⟩
    · rw [vn, vc]; exact wordVal_lt (by omega)
    · obtain ⟨a1, a2⟩ := above z hz hcz
      rw [vn, val_eq_wordVal hz (by omega)]
      exact wordVal_le (by omega)
  · refine ⟨.inl ?_, fun z hz hcz => ?_⟩
    · have : w + 1 = 0x7f800000 := by omega
      rw [this]; rfl
    · obtain ⟨a1, a2⟩ := above z hz hcz
      omega

/-- **The previous binary32** before a positive one or `+∞`: its word minus one. -/
theorem prev_spec {c : Binary32} (hc : (Fin32 c ∧ 0 < val c) ∨ c = pinf) :
    Fin32 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) ∧
      0 ≤ val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) ∧
      (Fin32 c → val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) <
        val c) ∧
      ∀ z : Binary32, Fin32 z → (c = pinf ∨ val z < val c) →
        val z ≤ val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary32) := by
  have hw : 0 < ExecFloat.Binary.toNatBits c ∧ ExecFloat.Binary.toNatBits c ≤ 0x7f800000 := by
    rcases hc with ⟨hc, h0⟩ | hc
    · have := word_pos hc h0; omega
    · rw [hc]; decide
  set w := ExecFloat.Binary.toNatBits c with hwd
  have fp := fin_of_word (n := w - 1) (by omega)
  have bp := bits_lt32 (w - 1) (by omega)
  have vp := val_eq_wordVal fp (by rw [bp]; omega)
  rw [bp] at vp
  refine ⟨fp, (val_word_sign _ fp).1 (by rw [bp]; omega), fun hf => ?_, fun z hz hzc => ?_⟩
  · have h0 : 0 < val c := by
      rcases hc with ⟨-, h0⟩ | hc
      · exact h0
      · exact absurd (hc ▸ hf) (by decide)
    obtain ⟨-, w1⟩ := word_pos hf h0
    rw [vp, val_eq_wordVal hf (by omega)]
    exact wordVal_lt (by omega)
  · have hwz := bits32_lt z
    by_cases zs : ExecFloat.Binary.toNatBits z < 2 ^ 31
    · have hzw : ExecFloat.Binary.toNatBits z < w := by
        rcases hzc with hp | hzc
        · have := (fin_iff_word z).1 hz
          rw [hwd, hp, show ExecFloat.Binary.toNatBits pinf = 0x7f800000 by decide]; omega
        · rcases hc with ⟨hc, h0⟩ | hc
          · obtain ⟨-, w1⟩ := word_pos hc h0
            exact word_lt_of_val hz hc zs (by omega) hzc
          · have := (fin_iff_word z).1 hz
            rw [hwd, hc, show ExecFloat.Binary.toNatBits pinf = 0x7f800000 by decide]; omega
      rw [vp, val_eq_wordVal hz zs]
      exact wordVal_le (by omega)
    · exact ((val_word_sign z hz).2.1 (by omega)).trans
        ((val_word_sign _ fp).1 (by rw [bp]; omega))

/-! ## Rounding to nearest and the binary32 around a real -/

/-- Two positive binary32 values differ by at least `2^-24` times the smaller. -/
theorem gap {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (h0 : 0 < a) (hab : a < b) :
    2 ^ (-24 : ℤ) * a ≤ b - a := by
  set E := Int.log 2 a with hE
  have h1 : (2 : ℝ) ^ E ≤ a := Int.zpow_log_le_self (by norm_num) h0
  have h2 : a < (2 : ℝ) ^ (E + 1) := Int.lt_zpow_succ_log_self (by norm_num) a
  obtain ⟨na, hna⟩ := exists_int_of_le ha E (by rwa [abs_of_pos h0])
  obtain ⟨nb, hnb⟩ := exists_int_of_le hb E (by rw [abs_of_pos (h0.trans hab)]; linarith)
  have hp := two_zpow_pos (E - 23)
  have hn : na < nb := by
    rw [hna, hnb] at hab
    exact_mod_cast lt_of_mul_lt_mul_right hab hp.le
  have hn1 : (1 : ℝ) ≤ (nb : ℝ) - na := by
    have : 1 ≤ nb - na := by omega
    exact_mod_cast this
  have e : (2 : ℝ) ^ (-24 : ℤ) * 2 ^ (E + 1) = 2 ^ (E - 23) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; ring
  calc 2 ^ (-24 : ℤ) * a ≤ 2 ^ (-24 : ℤ) * 2 ^ (E + 1) :=
        mul_le_mul_of_nonneg_left h2.le (two_zpow_pos _).le
    _ = 1 * 2 ^ (E - 23) := by rw [e, one_mul]
    _ ≤ ((nb : ℝ) - na) * 2 ^ (E - 23) := mul_le_mul_of_nonneg_right hn1 hp.le
    _ = b - a := by rw [hna, hnb]; ring

/-- **Above `RN(r)`**: when `h` is within `2^-50·h` of `r`, every binary32 above `c = RN(r)` is
above `h`. -/
theorem rn_above {r h : ℝ} {c : Binary32} (hc : Fin32 c) (hcr : val c = Model.roundAt fmt r)
    (c0 : 0 < val c) (hr : |r - h| ≤ 2 ^ (-50 : ℤ) * h) :
    ∀ z : Binary32, Fin32 z → val c < val z → h < val z := by
  intro z hz hcz
  by_contra hzh
  rw [not_lt] at hzh
  have hn := round_nearest (onGrid_val hz) r
  rw [← hcr] at hn
  rw [show (2 : ℝ) ^ (-50 : ℤ) = 1 / 2 ^ 50 by norm_num] at hr
  have hr' := abs_le.1 hr
  -- `r < z`: otherwise `z` is nearer to `r` than `c`
  have hrz : r < val z := by
    by_contra h'
    rw [not_lt] at h'
    rw [abs_of_nonpos (by linarith only [hcz, h']), abs_of_nonpos (by linarith only [h'])] at hn
    linarith only [hn, hcz]
  have hn' := abs_le.1 (hn.trans_eq (abs_of_pos (by linarith only [hrz])))
  have hg := gap (onGrid_val hc) (onGrid_val hz) c0 hcz
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hg
  -- `z - c < 2·2^-50·h` against `z - c ≥ 2^-24·c`, `c > h - 2·2^-50·h`
  linarith only [hn'.1, hr'.1, hg, hzh, c0]

/-- **Below `RN(r)`**: when `h` is within `2^-50·h` of `r`, every binary32 below `c = RN(r)` is
below `h`. -/
theorem rn_below {r h : ℝ} {c : Binary32} (hc : Fin32 c) (hcr : val c = Model.roundAt fmt r)
    (hh0 : 0 < h) (hr : |r - h| ≤ 2 ^ (-50 : ℤ) * h) :
    ∀ z : Binary32, Fin32 z → val z < val c → val z < h := by
  intro z hz hzc
  by_contra hzh
  rw [not_lt] at hzh
  have hn := round_nearest (onGrid_val hz) r
  rw [← hcr] at hn
  rw [show (2 : ℝ) ^ (-50 : ℤ) = 1 / 2 ^ 50 by norm_num] at hr
  have hr' := abs_le.1 hr
  -- `z < r`: otherwise `z` is nearer to `r` than `c`
  have hrz : val z < r := by
    by_contra h'
    rw [not_lt] at h'
    rw [abs_of_nonneg (by linarith only [hzc, h']), abs_of_nonneg (by linarith only [h'])] at hn
    linarith only [hn, hzc]
  have hn' := abs_le.1 (hn.trans_eq (abs_of_neg (by linarith only [hrz])))
  have hg := gap (onGrid_val hz) (onGrid_val hc) (hh0.trans_le hzh) hzc
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hg
  linarith only [hn'.2, hr'.2, hg, hzh, hh0]

end Mathri.F32
