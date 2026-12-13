/-
Binary64 enclosures, the promise of the interval versions `mathri_<func>_in` on binary64 (as
`Mathri.F32.Encl` on binary32): a pair `[lo, hi]` around the real result `v`, `lo` finite or `-∞`,
`hi` finite or `+∞`, with no finite binary64 strictly between them (`Encl`).

- `wordVal`: the value of a nonnegative word, increasing with it (`wordVal_lt`, `val_eq_wordVal`);
- `next_spec`, `prev_spec`: the word plus or minus one is the next or the previous binary64 of a
  positive value;
- `endsF`, `ends_encl`: from `c = RN(h)` and a word `e` whose sign is that of `h - c`, the ends:
  `[c, c]`, `[c, next c]` or `[prev c, c]`, without a branch on the sign; `[MAX, +∞]` when `c` is
  `+∞`.
-/
module

public import Mathri.F64.Scale
public import Mathri.F64.Sign
public import Mathri.F64.Ovf

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `+∞`. -/
def pinf : Binary64 := ExecFloat.Binary.ofNatBits 0x7ff0000000000000

/-- `-∞`. -/
def ninf : Binary64 := ExecFloat.Binary.ofNatBits 0xfff0000000000000

/-- `a < v`, `a` a finite binary64 or `-∞`. -/
def LtR (a : Binary64) (v : ℝ) : Prop := a = ninf ∨ (Fin64 a ∧ val a < v)

/-- `v < a`, `a` a finite binary64 or `+∞`. -/
def GtR (a : Binary64) (v : ℝ) : Prop := a = pinf ∨ (Fin64 a ∧ v < val a)

/-- **The enclosure** of `v`: `lo ≤ v ≤ hi`, `lo` finite or `-∞`, `hi` finite or `+∞`, and no
finite binary64 strictly between `lo` and `hi`. -/
def Encl (lo hi : Binary64) (v : ℝ) : Prop :=
  (lo = ninf ∨ (Fin64 lo ∧ val lo ≤ v)) ∧ (hi = pinf ∨ (Fin64 hi ∧ v ≤ val hi)) ∧
    ∀ z : Binary64, Fin64 z → LtR lo (val z) → GtR hi (val z) → False

theorem pinf_not_fin : ¬ Fin64 pinf := by decide

theorem ninf_not_fin : ¬ Fin64 ninf := by decide

/-- A binary64 value encloses itself. -/
theorem encl_self {c : Binary64} (hc : Fin64 c) : Encl c c (val c) :=
  ⟨.inr ⟨hc, le_rfl⟩, .inr ⟨hc, le_rfl⟩, fun _ _ h1 h2 => by
    rcases h1 with h1 | ⟨-, h1⟩
    · exact absurd (h1 ▸ hc) ninf_not_fin
    rcases h2 with h2 | ⟨-, h2⟩
    · exact absurd (h2 ▸ hc) pinf_not_fin
    exact lt_asymm h1 h2⟩

/-! ## Words -/

/-- The value of a nonnegative finite word. -/
noncomputable def wordVal (a : ℕ) : ℝ :=
  if a < 2 ^ 52 then (a : ℝ) * 2 ^ (-1074 : ℤ) else wordAbs a

set_option maxRecDepth 8000 in
theorem wordVal_lt {a c : ℕ} (h : a < c) : wordVal a < wordVal c := by
  unfold wordVal
  by_cases hc : c < 2 ^ 52
  · rw [ite_eq_left (by omega), ite_eq_left hc]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast h) (two_zpow_pos _)
  · rw [ite_eq_right hc]
    by_cases ha : a < 2 ^ 52
    · rw [ite_eq_left ha]
      have h1 : (a : ℝ) * 2 ^ (-1074 : ℤ) < 2 ^ (-1022 : ℤ) := by
        have : (a : ℝ) < 2 ^ 52 := by exact_mod_cast ha
        calc (a : ℝ) * 2 ^ (-1074 : ℤ) < 2 ^ 52 * 2 ^ (-1074 : ℤ) :=
              mul_lt_mul_of_pos_right this (two_zpow_pos _)
          _ = 2 ^ (-1022 : ℤ) := by
              rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
      have hE : 1 ≤ c / 2 ^ 52 := (Nat.one_le_div_iff (by norm_num)).2 (by omega)
      have h2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ wordAbs c :=
        (zpow_le_zpow_right₀ (by norm_num) (by omega)).trans (wordAbs_bounds c).1
      exact h1.trans_le h2
    · rw [ite_eq_right ha]; exact wordAbs_lt (by omega) h

set_option maxRecDepth 8000 in
theorem wordVal_le {a c : ℕ} (h : a ≤ c) : wordVal a ≤ wordVal c := by
  rcases eq_or_lt_of_le h with h | h
  · rw [h]
  · exact (wordVal_lt h).le

set_option maxRecDepth 8000 in
/-- The value of a nonnegative finite word. -/
theorem val_eq_wordVal {x : Binary64} (hx : Fin64 x) (hs : ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    val x = wordVal (ExecFloat.Binary.toNatBits x) := by
  unfold wordVal
  by_cases hn : ExecFloat.Binary.toNatBits x < 2 ^ 52
  · rw [ite_eq_left hn]
    obtain ⟨-, v⟩ := val_sub_word hn
    rwa [ExecFloat.Binary.ofNatBits_toNatBits] at v
  · rw [ite_eq_right hn, val_word hx (by rw [Nat.mod_eq_of_lt hs]; omega), ite_eq_left hs, one_mul,
      Nat.mod_eq_of_lt hs]

theorem bits_lt64 (n : ℕ) (hn : n < 2 ^ 64) :
    ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits n : Binary64) = n :=
  toNatBits_ofNatBits_lt n hn

/-- The words of the finite values below `+∞`. -/
theorem fin_of_word {n : ℕ} (hn : n < 0x7ff0000000000000) :
    Fin64 (ExecFloat.Binary.ofNatBits n : Binary64) := by
  unfold Fin64
  rw [fin_iff_word64, bits_lt64 n (by omega)]
  omega

/-- A positive finite value has a word below that of `+∞`, without its sign bit. -/
theorem word_pos {c : Binary64} (hc : Fin64 c) (h0 : 0 < val c) :
    0 < ExecFloat.Binary.toNatBits c ∧ ExecFloat.Binary.toNatBits c < 0x7ff0000000000000 := by
  have hs := val_word_sign c hc
  have h63 : ExecFloat.Binary.toNatBits c < 2 ^ 63 := by
    by_contra h; exact absurd (hs.2.1 (by omega)) (not_le.2 h0)
  have hfin := (fin_iff_word64 c).1 hc
  refine ⟨?_, ?_⟩
  · by_contra h
    exact absurd (hs.2.2.2 (by omega)) h0.ne'
  · omega

/-- The value order of nonnegative words is their order. -/
theorem word_lt_of_val {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (sa : ExecFloat.Binary.toNatBits a < 2 ^ 63) (sb : ExecFloat.Binary.toNatBits b < 2 ^ 63)
    (h : val a < val b) : ExecFloat.Binary.toNatBits a < ExecFloat.Binary.toNatBits b := by
  rw [val_eq_wordVal ha sa, val_eq_wordVal hb sb] at h
  by_contra hc
  exact absurd (wordVal_le (not_lt.1 hc)) (not_le.2 h)

theorem pinf_bits : ExecFloat.Binary.toNatBits pinf = 0x7ff0000000000000 := bits_lt64 _ (by norm_num)

/-- **The next binary64** after a positive one: its word plus one, `+∞` after the largest. -/
theorem next_spec {c : Binary64} (hc : Fin64 c) (h0 : 0 < val c) :
    ((ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64) = pinf ∨
      (Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64) ∧
        val c < val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64))) ∧
      ∀ z : Binary64, Fin64 z → val c < val z →
        Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64) ∧
        val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1) : Binary64) ≤ val z := by
  obtain ⟨w0, w1⟩ := word_pos hc h0
  set w := ExecFloat.Binary.toNatBits c with hw
  have vc := val_eq_wordVal hc (by omega)
  have above : ∀ z : Binary64, Fin64 z → val c < val z →
      w < ExecFloat.Binary.toNatBits z ∧ ExecFloat.Binary.toNatBits z < 0x7ff0000000000000 := by
    intro z hz hcz
    obtain ⟨-, z1⟩ := word_pos hz (h0.trans hcz)
    exact ⟨word_lt_of_val hc hz (by omega) (by omega) hcz, z1⟩
  rcases Nat.lt_or_ge (w + 1) 0x7ff0000000000000 with hl | hl
  · have fn := fin_of_word hl
    have bn := bits_lt64 (w + 1) (by omega)
    have vn := val_eq_wordVal fn (by rw [bn]; omega)
    rw [bn] at vn
    refine ⟨.inr ⟨fn, ?_⟩, fun z hz hcz => ⟨fn, ?_⟩⟩
    · rw [vn, vc]; exact wordVal_lt (by omega)
    · obtain ⟨a1, a2⟩ := above z hz hcz
      rw [vn, val_eq_wordVal hz (by omega)]
      exact wordVal_le (by omega)
  · refine ⟨.inl ?_, fun z hz hcz => ?_⟩
    · have : w + 1 = 0x7ff0000000000000 := by omega
      rw [this]; rfl
    · obtain ⟨a1, a2⟩ := above z hz hcz
      omega

/-- **The previous binary64** before a positive one or `+∞`: its word minus one. -/
theorem prev_spec {c : Binary64} (hc : (Fin64 c ∧ 0 < val c) ∨ c = pinf) :
    Fin64 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary64) ∧
      0 ≤ val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary64) ∧
      (Fin64 c → val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary64) <
        val c) ∧
      ∀ z : Binary64, Fin64 z → (c = pinf ∨ val z < val c) →
        val z ≤ val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c - 1) : Binary64) := by
  have hw : 0 < ExecFloat.Binary.toNatBits c ∧
      ExecFloat.Binary.toNatBits c ≤ 0x7ff0000000000000 := by
    rcases hc with ⟨hc, h0⟩ | hc
    · have := word_pos hc h0; omega
    · rw [hc, pinf_bits]; omega
  set w := ExecFloat.Binary.toNatBits c with hwd
  have fp := fin_of_word (n := w - 1) (by omega)
  have bp := bits_lt64 (w - 1) (by omega)
  have vp := val_eq_wordVal fp (by rw [bp]; omega)
  rw [bp] at vp
  refine ⟨fp, (val_word_sign _ fp).1 (by rw [bp]; omega), fun hf => ?_, fun z hz hzc => ?_⟩
  · have h0 : 0 < val c := by
      rcases hc with ⟨-, h0⟩ | hc
      · exact h0
      · exact absurd (hc ▸ hf) pinf_not_fin
    obtain ⟨-, w1⟩ := word_pos hf h0
    rw [vp, val_eq_wordVal hf (by omega)]
    exact wordVal_lt (by omega)
  · have hwz := toNatBits_lt64 z
    by_cases zs : ExecFloat.Binary.toNatBits z < 2 ^ 63
    · have hzw : ExecFloat.Binary.toNatBits z < w := by
        have hzf := (fin_iff_word64 z).1 hz
        rcases hzc with hp | hzc
        · rw [hwd, hp, pinf_bits]; omega
        · rcases hc with ⟨hc, h0⟩ | hc
          · obtain ⟨-, w1⟩ := word_pos hc h0
            exact word_lt_of_val hz hc zs (by omega) hzc
          · rw [hwd, hc, pinf_bits]; omega
      rw [vp, val_eq_wordVal hz zs]
      exact wordVal_le (by omega)
    · exact ((val_word_sign z hz).2.1 (by omega)).trans
        ((val_word_sign _ fp).1 (by rw [bp]; omega))

/-! ## The ends from `RN(h)` and the sign of `h - RN(h)` -/

/-- `e` carries the sign of `r`: zero without its sign bit exactly when `r = 0`, else its sign
bit (a binary64 word, or a two's-complement integer other than `-2^63`). -/
def SignW (e : BitVec 64) (r : ℝ) : Prop :=
  (e &&& 0x7fffffffffffffff#64 = 0 → r = 0) ∧
    (e &&& 0x7fffffffffffffff#64 ≠ 0 → e < 0x8000000000000000#64 → 0 < r) ∧
    (e &&& 0x7fffffffffffffff#64 ≠ 0 → ¬ e < 0x8000000000000000#64 → r < 0)

theorem and_mask (e : BitVec 64) :
    (e &&& 0x7fffffffffffffff#64).toNat = e.toNat % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- A positive factor keeps the sign. -/
theorem signW_mul {e : BitVec 64} {r k : ℝ} (h : SignW e r) (hk : 0 < k) : SignW e (r * k) :=
  ⟨fun a => by rw [h.1 a, zero_mul], fun a b => mul_pos (h.2.1 a b) hk,
    fun a b => mul_neg_of_neg_of_pos (h.2.2 a b) hk⟩

/-- The word of a finite nonzero `δ` carries the sign of `r` when `δ` does. -/
theorem signW_of_val {δ : Binary64} {r : ℝ} (fδ : Fin64 δ) (h0 : val δ ≠ 0)
    (hp : 0 < val δ → 0 < r) (hn : val δ < 0 → r < 0) :
    SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ)) r := by
  have hw := toNatBits_lt64 δ
  have hs := val_word_sign δ fδ
  have ht : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ)).toNat = ExecFloat.Binary.toNatBits δ := by
    rw [BitVec.toNat_ofNat]; omega
  have hm := and_mask (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits δ))
  rw [ht] at hm
  refine ⟨fun h => ?_, fun _ h => ?_, fun _ h => ?_⟩
  · have : ExecFloat.Binary.toNatBits δ % 2 ^ 63 = 0 := by rw [← hm, h]; rfl
    exact absurd (hs.2.2.2 this) h0
  · rw [BitVec.lt_def, ht] at h
    exact hp (lt_of_le_of_ne (hs.1 (by simpa using h)) (Ne.symm h0))
  · rw [BitVec.lt_def, ht] at h
    exact hn (lt_of_le_of_ne (hs.2.1 (by simp at h; omega)) h0)

/-- An integer `|D| < 2^63` carries the sign of `r` when `D` does. -/
theorem signW_of_int {D : ℤ} {r : ℝ} (hD : |D| < 2 ^ 63) (h0 : D = 0 → r = 0)
    (hp : 0 < D → 0 < r) (hn : D < 0 → r < 0) : SignW (D : BitVec 64) r := by
  have hm := and_mask (D : BitVec 64)
  have hD' := abs_lt.1 hD
  have ht : ((D : BitVec 64).toNat : ℤ) = D % 2 ^ 64 := by
    rw [BitVec.toNat_intCast]; rw [Int.toNat_of_nonneg (by omega)]
  refine ⟨fun h => h0 ?_, fun h1 h => hp ?_, fun h1 h => hn ?_⟩
  · have : (D : BitVec 64).toNat % 2 ^ 63 = 0 := by rw [← hm, h]; rfl
    omega
  · rw [BitVec.lt_def] at h
    have h1' : (D : BitVec 64).toNat % 2 ^ 63 ≠ 0 := by
      intro h'; apply h1; apply BitVec.eq_of_toNat_eq; rw [hm, h']; rfl
    have : (D : BitVec 64).toNat < 2 ^ 63 := by simpa using h
    omega
  · rw [BitVec.lt_def] at h
    have h1' : (D : BitVec 64).toNat % 2 ^ 63 ≠ 0 := by
      intro h'; apply h1; apply BitVec.eq_of_toNat_eq; rw [hm, h']; rfl
    have : 2 ^ 63 ≤ (D : BitVec 64).toNat := by simp at h; omega
    omega

/-- The ends around `c` from the sign word `e` of `h - c`: the word of `c` minus `dn` and plus
`nz - dn`, `nz = 1` for a nonzero `e`, `dn = 1` for a negative one; `[MAX, +∞]` at `+∞`. -/
def endsF (c : Binary64) (e : BitVec 64) : Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat < (0x7ff0000000000000#64).toNat then
    (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) -
        ((((e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) + (e >>> 63)) >>> 1).toNat,
      ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) +
        ((((e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) -
          ((((e &&& 0x7fffffffffffffff#64) + 0x7fffffffffffffff#64) >>> 63) + (e >>> 63)) >>> 1)).toNat)
  else (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c) - 1#64).toNat, c)

/-- The steps: `0, 0` for a zero `e`, `0, 1` for a positive one, `1, 0` for a negative one. -/
theorem steps (e a : BitVec 64) (ha : a.toNat = e.toNat % 2 ^ 63) :
    let nz := (a + 0x7fffffffffffffff#64) >>> 63
    let dn := (nz + (e >>> 63)) >>> 1
    (a = 0 → dn = 0 ∧ nz - dn = 0) ∧
    (a ≠ 0 → e < 0x8000000000000000#64 → dn = 0 ∧ nz - dn = 1) ∧
    (a ≠ 0 → ¬ e < 0x8000000000000000#64 → dn = 1 ∧ nz - dn = 0) := by
  intro nz dn
  refine ⟨fun h => ⟨?_, ?_⟩, fun h hw => ⟨?_, ?_⟩, fun h hw => ⟨?_, ?_⟩⟩ <;>
    simp only [nz, dn] at * <;> bv_omega

theorem word_add_one {w : ℕ} (hw : w < 2 ^ 63) : (BitVec.ofNat 64 w + 1).toNat = w + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]; omega

theorem word_sub_one {w : ℕ} (h0 : 0 < w) (hw : w < 2 ^ 64) :
    (BitVec.ofNat 64 w - 1).toNat = w - 1 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, show (1 : BitVec 64).toNat = 1 from rfl]; omega

set_option maxRecDepth 8000 in
/-- **The ends enclose `h`**: from a positive finite `c = RN(h)` and the sign word of `h - c`, or
from `c = +∞` above the largest finite value. -/
theorem ends_encl {c : Binary64} {e : BitVec 64} {h : ℝ}
    (hc : (Fin64 c ∧ 0 < val c ∧ val c = Model.roundAt fmt h ∧ SignW e (h - val c)) ∨
      (c = pinf ∧ (Model.posMaxFinite fmt).toReal ≤ h)) :
    Encl (endsF c e).1 (endsF c e).2 h := by
  rcases hc with ⟨fc, c0, vc, se⟩ | ⟨rfl, hm⟩
  swap
  · -- `[MAX, +∞]`
    unfold endsF
    rw [ite_eq_right (by rw [pinf_bits]; decide)]
    obtain ⟨fp, -, -, hp⟩ := prev_spec (c := pinf) (.inr rfl)
    have e1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits pinf) - 1#64).toNat =
        ExecFloat.Binary.toNatBits pinf - 1 := by rw [pinf_bits]; decide
    rw [e1]
    refine ⟨.inr ⟨fp, ((le_abs_self _).trans (abs_val_le_max fp)).trans hm⟩, .inl rfl,
      fun z hz h1 _ => ?_⟩
    rcases h1 with h1 | ⟨-, h1⟩
    · exact absurd (h1 ▸ fp) ninf_not_fin
    exact absurd (hp z hz (.inl rfl)) (not_le.2 h1)
  obtain ⟨w0, w1⟩ := word_pos fc c0
  have hwc : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)).toNat =
      ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; omega
  unfold endsF
  rw [ite_eq_left (by rw [hwc]; exact w1)]
  obtain ⟨s0, sp, sn⟩ := steps e _ (and_mask e)
  have hcb : ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c) = c :=
    ExecFloat.Binary.ofNatBits_toNatBits c
  have hn := round_nearest (onGrid_val fc) h
  rw [← vc] at hn
  by_cases ha : e &&& 0x7fffffffffffffff#64 = 0
  · obtain ⟨d0, d1⟩ := s0 ha
    have hz := se.1 ha
    rw [d1, d0, sub_zero, add_zero, hwc, hcb]
    have : h = val c := by linarith only [hz]
    rw [this]; exact encl_self fc
  by_cases hp : e < 0x8000000000000000#64
  · obtain ⟨d0, d1⟩ := sp ha hp
    have hpos := se.2.1 ha hp
    rw [d1, d0, sub_zero, hwc, hcb, word_add_one (by omega)]
    obtain ⟨nx, nz⟩ := next_spec fc c0
    refine ⟨.inr ⟨fc, by linarith only [hpos]⟩, ?_, fun z hz h1 h2 => ?_⟩
    · rcases nx with nx | ⟨fn, cn⟩
      · exact .inl nx
      refine .inr ⟨fn, le_of_not_gt fun hlt => ?_⟩
      -- the next value would be nearer to `h` than `c`
      have hg := round_nearest (onGrid_val fn) h
      rw [← vc, abs_of_neg (by linarith only [hpos]), abs_of_neg (by linarith only [hlt])] at hg
      linarith only [hg, cn]
    · rcases h1 with h1 | ⟨-, h1⟩
      · exact absurd (h1 ▸ fc) ninf_not_fin
      obtain ⟨fn, nle⟩ := nz z hz h1
      rcases h2 with h2 | ⟨-, h2⟩
      · exact absurd (h2 ▸ fn) pinf_not_fin
      exact absurd nle (not_le.2 h2)
  · obtain ⟨d0, d1⟩ := sn ha hp
    have hneg := se.2.2 ha hp
    rw [d1, d0, add_zero, hwc, hcb, word_sub_one w0 (by omega)]
    obtain ⟨fp, -, plt, pall⟩ := prev_spec (.inl ⟨fc, c0⟩)
    refine ⟨.inr ⟨fp, le_of_not_gt fun hlt => ?_⟩, .inr ⟨fc, by linarith only [hneg]⟩,
      fun z hz h1 h2 => ?_⟩
    · -- the previous value would be nearer to `h` than `c`
      have hg := round_nearest (onGrid_val fp) h
      rw [← vc, abs_of_pos (by linarith only [hneg]), abs_of_pos (by linarith only [hlt])] at hg
      linarith only [hg, plt fc]
    · rcases h1 with h1 | ⟨-, h1⟩
      · exact absurd (h1 ▸ fp) ninf_not_fin
      rcases h2 with h2 | ⟨-, h2⟩
      · exact absurd (h2 ▸ fc) pinf_not_fin
      exact absurd (pall z hz (.inr h2)) (not_le.2 h1)

end Mathri.F64
