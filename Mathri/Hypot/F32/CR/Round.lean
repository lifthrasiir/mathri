/-
Binary32 rounding near a grid point, and through the word of a binary64.

`round32_eq`: a real within half a step `2^c` of `K·2^c` rounds to it, `K·2^c` a binary32 value at
the bottom of its binade or above (or `c = -149`, where every step is `2^-149`); at the bottom of a
binade the step below is half as large, so there the real must not be a quarter step below.

For a positive normal binary64 `r = n·2^e` (`2^52 ≤ n < 2^53`) at least `2^-126`, the binary32
values around it are the multiples of `2^(e+29)`, and the midpoints between them are the `n` with
`n mod 2^29 = 2^28`:

- `round_fast`: when `n mod 2^29` is not within 2 of `2^28`, everything within `7/4·2^-53·r` of `r`
  rounds as `r` does;
- `round_up`, `round_down`: when it is, `m` the midpoint `(⌊n/2^29⌋·2^29 + 2^28)·2^e`, everything
  within that distance of `r` and above `m` rounds as `m + 2^e` does, and below `m` as `m - 2^e`.
-/
module

import Mathri.F64.Scale
public import Mathri.F32.EFT
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Hypot.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A binary32 value is an integer multiple of `2^-149`. -/
theorem F32_onGrid_int {v : ℝ} (h : F32.OnGrid v) : ∃ n : ℤ, v = n * 2 ^ (-149 : ℤ) := by
  obtain ⟨m, e, rfl, -, he⟩ := h
  refine ⟨m * 2 ^ (e + 149).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2; omega

/-- Two integers within less than one of each other are equal. -/
private theorem int_eq_of_close {n K : ℤ} {g : ℝ} (hg : 0 < g) (h : |(n : ℝ) * g - K * g| < g) : n = K := by
  rw [← sub_mul, abs_mul, abs_of_pos hg] at h
  have h1 : |((n - K : ℤ) : ℝ)| < 1 := by push_cast; nlinarith only [h, hg]
  rw [← Int.cast_abs] at h1
  have : |n - K| < 1 := by exact_mod_cast h1
  have := abs_lt.1 this
  omega

/-- **Rounding near a grid point.** -/
theorem round32_eq {c K : ℤ} {z : ℝ} (hc : -149 ≤ c) (hK0 : 0 ≤ K) (hK1 : K ≤ 2 ^ 24)
    (hK : c = -149 ∨ 2 ^ 23 ≤ K) (hz : |z - K * 2 ^ c| < 2 ^ c / 2)
    (hlow : c = -149 ∨ 2 ^ 23 < K ∨ K * 2 ^ c - 2 ^ c / 4 < z) :
    Model.roundAt F32.fmt z = K * 2 ^ c := by
  have hg := F32.two_zpow_pos c
  set g : ℝ := 2 ^ c with hgdef
  set R := Model.roundAt F32.fmt z with hR
  have hGg : F32.OnGrid ((K : ℝ) * g) :=
    F32.onGrid_of_int_le K c (by rw [abs_of_nonneg hK0]; exact hK1) hc
  have hn := F32.round_nearest hGg z
  rw [← hR] at hn
  -- `R` is within `g` of `K·g`
  have hRG : |R - K * g| < g := by
    have : |R - K * g| ≤ |R - z| + |z - K * g| := by
      calc |R - K * g| = |(R - z) + (z - K * g)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_sub_comm (K * g) z] at hn
    linarith only [this, hn, hz]
  have hRgrid : F32.OnGrid R := F32.onGrid_roundAt z
  by_cases hc' : c = -149
  · -- every step is `2^-149`
    obtain ⟨n, hn'⟩ := F32_onGrid_int hRgrid
    rw [show (-149 : ℤ) = c from hc'.symm] at hn'
    rw [hn'] at hRG ⊢
    rw [int_eq_of_close hg hRG]
  replace hK := hK.resolve_left hc'
  by_cases hRb : (2 : ℝ) ^ (c + 23) ≤ |R|
  · obtain ⟨n, hn'⟩ := F32.exists_int_of_le hRgrid (c + 23) hRb
    rw [show c + 23 - 23 = c by ring] at hn'
    rw [hn'] at hRG ⊢
    rw [int_eq_of_close hg hRG]
  · exfalso
    push Not at hRb
    have hKg : (2 : ℝ) ^ (c + 23) ≤ K * g := by
      rw [zpow_add₀ (by norm_num), hgdef, mul_comm]
      exact mul_le_mul_of_nonneg_right (show (2 : ℝ) ^ 23 ≤ K by exact_mod_cast hK) hg.le
    have hRlo := (abs_lt.1 hRG).1
    -- so `K = 2^23`, and `z` is not a quarter step below
    have hK' : ¬ 2 ^ 23 < K := by
      intro hK2
      have : (2 : ℝ) ^ (c + 23) + g ≤ K * g := by
        rw [zpow_add₀ (by norm_num), hgdef]
        have h' : (2 : ℝ) ^ 23 + 1 ≤ K := by exact_mod_cast hK2
        have := mul_le_mul_of_nonneg_right h' hg.le
        linarith only [this]
      have := le_abs_self R
      linarith only [hRlo, hRb, this, ‹(2 : ℝ) ^ (c + 23) + g ≤ K * g›]
    have hzl : K * g - g / 4 < z := by
      rcases hlow with h | h | h
      · exact absurd h hc'
      · exact absurd h hK'
      · exact h
    -- `R ≥ 2z - K·g > K·g - g/2`
    have hR2 : K * g - g / 2 < R := by
      have := (abs_le.1 hn).1
      rcases le_or_gt (K * g) z with hzK | hzK
      · rw [abs_of_nonpos (by linarith only [hzK])] at this
        linarith only [this, hzK, hg]
      · rw [abs_of_pos (by linarith only [hzK])] at this
        linarith only [this, hzl]
    have hR0 : 0 < R := by
      have : (2 : ℝ) ^ (c + 23) = 2 ^ 23 * g := by
        rw [zpow_add₀ (by norm_num), hgdef, mul_comm]; norm_num
      linarith only [hR2, hKg, this, hg]
    -- `R` is a multiple of `g/2` strictly between `K·g - g/2` and `2^(c+23) ≤ K·g`
    have hR22 : (2 : ℝ) ^ (c + 22) ≤ |R| := by
      rw [abs_of_pos hR0]
      have : (2 : ℝ) ^ (c + 23) = 2 * 2 ^ (c + 22) := by
        rw [show c + 23 = (c + 22) + 1 by ring, zpow_add_one₀ (by norm_num)]; ring
      have h22 : g / 2 ≤ 2 ^ (c + 22) := by
        rw [hgdef, show c + 22 = c + 22 by rfl, zpow_add₀ (by norm_num)]
        nlinarith only [hg]
      linarith only [hR2, hKg, this, h22]
    obtain ⟨n, hn'⟩ := F32.exists_int_of_le hRgrid (c + 22) hR22
    have hg2 : (2 : ℝ) ^ (c + 22 - 23) = g / 2 := by
      rw [show c + 22 - 23 = c - 1 by ring, zpow_sub_one₀ (by norm_num)]; ring
    rw [hg2] at hn'
    have hKe : (K : ℝ) * g = 2 ^ (c + 23) := by
      have : K = 2 ^ 23 := by omega
      rw [this, zpow_add₀ (by norm_num), hgdef]; push_cast; ring
    rw [hn', hKe] at hR2
    rw [hn'] at hRb
    -- `2^24 - 1 < n < 2^24`
    have e : (2 : ℝ) ^ (c + 23) = 2 ^ 24 * (g / 2) := by
      rw [zpow_add₀ (by norm_num), hgdef]; ring
    rw [e] at hR2 hRb
    have hg' : 0 < g / 2 := by linarith only [hg]
    have h1 : ((2 : ℤ) ^ 24 - 1 : ℝ) < n := by
      have : ((2 : ℝ) ^ 24 - 1) * (g / 2) < n * (g / 2) := by linarith only [hR2]
      exact_mod_cast lt_of_mul_lt_mul_right this hg'.le
    have h2 : (n : ℝ) < (2 : ℤ) ^ 24 := by
      have : n * (g / 2) < (2 : ℝ) ^ 24 * (g / 2) := by
        have := abs_lt.1 hRb
        linarith only [this.2]
      exact_mod_cast lt_of_mul_lt_mul_right this hg'.le
    have h1' : (2 : ℤ) ^ 24 - 1 < n := by exact_mod_cast h1
    have h2' : n < (2 : ℤ) ^ 24 := by exact_mod_cast h2
    omega

/-- Below a binary32 midpoint, in the step of `K·2^c` (`c = e + 29`). -/
private theorem round_K {K e : ℤ} {z : ℝ} (hK : 2 ^ 23 ≤ K) (hK1 : K < 2 ^ 24) (he : -178 ≤ e)
    (hlo : -(2 ^ 27 * 2 ^ e) < z - K * 2 ^ (e + 29)) (hhi : z - K * 2 ^ (e + 29) < 2 ^ 28 * 2 ^ e) :
    Model.roundAt F32.fmt z = K * 2 ^ (e + 29) := by
  have hp := F32.two_zpow_pos e
  have hc : (2 : ℝ) ^ (e + 29) = 2 ^ 29 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; ring
  refine round32_eq (by omega) (by omega) (by omega) (.inr hK) ?_ (.inr (.inr ?_))
  · rw [abs_lt, hc]; rw [hc] at hlo hhi; constructor <;> linarith only [hlo, hhi, hp]
  · rw [hc] at hlo ⊢; linarith only [hlo]

/-- Above a binary32 midpoint, in the step of `(K + 1)·2^c` (`c = e + 29`). -/
private theorem round_K1 {K e : ℤ} {z : ℝ} (hK : 2 ^ 23 ≤ K) (hK1 : K < 2 ^ 24) (he : -178 ≤ e)
    (hlo : -(2 ^ 28 * 2 ^ e) < z - (K + 1) * 2 ^ (e + 29))
    (hhi : z - (K + 1) * 2 ^ (e + 29) < 2 ^ 28 * 2 ^ e) :
    Model.roundAt F32.fmt z = (K + 1 : ℤ) * 2 ^ (e + 29) := by
  have hc : (2 : ℝ) ^ (e + 29) = 2 ^ 29 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; ring
  refine round32_eq (by omega) (by omega) (by omega) (.inr (by omega)) ?_ (.inr (.inl (by omega)))
  · push_cast; rw [abs_lt, hc]; rw [hc] at hlo hhi; constructor <;> linarith only [hlo, hhi]

set_option maxRecDepth 8000 in
/-- The word of a positive binary64 value at least `2^-126`: `r = n·2^e`, `n = 2^52 + (w mod 2^52)`,
`e = ⌊w/2^52⌋ - 1075 ≥ -178`. -/
theorem word_normal {r : Binary64} (fr : F64.Fin64 r) (hr : (2 : ℝ) ^ (-126 : ℤ) ≤ F64.val r) :
    ExecFloat.Binary.toNatBits r < 2 ^ 63 ∧ 897 ≤ ExecFloat.Binary.toNatBits r / 2 ^ 52 ∧
      F64.val r = ((2 ^ 52 + ExecFloat.Binary.toNatBits r % 2 ^ 52 : ℕ) : ℝ) *
        2 ^ (((ExecFloat.Binary.toNatBits r / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  set w := ExecFloat.Binary.toNatBits r with hw
  have hpos : 0 < F64.val r := lt_of_lt_of_le (F64.two_zpow_pos _) hr
  have h52 : 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra h
    have := F64.abs_val_lt_of_word (x := r) (by omega)
    rw [abs_of_pos hpos] at this
    have : (2 : ℝ) ^ (-126 : ℤ) < 2 ^ (-1022 : ℤ) := lt_of_le_of_lt hr this
    exact absurd this (not_lt.2 (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hs : w < 2 ^ 63 := by
    by_contra h
    have := (F64.sign_word fr h52).2 (by omega)
    linarith only [this, hpos]
  have hv := F64.val_word fr h52
  rw [← hw, ite_eq_left hs, one_mul, Nat.mod_eq_of_lt hs] at hv
  rw [Nat.mod_eq_of_lt hs] at h52
  refine ⟨hs, ?_, hv⟩
  by_contra hE
  have hb := (F64.wordAbs_bounds w).2
  rw [← hv] at hb
  have : (2 : ℝ) ^ (((w / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-126 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact lt_irrefl _ (lt_of_le_of_lt hr (lt_of_lt_of_le hb this))

/-- A normal word: finite, with its value. -/
theorem word_val {v : ℕ} (hv : v < 2 ^ 63) (hE : 1 ≤ v / 2 ^ 52) (hE' : v / 2 ^ 52 ≤ 2046) :
    F64.Fin64 (ExecFloat.Binary.ofNatBits v : Binary64) ∧
      F64.val (ExecFloat.Binary.ofNatBits v : Binary64) =
        ((2 ^ 52 + v % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((v / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  have hb := F64.toNatBits_ofNatBits_lt v (by omega)
  have hf : F64.Fin64 (ExecFloat.Binary.ofNatBits v : Binary64) := by
    unfold F64.Fin64; rw [F64.fin_iff_word64, hb]; omega
  refine ⟨hf, ?_⟩
  rw [F64.val_word hf (by rw [hb]; omega), hb, ite_eq_left hv, one_mul, Nat.mod_eq_of_lt hv]
  rfl

/-- The step and position of a normal word: `n = K·2^29 + L`. -/
private theorem word_split (w : ℕ) :
    ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) =
      (((2 ^ 52 + w % 2 ^ 52) / 2 ^ 29 : ℕ) : ℝ) * 2 ^ 29 + ((w % 2 ^ 29 : ℕ) : ℝ) := by
  have : 2 ^ 52 + w % 2 ^ 52 = (2 ^ 52 + w % 2 ^ 52) / 2 ^ 29 * 2 ^ 29 + w % 2 ^ 29 := by omega
  have h := congrArg (fun k : ℕ => (k : ℝ)) this
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h ⊢
  exact h

/-- **The fast path.** -/
theorem round_fast {r : Binary64} (fr : F64.Fin64 r) (hr : (2 : ℝ) ^ (-126 : ℤ) ≤ F64.val r)
    {h : ℝ} (hh : |h - F64.val r| ≤ 7 / 4 * 2 ^ (-53 : ℤ) * F64.val r)
    (ht : ¬ (2 ^ 28 - 2 ≤ ExecFloat.Binary.toNatBits r % 2 ^ 29 ∧
      ExecFloat.Binary.toNatBits r % 2 ^ 29 ≤ 2 ^ 28 + 2)) :
    Model.roundAt F32.fmt h = Model.roundAt F32.fmt (F64.val r) := by
  obtain ⟨hs, hE, hv⟩ := word_normal fr hr
  set w := ExecFloat.Binary.toNatBits r
  set e : ℤ := ((w / 2 ^ 52 : ℕ) : ℤ) - 1075 with he
  set K : ℤ := (((2 ^ 52 + w % 2 ^ 52) / 2 ^ 29 : ℕ) : ℤ) with hK
  set L : ℤ := ((w % 2 ^ 29 : ℕ) : ℤ) with hL
  have hK0 : 2 ^ 23 ≤ K := by omega
  have hK1 : K < 2 ^ 24 := by omega
  have hL0 : 0 ≤ L := by omega
  have hL1 : L < 2 ^ 29 := by omega
  have he0 : -178 ≤ e := by omega
  have hp := F64.two_zpow_pos e
  have hq : (2 : ℝ) ^ (e + 29) = 2 ^ 29 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; ring
  have hval : F64.val r = K * 2 ^ (e + 29) + L * 2 ^ e := by
    rw [hv, word_split, hq, hK, hL, Int.cast_natCast, Int.cast_natCast]; ring
  -- `|h - r| < 7/4·2^e`
  have hn : F64.val r < 2 ^ 53 * 2 ^ e := by
    rw [hval, hq]
    have : (K : ℝ) * 2 ^ 29 + L < 2 ^ 53 := by
      have : K * 2 ^ 29 + L < 2 ^ 53 := by omega
      exact_mod_cast this
    nlinarith only [this, hp]
  have hδ : |h - F64.val r| < 7 / 4 * 2 ^ e := by
    have e53 : (2 : ℝ) ^ (-53 : ℤ) * 2 ^ 53 = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    have : 7 / 4 * 2 ^ (-53 : ℤ) * F64.val r < 7 / 4 * 2 ^ e := by
      have h53 := F64.two_zpow_pos (-53)
      have := mul_lt_mul_of_pos_left hn h53
      nlinarith only [this, e53, hp]
    exact lt_of_le_of_lt hh this
  have hL' : L ≤ 2 ^ 28 - 3 ∨ 2 ^ 28 + 3 ≤ L := by omega
  -- every `z` within `7/4·2^e` of `r` rounds the same way
  have key : ∀ z : ℝ, |z - F64.val r| < 7 / 4 * 2 ^ e → Model.roundAt F32.fmt z =
      if L ≤ 2 ^ 28 - 3 then (K : ℝ) * 2 ^ (e + 29) else (K + 1 : ℤ) * 2 ^ (e + 29) := by
    intro z hz
    have hz' := abs_lt.1 hz
    rcases hL' with hl | hl
    · rw [ite_eq_left hl]
      have : (L : ℝ) ≤ 2 ^ 28 - 3 := by exact_mod_cast hl
      refine round_K hK0 hK1 he0 ?_ ?_
      · nlinarith only [hz'.1, hval, hp, (show (0 : ℝ) ≤ L by exact_mod_cast hL0)]
      · rw [hq] at hval ⊢; nlinarith only [hz'.2, hval, hp, this]
    · rw [ite_eq_right (show ¬ L ≤ 2 ^ 28 - 3 by omega)]
      have h1 : (2 : ℝ) ^ 28 + 3 ≤ L := by exact_mod_cast hl
      have h2 : (L : ℝ) ≤ 2 ^ 29 - 1 := by exact_mod_cast (show L ≤ 2 ^ 29 - 1 by omega)
      refine round_K1 hK0 hK1 he0 ?_ ?_
      · rw [hq] at hval ⊢; nlinarith only [hz'.1, hval, hp, h1]
      · rw [hq] at hval ⊢; nlinarith only [hz'.2, hval, hp, h2]
  rw [key h hδ, key (F64.val r) (by rw [sub_self, abs_zero]; positivity)]

/-- The midpoint word of `r`, the one with `2^28` as its low 29 bits. -/
def midWord (r : Binary64) : ℕ := ExecFloat.Binary.toNatBits r / 2 ^ 29 * 2 ^ 29 + 2 ^ 28

/-- **The slow path**: around the midpoint `m`, the words just above and below it. -/
theorem round_mid {r : Binary64} (fr : F64.Fin64 r) (hr : (2 : ℝ) ^ (-126 : ℤ) ≤ F64.val r)
    {h : ℝ} (hh : |h - F64.val r| ≤ 7 / 4 * 2 ^ (-53 : ℤ) * F64.val r)
    (ht : 2 ^ 28 - 2 ≤ ExecFloat.Binary.toNatBits r % 2 ^ 29 ∧
      ExecFloat.Binary.toNatBits r % 2 ^ 29 ≤ 2 ^ 28 + 2) :
    F64.Fin64 (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) ∧
    F64.Fin64 (ExecFloat.Binary.ofNatBits (midWord r + 1) : Binary64) ∧
    F64.Fin64 (ExecFloat.Binary.ofNatBits (midWord r - 1) : Binary64) ∧
    (∃ j f : ℤ, F64.val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) = j * 2 ^ f ∧
      0 < j ∧ j < 2 ^ 25 ∧ -150 ≤ f) ∧
    0 < F64.val (ExecFloat.Binary.ofNatBits (midWord r + 1) : Binary64) ∧
    0 < F64.val (ExecFloat.Binary.ofNatBits (midWord r - 1) : Binary64) ∧
    |F64.val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) - F64.val r| ≤
      2 * 2 ^ (-52 : ℤ) * F64.val r ∧
    (F64.val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) < h →
      Model.roundAt F32.fmt h =
        Model.roundAt F32.fmt (F64.val (ExecFloat.Binary.ofNatBits (midWord r + 1) : Binary64))) ∧
    (h < F64.val (ExecFloat.Binary.ofNatBits (midWord r) : Binary64) →
      Model.roundAt F32.fmt h =
        Model.roundAt F32.fmt (F64.val (ExecFloat.Binary.ofNatBits (midWord r - 1) : Binary64))) := by
  obtain ⟨hs, hE, hv⟩ := word_normal fr hr
  have hE' : ExecFloat.Binary.toNatBits r / 2 ^ 52 ≤ 2046 := by
    have := (F64.fin_iff_word64 r).1 fr; omega
  unfold midWord
  set w := ExecFloat.Binary.toNatBits r
  set e : ℤ := ((w / 2 ^ 52 : ℕ) : ℤ) - 1075 with he
  set K : ℤ := (((2 ^ 52 + w % 2 ^ 52) / 2 ^ 29 : ℕ) : ℤ) with hK
  set L : ℤ := ((w % 2 ^ 29 : ℕ) : ℤ) with hL
  have hK0 : 2 ^ 23 ≤ K := by omega
  have hK1 : K < 2 ^ 24 := by omega
  have hL2 : 2 ^ 28 - 2 ≤ L ∧ L ≤ 2 ^ 28 + 2 := by omega
  have he0 : -178 ≤ e := by omega
  have hp := F64.two_zpow_pos e
  have hq : (2 : ℝ) ^ (e + 29) = 2 ^ 29 * 2 ^ e := by rw [zpow_add₀ (by norm_num)]; ring
  have hval : F64.val r = (K * 2 ^ 29 + L) * 2 ^ e := by
    rw [hv, word_split, hK, hL, Int.cast_natCast, Int.cast_natCast]
  -- the three words
  have wm := word_val (v := w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28) (by omega) (by omega) (by omega)
  have wp := word_val (v := w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 + 1) (by omega) (by omega) (by omega)
  have wn := word_val (v := w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 - 1) (by omega) (by omega) (by omega)
  have eE : ∀ k : ℕ, k ≤ 2 ^ 28 + 1 → 2 ^ 28 - 1 ≤ k →
      (((w / 2 ^ 29 * 2 ^ 29 + k) / 2 ^ 52 : ℕ) : ℤ) - 1075 = e := fun k h1 h2 => by
    rw [he]; congr 2; omega
  have eF : ∀ k : ℕ, k ≤ 2 ^ 28 + 1 → 2 ^ 28 - 1 ≤ k →
      (((2 ^ 52 + (w / 2 ^ 29 * 2 ^ 29 + k) % 2 ^ 52) : ℕ) : ℝ) = K * 2 ^ 29 + k := fun k h1 h2 => by
    have : 2 ^ 52 + (w / 2 ^ 29 * 2 ^ 29 + k) % 2 ^ 52 =
        (2 ^ 52 + w % 2 ^ 52) / 2 ^ 29 * 2 ^ 29 + k := by omega
    rw [this, hK, Int.cast_natCast]; push_cast; ring
  have vm : F64.val (ExecFloat.Binary.ofNatBits (w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28) : Binary64) =
      (K * 2 ^ 29 + 2 ^ 28) * 2 ^ e := by
    rw [wm.2, eE (2 ^ 28) (by norm_num) (by norm_num), eF (2 ^ 28) (by norm_num) (by norm_num)]
    push_cast; ring
  have vp : F64.val (ExecFloat.Binary.ofNatBits (w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 + 1) : Binary64) =
      (K * 2 ^ 29 + 2 ^ 28 + 1) * 2 ^ e := by
    rw [wp.2, show w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 + 1 = w / 2 ^ 29 * 2 ^ 29 + (2 ^ 28 + 1) by ring,
      eE (2 ^ 28 + 1) (by norm_num) (by norm_num), eF (2 ^ 28 + 1) (by norm_num) (by norm_num)]
    push_cast; ring
  have vn : F64.val (ExecFloat.Binary.ofNatBits (w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 - 1) : Binary64) =
      (K * 2 ^ 29 + 2 ^ 28 - 1) * 2 ^ e := by
    rw [wn.2, show w / 2 ^ 29 * 2 ^ 29 + 2 ^ 28 - 1 = w / 2 ^ 29 * 2 ^ 29 + (2 ^ 28 - 1) by omega,
      eE (2 ^ 28 - 1) (by norm_num) (by norm_num), eF (2 ^ 28 - 1) (by norm_num) (by norm_num)]
    push_cast; ring
  -- distances
  have hL2' : (2 : ℝ) ^ 28 - 2 ≤ L ∧ (L : ℝ) ≤ 2 ^ 28 + 2 :=
    ⟨by exact_mod_cast hL2.1, by exact_mod_cast hL2.2⟩
  have hn : F64.val r < 2 ^ 53 * 2 ^ e := by
    rw [hval]
    have : (K : ℝ) * 2 ^ 29 + L < 2 ^ 53 := by
      have : K * 2 ^ 29 + L < 2 ^ 53 := by omega
      exact_mod_cast this
    nlinarith only [this, hp]
  have hn' : 2 ^ 52 * 2 ^ e ≤ F64.val r := by
    rw [hval]
    have : (2 : ℝ) ^ 52 ≤ K * 2 ^ 29 + L := by
      have : 2 ^ 52 ≤ K * 2 ^ 29 + L := by omega
      exact_mod_cast this
    nlinarith only [this, hp]
  have e53 : (2 : ℝ) ^ (-53 : ℤ) * 2 ^ 53 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have e52 : (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
  have hδ : |h - F64.val r| < 7 / 4 * 2 ^ e := by
    have h53 := F64.two_zpow_pos (-53)
    have := mul_lt_mul_of_pos_left hn h53
    have : 7 / 4 * 2 ^ (-53 : ℤ) * F64.val r < 7 / 4 * 2 ^ e := by nlinarith only [this, e53, hp]
    exact lt_of_le_of_lt hh this
  have hδ' := abs_lt.1 hδ
  have hK' : (2 : ℝ) ^ 23 ≤ K := by exact_mod_cast hK0
  refine ⟨wm.1, wp.1, wn.1, ⟨2 * K + 1, e + 28, ?_, by omega, by omega, by omega⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vm, zpow_add₀ (by norm_num)]; push_cast; ring
  · rw [vp]; exact mul_pos (by linarith only [hK']) hp
  · rw [vn]; exact mul_pos (by linarith only [hK']) hp
  · rw [vm, hval, show ((K : ℝ) * 2 ^ 29 + 2 ^ 28) * 2 ^ e - (K * 2 ^ 29 + L) * 2 ^ e =
      (2 ^ 28 - L) * 2 ^ e by ring, abs_mul, abs_of_pos hp]
    have h1 : |(2 : ℝ) ^ 28 - L| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [hL2']
    have h52 := F64.two_zpow_pos (-52)
    have : 2 * 2 ^ e ≤ 2 * 2 ^ (-52 : ℤ) * F64.val r := by
      have := mul_le_mul_of_nonneg_left hn' h52.le
      nlinarith only [this, e52, hp]
    rw [← hval]
    calc |(2 : ℝ) ^ 28 - L| * 2 ^ e ≤ 2 * 2 ^ e := mul_le_mul_of_nonneg_right h1 hp.le
      _ ≤ _ := this
  · intro hup
    rw [vm] at hup
    rw [round_K1 hK0 hK1 he0 (z := h) ?_ ?_, round_K1 hK0 hK1 he0 ?_ ?_]
    · rw [vp, hq]; nlinarith only [hp]
    · rw [vp, hq]; nlinarith only [hp]
    · rw [hq]; nlinarith only [hup, hp]
    · rw [hq]; rw [hval] at hδ'; nlinarith only [hδ'.2, hL2'.2, hp]
  · intro hdn
    rw [vm] at hdn
    rw [round_K hK0 hK1 he0 (z := h) ?_ ?_, round_K hK0 hK1 he0 ?_ ?_]
    · rw [vn, hq]; nlinarith only [hp]
    · rw [vn, hq]; nlinarith only [hp]
    · rw [hq]; rw [hval] at hδ'; nlinarith only [hδ'.1, hL2'.1, hp]
    · rw [hq]; nlinarith only [hdn, hp]

end Mathri.Hypot.F32
