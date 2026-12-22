/-
The bit-trick seed of the `rsqrt` tiers, for any format whose fraction has `f ≥ 23` bits and whose
exponent bias is `β` with `2·Mt + 1 = 3β` (binary32: `f = 23`, `β = 127`, `Mt = 190`; binary64:
`f = 52`, `β = 1023`, `Mt = 1534`). For a normal `x` with the word `ws = E·2^f + m`, the word
`seedM - ⌊ws/2⌋`, `seedM = Mt·2^f + 3630127·2^(f-23)`, is a `y0` with `x·y0²` in `[0.932, 1.07]`
(`seed_u0`), that is `y0` is within 3.5 % of `1/√x`. The word is piecewise linear in the
mantissa, in three pieces (the exponent of `x` even, below or above the carry, and odd); on each,
`x·y0²` is a cubic in the mantissa, bounded by `nlinarith`.
-/
module

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace Mathri.Rsqrt

/-- The value of the normal word `E·2^f + m` with the bias `β`. -/
noncomputable def normVal (f β E m : ℕ) : ℝ := ((2 ^ f + m : ℕ) : ℝ) * 2 ^ ((E : ℤ) - β - f)

/-- The magic constant of the seed. -/
def seedMagic (f Mt : ℕ) : ℕ := Mt * 2 ^ f + 3630127 * 2 ^ (f - 23)

private theorem cub0_hi (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 0.8656) :
    (1 + t) * (1 + (3630127 / 8388608 - t / 2) + 1 / 2 ^ 24) ^ 2 / 2 ≤ (107 / 100 : ℝ) := by
  nlinarith [sq_nonneg (t - 0.2885), mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (t - 0.5)]

private theorem cub0_lo (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 0.8656) :
    (233 / 250 : ℝ) ≤ (1 + t) * (1 + (3630127 / 8388608 - t / 2)) ^ 2 / 2 := by
  nlinarith [sq_nonneg (t - 0.2885), mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (t - 0.5),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h1)]

private theorem cub1_hi (t : ℝ) (h0 : 0.8654 ≤ t) (h1 : t ≤ 1) :
    (1 + t) * (1 + (12018735 / 8388608 - t / 2) + 1 / 2 ^ 24) ^ 2 / 8 ≤ (107 / 100 : ℝ) := by
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

private theorem cub1_lo (t : ℝ) (h0 : 0.8654 ≤ t) (h1 : t ≤ 1) :
    (233 / 250 : ℝ) ≤ (1 + t) * (1 + (12018735 / 8388608 - t / 2)) ^ 2 / 8 := by
  nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)]

private theorem cub2_hi (t : ℝ) (_h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (1 + t) * (1 + (7824431 / 8388608 - t / 2) + 1 / 2 ^ 24) ^ 2 / 4 ≤ (107 / 100 : ℝ) := by
  nlinarith [sq_nonneg (t - 0.6218), mul_nonneg _h0 (sub_nonneg.2 h1), sq_nonneg (t - 0.5)]

private theorem cub2_lo (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (233 / 250 : ℝ) ≤ (1 + t) * (1 + (7824431 / 8388608 - t / 2)) ^ 2 / 4 := by
  nlinarith [sq_nonneg (t - 0.6218), mul_nonneg h0 (sub_nonneg.2 h1), sq_nonneg (t - 0.5),
    mul_nonneg (mul_nonneg h0 (sub_nonneg.2 h1)) (sub_nonneg.2 h1)]

/-- The value of a normal word, from its mantissa `1 + m/2^f`. -/
private theorem normVal_eq (f β E m : ℕ) :
    normVal f β E m = (1 + (m : ℝ) / 2 ^ f) * 2 ^ ((E : ℤ) - β) := by
  unfold normVal
  have h : (2 : ℝ) ^ ((E : ℤ) - β - f) = 2 ^ ((E : ℤ) - β) / 2 ^ f := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast]
  rw [h]; push_cast; field_simp

/-- `x·y0²` as a polynomial: the two words, the exponent `E + 2E' - 3β`. -/
private theorem u0_eq (f β E m E' F : ℕ) :
    normVal f β E m * normVal f β E' F ^ 2 =
      (1 + (m : ℝ) / 2 ^ f) * (1 + (F : ℝ) / 2 ^ f) ^ 2 * 2 ^ ((E : ℤ) + 2 * E' - 3 * β) := by
  rw [normVal_eq, normVal_eq]
  have h3 : (2 : ℝ) ^ ((E : ℤ) + 2 * E' - 3 * β) =
      2 ^ ((E : ℤ) - β) * (2 ^ ((E' : ℤ) - β)) ^ 2 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  rw [h3]; ring

/-- Monotony in the fraction: `G` between `Glo` and `Glo + δ`. -/
private theorem mono_G {T G Glo d δ : ℝ} (hT : 0 ≤ T) (hd : 0 < d) (hGlo0 : 0 ≤ 1 + Glo)
    (h1 : Glo ≤ G) (h2 : G ≤ Glo + δ) :
    (1 + T) * (1 + Glo) ^ 2 / d ≤ (1 + T) * (1 + G) ^ 2 / d ∧
      (1 + T) * (1 + G) ^ 2 / d ≤ (1 + T) * (1 + Glo + δ) ^ 2 / d := by
  have hG0 : 0 ≤ 1 + G := by linarith only [hGlo0, h1]
  constructor
  · apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hGlo0 (by linarith only [h1]) 2)
      (by linarith only [hT])
  · apply div_le_div_of_nonneg_right _ hd.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG0 (by linarith only [h2]) 2)
      (by linarith only [hT])

/-- One piece: `F = B - m/2` (rounded), `t = m/2^f` in `[tl, th]`, the cubic bounds of the piece. -/
private theorem seg_final {f m F B : ℕ} {d tl th : ℝ} (hf : 23 ≤ f) (hd : 0 < d)
    (hBt : (B : ℝ) / 2 ^ f - th / 2 ≥ -1) (h : 2 * F + m = 2 * B + m % 2)
    (htl : tl ≤ (m : ℝ) / 2 ^ f) (hth : (m : ℝ) / 2 ^ f ≤ th) (htl0 : 0 ≤ tl)
    (hlo : ∀ t : ℝ, tl ≤ t → t ≤ th →
      (233 / 250 : ℝ) ≤ (1 + t) * (1 + ((B : ℝ) / 2 ^ f - t / 2)) ^ 2 / d)
    (hhi : ∀ t : ℝ, tl ≤ t → t ≤ th →
      (1 + t) * (1 + ((B : ℝ) / 2 ^ f - t / 2) + 1 / 2 ^ 24) ^ 2 / d ≤ (107 / 100 : ℝ)) :
    (233 / 250 : ℝ) ≤ (1 + (m : ℝ) / 2 ^ f) * (1 + (F : ℝ) / 2 ^ f) ^ 2 / d ∧
      (1 + (m : ℝ) / 2 ^ f) * (1 + (F : ℝ) / 2 ^ f) ^ 2 / d ≤ (107 / 100 : ℝ) := by
  have hr : (2 : ℝ) * F + m = 2 * B + ((m % 2 : ℕ) : ℝ) := by exact_mod_cast h
  have hmod0 : (0 : ℝ) ≤ ((m % 2 : ℕ) : ℝ) := by positivity
  have hmod1 : ((m % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (by omega : m % 2 ≤ 1)
  have hP : (0 : ℝ) < 2 ^ f := by positivity
  have hP23 : (2 : ℝ) ^ 24 ≤ 2 * 2 ^ f := by
    calc (2 : ℝ) ^ 24 = 2 * 2 ^ 23 := by norm_num
      _ ≤ 2 * 2 ^ f := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hf) (by norm_num)
  set t : ℝ := (m : ℝ) / 2 ^ f with ht
  have h1 : (F : ℝ) / 2 ^ f = (B : ℝ) / 2 ^ f - t / 2 + ((m % 2 : ℕ) : ℝ) / (2 * 2 ^ f) := by
    rw [ht]; field_simp; linarith only [hr]
  have h0' : 0 ≤ ((m % 2 : ℕ) : ℝ) / (2 * 2 ^ f) := by positivity
  have hG1 : (B : ℝ) / 2 ^ f - t / 2 ≤ (F : ℝ) / 2 ^ f := by linarith only [h1, h0']
  have hG2 : (F : ℝ) / 2 ^ f ≤ (B : ℝ) / 2 ^ f - t / 2 + 1 / 2 ^ 24 := by
    have h2 : ((m % 2 : ℕ) : ℝ) / (2 * 2 ^ f) ≤ 1 / 2 ^ 24 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [hmod1, hP23, hmod0]
    linarith only [h1, h2]
  have hT0 : 0 ≤ t := htl0.trans htl
  have := mono_G (T := t) (G := (F : ℝ) / 2 ^ f) (Glo := (B : ℝ) / 2 ^ f - t / 2) (d := d)
    (δ := 1 / 2 ^ 24) hT0 hd (by linarith only [hBt, hth]) hG1 hG2
  exact ⟨(hlo t htl hth).trans this.1, this.2.trans (hhi t htl hth)⟩

/-- The words of the seed, the exponent of `x` even and `m/2 ≤ 3630127K` (no carry). -/
private theorem nat_even0 (N K Mt a m : ℕ) (_hN : N = 8388608 * K) (haM : a + 1 ≤ Mt)
    (hc : m / 2 ≤ 3630127 * K) :
    Mt * N + 3630127 * K - (2 * a * N + m) / 2 = (3630127 * K - m / 2) + (Mt - a) * N := by
  have e1 : 2 * a * N = 2 * (a * N) := by ring
  have e2 : (Mt - a) * N = Mt * N - a * N := Nat.sub_mul _ _ _
  have e3 : a * N ≤ Mt * N := Nat.mul_le_mul_right _ (by omega)
  rw [e1, e2]; omega

/-- The same with the carry, `3630127K < m/2`. -/
private theorem nat_even1 (N K Mt a m : ℕ) (hN : N = 8388608 * K) (haM : a + 1 < Mt)
    (hm : m < N) (hc : 3630127 * K < m / 2) :
    Mt * N + 3630127 * K - (2 * a * N + m) / 2 =
      (N + 3630127 * K - m / 2) + (Mt - (a + 1)) * N := by
  have e1 : 2 * a * N = 2 * (a * N) := by ring
  have e2 : (Mt - (a + 1)) * N = Mt * N - (a + 1) * N := Nat.sub_mul _ _ _
  have e3 : (a + 1) * N ≤ Mt * N := Nat.mul_le_mul_right _ (by omega)
  have e4 : (a + 1) * N = a * N + N := by ring
  rw [e1, e2]; omega

/-- The same, the exponent of `x` odd. -/
private theorem nat_odd (N K Mt a m : ℕ) (hN : N = 8388608 * K) (haM : a + 1 < Mt) (hm : m < N) :
    Mt * N + 3630127 * K - ((2 * a + 1) * N + m) / 2 =
      (4194304 * K + 3630127 * K - m / 2) + (Mt - (a + 1)) * N := by
  have e1 : (2 * a + 1) * N = 2 * (a * N) + N := by ring
  have e2 : (Mt - (a + 1)) * N = Mt * N - (a + 1) * N := Nat.sub_mul _ _ _
  have e3 : (a + 1) * N ≤ Mt * N := Nat.mul_le_mul_right _ (by omega)
  have e4 : (a + 1) * N = a * N + N := by ring
  rw [e1, e2]; omega

/-- A word `r + q·N` with `r < N`. -/
private theorem div_mod_word (q r N : ℕ) (hr : r < N) : (r + q * N) / N = q ∧ (r + q * N) % N = r
    := by
  have hN : 0 < N := by omega
  constructor
  · rw [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hr, zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- The seed word of a normal word: `x·y0²` is in `[0.932, 1.07]`, and the exponent of `y0` is
in range. -/
theorem seed_u0 (f β Mt : ℕ) (hf : 23 ≤ f) (hMt : 2 * Mt + 1 = 3 * β) (hβ : 5 ≤ β) (E m : ℕ)
    (hE1 : 1 ≤ E) (hE2 : E ≤ 2 * β) (hm : m < 2 ^ f) :
    1 ≤ (seedMagic f Mt - (E * 2 ^ f + m) / 2) / 2 ^ f ∧
    (seedMagic f Mt - (E * 2 ^ f + m) / 2) / 2 ^ f ≤ 2 * β ∧
    (233 / 250 : ℝ) ≤ normVal f β E m * normVal f β ((seedMagic f Mt - (E * 2 ^ f + m) / 2) / 2 ^ f)
      ((seedMagic f Mt - (E * 2 ^ f + m) / 2) % 2 ^ f) ^ 2 ∧
    normVal f β E m * normVal f β ((seedMagic f Mt - (E * 2 ^ f + m) / 2) / 2 ^ f)
      ((seedMagic f Mt - (E * 2 ^ f + m) / 2) % 2 ^ f) ^ 2 ≤ (107 / 100 : ℝ) := by
  obtain ⟨K, hKN, hK1⟩ : ∃ K : ℕ, 2 ^ f = 8388608 * K ∧ 1 ≤ K := by
    refine ⟨2 ^ (f - 23), ?_, Nat.one_le_two_pow⟩
    rw [show (8388608 : ℕ) = 2 ^ 23 by norm_num, ← pow_add]; congr 1; omega
  have hMagic : seedMagic f Mt = Mt * (2 ^ f) + 3630127 * K := by
    unfold seedMagic
    have : 2 ^ (f - 23) = K := by
      have h2 : 2 ^ f = 2 ^ 23 * 2 ^ (f - 23) := by rw [← pow_add]; congr 1; omega
      rw [hKN] at h2
      omega
    rw [this]
  have hNr : (2 : ℝ) ^ f = 8388608 * (K : ℝ) := by exact_mod_cast hKN
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hT0 : (0 : ℝ) ≤ (m : ℝ) / 2 ^ f := by positivity
  have hT1 : (m : ℝ) / 2 ^ f ≤ 1 := by
    rw [div_le_one (by positivity)]; exact_mod_cast hm.le
  have hBr : ∀ B : ℕ, B = 3630127 * K → (B : ℝ) / 2 ^ f = 3630127 / 8388608 := by
    intro B hB
    rw [hNr, hB]; push_cast; field_simp
  have hBr2 : ∀ B : ℕ, B = 8388608 * K + 3630127 * K → (B : ℝ) / 2 ^ f = 12018735 / 8388608 := by
    intro B hB
    rw [hNr, hB]; push_cast; field_simp; ring
  have hBr3 : ∀ B : ℕ, B = 4194304 * K + 3630127 * K → (B : ℝ) / 2 ^ f = 7824431 / 8388608 := by
    intro B hB
    rw [hNr, hB]; push_cast; field_simp; ring
  rw [hMagic, u0_eq]
  rcases Nat.even_or_odd' E with ⟨a, rfl | rfl⟩
  · by_cases hq : m / 2 ≤ 3630127 * K
    · -- the exponent of `x` is even, no carry
      have hw := nat_even0 (2 ^ f) K Mt a m hKN (by omega) hq
      have hr : 3630127 * K - m / 2 < 2 ^ f := by omega
      obtain ⟨hd, hmd⟩ := div_mod_word (Mt - a) _ _ hr
      rw [hw, hd, hmd]
      refine ⟨by omega, by omega, ?_⟩
      have hK : ((2 * a : ℕ) : ℤ) + 2 * ((Mt - a : ℕ) : ℤ) - 3 * β = -1 := by
        push_cast [Nat.cast_sub (show a ≤ Mt by omega)]; omega
      have hmm : (m : ℝ) ≤ 7260255 * K := by
        have : m ≤ 7260255 * K := by omega
        exact_mod_cast this
      have hB := hBr (3630127 * K) rfl
      have hfin := seg_final (f := f) (m := m) (F := 3630127 * K - m / 2) (B := 3630127 * K) (d
          := 2)
        (tl := 0) (th := 0.8656) hf (by norm_num) (by rw [hB]; norm_num) (by omega) (by positivity)
        (by rw [div_le_iff₀ (by positivity), hNr]; nlinarith only [hmm, hKr]) le_rfl
        (fun t h0 h1 => by rw [hB]; exact cub0_lo t h0 h1)
        (fun t h0 h1 => by rw [hB]; exact cub0_hi t h0 h1)
      rw [hK, show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num, mul_one_div]
      exact hfin
    · -- the exponent of `x` is even, carry
      have hw := nat_even1 (2 ^ f) K Mt a m hKN (by omega) hm (by omega)
      have hr : 8388608 * K + 3630127 * K - m / 2 < 2 ^ f := by omega
      have hw' : (2 ^ f + 3630127 * K - m / 2) = 8388608 * K + 3630127 * K - m / 2 := by omega
      rw [hw'] at hw
      obtain ⟨hd, hmd⟩ := div_mod_word (Mt - (a + 1)) _ _ hr
      rw [hw, hd, hmd]
      refine ⟨by omega, by omega, ?_⟩
      have hK : ((2 * a : ℕ) : ℤ) + 2 * ((Mt - (a + 1) : ℕ) : ℤ) - 3 * β = -3 := by
        push_cast [Nat.cast_sub (show a + 1 ≤ Mt by omega)]; omega
      have hmm : (7260254 : ℝ) * K ≤ m := by
        have : 7260254 * K ≤ m := by omega
        exact_mod_cast this
      have hB := hBr2 (8388608 * K + 3630127 * K) rfl
      have hfin := seg_final (f := f) (m := m) (F := 8388608 * K + 3630127 * K - m / 2)
        (B := 8388608 * K + 3630127 * K) (d := 8) (tl := 0.8654) (th := 1) hf (by norm_num)
        (by rw [hB]; norm_num) (by omega)
        (by rw [le_div_iff₀ (by positivity), hNr]; nlinarith only [hmm, hKr]) hT1 (by norm_num)
        (fun t h0 h1 => by rw [hB]; exact cub1_lo t h0 h1)
        (fun t h0 h1 => by rw [hB]; exact cub1_hi t h0 h1)
      rw [hK, show (2 : ℝ) ^ (-3 : ℤ) = 1 / 8 by norm_num, mul_one_div]
      exact hfin
  · -- the exponent of `x` is odd
    have hw := nat_odd (2 ^ f) K Mt a m hKN (by omega) hm
    have hr : 4194304 * K + 3630127 * K - m / 2 < 2 ^ f := by omega
    obtain ⟨hd, hmd⟩ := div_mod_word (Mt - (a + 1)) _ _ hr
    rw [hw, hd, hmd]
    refine ⟨by omega, by omega, ?_⟩
    have hK : ((2 * a + 1 : ℕ) : ℤ) + 2 * ((Mt - (a + 1) : ℕ) : ℤ) - 3 * β = -2 := by
      push_cast [Nat.cast_sub (show a + 1 ≤ Mt by omega)]; omega
    have hB := hBr3 (4194304 * K + 3630127 * K) rfl
    have hfin := seg_final (f := f) (m := m) (F := 4194304 * K + 3630127 * K - m / 2)
      (B := 4194304 * K + 3630127 * K) (d := 4) (tl := 0) (th := 1) hf (by norm_num)
      (by rw [hB]; norm_num) (by omega) (by positivity) hT1 le_rfl
      (fun t h0 h1 => by rw [hB]; exact cub2_lo t h0 h1)
      (fun t h0 h1 => by rw [hB]; exact cub2_hi t h0 h1)
    rw [hK, show (2 : ℝ) ^ (-2 : ℤ) = 1 / 4 by norm_num, mul_one_div]
    exact hfin

end Mathri.Rsqrt
