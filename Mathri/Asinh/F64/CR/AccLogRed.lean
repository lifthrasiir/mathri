/-
The reduction of `v = V/2^376 ∈ [1, 32)` in the accurate path of the binary64 `asinh_cr`
(`Mathri.Asinh.asLogV`).

The word `asWv V` is `v` truncated to 53 bits, and `log2`'s reduction of that word
(`Mathri.Log2.l2_red_word`) gives `q = k + 1024` and the index `j`. Truncation keeps `v/2^k` in the
`j`-th interval: the ends of the intervals are binary64 numbers, and `v` lies between the word and
the next one (`asRed_spec`). `Z = V·2^(1029 - q)` is `z·2^381` exactly.
-/
module

public import Mathri.Asinh.F64.CR.Acc
public import Mathri.Log2.Table
public import Mathri.Log2.Red

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- Adding `d` to the exponent field multiplies by `2^d`. -/
private theorem wordAbs_add_exp (a d : ℕ) : wordAbs (a + d * 2 ^ 52) = wordAbs a * 2 ^ (d : ℤ) := by
  unfold wordAbs
  rw [show (a + d * 2 ^ 52) % 2 ^ 52 = a % 2 ^ 52 by omega,
    show (a + d * 2 ^ 52) / 2 ^ 52 = a / 2 ^ 52 + d by omega, mul_assoc, ← zpow_add₀ (by norm_num)]
  congr 2; push_cast; ring

/-- The words `2^52 … 2^53` are worth `n·2^-1074`. -/
private theorem wordAbs_low {n : ℕ} (h1 : 2 ^ 52 ≤ n) (h2 : n ≤ 2 ^ 53) :
    wordAbs n = n * 2 ^ (-1074 : ℤ) := by
  unfold wordAbs
  rcases Nat.lt_or_ge n (2 ^ 53) with h | h
  · rw [show n / 2 ^ 52 = 1 by omega, show 2 ^ 52 + n % 2 ^ 52 = n by omega]; norm_num
  · rw [show n = 2 ^ 53 by omega]; norm_num

/-- `wordAbs` is monotone. -/
private theorem wordAbs_le {a c : ℕ} (ha : 2 ^ 52 ≤ a) (h : a ≤ c) : wordAbs a ≤ wordAbs c := by
  rcases Nat.lt_or_ge a c with h' | h'
  · exact (wordAbs_lt ha h').le
  · rw [show a = c by omega]

private theorem asPow381 {k : ℕ} (hk : k ≤ 5) : (2 : ℝ) ^ 381 = 2 ^ 376 * 2 ^ k * 2 ^ (5 - k) := by
  rw [← pow_add, ← pow_add, show 376 + k + (5 - k) = 381 by omega]

/-- **The reduction of `v`**: `q = k + 1024 ∈ [1024, 1029]`, `j < 128`, and `z = v/2^k` in the
`j`-th interval, with `Z = z·2^381`. -/
theorem asRed_spec {V : ℕ} (hV0 : 2 ^ 376 ≤ V) (hV1 : V < 2 ^ 381) :
    1024 ≤ asQ V ∧ asQ V ≤ 1029 ∧ asJ V < 128 ∧
      ∃ z : ℝ, (zLo (asJ V) : ℝ) ≤ z ∧ z ≤ zHi (asJ V) ∧
        z * 2 ^ ((asQ V : ℤ) - 1024) = (V : ℝ) / 2 ^ 376 ∧
        ((V * 2 ^ (1029 - asQ V) : ℕ) : ℝ) = z * 2 ^ 381 := by
  -- the exponent `ev` and `N = ⌊V/2^(324 + ev)⌋ ∈ [2^52, 2^53)`
  have hW : V / 2 ^ 320 ≠ 0 := by
    have : 2 ^ 56 ≤ V / 2 ^ 320 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]; calc 2 ^ 56 * 2 ^ 320 = 2 ^ 376 := by norm_num
        _ ≤ V := hV0
    omega
  set L := Nat.log2 (V / 2 ^ 320) with hLd
  have hL1 : 2 ^ L ≤ V / 2 ^ 320 := Nat.log2_self_le hW
  have hL2 : V / 2 ^ 320 < 2 ^ (L + 1) := Nat.lt_log2_self
  have hL56 : 56 ≤ L := (Nat.le_log2 hW).2 (by
    rw [Nat.le_div_iff_mul_le (by positivity)]; calc 2 ^ 56 * 2 ^ 320 = 2 ^ 376 := by norm_num
      _ ≤ V := hV0)
  have hL60 : L < 61 := (Nat.log2_lt hW).2 (by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]; calc V < 2 ^ 381 := hV1
      _ = 2 ^ 61 * 2 ^ 320 := by norm_num)
  have hev : asEv V = L - 56 := rfl
  set ev := L - 56 with hevd
  have hev4 : ev ≤ 4 := by omega
  have hVlo : 2 ^ (376 + ev) ≤ V := by
    have h := (Nat.le_div_iff_mul_le (by positivity)).1 hL1
    rw [← pow_add] at h
    calc 2 ^ (376 + ev) = 2 ^ (L + 320) := by congr 1; omega
      _ ≤ V := h
  have hVhi : V < 2 ^ (377 + ev) := by
    have h := (Nat.div_lt_iff_lt_mul (by positivity)).1 hL2
    rw [← pow_add] at h
    calc V < 2 ^ (L + 1 + 320) := h
      _ = 2 ^ (377 + ev) := by congr 1; omega
  set N := V / 2 ^ (324 + ev) with hNd
  have hN1 : 2 ^ 52 ≤ N := by
    rw [hNd, Nat.le_div_iff_mul_le (by positivity), ← pow_add]
    calc 2 ^ (52 + (324 + ev)) = 2 ^ (376 + ev) := by congr 1; omega
      _ ≤ V := hVlo
  have hN2 : N < 2 ^ 53 := by
    rw [hNd, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    calc V < 2 ^ (377 + ev) := hVhi
      _ = 2 ^ (53 + (324 + ev)) := by congr 1; omega
  have hNV1 : N * 2 ^ (324 + ev) ≤ V := Nat.div_mul_le_self _ _
  have hNV2 : V < (N + 1) * 2 ^ (324 + ev) := by
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hWv : asWv V = N + (1022 + ev) * 2 ^ 52 := by unfold asWv; rw [hev]
  -- `v` between the word and the next one
  have hpe : (2 : ℝ) ^ (324 + ev) / 2 ^ 376 = 2 ^ ((1022 + ev : ℕ) : ℤ) * 2 ^ (-1074 : ℤ) := by
    rw [← zpow_add₀ (by norm_num), ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (by norm_num)]
    congr 1; push_cast; ring
  have hpe' : (2 : ℝ) ^ (-1074 : ℤ) * (2 ^ ((1022 + ev : ℕ) : ℤ) * 2 ^ 376) = 2 ^ (324 + ev) := by
    rw [← zpow_natCast (2 : ℝ) 376, ← zpow_natCast (2 : ℝ) (324 + ev), ← zpow_add₀ (by norm_num),
      ← zpow_add₀ (by norm_num)]
    congr 1; push_cast; ring
  have hv1 : wordAbs (asWv V) ≤ (V : ℝ) / 2 ^ 376 := by
    rw [hWv, wordAbs_add_exp, wordAbs_low hN1 hN2.le, le_div_iff₀ (by positivity)]
    have : (N : ℝ) * 2 ^ (324 + ev) ≤ V := by exact_mod_cast hNV1
    calc (N : ℝ) * 2 ^ (-1074 : ℤ) * 2 ^ ((1022 + ev : ℕ) : ℤ) * 2 ^ 376
        = N * 2 ^ (324 + ev) := by rw [mul_assoc, mul_assoc, hpe']
      _ ≤ V := this
  have hv2 : (V : ℝ) / 2 ^ 376 < wordAbs (asWv V + 1) := by
    rw [hWv, show N + (1022 + ev) * 2 ^ 52 + 1 = (N + 1) + (1022 + ev) * 2 ^ 52 by ring,
      wordAbs_add_exp, wordAbs_low (by omega) (by omega), div_lt_iff₀ (by positivity)]
    have : (V : ℝ) < (N + 1) * 2 ^ (324 + ev) := by exact_mod_cast hNV2
    calc (V : ℝ) < (N + 1) * 2 ^ (324 + ev) := this
      _ = ((N + 1 : ℕ) : ℝ) * 2 ^ (-1074 : ℤ) * 2 ^ ((1022 + ev : ℕ) : ℤ) * 2 ^ 376 := by
          rw [mul_assoc, mul_assoc, hpe']; push_cast; ring
  -- `log2`'s reduction of the word
  have hWlt : asWv V < 2047 * 2 ^ 52 := by rw [hWv]; omega
  obtain ⟨q, j, zw, hq1, hq2, hj, hz1, hz2, -, hjj, hzw, hzx⟩ := l2_red_word (asWv V) hWlt
  obtain ⟨-, bj, bz⟩ := l2_bits (asWv V) hWlt
  rw [hjj] at bj; rw [hzw] at bz
  have hQ : asQ V = q := Nat.div_eq_of_lt_le hq1 hq2
  have hJ : asJ V = j := by unfold asJ; rw [bj]; omega
  have hq1024 : 1024 ≤ q := by rw [hWv] at hq2; omega
  have hq1029 : q ≤ 1029 := by rw [hWv] at hq1; omega
  rw [hQ, hJ]
  refine ⟨hq1024, hq1029, hj, (V : ℝ) / 2 ^ 376 / 2 ^ ((q : ℤ) - 1024), ?_, ?_, ?_, ?_⟩
  · -- `zLo j ≤ wordAbs zw ≤ z`
    have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
    have h1 : (zLo j : ℝ) ≤ wordAbs zw := by
      unfold zLo; rw [← wordAbs_eq]; exact wordAbs_le (by unfold wOff; omega) hz1
    refine h1.trans ?_
    rw [le_div_iff₀ (by positivity), hzx]; exact hv1
  · -- `z < wordAbs (zw + 1) ≤ zHi j`
    have h1 : wordAbs (zw + 1) ≤ (zHi j : ℝ) := by
      unfold zHi; rw [← wordAbs_eq]; exact wordAbs_le (by unfold wOff at hz1; omega) (by omega)
    have h2 : asWv V + 1 = (zw + 1) + (q - 1024) * 2 ^ 52 := by
      unfold wOff at bz; omega
    rw [h2, wordAbs_add_exp, show (((q - 1024 : ℕ) : ℤ)) = (q : ℤ) - 1024 by omega] at hv2
    refine le_trans (le_of_lt ?_) h1
    rw [div_lt_iff₀ (by positivity)]; exact hv2
  · exact div_mul_cancel₀ _ (by positivity)
  · have hk : q - 1024 ≤ 5 := by omega
    rw [show 1029 - q = 5 - (q - 1024) by omega, asPow381 hk]
    have e : (2 : ℝ) ^ ((q : ℤ) - 1024) = 2 ^ (q - 1024) := by
      rw [show ((q : ℤ) - 1024) = ((q - 1024 : ℕ) : ℤ) by omega, zpow_natCast]
    rw [e]
    push_cast
    field_simp

end Mathri.Asinh
