/-
**Ziv's test of the binary64 `asinh_cr`'s fast path**: `log X + c` as `asinh_p0` computes it
(`Mathri.Asinh.lnAddF`), with the bound `e = RN(rh·2^-63)` added to and taken from the low part:

    (h, l) = log2's kernel on X,   rh = h·LH,   t = fma(h, LL, fma(h, LH, -rh))
    m = RN(t + c),   e = RN(rh·2^-63)
    lb = rh + fma(l, LH, m - e),   ub = rh + fma(l, LH, m + e)

As `Mathri.Log.ln_ziv_real`, but for a target `ℓ > 0` that `log X + c` meets only within `2^-68·ℓ`,
and a low part `m` up to `2^-19·ℓ` (`c` is `tl/th`, up to `2^-48`, against `ℓ ≥ 2^-27`): the sum
`rh + A + m` is within `46·2^-69·ℓ` of `ℓ` (`as_ziv_real`). When `lb` and `ub` are the same binary64,
it is `RN(ℓ)` (`asZiv_spec`).
-/
module

public import Mathri.Asinh.F64.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `(lb, ub)` of Ziv's test on `log X + c`. -/
def asZiv (W : L64Words) (X c : Binary64) : Binary64 × Binary64 :=
  let r := l64Ker W X (d64 w1024)
  let q := lnHead r.1
  let m := q.2 + c
  let e := q.1 * d64 wE63
  (q.1 + ExecFloat.Binary.fma r.2 (d64 wLnH) (m - e), q.1 + ExecFloat.Binary.fma r.2 (d64 wLnH) (m + e))

/-- **Ziv's test on real numbers**, for `ℓ > 0`: `rh + d₋ ≤ ℓ ≤ rh + d₊`, where
`d∓ = RN(A + RN(t ∓ e))` and `e = RN(rh·2^-63)`. -/
theorem as_ziv_real {ℓ rh A t e m1 d1 m2 d2 E : ℝ}
    (hS : |rh + A + t - ℓ| ≤ 46 / 2 ^ 69 * ℓ) (hA : |A| ≤ 102 / 100 / 2 ^ 12 * ℓ)
    (ht : |t| ≤ 1 / 2 ^ 19 * ℓ) (hℓ : 1 / 2 ^ 55 ≤ ℓ)
    (he : |e - rh * (1 / 2 ^ 63)| ≤ 1 / 2 ^ 53 * |rh * (1 / 2 ^ 63)| + E)
    (hm1 : |m1 - (t - e)| ≤ 1 / 2 ^ 53 * |t - e| + E) (hd1 : |d1 - (A + m1)| ≤ 1 / 2 ^ 53 * |A + m1| + E)
    (hm2 : |m2 - (t + e)| ≤ 1 / 2 ^ 53 * |t + e| + E) (hd2 : |d2 - (A + m2)| ≤ 1 / 2 ^ 53 * |A + m2| + E)
    (hE' : E ≤ 1 / 2 ^ 1000) :
    rh + d1 ≤ ℓ ∧ ℓ ≤ rh + d2 := by
  have hQ0 : 0 ≤ ℓ := le_trans (by norm_num) hℓ
  have hEQ : E ≤ 1 / 2 ^ 900 * ℓ := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 * (1 / 2 ^ 55) := by norm_num
    nlinarith only [this, hE', hℓ]
  have hrl : |rh - ℓ| ≤ 1 / 2 ^ 11 * ℓ := by
    have h1 := abs_sub (rh + A + t - ℓ) (A + t)
    rw [show rh + A + t - ℓ - (A + t) = rh - ℓ by ring] at h1
    have h2 := abs_add_le A t
    linarith only [h1, h2, hS, hA, ht, hQ0]
  obtain ⟨r1, r2⟩ := abs_le.1 hrl
  have hrp : 0 < rh := by
    have : (0 : ℝ) < ℓ - 1 / 2 ^ 11 * ℓ := by nlinarith only [hℓ]
    linarith only [this, r1]
  have hr63 : |rh * (1 / 2 ^ 63)| = rh * (1 / 2 ^ 63) := abs_of_pos (by positivity)
  rw [hr63] at he
  have he' : |e - rh * (1 / 2 ^ 63)| ≤ 2 / 2 ^ 116 * ℓ + E := by linarith only [he, r2, hQ0]
  have hea : |e| ≤ 3 / 2 ^ 63 * ℓ := by
    have h1 := abs_sub_abs_le_abs_sub e (rh * (1 / 2 ^ 63))
    rw [abs_of_pos (by positivity : 0 < rh * (1 / 2 ^ 63))] at h1
    linarith only [h1, he', hEQ, hQ0, r2]
  have bm1 : |m1 - (t - e)| ≤ 1 / 2 ^ 71 * ℓ := by
    have := abs_sub t e; have : 1 / 2 ^ 53 * |t - e| ≤ 1 / 2 ^ 53 * (|t| + |e|) :=
      mul_le_mul_of_nonneg_left this (by norm_num)
    linarith only [hm1, this, ht, hea, hEQ, hQ0]
  have bm2 : |m2 - (t + e)| ≤ 1 / 2 ^ 71 * ℓ := by
    have := abs_add_le t e; have : 1 / 2 ^ 53 * |t + e| ≤ 1 / 2 ^ 53 * (|t| + |e|) :=
      mul_le_mul_of_nonneg_left this (by norm_num)
    linarith only [hm2, this, ht, hea, hEQ, hQ0]
  have bA1 : |A + m1| ≤ 103 / 100 / 2 ^ 12 * ℓ := by
    have h1 := abs_add_le A m1
    have h2 : |m1| ≤ |t| + |e| + 1 / 2 ^ 71 * ℓ := by
      have k1 := abs_sub_abs_le_abs_sub m1 (t - e); have k2 := abs_sub t e
      linarith only [k1, k2, bm1]
    linarith only [h1, h2, hA, ht, hea, hQ0]
  have bA2 : |A + m2| ≤ 103 / 100 / 2 ^ 12 * ℓ := by
    have h1 := abs_add_le A m2
    have h2 : |m2| ≤ |t| + |e| + 1 / 2 ^ 71 * ℓ := by
      have k1 := abs_sub_abs_le_abs_sub m2 (t + e); have k2 := abs_add_le t e
      linarith only [k1, k2, bm2]
    linarith only [h1, h2, hA, ht, hea, hQ0]
  have bd1 : |d1 - (A + m1)| ≤ 1663 / 100 / 2 ^ 69 * ℓ := by
    have : 1 / 2 ^ 53 * |A + m1| ≤ 1 / 2 ^ 53 * (103 / 100 / 2 ^ 12 * ℓ) :=
      mul_le_mul_of_nonneg_left bA1 (by norm_num)
    linarith only [hd1, this, hEQ, hQ0]
  have bd2 : |d2 - (A + m2)| ≤ 1663 / 100 / 2 ^ 69 * ℓ := by
    have : 1 / 2 ^ 53 * |A + m2| ≤ 1 / 2 ^ 53 * (103 / 100 / 2 ^ 12 * ℓ) :=
      mul_le_mul_of_nonneg_left bA2 (by norm_num)
    linarith only [hd2, this, hEQ, hQ0]
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  obtain ⟨m11, m12⟩ := abs_le.1 bm1
  obtain ⟨m21, m22⟩ := abs_le.1 bm2
  obtain ⟨d11, d12⟩ := abs_le.1 bd1
  obtain ⟨d21, d22⟩ := abs_le.1 bd2
  obtain ⟨e1, e2⟩ := abs_le.1 he'
  constructor
  · linarith only [s1, s2, m11, m12, d11, d12, e1, e2, r1, r2, hEQ, hQ0]
  · linarith only [s1, s2, m21, m22, d21, d22, e1, e2, r1, r2, hEQ, hQ0]

end Mathri.Asinh
