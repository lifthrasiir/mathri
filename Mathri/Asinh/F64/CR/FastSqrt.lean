/-
The square root of the fast paths of the binary64 correctly rounded `asinh` and `acosh`: `√S` as `r + rl`
from a double-double `sh + sl` of `S`, with one square root and one division,

    r  = √sh,  i = 0.5/r
    rl = (fma(-r, r, sh) + sl)·i            ≈ (S - r²)/(2r), a Newton step

`r + rl` is within `2^-100·√S` of `√S` (`fsSqrt_spec`), when `sh` is within `2.02·2^-53·S` of `S` and
`sh + sl` within `2^-102·S`.
-/
module

public import Mathri.Log.F64.CR.FastErr
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `1/2`. -/
def wHalf64 : Nat := 0x3fe0000000000000

/-- `r = √sh`. -/
def fsR (sh : Binary64) : Binary64 := ExecFloat.Binary.sqrt sh

/-- `rl`. -/
def fsRl (sh sl : Binary64) : Binary64 :=
  (ExecFloat.Binary.fma (-fsR sh) (fsR sh) sh + sl) * (d64 wHalf64 / fsR sh)

/-- `r` against `q = √S`. -/
private theorem root_real {q s s1 r : ℝ} (hq : 1 / 2 ^ 30 ≤ q) (hs1 : 0 ≤ s1) (hs : s1 * s1 = s)
    (h : |s - q * q| ≤ 202 / 100 / 2 ^ 53 * (q * q)) (hr : Rnd r s1) :
    |r - q| ≤ 203 / 100 / 2 ^ 53 * q ∧ 99 / 100 * q ≤ r ∧ r ≤ 101 / 100 * q := by
  have hq0 : 0 < q := by linarith only [hq]
  have k1 : |s1 - q| ≤ 202 / 100 / 2 ^ 53 * q := by
    have e : |s - q * q| = |s1 - q| * (s1 + q) := by
      rw [← hs, show s1 * s1 - q * q = (s1 - q) * (s1 + q) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ s1 + q by linarith only [hs1, hq0])]
    rw [e] at h
    have h2 := mul_le_mul_of_nonneg_left (show q ≤ s1 + q by linarith only [hs1]) (abs_nonneg (s1 - q))
    exact le_of_mul_le_mul_right (by linarith only [h, h2]) hq0
  -- `s1 + q ≥ 1.99·q`: the bound halves
  have k2 : |s1 - q| ≤ 102 / 100 / 2 ^ 53 * q := by
    have e : |s - q * q| = |s1 - q| * (s1 + q) := by
      rw [← hs, show s1 * s1 - q * q = (s1 - q) * (s1 + q) by ring, abs_mul,
        abs_of_nonneg (show 0 ≤ s1 + q by linarith only [hs1, hq0])]
    rw [e] at h
    have h2 := mul_le_mul_of_nonneg_left (show 199 / 100 * q ≤ s1 + q by
      linarith only [(abs_le.1 k1).1, hq0]) (abs_nonneg (s1 - q))
    have h3 : |s1 - q| * q ≤ 102 / 100 / 2 ^ 53 * q * q := by
      linarith only [h, h2, mul_pos hq0 hq0]
    exact le_of_mul_le_mul_right h3 hq0
  rw [Rnd, abs_of_nonneg hs1] at hr
  have k3 : |r - q| ≤ 203 / 100 / 2 ^ 53 * q := by
    have := abs_sub_le r s1 q
    linarith only [this, hr, k2, (abs_le.1 k2).2, hq]
  exact ⟨k3, by linarith only [(abs_le.1 k3).1, hq0], by linarith only [(abs_le.1 k3).2, hq0]⟩

/-- `rl` against the Newton step, on real numbers. -/
private theorem step_real {q s sl r e n i rl : ℝ} (hq : 1 / 2 ^ 30 ≤ q) (hq' : q ≤ 2 ^ 30)
    (h : |s - q * q| ≤ 202 / 100 / 2 ^ 53 * (q * q)) (hl : |s + sl - q * q| ≤ 1 / 2 ^ 102 * (q * q))
    (hr : |r - q| ≤ 203 / 100 / 2 ^ 53 * q) (hr0 : 99 / 100 * q ≤ r) (hr1 : r ≤ 101 / 100 * q)
    (he : Rnd e (-r * r + s)) (hn : Rnd n (e + sl)) (hi : Rnd i (1 / 2 / r)) (hrl : Rnd rl (n * i)) :
    |r + rl - q| ≤ 1 / 2 ^ 100 * q ∧ |rl| ≤ 206 / 100 / 2 ^ 53 * q := by
  have hq0 : 0 < q := by linarith only [hq]
  have hrp : 0 < r := by linarith only [hr0, hq0]
  have hqq : 0 < q * q := mul_pos hq0 hq0
  have hqq1 : 1 / 2 ^ 60 ≤ q * q := by
    have := mul_le_mul hq hq (by norm_num) hq0.le; linarith only [this]
  -- `D = q² - r²`
  have bD : |q * q - r * r| ≤ 409 / 100 / 2 ^ 53 * (q * q) := by
    rw [show q * q - r * r = -((r - q) * (r + q)) by ring, abs_neg, abs_mul,
      abs_of_pos (show 0 < r + q by linarith only [hrp, hq0])]
    have := mul_le_mul hr (show r + q ≤ 201 / 100 * q by linarith only [hr1]) (by linarith only [hrp, hq0])
      (by positivity)
    linarith only [this, hqq]
  have b0 : |-r * r + s| ≤ 612 / 100 / 2 ^ 53 * (q * q) := by
    have := abs_add_le (q * q - r * r) (s - q * q)
    rw [show q * q - r * r + (s - q * q) = -r * r + s by ring] at this
    linarith only [this, bD, h, hqq]
  obtain ⟨e1, -⟩ := he.abs_le b0
  have d1 : |e + sl - (q * q - r * r)| ≤ 9 / 2 ^ 106 * (q * q) + 16 / 2 ^ 106 * (q * q) := by
    have := abs_add_le (e - (-r * r + s)) (s + sl - q * q)
    rw [show e - (-r * r + s) + (s + sl - q * q) = e + sl - (q * q - r * r) by ring] at this
    linarith only [this, e1, hl, hqq1]
  have b1 : |e + sl| ≤ 410 / 100 / 2 ^ 53 * (q * q) := by
    have := abs_sub_abs_le_abs_sub (e + sl) (q * q - r * r)
    linarith only [this, d1, bD, hqq]
  obtain ⟨e2, b2⟩ := hn.abs_le b1
  have d2 : |n - (q * q - r * r)| ≤ 30 / 2 ^ 106 * (q * q) := by
    have := abs_sub_le n (e + sl) (q * q - r * r)
    linarith only [this, e2, d1, hqq1]
  have b2' : |n| ≤ 411 / 100 / 2 ^ 53 * (q * q) := by linarith only [b2, hqq1]
  -- `i`, against `1/(2r)`
  set j := 1 / 2 / r with hj
  have hj0 : 0 < j := by positivity
  have hjr : j * r = 1 / 2 := by rw [hj]; field_simp
  have hjq : j * q ≤ 5001 / 10000 := by
    have := mul_le_mul_of_nonneg_left (show 9999 / 10000 * q ≤ r by
      linarith only [(abs_le.1 hr).1, hq0]) hj0.le
    linarith only [this, hjr]
  have hjqq : j * (q * q) ≤ 5001 / 10000 * q := by
    have := mul_le_mul_of_nonneg_right hjq hq0.le; linarith only [this]
  rw [Rnd, abs_of_pos hj0] at hi
  have d3 : |n * i - (q * q - r * r) * j| ≤ 18 / 2 ^ 106 * q := by
    have e : n * i - (q * q - r * r) * j = n * (i - j) + (n - (q * q - r * r)) * j := by ring
    rw [e]
    have h1 := abs_add_le (n * (i - j)) ((n - (q * q - r * r)) * j)
    rw [abs_mul, abs_mul, abs_of_pos hj0] at h1
    have m1 := mul_le_mul b2' hi (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right d2 hj0.le
    have hq2 := mul_le_mul_of_nonneg_left hq' hq0.le
    linarith only [h1, m1, m2, hjqq, hq2, hq0]
  have bDj : |(q * q - r * r) * j| ≤ 2046 / 1000 / 2 ^ 53 * q := by
    rw [abs_mul, abs_of_pos hj0]
    have := mul_le_mul_of_nonneg_right bD hj0.le
    linarith only [this, hjqq, hq0]
  have b3 : |n * i| ≤ 205 / 100 / 2 ^ 53 * q := by
    have := abs_sub_abs_le_abs_sub (n * i) ((q * q - r * r) * j)
    linarith only [this, d3, bDj, hq0]
  obtain ⟨e3, b3'⟩ := hrl.abs_le b3
  refine ⟨?_, by linarith only [b3', hq]⟩
  -- the Newton step
  have nw : |r + (q * q - r * r) * j - q| ≤ 3 / 2 ^ 106 * q := by
    have e : r + (q * q - r * r) * j - q = (r - q) * (r - q) * j := by
      have : r = 2 * (j * r) * r := by rw [hjr]; ring
      have h2 : q = 2 * (j * r) * q := by rw [hjr]; ring
      calc r + (q * q - r * r) * j - q
          = 2 * (j * r) * r + (q * q - r * r) * j - 2 * (j * r) * q := by rw [← this, ← h2]
        _ = _ := by ring
    rw [e, abs_mul, abs_of_pos hj0, ← abs_mul_abs_self (r - q), abs_mul, abs_abs]
    have m1 := mul_le_mul hr hr (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right m1 hj0.le
    linarith only [m2, hjqq, hq0]
  have e : r + rl - q = (rl - n * i) + (n * i - (q * q - r * r) * j) + (r + (q * q - r * r) * j - q) := by
    ring
  rw [e]
  have a1 := abs_add_le ((rl - n * i) + (n * i - (q * q - r * r) * j)) (r + (q * q - r * r) * j - q)
  have a2 := abs_add_le (rl - n * i) (n * i - (q * q - r * r) * j)
  linarith only [a1, a2, e3, d3, nw, hq]

/-- **The square root** of a double-double. -/
theorem fsSqrt_spec {sh sl : Binary64} (fh : Fin64 sh) (fl : Fin64 sl) {q : ℝ} (hq : 1 / 2 ^ 30 ≤ q)
    (hq' : q ≤ 2 ^ 28) (h : |val sh - q * q| ≤ 202 / 100 / 2 ^ 53 * (q * q))
    (hl : |val sh + val sl - q * q| ≤ 1 / 2 ^ 102 * (q * q)) :
    Fin64 (fsR sh) ∧ Fin64 (fsRl sh sl) ∧ val (fsR sh) = Model.roundAt fmt (√(val sh)) ∧
      |val (fsR sh) - q| ≤ 203 / 100 / 2 ^ 53 * q ∧
      |val (fsR sh) + val (fsRl sh sl) - q| ≤ 1 / 2 ^ 100 * q ∧
      |val (fsRl sh sl)| ≤ 206 / 100 / 2 ^ 53 * q := by
  have hq0 : 0 < q := by linarith only [hq]
  have hqq : 0 < q * q := mul_pos hq0 hq0
  have hqq2 : q * q ≤ 2 ^ 56 := by
    have := mul_le_mul hq' hq' hq0.le (by norm_num); linarith only [this]
  have hsh : 0 ≤ val sh := by linarith only [(abs_le.1 h).1, hqq]
  have big : ∀ {y : ℝ}, |y| ≤ 2 ^ 60 → |y| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  have fr : Fin64 (fsR sh) := sqrt_fin fh hsh
  have vr : val (fsR sh) = Model.roundAt fmt (√(val sh)) := sqrt_val fh hsh
  have rr : Rnd (val (fsR sh)) (√(val sh)) := by rw [Rnd, vr]; exact rn_err _
  obtain ⟨r1, r2, r3⟩ := root_real hq (Real.sqrt_nonneg _) (Real.mul_self_sqrt hsh) h rr
  have hrp : 0 < val (fsR sh) := by linarith only [r2, hq0]
  have fnr := neg_fin fr
  -- `e`
  have brr : val (fsR sh) * val (fsR sh) ≤ 2 ^ 57 := by
    have := mul_le_mul r3 r3 hrp.le (by linarith only [hq0]); linarith only [this, hqq2]
  have bsh : val sh ≤ 2 ^ 57 := by linarith only [(abs_le.1 h).2, hqq2]
  have be : |val (-fsR sh) * val (fsR sh) + val sh| ≤ 2 ^ 58 := by
    rw [val_neg fr, abs_le]
    constructor <;> linarith only [brr, bsh, hsh, mul_pos hrp hrp]
  have fe := fma_fin fnr fr fh (big64 (big (be.trans (by norm_num))))
  have re : Rnd (val (ExecFloat.Binary.fma (-fsR sh) (fsR sh) sh)) (-val (fsR sh) * val (fsR sh) + val sh) := by
    rw [Rnd, fma_val fe, val_neg fr]; exact rn_err _
  have be' := (re.abs_le (X := 2 ^ 58) (by rw [← val_neg fr]; exact be)).2
  have bsl : |val sl| ≤ 2 ^ 58 := by
    have := abs_sub (val sh + val sl - q * q) (val sh - q * q)
    rw [show val sh + val sl - q * q - (val sh - q * q) = val sl by ring] at this
    linarith only [this, hl, h, hqq2]
  obtain ⟨fn, vn⟩ := add_ok fe fl (by
    have := abs_add_le (val (ExecFloat.Binary.fma (-fsR sh) (fsR sh) sh)) (val sl)
    linarith only [this, be', bsl])
  have rn := rn_err (val (ExecFloat.Binary.fma (-fsR sh) (fsR sh) sh) + val sl)
  rw [← vn] at rn
  have bn := (Rnd.abs_le (X := 2 ^ 60) rn (by
    have := abs_add_le (val (ExecFloat.Binary.fma (-fsR sh) (fsR sh) sh)) (val sl)
    linarith only [this, be', bsl])).2
  -- `i`
  obtain ⟨f5, v5⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
  push_cast at v5
  have bi : |1 / 2 / val (fsR sh)| ≤ 2 ^ 30 := by
    rw [abs_of_pos (by positivity), div_le_iff₀ hrp]
    linarith only [r2, hq]
  obtain ⟨fi, vi⟩ := div_ok f5 fr hrp.ne' (by rw [v5]; exact bi.trans (by norm_num))
  have ri : Rnd (val (d64 wHalf64 / fsR sh)) (1 / 2 / val (fsR sh)) := by
    rw [Rnd, vi, v5]; exact rn_err _
  have bi' := (ri.abs_le bi).2
  -- `n` is small, so the product is
  have hbig : |val (ExecFloat.Binary.fma (-fsR sh) (fsR sh) sh + sl) * val (d64 wHalf64 / fsR sh)| ≤
      2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    refine (mul_le_mul bn bi' (abs_nonneg _) (by positivity)).trans ?_
    exact le_trans (by norm_num : _ ≤ (2 : ℝ) ^ (100 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have frl : Fin64 (fsRl sh sl) := mul_fin fn fi hbig
  have rrl : Rnd (val (fsRl sh sl)) (val (ExecFloat.Binary.fma (-fsR sh) (fsR sh) sh + sl) *
      val (d64 wHalf64 / fsR sh)) := by rw [Rnd, fsRl, mul_val frl]; exact rn_err _
  obtain ⟨k1, k2⟩ := step_real hq (hq'.trans (by norm_num)) h hl r1 r2 r3 re rn ri rrl
  exact ⟨fr, frl, vr, r1, k1, k2⟩

end Mathri.Asinh
