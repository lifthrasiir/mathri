/-
The errors of the reduction of `acsc_p0` and `asec_p0` (`Mathri.Special.Acsc.F64.P0.Red`) on real numbers: the
root `s + sl ≈ S = √P`, `P = U + V + pl`, and the reciprocal `qh + ql ≈ 1/S`; all relative, `u = 2^-53`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Acsc.P0

/-- **The root**: one Newton step from `s`, with the residual `P - s² = ((U - g) + V) + (pl - gl)`. -/
theorem root_real {U V P S s g pl D2 M N W sl : ℝ} (hP : P = U + V + pl) (hS : S ^ 2 = P)
    (hS0 : 1 / 2 ^ 27 ≤ S) (hpl : |pl| ≤ 2 / 2 ^ 53 * P) (hs : |s - S| ≤ 4 / 2 ^ 53 * S)
    (hg : |g - s ^ 2| ≤ |s ^ 2| / 2 ^ 53 + 1 / 2 ^ 200)
    (hD2 : |D2 - (U - g + V)| ≤ |U - g + V| / 2 ^ 53 + 1 / 2 ^ 200)
    (hM : |M - (pl - (s ^ 2 - g))| ≤ |pl - (s ^ 2 - g)| / 2 ^ 53 + 1 / 2 ^ 200)
    (hN : |N - (D2 + M)| ≤ |D2 + M| / 2 ^ 53 + 1 / 2 ^ 200)
    (hW : |W - (s + s)| ≤ |s + s| / 2 ^ 53 + 1 / 2 ^ 200)
    (hsl : |sl - N / W| ≤ |N / W| / 2 ^ 53 + 1 / 2 ^ 200) :
    |s + sl - S| ≤ 1 / 2 ^ 97 * S ∧ |sl| ≤ 5 / 2 ^ 53 * S := by
  have hSp : 0 < S := lt_of_lt_of_le (by positivity) hS0
  have hP0 : 1 / 2 ^ 54 ≤ P := by
    rw [← hS]; refine le_trans (by norm_num) (pow_le_pow_left₀ (by positivity) hS0 2)
  have hE : (1 : ℝ) / 2 ^ 200 ≤ P / 2 ^ 140 :=
    (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 54 / 2 ^ 140).trans
      (div_le_div_of_nonneg_right hP0 (by positivity))
  have hES : (1 : ℝ) / 2 ^ 200 ≤ S / 2 ^ 140 :=
    (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 27 / 2 ^ 140).trans
      (div_le_div_of_nonneg_right hS0 (by positivity))
  generalize (1 : ℝ) / 2 ^ 200 = E at *
  obtain ⟨a1, a2⟩ := abs_le.1 hs
  have k1 : |P - s ^ 2| ≤ 9 / 2 ^ 53 * P := by
    rw [← hS, show S ^ 2 - s ^ 2 = -((s - S) * (s + S)) by ring, abs_neg, abs_mul]
    have : |s + S| ≤ 9 / 4 * S := by rw [abs_le]; constructor <;> linarith only [a1, a2, hSp]
    refine (mul_le_mul hs this (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  obtain ⟨b1, b2⟩ := abs_le.1 k1
  rw [abs_of_nonneg (sq_nonneg s)] at hg
  have e2 : |g - s ^ 2| ≤ 12 / 10 / 2 ^ 53 * P := by linarith only [hg, b1, b2, hE, hP0]
  obtain ⟨b3, b4⟩ := abs_le.1 e2
  obtain ⟨b5, b6⟩ := abs_le.1 hpl
  have c1 : |U - g + V| ≤ 13 / 2 ^ 53 * P := by
    rw [show U - g + V = (P - s ^ 2) - (g - s ^ 2) - pl by rw [hP]; ring, abs_le]
    constructor <;> linarith only [b1, b2, b3, b4, b5, b6, hP0]
  have c2 : |pl - (s ^ 2 - g)| ≤ 4 / 2 ^ 53 * P := by
    rw [abs_le]; constructor <;> linarith only [b3, b4, b5, b6, hP0]
  have e3 : |D2 - (U - g + V)| ≤ 14 / 2 ^ 106 * P := by linarith only [hD2, c1, hE, hP0]
  have e4 : |M - (pl - (s ^ 2 - g))| ≤ 5 / 2 ^ 106 * P := by linarith only [hM, c2, hE, hP0]
  obtain ⟨d1, d2⟩ := abs_le.1 c1
  obtain ⟨d3, d4⟩ := abs_le.1 c2
  obtain ⟨d5, d6⟩ := abs_le.1 e3
  obtain ⟨d7, d8⟩ := abs_le.1 e4
  have c3 : |D2 + M| ≤ 18 / 2 ^ 53 * P := by
    rw [abs_le]; constructor <;> linarith only [d1, d2, d3, d4, d5, d6, d7, d8, hP0]
  have e5 : |N - (D2 + M)| ≤ 19 / 2 ^ 106 * P := by linarith only [hN, c3, hE, hP0]
  obtain ⟨d9, d10⟩ := abs_le.1 e5
  have num : |N - (P - s ^ 2)| ≤ 40 / 2 ^ 106 * P := by
    rw [abs_le]; constructor <;> linarith only [d5, d6, d7, d8, d9, d10, hP, hP0]
  -- the Newton step
  rw [abs_of_nonneg (show 0 ≤ s + s by linarith only [a1, hSp])] at hW
  have hW' : |W - 2 * s| ≤ 3 / 2 ^ 53 * S := by
    rw [show 2 * s = s + s by ring]; linarith only [hW, a2, hES, hSp]
  obtain ⟨w1, w2⟩ := abs_le.1 hW'
  have hW1 : S ≤ W := by linarith only [w1, a1, hSp]
  have hWp : 0 < W := by linarith only [hW1, hSp]
  have bΔ : |S - s| ≤ 4 / 2 ^ 53 * S := by rw [abs_sub_comm]; exact hs
  have e1 : |N / W - (S - s)| ≤ 100 / 2 ^ 106 * S := by
    have e : N / W - (S - s) = ((N - (P - s ^ 2)) + (S - s) * ((S - s) - (W - 2 * s))) / W := by
      rw [eq_div_iff hWp.ne', sub_mul, div_mul_cancel₀ _ hWp.ne', ← hS]; ring
    have b1 : |(S - s) * ((S - s) - (W - 2 * s))| ≤ 28 / 2 ^ 106 * S ^ 2 := by
      rw [abs_mul]
      have := abs_sub (S - s) (W - 2 * s)
      refine (mul_le_mul bΔ (this.trans (add_le_add bΔ hW')) (abs_nonneg _) (by positivity)).trans ?_
      exact le_of_eq (by ring)
    rw [e, abs_div, abs_of_pos hWp, div_le_iff₀ hWp]
    refine (abs_add_le _ _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left hW1 (by positivity : (0 : ℝ) ≤ 100 / 2 ^ 106 * S)
    rw [show 100 / 2 ^ 106 * S * S = 100 / 2 ^ 106 * S ^ 2 by ring] at h2
    linarith only [num, b1, h2, hS, hP0]
  obtain ⟨f1, f2⟩ := abs_le.1 bΔ
  obtain ⟨f3, f4⟩ := abs_le.1 e1
  have f5 : |N / W| ≤ 45 / 10 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;> linarith only [f1, f2, f3, f4, hSp]
  have f6 : |sl - N / W| ≤ 6 / 2 ^ 106 * S := by linarith only [hsl, f5, hES, hSp]
  obtain ⟨f7, f8⟩ := abs_le.1 f6
  constructor
  · rw [abs_le]; constructor <;> linarith only [f3, f4, f7, f8, hSp]
  · rw [abs_le]; constructor <;> linarith only [f1, f2, f3, f4, f7, f8, hSp]

/-- **The reciprocal** `qh + ql ≈ 1/S`. -/
theorem inv_real {S s sl qh r m d ql : ℝ} (hs : 1 ≤ s) (hs2 : s ≤ 2 ^ 55) (hS0 : 0 < S)
    (h1 : |s + sl - S| ≤ 1 / 2 ^ 97 * S) (h2 : |sl| ≤ 5 / 2 ^ 53 * S) (hsS : |s - S| ≤ 4 / 2 ^ 53 * S)
    (hq0 : 0 < qh) (hq : |1 - qh * s| ≤ 102 / 100 / 2 ^ 53)
    (hr : |r - (1 - qh * s)| ≤ |1 - qh * s| / 2 ^ 53 + 1 / 2 ^ 200)
    (hm : |m - qh * sl| ≤ |qh * sl| / 2 ^ 53 + 1 / 2 ^ 200)
    (hd : |d - (r - m)| ≤ |r - m| / 2 ^ 53 + 1 / 2 ^ 200)
    (hl : |ql - d / s| ≤ |d / s| / 2 ^ 53 + 1 / 2 ^ 200) :
    |qh + ql - S⁻¹| ≤ S⁻¹ / 2 ^ 90 ∧ |ql| ≤ qh / 2 ^ 50 := by
  have hE : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 145 := by norm_num
  have hE2 : (1 : ℝ) / 2 ^ 200 * 2 ^ 55 ≤ 1 / 2 ^ 145 := by norm_num
  have hsp : 0 < s := by linarith only [hs]
  obtain ⟨a1, a2⟩ := abs_le.1 hsS
  obtain ⟨a3, a4⟩ := abs_le.1 hq
  have hSs : S ≤ 101 / 100 * s := by linarith only [a1, hS0]
  have hsS' : s ≤ 101 / 100 * S := by linarith only [a2, hS0]
  have bqs : qh * s ≤ 101 / 100 := by linarith only [a3]
  have bqS : qh * S ≤ 103 / 100 := by
    have := mul_le_mul_of_nonneg_left hSs hq0.le; linarith only [this, bqs]
  have bqS0 : 0 < qh * S := mul_pos hq0 hS0
  have b1 : |qh * sl| ≤ 52 / 10 / 2 ^ 53 := by
    rw [abs_mul, abs_of_pos hq0]
    have := mul_le_mul_of_nonneg_left h2 hq0.le
    linarith only [this, bqS]
  have e1 : |r - (1 - qh * s)| ≤ 3 / 2 ^ 106 := by linarith only [hr, hq, hE]
  have e2 : |m - qh * sl| ≤ 7 / 2 ^ 106 := by linarith only [hm, b1, hE]
  obtain ⟨b3, b4⟩ := abs_le.1 b1
  obtain ⟨b5, b6⟩ := abs_le.1 e1
  obtain ⟨b7, b8⟩ := abs_le.1 e2
  have b2 : |r - m| ≤ 63 / 10 / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [a3, a4, b3, b4, b5, b6, b7, b8]
  have e3 : |d - (r - m)| ≤ 10 / 2 ^ 106 := by linarith only [hd, b2, hE]
  obtain ⟨c1, c2⟩ := abs_le.1 e3
  obtain ⟨c3, c4⟩ := abs_le.1 b2
  have b9 : |d| ≤ 64 / 10 / 2 ^ 53 := by rw [abs_le]; constructor <;> linarith only [c1, c2, c3, c4]
  -- `ql·s`
  have e4 : |ql * s - d| ≤ 11 / 2 ^ 106 := by
    have k := mul_le_mul_of_nonneg_right hl hsp.le
    rw [← abs_of_pos hsp, ← abs_mul, abs_of_pos hsp, sub_mul, div_mul_cancel₀ _ hsp.ne', add_mul,
      abs_div, abs_of_pos hsp, div_mul_eq_mul_div, div_mul_cancel₀ _ hsp.ne'] at k
    have k2 := mul_le_mul_of_nonneg_left hs2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200)
    linarith only [k, k2, hE2, b9]
  obtain ⟨d1, d2⟩ := abs_le.1 e4
  obtain ⟨d3, d4⟩ := abs_le.1 b9
  have b10 : |ql| * s ≤ 65 / 10 / 2 ^ 53 := by
    rw [show |ql| * s = |ql * s| by rw [abs_mul, abs_of_pos hsp], abs_le]
    constructor <;> linarith only [d1, d2, d3, d4]
  have hql0 := abs_nonneg ql
  constructor
  · have e : (qh + ql - S⁻¹) * S = (ql * s - d) + (d - (r - m)) + (r - (1 - qh * s)) - (m - qh * sl)
        - qh * (s + sl - S) - ql * (s - S) := by
      rw [sub_mul, inv_mul_cancel₀ hS0.ne']; ring
    have k1 : |qh * (s + sl - S)| ≤ 2 / 2 ^ 97 := by
      rw [abs_mul, abs_of_pos hq0]
      have := mul_le_mul_of_nonneg_left h1 hq0.le
      linarith only [this, bqS]
    have k2 : |ql * (s - S)| ≤ 50 / 2 ^ 106 := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_left hsS hql0
      have h3 := mul_le_mul_of_nonneg_left hSs hql0
      linarith only [this, h3, b10]
    have k : |(qh + ql - S⁻¹) * S| ≤ 1 / 2 ^ 90 := by
      rw [e]
      obtain ⟨g1, g2⟩ := abs_le.1 k1
      obtain ⟨g3, g4⟩ := abs_le.1 k2
      rw [abs_le]; constructor <;> linarith only [d1, d2, c1, c2, b5, b6, b7, b8, g1, g2, g3, g4]
    rw [abs_mul, abs_of_pos hS0, ← le_div_iff₀ hS0] at k
    refine k.trans (le_of_eq ?_)
    rw [div_div, mul_comm, ← div_div, one_div]
  · refine le_of_mul_le_mul_right ?_ hsp
    have : 99 / 100 ≤ qh * s := by linarith only [a4]
    rw [div_mul_eq_mul_div]
    linarith only [b10, this]

end Mathri.Special.Acsc.P0
