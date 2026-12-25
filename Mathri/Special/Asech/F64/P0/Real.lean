/-
The errors of `asech_p0` (`Mathri.Special.Asech.F64.P0.Fn`) on real numbers: the root `s + sl ≈ √P`, `P = A - B²`
(`root_num`, `root_real`), and the logarithm of the quotient, `log X + c ≈ log((1 + S)/x)` (`quot_real`).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Asech.P0

private theorem rnd {x z b : ℝ} (h : |x - z| ≤ |z| / 2 ^ 53 + 1 / 2 ^ 200) (hz : |z| ≤ b) :
    |x - z| ≤ b / 2 ^ 53 + 1 / 2 ^ 200 := by linarith only [h, hz]

/-- The residual `P - s²`. -/
theorem root_num {A B2 P S p s g D2 pl gl M N : ℝ} (hP : P = A - B2) (hB0 : 0 ≤ B2) (hB : B2 ≤ A / 4)
    (hS : S ^ 2 = P) (hS0 : 0 < S) (hP0 : 1 / 2 ^ 53 ≤ P)
    (hp : |p - B2| ≤ |B2| / 2 ^ 53 + 1 / 2 ^ 200) (hs : |s - S| ≤ 4 / 2 ^ 53 * S)
    (hg : |g - s ^ 2| ≤ |s ^ 2| / 2 ^ 53 + 1 / 2 ^ 200)
    (hD2 : |D2 - (A - g - p)| ≤ |A - g - p| / 2 ^ 53 + 1 / 2 ^ 200)
    (hpl : |pl - (B2 - p)| ≤ |B2 - p| / 2 ^ 53 + 1 / 2 ^ 200)
    (hgl : |gl - (s ^ 2 - g)| ≤ |s ^ 2 - g| / 2 ^ 53 + 1 / 2 ^ 200)
    (hM : |M - (pl + gl)| ≤ |pl + gl| / 2 ^ 53 + 1 / 2 ^ 200)
    (hN : |N - (D2 - M)| ≤ |D2 - M| / 2 ^ 53 + 1 / 2 ^ 200) :
    |N - (P - s ^ 2)| ≤ P / 2 ^ 98 ∧ |P - s ^ 2| ≤ 9 / 2 ^ 53 * P := by
  have hE : (1 : ℝ) / 2 ^ 200 ≤ P / 2 ^ 140 := by
    refine (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 53 / 2 ^ 140).trans ?_
    exact div_le_div_of_nonneg_right hP0 (by positivity)
  generalize (1 : ℝ) / 2 ^ 200 = E at *
  have hB2 : B2 ≤ P / 3 := by linarith only [hP, hB]
  rw [abs_of_nonneg hB0] at hp
  have e1 : |p - B2| ≤ P / 2 ^ 54 := by linarith only [hp, hB2, hE, hP0]
  have k1 : |P - s ^ 2| ≤ 9 / 2 ^ 53 * P := by
    rw [← hS, show S ^ 2 - s ^ 2 = -((s - S) * (s + S)) by ring, abs_neg, abs_mul]
    obtain ⟨a1, a2⟩ := abs_le.1 hs
    have : |s + S| ≤ 9 / 4 * S := by
      rw [abs_le]; constructor <;> linarith only [a1, a2, hS0]
    refine (mul_le_mul hs this (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
  have hs2 : |s ^ 2| ≤ 11 / 10 * P := by
    have := abs_sub_abs_le_abs_sub (s ^ 2) P
    rw [abs_sub_comm (s ^ 2), abs_of_pos (show 0 < P by rw [← hS]; positivity)] at this
    linarith only [this, k1, hP0]
  have e2 : |g - s ^ 2| ≤ 12 / 10 / 2 ^ 53 * P := by linarith only [hg, hs2, hE, hP0]
  have b2 : |A - g - p| ≤ 11 / 2 ^ 53 * P := by
    rw [show A - g - p = (P - s ^ 2) - (g - s ^ 2) - (p - B2) by rw [hP]; ring]
    have := abs_sub ((P - s ^ 2) - (g - s ^ 2)) (p - B2)
    have h2 := abs_sub (P - s ^ 2) (g - s ^ 2)
    linarith only [this, h2, k1, e1, e2, hP0]
  have e3 : |D2 - (A - g - p)| ≤ 12 / 2 ^ 106 * P := by linarith only [hD2, b2, hE, hP0]
  rw [abs_sub_comm B2] at hpl
  rw [abs_sub_comm (s ^ 2)] at hgl
  have e4 : |pl - (B2 - p)| ≤ 1 / 2 ^ 106 * P := by linarith only [hpl, e1, hE, hP0]
  have e5 : |gl - (s ^ 2 - g)| ≤ 2 / 2 ^ 106 * P := by linarith only [hgl, e2, hE, hP0]
  obtain ⟨a1, a2⟩ := abs_le.1 e1
  obtain ⟨a3, a4⟩ := abs_le.1 e2
  obtain ⟨a5, a6⟩ := abs_le.1 e4
  obtain ⟨a7, a8⟩ := abs_le.1 e5
  have b3 : |pl + gl| ≤ 2 / 2 ^ 53 * P := by
    rw [abs_le]; constructor <;> linarith only [a1, a2, a3, a4, a5, a6, a7, a8, hP0]
  have e6 : |M - (pl + gl)| ≤ 3 / 2 ^ 106 * P := by linarith only [hM, b3, hE, hP0]
  obtain ⟨c1, c2⟩ := abs_le.1 b2
  obtain ⟨c3, c4⟩ := abs_le.1 e3
  obtain ⟨c5, c6⟩ := abs_le.1 b3
  obtain ⟨c7, c8⟩ := abs_le.1 e6
  have b4 : |D2 - M| ≤ 14 / 2 ^ 53 * P := by
    rw [abs_le]; constructor <;> linarith only [c1, c2, c3, c4, c5, c6, c7, c8, hP0]
  have e7 : |N - (D2 - M)| ≤ 15 / 2 ^ 106 * P := by linarith only [hN, b4, hE, hP0]
  obtain ⟨d1, d2⟩ := abs_le.1 e7
  refine ⟨?_, k1⟩
  rw [abs_le]
  constructor <;> linarith only [c3, c4, c7, c8, d1, d2, a5, a6, a7, a8, hP, hP0]

/-- **The root**: one Newton step from `s`. -/
theorem root_real {P S s N W sl : ℝ} (hS : S ^ 2 = P) (hS0 : 1 / 2 ^ 27 ≤ S) (hS1 : S ≤ 1)
    (hs : |s - S| ≤ 4 / 2 ^ 53 * S) (hN : |N - (P - s ^ 2)| ≤ P / 2 ^ 98)
    (hW : |W - (s + s)| ≤ |s + s| / 2 ^ 53 + 1 / 2 ^ 200)
    (hsl : |sl - N / W| ≤ |N / W| / 2 ^ 53 + 1 / 2 ^ 200) :
    |s + sl - S| ≤ 1 / 2 ^ 97 ∧ |sl| ≤ 5 / 2 ^ 53 := by
  have hSp : 0 < S := lt_of_lt_of_le (by positivity) hS0
  obtain ⟨a1, a2⟩ := abs_le.1 hs
  rw [abs_of_nonneg (show 0 ≤ s + s by linarith only [a1, hSp])] at hW
  have hW' : |W - 2 * s| ≤ 3 / 2 ^ 53 * S := by
    rw [show 2 * s = s + s by ring]
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 27 / 2 ^ 100 := by norm_num
    linarith only [hW, a2, hS0, this]
  obtain ⟨w1, w2⟩ := abs_le.1 hW'
  have hW1 : S ≤ W := by linarith only [w1, a1, hSp]
  have hWp : 0 < W := by linarith only [hW1, hSp]
  set Δ := S - s with hΔ
  have bΔ : |Δ| ≤ 4 / 2 ^ 53 * S := by rw [hΔ, abs_sub_comm]; exact hs
  have e1 : |N / W - Δ| ≤ 300 / 2 ^ 106 * S := by
    have e : N / W - Δ = ((N - (P - s ^ 2)) + Δ * (Δ - (W - 2 * s))) / W := by
      rw [eq_div_iff hWp.ne', sub_mul, div_mul_cancel₀ _ hWp.ne', ← hS, hΔ]; ring
    have b1 : |Δ * (Δ - (W - 2 * s))| ≤ 28 / 2 ^ 106 * (S * S) := by
      rw [abs_mul]
      have := abs_sub Δ (W - 2 * s)
      refine (mul_le_mul bΔ (this.trans (add_le_add bΔ hW')) (abs_nonneg _) (by positivity)).trans ?_
      exact le_of_eq (by ring)
    rw [e, abs_div, abs_of_pos hWp, div_le_iff₀ hWp]
    refine (abs_add_le _ _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left hW1 (by positivity : (0 : ℝ) ≤ 300 / 2 ^ 106 * S)
    have h3 : 0 ≤ S * S := by positivity
    rw [← sq] at b1 h3
    rw [show 300 / 2 ^ 106 * S * S = 300 / 2 ^ 106 * S ^ 2 by ring] at h2
    linarith only [hN, b1, h2, h3, hS]
  obtain ⟨b1, b2⟩ := abs_le.1 bΔ
  obtain ⟨b3, b4⟩ := abs_le.1 e1
  have b5 : |N / W| ≤ 45 / 10 / 2 ^ 53 * S := by
    rw [abs_le]; constructor <;> linarith only [b1, b2, b3, b4, hSp]
  have e2 : |sl - N / W| ≤ 6 / 2 ^ 106 := by
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 106 := by norm_num
    linarith only [hsl, b5, hS1, this]
  obtain ⟨b6, b7⟩ := abs_le.1 e2
  constructor
  · rw [show s + sl - S = sl - Δ by rw [hΔ]; ring, abs_le]
    constructor <;> linarith only [b3, b4, b6, b7, hS1]
  · rw [abs_le]; constructor <;> linarith only [b1, b2, b3, b4, b6, b7, hS1]

/-- `log(1 + ε)` to `2ε²`. -/
private theorem log1p_two {ε : ℝ} (h : |ε| ≤ 1 / 2) : |Real.log (1 + ε) - ε| ≤ 2 * ε ^ 2 := by
  obtain ⟨p1, p2⟩ := abs_le.1 h
  have h1 : 0 < 1 + ε := by linarith only [p1]
  have a1 := Real.log_le_sub_one_of_pos h1
  have a2 := Real.one_sub_inv_le_log_of_pos h1
  have a3 : 1 - (1 + ε)⁻¹ = ε - ε ^ 2 / (1 + ε) := by field_simp; ring
  have a4 : ε ^ 2 / (1 + ε) ≤ 2 * ε ^ 2 := by
    rw [div_le_iff₀ h1]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 2 * (1 + ε) by linarith only [p1]) (sq_nonneg ε)
    linarith only [this]
  rw [a3] at a2
  rw [abs_le]; constructor <;> linarith only [a1, a2, a4, sq_nonneg ε]

/-- **The quotient**: `log X + c` against `log((1 + S)/x)`, up to the error of the residual `R`. -/
theorem quot_real {S s sl n nl x X R z1 z2 c F : ℝ} (hx : 0 < x) (hS0 : 0 ≤ S)
    (hroot : |s + sl - S| ≤ 1 / 2 ^ 97) (hsl : |sl| ≤ 5 / 2 ^ 53) (hn : n + nl = 1 + s)
    (hnl : |nl| ≤ 201 / 100 / 2 ^ 53) (hn1 : 1 ≤ n) (hn2 : n ≤ 2)
    (hX : |n - X * x| ≤ 101 / 100 / 2 ^ 53 * n) (hR : |R - (n - X * x)| ≤ F) (hR' : |R| ≤ 3 / 2 ^ 53)
    (h1 : |z1 - (nl + sl)| ≤ |nl + sl| / 2 ^ 53 + 1 / 2 ^ 200)
    (h2 : |z2 - (R + z1)| ≤ |R + z1| / 2 ^ 53 + 1 / 2 ^ 200)
    (hc : |c - z2 / n| ≤ |z2 / n| / 2 ^ 53 + 1 / 2 ^ 200) :
    |Real.log X + c - Real.log ((1 + S) / x)| ≤ F + 1 / 2 ^ 95 ∧ |c| ≤ 1 / 2 ^ 48 := by
  have hE : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 120 := by norm_num
  set ρ := n - X * x with hρ
  have hρ' : |ρ| ≤ 202 / 100 / 2 ^ 53 := by linarith only [hX, hn2]
  obtain ⟨r1, r2⟩ := abs_le.1 hρ'
  obtain ⟨a1, a2⟩ := abs_le.1 hroot
  obtain ⟨a3, a4⟩ := abs_le.1 hsl
  obtain ⟨a5, a6⟩ := abs_le.1 hnl
  obtain ⟨a7, a8⟩ := abs_le.1 hR'
  have hK : 1 / 2 ≤ X * x := by linarith only [hρ, r2, hn1]
  have hX0 : 0 < X := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) hx.le
    linarith only [this, hK]
  have b1 : |nl + sl| ≤ 8 / 2 ^ 53 := by rw [abs_le]; constructor <;> linarith only [a3, a4, a5, a6]
  have e1 : |z1 - (nl + sl)| ≤ 9 / 2 ^ 106 := by linarith only [h1, b1, hE]
  obtain ⟨a9, a10⟩ := abs_le.1 e1
  obtain ⟨b2, b3⟩ := abs_le.1 b1
  have b4 : |R + z1| ≤ 12 / 2 ^ 53 := by
    rw [abs_le]; constructor <;> linarith only [a7, a8, a9, a10, b2, b3]
  have e2 : |z2 - (R + z1)| ≤ 13 / 2 ^ 106 := by linarith only [h2, b4, hE]
  obtain ⟨c1, c2⟩ := abs_le.1 e2
  obtain ⟨c3, c4⟩ := abs_le.1 b4
  have hnp : 0 < n := by linarith only [hn1]
  have b5 : |z2 / n| ≤ 13 / 2 ^ 53 := by
    rw [abs_div, abs_of_pos hnp]
    refine (div_le_self (abs_nonneg _) hn1).trans ?_
    rw [abs_le]; constructor <;> linarith only [c1, c2, c3, c4]
  have e3 : |c - z2 / n| ≤ 14 / 2 ^ 106 := by linarith only [hc, b5, hE]
  -- `(1 + S)/x = X·(1 + δ)`
  set δ := (1 + S) / (X * x) - 1 with hδ
  have hKp : 0 < X * x := by linarith only [hK]
  have hδK : δ * (X * x) = 1 + S - X * x := by rw [hδ, sub_mul, div_mul_cancel₀ _ hKp.ne', one_mul]
  have num : 1 + S - X * x = ρ + (nl + sl) - (s + sl - S) := by rw [hρ]; linarith only [hn]
  have bδ : |δ| ≤ 25 / 2 ^ 53 := by
    have h : |δ| * (X * x) ≤ 12 / 2 ^ 53 := by
      rw [show |δ| * (X * x) = |δ * (X * x)| by rw [abs_mul, abs_of_pos hKp], hδK, num, abs_le]
      constructor <;> linarith only [r1, r2, b2, b3, a1, a2]
    have := mul_le_mul_of_nonneg_left hK (abs_nonneg δ)
    linarith only [h, this]
  have hlog : Real.log ((1 + S) / x) = Real.log X + Real.log (1 + δ) := by
    have hp : 0 < (1 + S) / (X * x) := div_pos (by linarith only [hS0]) hKp
    rw [show 1 + δ = (1 + S) / (X * x) by rw [hδ]; ring, ← Real.log_mul hX0.ne' hp.ne']
    congr 1; field_simp
  have lδ := log1p_two (bδ.trans (by norm_num))
  have qδ : δ ^ 2 ≤ 625 / 2 ^ 106 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) bδ 2).trans (by norm_num)
  have e4 : |z2 / n - δ| ≤ F + 100 / 2 ^ 106 + 1 / 2 ^ 97 := by
    have e : z2 / n - δ = ((z2 - (R + z1)) + (R - ρ) + (z1 - (nl + sl)) + (s + sl - S) - δ * ρ) / n := by
      rw [eq_div_iff hnp.ne', sub_mul, div_mul_cancel₀ _ hnp.ne']
      have : δ * n = δ * (X * x) + δ * ρ := by rw [hρ]; ring
      rw [this, hδK, num]; ring
    have bδρ : |δ * ρ| ≤ 60 / 2 ^ 106 := by
      rw [abs_mul]; refine (mul_le_mul bδ hρ' (abs_nonneg _) (by positivity)).trans (by norm_num)
    rw [e, abs_div, abs_of_pos hnp]
    refine (div_le_self (abs_nonneg _) hn1).trans ?_
    obtain ⟨d1, d2⟩ := abs_le.1 hR
    obtain ⟨d3, d4⟩ := abs_le.1 bδρ
    rw [abs_le]; constructor <;> linarith only [c1, c2, a9, a10, a1, a2, d1, d2, d3, d4]
  obtain ⟨d1, d2⟩ := abs_le.1 lδ
  obtain ⟨d3, d4⟩ := abs_le.1 e4
  obtain ⟨d5, d6⟩ := abs_le.1 e3
  obtain ⟨d7, d8⟩ := abs_le.1 b5
  constructor
  · rw [hlog, abs_le]; constructor <;> linarith only [d1, d2, d3, d4, d5, d6, qδ]
  · rw [abs_le]; constructor <;> linarith only [d5, d6, d7, d8]

end Mathri.Special.Asech.P0
