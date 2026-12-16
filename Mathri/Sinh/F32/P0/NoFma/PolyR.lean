/-
The polynomials of the FMA-free binary32 `sinh`, `cosh` and `tanh` (`Mathri.Sinh.nfCP`,
`Mathri.Sinh.nfSP`) in exact arithmetic: on `|R| ≤ 0.3467`, with `X = R²`,

    (1 + X·C2) + X²·(C4 + X·C6)          within 2^-32 + 2^-46 of cosh R   (`nfCR_spec`)
    R + R·X·((S3 + X·S5) + X²·S7)         within (2^-35 + 2^-40)·|R| of sinh R   (`nfSR_spec`)

The polynomials against Taylor's of `cosh` to degree 10 and of `sinh` to degree 9 are bounds on
one polynomial in `X` with rational coefficients, which `interval` proves; the Taylor remainders come
from `Real.exp_bound`.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential
public import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh

open Finset

/-- The coefficients' values. -/
noncomputable abbrev nfqC2 : ℝ := 4503599639518709 / 9007199254740992
noncomputable abbrev nfqC4 : ℝ := 750596299792051 / 18014398509481984
noncomputable abbrev nfqC6 : ℝ := 6425772833949077 / 4611686018427387904
noncomputable abbrev nfqS3 : ℝ := 6004799508557901 / 36028797018963968
noncomputable abbrev nfqS5 : ℝ := 4803826671587273 / 576460752303423488
noncomputable abbrev nfqS7 : ℝ := 3669245033645783 / 18446744073709551616

/-- `cosh R`'s polynomial in exact arithmetic. -/
noncomputable def nfCR (R : ℝ) : ℝ := (1 + R * R * nfqC2) + (R * R) * (R * R) * (nfqC4 + R * R * nfqC6)

/-- `sinh R`'s polynomial in exact arithmetic. -/
noncomputable def nfSR (R : ℝ) : ℝ :=
  R + R * (R * R) * ((nfqS3 + R * R * nfqS5) + (R * R) * (R * R) * nfqS7)

/-- `e^x` and `e^-x` to degree `n - 1`, on `|x| ≤ 1`. -/
private theorem nf_exp2 {x : ℝ} (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n) :
    |Real.exp x - ∑ i ∈ range n, x ^ i / (i.factorial : ℝ)| ≤
        |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) ∧
      |Real.exp (-x) - ∑ i ∈ range n, (-x) ^ i / (i.factorial : ℝ)| ≤
        |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * n)) := by
  refine ⟨Real.exp_bound hx hn, ?_⟩
  have := Real.exp_bound (x := -x) (by rwa [abs_neg]) hn
  rwa [abs_neg] at this

/-- **Taylor's polynomial of `cosh`** to degree 10, on `|x| ≤ 1`. -/
theorem nf_cosh_t {x : ℝ} (hx : |x| ≤ 1) :
    |Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24 + x ^ 6 / 720 + x ^ 8 / 40320 + x ^ 10 / 3628800)| ≤
      |x| ^ 12 / 2 ^ 28 := by
  obtain ⟨e1, e2⟩ := nf_exp2 hx 12 (by norm_num)
  have s : ∀ y : ℝ, ∑ i ∈ range 12, y ^ i / (i.factorial : ℝ) =
      1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040 +
        y ^ 8 / 40320 + y ^ 9 / 362880 + y ^ 10 / 3628800 + y ^ 11 / 39916800 := fun y => by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s] at e1 e2
  have hc : ((Nat.succ 12 : ℕ) : ℝ) / (((Nat.factorial 12 : ℕ) : ℝ) * (12 : ℕ)) ≤ 1 / 2 ^ 28 := by
    simp only [Nat.factorial, Nat.succ_eq_add_one]; norm_num
  have hp : 0 ≤ |x| ^ 12 := by positivity
  have hb := mul_le_mul_of_nonneg_left hc hp
  rw [Real.cosh_eq]
  obtain ⟨l1, r1⟩ := abs_le.1 e1
  obtain ⟨l2, r2⟩ := abs_le.1 e2
  rw [abs_le]; constructor <;> nlinarith only [l1, r1, l2, r2, hb]

/-- **Taylor's polynomial of `sinh`** to degree 9, on `|x| ≤ 1`. -/
theorem nf_sinh_t {x : ℝ} (hx : |x| ≤ 1) :
    |Real.sinh x - (x + x ^ 3 / 6 + x ^ 5 / 120 + x ^ 7 / 5040 + x ^ 9 / 362880)| ≤
      |x| ^ 11 / 2 ^ 25 := by
  obtain ⟨e1, e2⟩ := nf_exp2 hx 11 (by norm_num)
  have s : ∀ y : ℝ, ∑ i ∈ range 11, y ^ i / (i.factorial : ℝ) =
      1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120 + y ^ 6 / 720 + y ^ 7 / 5040 +
        y ^ 8 / 40320 + y ^ 9 / 362880 + y ^ 10 / 3628800 := fun y => by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; push_cast; ring
  rw [s] at e1 e2
  have hc : ((Nat.succ 11 : ℕ) : ℝ) / (((Nat.factorial 11 : ℕ) : ℝ) * (11 : ℕ)) ≤ 1 / 2 ^ 25 := by
    simp only [Nat.factorial, Nat.succ_eq_add_one]; norm_num
  have hp : 0 ≤ |x| ^ 11 := by positivity
  have hb := mul_le_mul_of_nonneg_left hc hp
  rw [Real.sinh_eq]
  obtain ⟨l1, r1⟩ := abs_le.1 e1
  obtain ⟨l2, r2⟩ := abs_le.1 e2
  rw [abs_le]; constructor <;> nlinarith only [l1, r1, l2, r2, hb]

set_option maxHeartbeats 4000000 in
/-- `cosh`'s polynomial against Taylor's, in `X = R²`. -/
private theorem nf_cosh_iv : ∀ X ∈ Set.Icc (0 : ℝ) (1203 / 10000),
    |X * ((4503599639518709 / 9007199254740992 - 1 / 2) +
        X * ((750596299792051 / 18014398509481984 - 1 / 24) +
          X * ((6425772833949077 / 4611686018427387904 - 1 / 720) -
            X * (1 / 40320 + X / 3628800))))| ≤ 1 / 2 ^ 32 := by
  intro X hX
  interval (depth := 10) (precision := 128)

set_option maxHeartbeats 4000000 in
/-- `sinh`'s polynomial against Taylor's, divided by `R`, in `X = R²`. -/
private theorem nf_sinh_iv : ∀ X ∈ Set.Icc (0 : ℝ) (1203 / 10000),
    |X * ((6004799508557901 / 36028797018963968 - 1 / 6) +
        X * ((4803826671587273 / 576460752303423488 - 1 / 120) +
          X * ((3669245033645783 / 18446744073709551616 - 1 / 5040) - X / 362880)))| ≤
      1 / 2 ^ 35 := by
  intro X hX
  interval (depth := 10) (precision := 128)

/-- **`cosh`'s polynomial**, on `|R| ≤ 0.3467`. -/
theorem nfCR_spec {R : ℝ} (hR : |R| ≤ 3467 / 10000) :
    |nfCR R - Real.cosh R| ≤ 1 / 2 ^ 32 + 1 / 2 ^ 46 := by
  have hX : R * R ∈ Set.Icc (0 : ℝ) (1203 / 10000) := by
    refine ⟨mul_self_nonneg R, ?_⟩
    have := mul_le_mul hR hR (abs_nonneg _) (by norm_num)
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg R)] at this; linarith only [this]
  have h1 := nf_cosh_iv (R * R) hX
  have h2 := nf_cosh_t (x := R) (hR.trans (by norm_num))
  have h12 : |R| ^ 12 ≤ (3467 / 10000) ^ 12 := pow_le_pow_left₀ (abs_nonneg R) hR 12
  have e : nfCR R - Real.cosh R =
      R * R * ((4503599639518709 / 9007199254740992 - 1 / 2) +
        R * R * ((750596299792051 / 18014398509481984 - 1 / 24) +
          R * R * ((6425772833949077 / 4611686018427387904 - 1 / 720) -
            R * R * (1 / 40320 + R * R / 3628800)))) -
      (Real.cosh R - (1 + R ^ 2 / 2 + R ^ 4 / 24 + R ^ 6 / 720 + R ^ 8 / 40320 +
          R ^ 10 / 3628800)) := by
    unfold nfCR; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  have : |R| ^ 12 / 2 ^ 28 ≤ 1 / 2 ^ 46 := by
    have : (3467 / 10000 : ℝ) ^ 12 / 2 ^ 28 ≤ 1 / 2 ^ 46 := by norm_num
    linarith only [h12, this]
  linarith only [h1, h2, this]

/-- **`sinh`'s polynomial**, on `|R| ≤ 0.3467`. -/
theorem nfSR_spec {R : ℝ} (hR : |R| ≤ 3467 / 10000) :
    |nfSR R - Real.sinh R| ≤ (1 / 2 ^ 35 + 1 / 2 ^ 40) * |R| := by
  have hX : R * R ∈ Set.Icc (0 : ℝ) (1203 / 10000) := by
    refine ⟨mul_self_nonneg R, ?_⟩
    have := mul_le_mul hR hR (abs_nonneg _) (by norm_num)
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg R)] at this; linarith only [this]
  have h1 := nf_sinh_iv (R * R) hX
  have h2 := nf_sinh_t (x := R) (hR.trans (by norm_num))
  have h10 : |R| ^ 10 ≤ (3467 / 10000) ^ 10 := pow_le_pow_left₀ (abs_nonneg R) hR 10
  have e : nfSR R - Real.sinh R =
      R * (R * R * ((6004799508557901 / 36028797018963968 - 1 / 6) +
        R * R * ((4803826671587273 / 576460752303423488 - 1 / 120) +
          R * R * ((3669245033645783 / 18446744073709551616 - 1 / 5040) - R * R / 362880)))) -
      (Real.sinh R - (R + R ^ 3 / 6 + R ^ 5 / 120 + R ^ 7 / 5040 + R ^ 9 / 362880)) := by
    unfold nfSR; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have k1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg R)
  have k2 : |R| ^ 11 / 2 ^ 25 ≤ 1 / 2 ^ 40 * |R| := by
    have h3 : (3467 / 10000 : ℝ) ^ 10 / 2 ^ 25 ≤ 1 / 2 ^ 40 := by norm_num
    have : |R| ^ 11 = |R| ^ 10 * |R| := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_right (h10.trans (by linarith only [h3] : (3467 / 10000 : ℝ) ^ 10 ≤
      2 ^ 25 / 2 ^ 40)) (abs_nonneg R)
    linarith only [this]
  linarith only [k1, h2, k2]

end Mathri.Sinh
