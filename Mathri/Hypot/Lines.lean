/-
What the coarse `hypot` and `hypotf` kernels share: lines `α·a + β·b` that approximate
`h = √(a² + b²)` for `0 ≤ b ≤ a` (one line `ab_real`, the largest of four `k4_real`), and the
binary64 maximum `fmax` that picks the largest, also in MathriIR (`lineIR`, `maxIR`).

`α = 62943/65536` and `β = 3259/8192` round the minimax pair `2cos(π/8)/(1 + cos(π/8))`,
`2sin(π/8)/(1 + cos(π/8))`: `α·a + β·b` is within `h/25` of `h` (the exact worst case is 3.957%).

The four lines are the tangents of the unit circle at `(2k + 1)π/32`, `k = 0, …, 3`, scaled by
`2/(1 + cos(π/32))` and rounded to `2^-20`. None exceeds `(1 + 1/400)·h` and, on the sector of
the angle `(2k + 1)π/32 ± π/32`, line `k` is at least `(1 - 1/400)·h` (the exact worst case is
0.2414%). The sectors are split at slopes `199/1000`, `29/70` and `167/250`, near `tan(π/16)`,
`tan(π/8)` and `tan(3π/16)`.
-/
module

public import Mathri.Hypot.Spec

@[expose] public section

namespace Mathri.Hypot

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `M ≤ h` for `h = √(M² + m²)`. -/
theorem le_norm2 {M m : ℝ} (hM0 : 0 ≤ M) : M ≤ Real.sqrt (M ^ 2 + m ^ 2) :=
  calc M = Real.sqrt (M ^ 2) := (Real.sqrt_sq hM0).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith only [sq_nonneg m])

/-! ## One line -/

/-- `α·a + β·b` is within `h/25` of `h = √(a² + b²)` for `0 ≤ b ≤ a`. -/
theorem ab_real {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    |62943 / 65536 * a + 3259 / 8192 * b - Real.sqrt (a ^ 2 + b ^ 2)| ≤
      Real.sqrt (a ^ 2 + b ^ 2) / 25 := by
  set h := Real.sqrt (a ^ 2 + b ^ 2) with hh
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have h2 : h ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  set S := 62943 / 65536 * a + 3259 / 8192 * b with hS
  have hS0 : 0 ≤ S := by rw [hS]; nlinarith only [hb, hab]
  -- the squares
  have up : S ^ 2 ≤ (26 / 25 * h) ^ 2 := by
    rw [mul_pow, h2, hS]
    nlinarith only [sq_nonneg ((676 / 625 - (62943 / 65536) ^ 2) * a - 62943 / 65536 * (3259 / 8192) * b),
      sq_nonneg b]
  have lo : (24 / 25 * h) ^ 2 ≤ S ^ 2 := by
    rw [mul_pow, h2, hS]
    nlinarith only [mul_nonneg hb (sub_nonneg.2 hab), sq_nonneg (a - b), sq_nonneg b]
  have up' : S ≤ 26 / 25 * h := (pow_le_pow_iff_left₀ hS0 (by positivity) two_ne_zero).1 up
  have lo' : 24 / 25 * h ≤ S := (pow_le_pow_iff_left₀ (by positivity) hS0 two_ne_zero).1 lo
  rw [abs_le]; constructor <;> linarith only [up', lo']

/-- `α = 62943/65536` in binary64. -/
def wAlpha : Nat := 0x3feebbe000000000

/-- `β = 3259/8192` in binary64. -/
def wBeta : Nat := 0x3fd9760000000000

/-! ## The four lines -/

/-- A quadratic form nonnegative on the two edges of a cone `t·a ≤ b ≤ T·a`, with a nonnegative
cross term, is nonnegative inside it. -/
private theorem cone_nonneg {P R S t T a b : ℝ} (htT : t < T) (h1 : t * a ≤ b) (h2 : b ≤ T * a)
    (q1 : 0 ≤ P + 2 * R * t + S * t ^ 2) (q2 : 0 ≤ P + 2 * R * T + S * T ^ 2)
    (q3 : 0 ≤ P + R * (t + T) + S * t * T) : 0 ≤ P * a ^ 2 + 2 * R * a * b + S * b ^ 2 := by
  have hu : 0 ≤ b - t * a := sub_nonneg.2 h1
  have hv : 0 ≤ T * a - b := sub_nonneg.2 h2
  have key : (T - t) ^ 2 * (P * a ^ 2 + 2 * R * a * b + S * b ^ 2) =
      (b - t * a) ^ 2 * (P + 2 * R * T + S * T ^ 2) + (T * a - b) ^ 2 * (P + 2 * R * t + S * t ^ 2)
        + 2 * ((b - t * a) * (T * a - b)) * (P + R * (t + T) + S * t * T) := by ring
  have ht : 0 < T - t := sub_pos.2 htT
  have hr : 0 ≤ (T - t) ^ 2 * (P * a ^ 2 + 2 * R * a * b + S * b ^ 2) := by
    rw [key]
    have := mul_nonneg hu hv
    positivity
  exact nonneg_of_mul_nonneg_right hr (by positivity)

/-- A line is at most `c·h` when `α² + β² ≤ c²`. -/
private theorem line_le {α β c a b : ℝ} (hc : 0 ≤ c) (h : α ^ 2 + β ^ 2 ≤ c ^ 2) :
    α * a + β * b ≤ c * Real.sqrt (a ^ 2 + b ^ 2) := by
  have hn : 0 ≤ c * Real.sqrt (a ^ 2 + b ^ 2) := mul_nonneg hc (Real.sqrt_nonneg _)
  rcases le_or_gt (α * a + β * b) 0 with h0 | h0
  · exact h0.trans hn
  refine (pow_le_pow_iff_left₀ h0.le hn two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)
  nlinarith only [this, sq_nonneg (α * b - β * a)]

/-- A nonnegative line is at least `c·h` where `(α·a + β·b)² - c²·(a² + b²) ≥ 0`. -/
private theorem line_ge {α β c a b : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ α * a + β * b)
    (h : 0 ≤ (α ^ 2 - c ^ 2) * a ^ 2 + 2 * (α * β) * a * b + (β ^ 2 - c ^ 2) * b ^ 2) :
    c * Real.sqrt (a ^ 2 + b ^ 2) ≤ α * a + β * b := by
  refine (pow_le_pow_iff_left₀ (mul_nonneg hc (Real.sqrt_nonneg _)) h0 two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  linarith only [h]

/-- **The four lines.** For `0 ≤ b ≤ a`, every line is at most `(1 + 1/400)·h`, and one is at least
`(1 - 1/400)·h`. -/
theorem k4_real {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    (1046045 / 1048576 * a + 51513 / 524288 * b ≤ 401 / 400 * Real.sqrt (a ^ 2 + b ^ 2) ∧
      502923 / 524288 * a + 9535 / 32768 * b ≤ 401 / 400 * Real.sqrt (a ^ 2 + b ^ 2) ∧
      926993 / 1048576 * a + 3871 / 8192 * b ≤ 401 / 400 * Real.sqrt (a ^ 2 + b ^ 2) ∧
      203129 / 262144 * a + 666815 / 1048576 * b ≤ 401 / 400 * Real.sqrt (a ^ 2 + b ^ 2)) ∧
    (399 / 400 * Real.sqrt (a ^ 2 + b ^ 2) ≤ 1046045 / 1048576 * a + 51513 / 524288 * b ∨
      399 / 400 * Real.sqrt (a ^ 2 + b ^ 2) ≤ 502923 / 524288 * a + 9535 / 32768 * b ∨
      399 / 400 * Real.sqrt (a ^ 2 + b ^ 2) ≤ 926993 / 1048576 * a + 3871 / 8192 * b ∨
      399 / 400 * Real.sqrt (a ^ 2 + b ^ 2) ≤ 203129 / 262144 * a + 666815 / 1048576 * b) := by
  have ha : 0 ≤ a := hb.trans hab
  refine ⟨⟨line_le (by norm_num) (by norm_num), line_le (by norm_num) (by norm_num),
    line_le (by norm_num) (by norm_num), line_le (by norm_num) (by norm_num)⟩, ?_⟩
  have pos : ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → 0 ≤ α * a + β * b := fun hα hβ =>
    add_nonneg (mul_nonneg hα ha) (mul_nonneg hβ hb)
  rcases le_or_gt b (199 / 1000 * a) with h1 | h1
  · exact .inl (line_ge (by norm_num) (pos (by norm_num) (by norm_num))
      (cone_nonneg (t := 0) (T := 199 / 1000) (by norm_num) (by linarith only [hb]) h1
        (by norm_num) (by norm_num) (by norm_num)))
  rcases le_or_gt b (29 / 70 * a) with h2 | h2
  · exact .inr (.inl (line_ge (by norm_num) (pos (by norm_num) (by norm_num))
      (cone_nonneg (t := 199 / 1000) (T := 29 / 70) (by norm_num) h1.le h2
        (by norm_num) (by norm_num) (by norm_num))))
  rcases le_or_gt b (167 / 250 * a) with h3 | h3
  · exact .inr (.inr (.inl (line_ge (by norm_num) (pos (by norm_num) (by norm_num))
      (cone_nonneg (t := 29 / 70) (T := 167 / 250) (by norm_num) h2.le h3
        (by norm_num) (by norm_num) (by norm_num)))))
  · exact .inr (.inr (.inr (line_ge (by norm_num) (pos (by norm_num) (by norm_num))
      (cone_nonneg (t := 167 / 250) (T := 1) (by norm_num) h3.le (by linarith only [hab])
        (by norm_num) (by norm_num) (by norm_num)))))

/-! ## The binary64 maximum -/

/-- The larger of two binary64 values, by `a < b`. -/
def fmax (a b : Binary64) : Binary64 := if decide (a < b) = true then b else a

theorem fmax_spec {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    Fin64 (fmax a b) ∧ val (fmax a b) = max (val a) (val b) := by
  unfold fmax
  by_cases h : a < b
  · simp only [h, decide_true, ite_true]
    exact ⟨hb, (max_eq_right ((F64.lt_iff ha hb).1 h).le).symm⟩
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨ha, (max_eq_left (not_lt.1 fun h' => h ((F64.lt_iff ha hb).2 h'))).symm⟩

/-! ## The lines in binary64 -/

/-- The line of the coefficient words `wa`, `wb` at `(M, m)`. -/
def lineF (wa wb : Nat) (M m : Binary64) : Binary64 :=
  (ExecFloat.Binary.ofNatBits wa : Binary64) * M + (ExecFloat.Binary.ofNatBits wb : Binary64) * m

/-- A line of the coefficient words `wa`, `wb` at `(M, m)`. -/
def lineIR {Γ : List Ty} (wa wb : Nat) (M m : Exp Γ .f64) : Exp Γ .f64 :=
  .add64 (.mul64 (.f64 wa) M) (.mul64 (.f64 wb) m)

/-- The larger of two values. -/
def maxIR {Γ : List Ty} (a b : Exp Γ .f64) : Exp Γ .f64 := .ite (.lt64 a b) b a

end Mathri.Hypot
