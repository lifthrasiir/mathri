/-
`hypotf` within `2^16` ulp: the largest of four lines `αₖ·max(|x|, |y|) + βₖ·min(|x|, |y|)` in
binary64, rounded to binary32 (`k4K_spec`, then `Mathri.Hypot.F32.coarse_spec`).

The lines are the tangents of the unit circle at `(2k + 1)π/32`, `k = 0, …, 3`, scaled by
`2/(1 + cos(π/32))` and rounded to `2^-20`. For `0 ≤ b ≤ a`, none exceeds `(1 + 1/400)·h` and, on
the sector of the angle `(2k + 1)π/32 ± π/32`, line `k` is at least `(1 - 1/400)·h` (`k4_real`;
the exact worst case is 0.2414%); `2^24/400 < 2^16 - 2`. The sectors are split at slopes `199/1000`,
`29/70` and `167/250`, near `tan(π/16)`, `tan(π/8)` and `tan(3π/16)`.
-/
import Mathri.Hypot.F32.Coarse
import Mathri.Hypot.F32.Dot

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The real lines -/

/-- A quadratic form nonnegative on the two edges of a cone `t·a ≤ b ≤ T·a`, with a nonnegative
cross term, is nonnegative inside it. -/
theorem cone_nonneg {P R S t T a b : ℝ} (htT : t < T) (h1 : t * a ≤ b) (h2 : b ≤ T * a)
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
theorem line_le {α β c a b : ℝ} (hc : 0 ≤ c) (h : α ^ 2 + β ^ 2 ≤ c ^ 2) :
    α * a + β * b ≤ c * Real.sqrt (a ^ 2 + b ^ 2) := by
  have hn : 0 ≤ c * Real.sqrt (a ^ 2 + b ^ 2) := mul_nonneg hc (Real.sqrt_nonneg _)
  rcases le_or_gt (α * a + β * b) 0 with h0 | h0
  · exact h0.trans hn
  refine (pow_le_pow_iff_left₀ h0.le hn two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ a ^ 2 + b ^ 2)
  nlinarith only [this, sq_nonneg (α * b - β * a)]

/-- A nonnegative line is at least `c·h` where `(α·a + β·b)² - c²·(a² + b²) ≥ 0`. -/
theorem line_ge {α β c a b : ℝ} (hc : 0 ≤ c) (h0 : 0 ≤ α * a + β * b)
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
def max64 (a b : Binary64) : Binary64 := if decide (a < b) = true then b else a

theorem max64_spec {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    Fin64 (max64 a b) ∧ val (max64 a b) = max (val a) (val b) := by
  unfold max64
  by_cases h : a < b
  · simp only [h, decide_true, ite_true]
    exact ⟨hb, (max_eq_right ((F64.lt_iff ha hb).1 h).le).symm⟩
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    exact ⟨ha, (max_eq_left (not_lt.1 fun h' => h ((F64.lt_iff ha hb).2 h'))).symm⟩

/-! ## The kernel -/

/-- The line coefficients in binary64: `αₖ` (`wAₖ`) and `βₖ` (`wBₖ`). -/
def wA0 : Nat := 0x3fefec3a00000000
def wB0 : Nat := 0x3fb9272000000000
def wA1 : Nat := 0x3feeb22c00000000
def wB1 : Nat := 0x3fd29f8000000000
def wA2 : Nat := 0x3fec4a2200000000
def wB2 : Nat := 0x3fde3e0000000000
def wA3 : Nat := 0x3fe8cbc800000000
def wB3 : Nat := 0x3fe4597e00000000

/-- The line of the coefficient words `wa`, `wb` at `(M, m)`. -/
def lineF (wa wb : Nat) (M m : Binary64) : Binary64 :=
  (ExecFloat.Binary.ofNatBits wa : Binary64) * M + (ExecFloat.Binary.ofNatBits wb : Binary64) * m

/-- The largest of the four lines at `(M, m)`. -/
def k4Of (M m : Binary64) : Binary64 :=
  max64 (max64 (lineF wA0 wB0 M m) (lineF wA1 wB1 M m)) (max64 (lineF wA2 wB2 M m) (lineF wA3 wB3 M m))

/-- The kernel: the four lines at `max(|x|, |y|)`, `min(|x|, |y|)`. -/
def k4K (x y : Binary32) : Binary64 :=
  k4Of (extF (if decide (ExecFloat.Binary.abs x < ExecFloat.Binary.abs y) = true
      then ExecFloat.Binary.abs y else ExecFloat.Binary.abs x))
    (extF (if decide (ExecFloat.Binary.abs x < ExecFloat.Binary.abs y) = true
      then ExecFloat.Binary.abs x else ExecFloat.Binary.abs y))

/-- `hypotf` within `2^16` ulp. -/
def hypotfP16 : Binary32 → Binary32 → Binary32 := hShell fun x y => rndF (k4K x y)

/-- A line of decoded words. -/
theorem dot_words {M m : Binary32} {wa wb : Nat} {qa qb : ℚ} (fM : F32.Fin32 M) (fm : F32.Fin32 m)
    (hm0 : 0 ≤ F32.val m) (hmM : F32.val m ≤ F32.val M) (ha : decodes wa qa = true)
    (hb : decodes wb qb = true) (ha0 : (0 : ℝ) ≤ qa) (ha2 : (qa : ℝ) ≤ 2) (hb0 : (0 : ℝ) ≤ qb)
    (hb2 : (qb : ℝ) ≤ 2) :
    Fin64 (lineF wa wb (extF M) (extF m)) ∧ 0 ≤ val (lineF wa wb (extF M) (extF m)) ∧
      |val (lineF wa wb (extF M) (extF m)) - ((qa : ℝ) * F32.val M + (qb : ℝ) * F32.val m)| ≤
        ((qa : ℝ) * F32.val M + (qb : ℝ) * F32.val m) / 2 ^ 48 + F32.val M / 2 ^ 90 := by
  obtain ⟨fa, va⟩ := of_decodes ha
  obtain ⟨fb, vb⟩ := of_decodes hb
  have := dot_spec fM fm hm0 hmM fa fb (va ▸ ha0) (va ▸ ha2) (vb ▸ hb0) (vb ▸ hb2)
  rwa [va, vb] at this

/-- One line against `h`: above. -/
theorem k4_up {L S h M : ℝ} (e : |L - S| ≤ S / 2 ^ 48 + M / 2 ^ 90) (hS : S ≤ 401 / 400 * h)
    (hM : M ≤ h) (h0 : 0 ≤ h) : L - h ≤ (1 / 400 + 1 / 2 ^ 40) * h := by
  have := (abs_le.1 e).2
  linarith only [this, hS, hM, h0]

/-- One line against `h`: below. -/
theorem k4_lo {L S h M : ℝ} (e : |L - S| ≤ S / 2 ^ 48 + M / 2 ^ 90) (hS : S ≤ 401 / 400 * h)
    (hS' : 399 / 400 * h ≤ S) (hM : M ≤ h) : -((1 / 400 + 1 / 2 ^ 40) * h) ≤ L - h := by
  have := (abs_le.1 e).1
  linarith only [this, hS, hS', hM]

/-- The kernel on `M ≥ m ≥ 0`: within `(1/400 + 2^-40)·h`. -/
theorem k4_core {M m : Binary32} (fM : F32.Fin32 M) (fm : F32.Fin32 m) (hm0 : 0 ≤ F32.val m)
    (hmM : F32.val m ≤ F32.val M) :
    Fin64 (k4Of (extF M) (extF m)) ∧ 0 ≤ val (k4Of (extF M) (extF m)) ∧
      |val (k4Of (extF M) (extF m)) - Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2)| ≤
        (1 / 400 + 1 / 2 ^ 40) * Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2) := by
  obtain ⟨f0, p0, e0⟩ := dot_words (wa := wA0) (wb := wB0) (qa := 1046045 / 1048576)
    (qb := 51513 / 524288) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f1, p1, e1⟩ := dot_words (wa := wA1) (wb := wB1) (qa := 502923 / 524288)
    (qb := 9535 / 32768) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f2, p2, e2⟩ := dot_words (wa := wA2) (wb := wB2) (qa := 926993 / 1048576)
    (qb := 3871 / 8192) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f3, p3, e3⟩ := dot_words (wa := wA3) (wb := wB3) (qa := 203129 / 262144)
    (qb := 666815 / 1048576) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at e0 e1 e2 e3
  obtain ⟨f01, v01⟩ := max64_spec f0 f1
  obtain ⟨f23, v23⟩ := max64_spec f2 f3
  obtain ⟨f, v⟩ := max64_spec f01 f23
  unfold k4Of
  refine ⟨f, ?_, ?_⟩
  · rw [v, v01]; exact (p0.trans (le_max_left _ _)).trans (le_max_left _ _)
  obtain ⟨⟨u0, u1, u2, u3⟩, lo⟩ := k4_real hm0 hmM
  have hMh := le_norm2 (m := F32.val m) (hm0.trans hmM)
  have hh0 : 0 ≤ Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2) := Real.sqrt_nonneg _
  rw [v, v01, v23]
  generalize Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2) = h at *
  generalize val (lineF wA0 wB0 (extF M) (extF m)) = L0 at *
  generalize val (lineF wA1 wB1 (extF M) (extF m)) = L1 at *
  generalize val (lineF wA2 wB2 (extF M) (extF m)) = L2 at *
  generalize val (lineF wA3 wB3 (extF M) (extF m)) = L3 at *
  have d0 := k4_up e0 u0 hMh hh0
  have d1 := k4_up e1 u1 hMh hh0
  have d2 := k4_up e2 u2 hMh hh0
  have d3 := k4_up e3 u3 hMh hh0
  rw [abs_le]; constructor
  · rcases lo with l | l | l | l
    · have := k4_lo e0 u0 l hMh
      linarith only [this, le_max_left L0 L1, le_max_left (max L0 L1) (max L2 L3)]
    · have := k4_lo e1 u1 l hMh
      linarith only [this, le_max_right L0 L1, le_max_left (max L0 L1) (max L2 L3)]
    · have := k4_lo e2 u2 l hMh
      linarith only [this, le_max_left L2 L3, le_max_right (max L0 L1) (max L2 L3)]
    · have := k4_lo e3 u3 l hMh
      linarith only [this, le_max_right L2 L3, le_max_right (max L0 L1) (max L2 L3)]
  · rw [sub_le_iff_le_add]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · linarith only [d0]
    · linarith only [d1]
    · linarith only [d2]
    · linarith only [d3]

end Mathri.Hypot.F32
