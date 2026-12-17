/-
The polynomial path of the CellPoly `expm1f` in any rounding mode `m`, for `2^-25 ≤ |x| < 2^-10`:
`y = x + x²·(1/2 + x·(S3 + x·(S4 + x·S5)))` lies within `2·2^-52·|e^x - 1|` of `e^x - 1`
(`crSmallM_err`). The nine roundings add at most `2^-52·|x|·(1 + 2^-5)` (`small_alg`), and the
polynomial is within `2^-54·|x|` of `e^x - 1` (Taylor's polynomial of degree 5, and
`|S3 - 1/6| = 2^-55/3`, `|S4 - 1/24| = 2^-57/3`, `|S5 - 1/120| < 2^-62`).
-/
module

public import Mathri.Expm1.F32.CR.Fn
import Mathri.Expm1.Real
import Mathri.Sinh.F32.CR.CellPoly.Finish
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.Sinh FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

theorem wS3_spec : Fin64 (f64w wS3) ∧ val (f64w wS3) = 6004799503160661 / 2 ^ 55 := by
  have := of_decodes (w := wS3) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  refine ⟨this.1, ?_⟩; rw [this.2]; norm_num

theorem wS5_spec : Fin64 (f64w wS5) ∧ val (f64w wS5) = 4803839602528529 / 2 ^ 59 := by
  have := of_decodes (w := wS5) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel)
  refine ⟨this.1, ?_⟩; rw [this.2]; norm_num

theorem wS4_spec : Fin64 (f64w wS4) ∧ val (f64w wS4) = 6004799503160661 / 2 ^ 57 := by
  have := of_decodes (w := wS4) (q := 6004799503160661 / 2 ^ 57) (by decide +kernel)
  refine ⟨this.1, ?_⟩; rw [this.2]; norm_num

/-- `|a·b| ≤ A·B` from `|a| ≤ A`, `|b| ≤ B`. -/
private theorem amul {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

/-- `|a + b| ≤ A + B`. -/
private theorem aadd {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B :=
  (abs_add_le _ _).trans (add_le_add ha hb)

/-- One rounding: `|r - e| ≤ δ·|e| + t` and `|e| ≤ B` give `|r - e| ≤ δ·B + t` and
`|r| ≤ B + δ·B + t`. -/
private theorem rstep {r e B t : ℝ} (h : |r - e| ≤ 1 / 2 ^ 52 * |e| + t) (hB : |e| ≤ B) :
    |r - e| ≤ B / 2 ^ 52 + t ∧ |r| ≤ B + B / 2 ^ 52 + t := by
  have h1 : 1 / 2 ^ 52 * |e| ≤ B / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [this]
  have h2 := abs_sub_abs_le_abs_sub r e
  constructor <;> linarith only [h, h1, h2, hB]

/-- **The roundings**, on reals: the nine steps against
`P = X + X²·(1/2 + X·(s3 + X·(s4 + X·s5)))`. -/
theorem small_alg {X s3 s4 s5 p0 b0 p1 a1 p2 a2 x2 p3 y t : ℝ} (hA : |X| ≤ 1 / 2 ^ 10)
    (ht0 : 0 ≤ t) (ht : t ≤ |X| / 2 ^ 900) (ht2 : t ≤ |X| * |X| / 2 ^ 900)
    (hs3 : 0 ≤ s3) (hs3' : s3 ≤ 1 / 5) (hs4 : 0 ≤ s4) (hs4' : s4 ≤ 1 / 20)
    (hs5 : 0 ≤ s5) (hs5' : s5 ≤ 1 / 100)
    (h0 : |p0 - X * s5| ≤ 2 * u * |X * s5| + t)
    (hb : |b0 - (s4 + p0)| ≤ 2 * u * |s4 + p0| + t)
    (h1 : |p1 - X * b0| ≤ 2 * u * |X * b0| + t)
    (h2 : |a1 - (s3 + p1)| ≤ 2 * u * |s3 + p1| + t)
    (h3 : |p2 - X * a1| ≤ 2 * u * |X * a1| + t)
    (h4 : |a2 - (1 / 2 + p2)| ≤ 2 * u * |1 / 2 + p2| + t)
    (h5 : |x2 - X * X| ≤ 2 * u * |X * X| + t)
    (h6 : |p3 - x2 * a2| ≤ 2 * u * |x2 * a2| + t)
    (h7 : |y - (X + p3)| ≤ 2 * u * |X + p3| + t) :
    |y - (X + X * X * (1 / 2 + X * (s3 + X * (s4 + X * s5))))| ≤
      |X| * ((1 + 1 / 2 ^ 5) / 2 ^ 52) := by
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at h0 hb h1 h2 h3 h4 h5 h6 h7
  set A := |X|
  have hA0 : 0 ≤ A := abs_nonneg X
  have hs3a : |s3| ≤ 1 / 5 := by rw [abs_of_nonneg hs3]; exact hs3'
  have hs4a : |s4| ≤ 1 / 20 := by rw [abs_of_nonneg hs4]; exact hs4'
  have hs5a : |s5| ≤ 1 / 100 := by rw [abs_of_nonneg hs5]; exact hs5'
  -- p0
  obtain ⟨e0, b0'⟩ := rstep h0 (amul (le_refl A) hs5a)
  have bp0 : |p0| ≤ A / 64 := by linarith only [b0', ht, hA0]
  -- b0
  obtain ⟨eb, bb⟩ := rstep hb (aadd hs4a bp0)
  have bB0 : |b0| ≤ 1 / 16 := by linarith only [bb, ht, hA, hA0]
  have db0 : |b0 - (s4 + X * s5)| ≤ 1 / 8 / 2 ^ 52 := by
    have := abs_sub_le b0 (s4 + p0) (s4 + X * s5)
    have e : s4 + p0 - (s4 + X * s5) = p0 - X * s5 := by ring
    rw [e] at this
    linarith only [this, e0, eb, ht, hA, hA0]
  -- p1
  obtain ⟨e1, b1⟩ := rstep h1 (amul (le_refl A) bB0)
  have bp1 : |p1| ≤ A / 8 := by linarith only [b1, ht, hA0]
  have dp1 : |p1 - X * (s4 + X * s5)| ≤ A * (1 / 4 / 2 ^ 52) := by
    have := abs_sub_le p1 (X * b0) (X * (s4 + X * s5))
    have e : X * b0 - X * (s4 + X * s5) = X * (b0 - (s4 + X * s5)) := by ring
    rw [e] at this
    have m1 := amul (le_refl A) db0
    linarith only [this, e1, m1, ht, hA0]
  -- a1
  obtain ⟨e2, b2⟩ := rstep h2 (aadd hs3a bp1)
  have bA1 : |a1| ≤ 1 / 4 := by linarith only [b2, ht, hA, hA0]
  have da1 : |a1 - (s3 + X * (s4 + X * s5))| ≤ 1 / 2 / 2 ^ 52 := by
    have := abs_sub_le a1 (s3 + p1) (s3 + X * (s4 + X * s5))
    have e : s3 + p1 - (s3 + X * (s4 + X * s5)) = p1 - X * (s4 + X * s5) := by ring
    rw [e] at this
    linarith only [this, dp1, e2, ht, hA, hA0]
  -- p2
  obtain ⟨e3, b3⟩ := rstep h3 (amul (le_refl A) bA1)
  have bp2 : |p2| ≤ A / 2 := by linarith only [b3, ht, hA0]
  have dp2 : |p2 - X * (s3 + X * (s4 + X * s5))| ≤ A * (1 / 2 ^ 52) := by
    have := abs_sub_le p2 (X * a1) (X * (s3 + X * (s4 + X * s5)))
    have e : X * a1 - X * (s3 + X * (s4 + X * s5)) = X * (a1 - (s3 + X * (s4 + X * s5))) := by
      ring
    rw [e] at this
    have m1 := amul (le_refl A) da1
    linarith only [this, e3, m1, ht, hA0]
  -- a2
  have bh : |(1 / 2 : ℝ)| ≤ 1 / 2 := by norm_num
  obtain ⟨e4, b4⟩ := rstep h4 (aadd bh bp2)
  have bA2 : |a2| ≤ 1 := by linarith only [b4, ht, hA, hA0]
  set Q := 1 / 2 + X * (s3 + X * (s4 + X * s5))
  have dQ : |a2 - Q| ≤ 1 / 2 / 2 ^ 51 := by
    have := abs_sub_le a2 (1 / 2 + p2) Q
    have e : 1 / 2 + p2 - Q = p2 - X * (s3 + X * (s4 + X * s5)) := by simp only [Q]; ring
    rw [e] at this
    have : A * (1 / 2 ^ 52) ≤ 1 / 2 ^ 62 := by
      have := mul_le_mul_of_nonneg_right hA (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
      linarith only [this]
    linarith only [‹|a2 - Q| ≤ _›, e4, dp2, this, ht, hA, hA0]
  -- x2
  have bXX : |X * X| ≤ A * A := amul (le_refl A) (le_refl A)
  obtain ⟨e5, b5⟩ := rstep h5 bXX
  have hAA : A * A ≤ A / 2 ^ 10 := by
    have := mul_le_mul_of_nonneg_left hA hA0; linarith only [this]
  have bx2 : |x2| ≤ 2 * (A * A) + t := by linarith only [b5, mul_nonneg hA0 hA0, ht0]
  -- p3
  obtain ⟨e6, b6⟩ := rstep h6 (amul bx2 bA2)
  -- `p3 - X²·Q = (p3 - x2·a2) + (x2 - X²)·a2 + X²·(a2 - Q)`
  have dp3 : |p3 - X * X * Q| ≤ A * A * (4 / 2 ^ 52) + 3 * t := by
    have e : p3 - X * X * Q = (p3 - x2 * a2) + (x2 - X * X) * a2 + X * X * (a2 - Q) := by ring
    rw [e]
    have m1' : |(x2 - X * X) * a2| ≤ (A * A / 2 ^ 52 + t) * 1 := by
      rw [abs_mul]; exact mul_le_mul e5 bA2 (abs_nonneg _) (by positivity)
    have m2 : |X * X * (a2 - Q)| ≤ A * A * (1 / 2 / 2 ^ 51) := amul bXX dQ
    have t1 := aadd (aadd e6 m1') m2
    have hAt : 2 * (A * A) * 1 / 2 ^ 52 ≤ A * A * (2 / 2 ^ 52) := by ring_nf; rfl
    linarith only [t1, hAt, ht0, ht, hA0]
  -- y
  have bXp : |X + p3| ≤ A + 2 * (A * A) := by
    have := abs_sub_abs_le_abs_sub p3 (X * X * Q)
    have bQ : |X * X * Q| ≤ A * A * 1 := by
      refine amul bXX ?_
      have := aadd bh (amul (le_refl A) (aadd hs3a (amul (le_refl A) (aadd hs4a
        (amul (le_refl A) hs5a)))))
      have e2' : A * (1 / 5 + A * (1 / 20 + A * (1 / 100))) ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left hA hA0
        have := mul_le_mul_of_nonneg_left this hA0
        nlinarith only [hA, hA0, this]
      linarith only [this, e2']
    have hq : A * A * (4 / 2 ^ 52) + 3 * t ≤ A * A / 2 := by linarith only [ht2, mul_nonneg hA0 hA0]
    have := aadd (le_refl A) (show |p3| ≤ A * A + A * A / 2 by linarith only [this, bQ, dp3, hq])
    linarith only [this, mul_nonneg hA0 hA0]
  obtain ⟨e7, -⟩ := rstep h7 bXp
  have e : y - (X + X * X * Q) = (y - (X + p3)) + (p3 - X * X * Q) := by ring
  rw [e]
  have := aadd e7 dp3
  have k1 : (A + 2 * (A * A)) / 2 ^ 52 + A * A * (4 / 2 ^ 52) ≤ A * ((1 + 1 / 2 ^ 6) / 2 ^ 52) := by
    linarith only [hAA, hA0]
  have k2 : t + 3 * t ≤ A * (1 / 2 ^ 70) := by linarith only [ht, hA0]
  have k3 : A * ((1 + 1 / 2 ^ 6) / 2 ^ 52) + A * (1 / 2 ^ 70) ≤ A * ((1 + 1 / 2 ^ 5) / 2 ^ 52) := by
    linarith only [hA0]
  linarith only [this, k1, k2, k3]

private theorem pow_le {A : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 1 / 2 ^ 10) (n : ℕ) :
    A ^ (n + 1) ≤ A / 2 ^ (10 * n) := by
  have h1 : A ^ n ≤ (1 / 2 ^ 10) ^ n := pow_le_pow_left₀ hA0 hA n
  have e : ((1 : ℝ) / 2 ^ 10) ^ n = 1 / 2 ^ (10 * n) := by rw [div_pow, one_pow, pow_mul]
  rw [pow_succ, mul_comm, div_eq_mul_one_div A, ← e]
  exact mul_le_mul_of_nonneg_left h1 hA0

/-- **The polynomial path against `e^x - 1`**, in any mode. -/
theorem crSmallM_err (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 2 ^ 25 ≤ |F32.val x|) (hhi : |F32.val x| < 1 / 2 ^ 10) :
    Fin64 (crSmallM m (extM m x)) ∧
      |val (crSmallM m (extM m x)) - (Real.exp (F32.val x) - 1)| ≤
        2 / 2 ^ 52 * |Real.exp (F32.val x) - 1| := by
  obtain ⟨fx, vx⟩ := extM_spec m hx
  obtain ⟨f3, v3⟩ := wS3_spec
  obtain ⟨f4, v4⟩ := wS4_spec
  obtain ⟨f5, v5⟩ := wS5_spec
  obtain ⟨fh, vh⟩ := hcpWHalf
  set X := F32.val x
  have hA : |X| ≤ 1 / 2 ^ 10 := hhi.le
  have hxa : |val (extM m x)| ≤ 1 / 2 ^ 10 := by rw [vx]; exact hA
  set xd := extM m x
  -- the steps, each finite with its bound for the next
  obtain ⟨fp0, ep0, bp0⟩ := rm_mul m fx f5 hxa (show |val (f64w wS5)| ≤ 1 / 100 by
    rw [v5]; norm_num) (by norm_num)
  set p0 := mul64M m xd (f64w wS5)
  obtain ⟨fb0, eb0, bb0⟩ := rm_add m f4 fp0 (show |val (f64w wS4)| ≤ 1 / 20 by
    rw [v4]; norm_num) bp0 (by norm_num)
  set b0 := add64M m (f64w wS4) p0
  obtain ⟨fp1, ep1, bp1⟩ := rm_mul m fx fb0 hxa bb0 (by norm_num)
  set p1 := mul64M m xd b0
  obtain ⟨fa1, ea1, ba1⟩ := rm_add m f3 fp1 (show |val (f64w wS3)| ≤ 1 / 5 by
    rw [v3]; norm_num) bp1 (by norm_num)
  set a1 := add64M m (f64w wS3) p1
  obtain ⟨fp2, ep2, bp2⟩ := rm_mul m fx fa1 hxa ba1 (by norm_num)
  set p2 := mul64M m xd a1
  obtain ⟨fa2, ea2, ba2⟩ := rm_add m fh fp2 (show |val (f64w wHHalf)| ≤ 1 / 2 by
    rw [vh]; norm_num) bp2 (by norm_num)
  set a2 := add64M m (f64w wHHalf) p2
  obtain ⟨fx2, ex2, bx2⟩ := rm_mul m fx fx hxa hxa (by norm_num)
  set x2 := mul64M m xd xd
  obtain ⟨fp3, ep3, bp3⟩ := rm_mul m fx2 fa2 bx2 ba2 (by norm_num)
  set p3 := mul64M m x2 a2
  obtain ⟨fy, ey, -⟩ := rm_add m fx fp3 hxa bp3 (by norm_num)
  refine ⟨fy, ?_⟩
  have ht1 : 2 * η ≤ 1 / 2 ^ 1000 := by
    obtain ⟨t, htd, ht1⟩ : ∃ t : ℝ, 2 * η = t ∧ t ≤ 1 / 2 ^ 1000 := ⟨_, rfl, by norm_num⟩
    rw [htd]; exact ht1
  have ht0 : (0 : ℝ) ≤ 2 * η := by positivity
  have ht : 2 * η ≤ |val xd| / 2 ^ 900 := by
    rw [vx]
    have := div_le_div_of_nonneg_right hlo (by positivity : (0 : ℝ) ≤ 2 ^ 900)
    have e : (1 : ℝ) / 2 ^ 25 / 2 ^ 900 = 1 / 2 ^ 925 := by norm_num
    linarith only [this, e, ht1]
  have ht2 : 2 * η ≤ |val xd| * |val xd| / 2 ^ 900 := by
    rw [vx]
    have := mul_le_mul hlo hlo (by norm_num) (abs_nonneg _)
    have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 900)
    have e : (1 : ℝ) / 2 ^ 25 * (1 / 2 ^ 25) / 2 ^ 900 = 1 / 2 ^ 950 := by norm_num
    linarith only [this, e, ht1]
  have hP0 := small_alg hxa ht0 ht ht2 (by rw [v3]; norm_num) (by rw [v3]; norm_num)
    (by rw [v4]; norm_num) (by rw [v4]; norm_num) (by rw [v5]; norm_num) (by rw [v5]; norm_num)
    ep0 eb0 ep1 ea1 ep2 (by rw [vh] at ea2; exact ea2) ex2 ep3 ey
  have hP : |val (add64M m xd p3) - (X + X * X * (1 / 2 + X * (6004799503160661 / 2 ^ 55 +
      X * (6004799503160661 / 2 ^ 57 + X * (4803839602528529 / 2 ^ 59)))))| ≤
      |X| * ((1 + 1 / 2 ^ 5) / 2 ^ 52) := by
    rw [vx, v3, v4, v5] at hP0; exact hP0
  -- the polynomial against `e^X - 1`
  have hXa : |X| ≤ 1 := hA.trans (by norm_num)
  have hT := expm1_taylor5 hXa
  have hG := abs_expm1_ge hXa
  have hA0 : 0 ≤ |X| := abs_nonneg X
  set F := Real.exp X - 1
  set c3 : ℝ := 6004799503160661 / 2 ^ 55
  set c4 : ℝ := 6004799503160661 / 2 ^ 57
  set c5 : ℝ := 4803839602528529 / 2 ^ 59
  have e : X + X * X * (1 / 2 + X * (c3 + X * (c4 + X * c5))) - F =
      X ^ 3 * (c3 - 1 / 6) + X ^ 4 * (c4 - 1 / 24) + X ^ 5 * (c5 - 1 / 120)
        - (F - (X + X ^ 2 / 2 + X ^ 3 / 6 + X ^ 4 / 24 + X ^ 5 / 120)) := by
    simp only [F]; ring
  have hX3 : |X ^ 3| ≤ |X| / 2 ^ 20 := by rw [abs_pow]; exact pow_le hA0 hA 2
  have hX4 : |X ^ 4| ≤ |X| / 2 ^ 30 := by rw [abs_pow]; exact pow_le hA0 hA 3
  have hX5 : |X ^ 5| ≤ |X| / 2 ^ 40 := by rw [abs_pow]; exact pow_le hA0 hA 4
  have hX6 : |X| ^ 6 ≤ |X| / 2 ^ 50 := pow_le hA0 hA 5
  have hPF : |X + X * X * (1 / 2 + X * (c3 + X * (c4 + X * c5))) - F| ≤ |X| / 2 ^ 54 := by
    rw [e]
    have m1 : |X ^ 3 * (c3 - 1 / 6)| ≤ |X| / 2 ^ 20 * (1 / 2 ^ 56) := amul hX3 (by norm_num [c3])
    have m2 : |X ^ 4 * (c4 - 1 / 24)| ≤ |X| / 2 ^ 30 * (1 / 2 ^ 58) := amul hX4 (by norm_num [c4])
    have m3 : |X ^ 5 * (c5 - 1 / 120)| ≤ |X| / 2 ^ 40 * (1 / 2 ^ 62) := amul hX5 (by norm_num [c5])
    have q1 := abs_sub (X ^ 3 * (c3 - 1 / 6) + X ^ 4 * (c4 - 1 / 24) + X ^ 5 * (c5 - 1 / 120))
      (F - (X + X ^ 2 / 2 + X ^ 3 / 6 + X ^ 4 / 24 + X ^ 5 / 120))
    have q2 := aadd (aadd m1 m2) m3
    have h6 : |X| ^ 6 * (1 / 600) ≤ |X| / 2 ^ 50 / 600 := by linarith only [hX6]
    linarith only [q1, q2, hT, h6, hA0]
  have h1 := abs_sub_le (val (crSmallM m xd))
    (X + X * X * (1 / 2 + X * (c3 + X * (c4 + X * c5)))) F
  have hG' : |X| * (1 - 1 / 2 ^ 10) ≤ |F| := by
    have : |X| * (1 - 1 / 2 ^ 10) ≤ |X| * (1 - |X|) :=
      mul_le_mul_of_nonneg_left (by linarith only [hA]) hA0
    linarith only [this, hG]
  have hy : val (crSmallM m xd) = val (add64M m xd p3) := rfl
  rw [hy] at h1 ⊢
  linarith only [h1, hP, hPF, hG', hA0]

end Mathri.Expm1
