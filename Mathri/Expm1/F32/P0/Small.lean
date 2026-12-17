/-
The polynomial of the binary32 `expm1` `p0` programs in any rounding mode `m`, for
`0 < |x| ≤ 2^-10`: `y = x·(1 + 2^-30 + x·(1/2 + x·C3))` (with or without FMA) lies within
`2^-29·|e^x - 1|` of `e^x - 1` (`em1SmallM_err`). The roundings add at most `2^-50·|x|`, and
`P = x + x²/2 + C3·x³` is within `2^-34·|x|` of `e^x - 1` (Taylor's polynomial of degree 3, and
`|C3 - 1/6| = 2^-55/3`); the `2^-30·x` makes the last rounding inexact on a tiny `x`.
-/
module

public import Mathri.Expm1.F32.P0.Fn
import Mathri.Expm1.Real
import Mathri.F64.Mode
import Mathri.F32.Grid

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `C3` as a rational. -/
def c3Q : ℚ := 6004799503160661 / 2 ^ 55

theorem wC3_spec : Fin64 (f64w wC3) ∧ val (f64w wC3) = ((c3Q : ℚ) : ℝ) :=
  of_decodes (w := wC3) (q := c3Q) (by decide +kernel)

theorem wHalf_spec : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  have := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel); simpa using this

theorem wOne_spec : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  have := of_decodes (w := wOne) (q := 1) (by decide +kernel); simpa using this

theorem wOneP_spec : Fin64 (f64w wOneP) ∧ val (f64w wOneP) = 1 + 1 / 2 ^ 30 := by
  have := of_decodes (w := wOneP) (q := 1073741825 / 1073741824) (by decide +kernel)
  refine ⟨this.1, ?_⟩; rw [this.2]; norm_num

private theorem two_u : 2 * u = 1 / 2 ^ 52 := by norm_num

/-- A nonzero binary32 is at least `2^-149` in magnitude (as `Mathri.F32.min_le_abs_val`). -/
theorem min_le_abs32 {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| := by
  obtain ⟨n, e, hv, -, he⟩ := F32.onGrid_val hx
  rw [hv] at h0 ⊢
  have hn : n ≠ 0 := by rintro rfl; simp at h0
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  calc (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) := by norm_num
    _ ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
    _ = 1 * 2 ^ e := (one_mul _).symm
    _ ≤ |(n : ℝ)| * 2 ^ e := mul_le_mul_of_nonneg_right h1 (by positivity)

/-- The rounding errors without FMA, against the real polynomial `P = X·(1 + 2^-30 + X·(1/2 + X·c))`. -/
private theorem small_round_nf (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hX : |F32.val x| ≤ 1 / 2 ^ 10) :
    Fin64 (em1SmallM m false (extM m x)) ∧
      |val (em1SmallM m false (extM m x)) -
          F32.val x * (1 + 1 / 2 ^ 30 + F32.val x * (1 / 2 + F32.val x * ((c3Q : ℚ) : ℝ)))| ≤
        |F32.val x| * (3 / 2 ^ 51) + 3 * (2 * η) := by
  obtain ⟨fx, vx⟩ := extM_spec m hx
  obtain ⟨fc, vc⟩ := wC3_spec
  obtain ⟨fh, vh⟩ := wHalf_spec
  obtain ⟨f1, v1⟩ := wOneP_spec
  obtain ⟨t, ht, ht0, ht1⟩ : ∃ t : ℝ, 2 * η = t ∧ 0 ≤ t ∧ t ≤ 1 / 2 ^ 60 :=
    ⟨_, rfl, by positivity, by norm_num⟩
  rw [ht]
  set X := F32.val x
  generalize hoe : (1 + 1 / 2 ^ 30 : ℝ) = o at v1 ⊢
  have ho0 : 0 < o := by rw [← hoe]; norm_num
  set c : ℝ := ((c3Q : ℚ) : ℝ)
  have hc0 : 0 ≤ c := by simp only [c, c3Q]; norm_num
  have hc1 : c ≤ 1 / 5 := by simp only [c, c3Q]; norm_num
  obtain ⟨hX1, hX2⟩ := abs_le.1 hX
  have hXa : |X| ≤ 1 := hX.trans (by norm_num)
  have hxa : |val (extM m x)| ≤ 1 / 2 ^ 10 := by rw [vx]; exact hX
  have hca : |val (f64w wC3)| ≤ 1 / 5 := by rw [vc, abs_of_nonneg hc0]; exact hc1
  have hha : |val (f64w wHalf)| ≤ 1 / 2 := by rw [vh]; norm_num
  have h1a : |val (f64w wOneP)| ≤ 2 := by rw [v1, abs_of_pos ho0, ← hoe]; norm_num
  -- p1 = x·c, a = 1/2 + p1, p2 = x·a, b = 1′ + p2, y = x·b
  obtain ⟨fp1, ep1, bp1⟩ := rm_mul m fx fc hxa hca (by norm_num)
  set p1 := mul64M m (extM m x) (f64w wC3)
  rw [vx, vc, two_u, ht] at ep1
  have hXc : |X * c| ≤ 1 / 2 ^ 12 := by
    rw [abs_mul, abs_of_nonneg hc0]
    calc |X| * c ≤ 1 / 2 ^ 10 * (1 / 5) := mul_le_mul hX hc1 hc0 (by norm_num)
      _ ≤ 1 / 2 ^ 12 := by norm_num
  have hp1 : |val p1| ≤ 1 / 2 ^ 11 := by
    have := abs_sub_abs_le_abs_sub (val p1) (X * c)
    have : 1 / 2 ^ 52 * |X * c| ≤ 1 / 2 ^ 52 := by
      have := mul_le_mul_of_nonneg_left (hXc.trans (by norm_num : (1 : ℝ) / 2 ^ 12 ≤ 1))
        (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
      linarith only [this, ht0, ht1]
    linarith only [ep1, hXc, this, ‹|val p1| - |X * c| ≤ _›, ht0, ht1]
  obtain ⟨fa, ea, ba⟩ := rm_add m fh fp1 hha hp1 (by norm_num)
  set a := add64M m (f64w wHalf) p1
  rw [vh, two_u, ht] at ea
  have ha : |val a| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val a) (1 / 2 + val p1)
    have h2 : |1 / 2 + val p1| ≤ 1 / 2 + 1 / 2 ^ 11 :=
      (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hp1, ht0, ht1])
    have h3 : 1 / 2 ^ 52 * |1 / 2 + val p1| ≤ 1 / 2 ^ 52 := by
      have := mul_le_mul_of_nonneg_left (h2.trans (by norm_num : (1 : ℝ) / 2 + 1 / 2 ^ 11 ≤ 1))
        (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
      linarith only [this, ht0, ht1]
    linarith only [this, h2, h3, ea, ht0, ht1]
  obtain ⟨fp2, ep2, bp2⟩ := rm_mul m fx fa hxa ha (by norm_num)
  set p2 := mul64M m (extM m x) a
  rw [vx, two_u, ht] at ep2
  have hp2 : |val p2| ≤ 1 / 2 ^ 9 := by
    have hXa' : |X * val a| ≤ 1 / 2 ^ 10 := by
      rw [abs_mul]; calc |X| * |val a| ≤ 1 / 2 ^ 10 * 1 := mul_le_mul hX ha (abs_nonneg _) (by norm_num)
        _ = 1 / 2 ^ 10 := by norm_num
    have := abs_sub_abs_le_abs_sub (val p2) (X * val a)
    have h3 : 1 / 2 ^ 52 * |X * val a| ≤ 1 / 2 ^ 52 := by
      have := mul_le_mul_of_nonneg_left (hXa'.trans (by norm_num : (1 : ℝ) / 2 ^ 10 ≤ 1))
        (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
      linarith only [this, ht0, ht1]
    linarith only [this, hXa', h3, ep2, ht0, ht1]
  obtain ⟨fb, eb, bb⟩ := rm_add m f1 fp2 h1a hp2 (by norm_num)
  set b := add64M m (f64w wOneP) p2
  rw [v1, two_u, ht] at eb
  have hb : |val b| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val b) (o + val p2)
    have h2 : |o + val p2| ≤ 1 + 1 / 2 ^ 8 :=
      (abs_add_le _ _).trans (by rw [abs_of_pos ho0]; linarith only [hp2, hoe, ht0, ht1])
    have h3 : 1 / 2 ^ 52 * |o + val p2| ≤ 1 / 2 ^ 52 * 2 := by
      exact mul_le_mul_of_nonneg_left (h2.trans (by norm_num)) (by norm_num)
    linarith only [this, h2, h3, eb, ht0, ht1]
  obtain ⟨fy, ey, -⟩ := rm_mul m fx fb hxa hb (by norm_num)
  rw [vx, two_u, ht] at ey
  refine ⟨fy, ?_⟩
  show |val (mul64M m (extM m x) b) - _| ≤ _
  -- assemble
  have hb1 : |val b - (o + val p2)| ≤ 1 / 2 ^ 52 * (1 + 1 / 2 ^ 8) + t := by
    have h2 : |o + val p2| ≤ 1 + 1 / 2 ^ 8 :=
      (abs_add_le _ _).trans (by rw [abs_of_pos ho0]; linarith only [hp2, hoe, ht0, ht1])
    have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [eb, this, ht0, ht1]
  have ha1 : |val a - (1 / 2 + val p1)| ≤ 1 / 2 ^ 52 + t := by
    have h2 : |1 / 2 + val p1| ≤ 1 :=
      (abs_add_le _ _).trans (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [hp1, ht0, ht1])
    have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [ea, this, ht0, ht1]
  have hp11 : |val p1 - X * c| ≤ 1 / 2 ^ 52 * |X| + t := by
    have : |X * c| ≤ |X| := by
      rw [abs_mul, abs_of_nonneg hc0]
      exact mul_le_of_le_one_right (abs_nonneg _) (hc1.trans (by norm_num))
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [ep1, this, ht0, ht1]
  have hp21 : |val p2 - X * val a| ≤ 1 / 2 ^ 52 * |X| + t := by
    have : |X * val a| ≤ |X| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ha
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [ep2, this, ht0, ht1]
  have hy1 : |val (mul64M m (extM m x) b) - X * val b| ≤ 1 / 2 ^ 52 * (2 * |X|) + t := by
    have : |X * val b| ≤ 2 * |X| := by
      rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [ey, this, ht0, ht1]
  -- y - P = (y - X b) + X (b - (1 + p2)) + X (p2 - X a) + X² (a - (1/2 + p1)) + X² (p1 - X c)
  have e : val (mul64M m (extM m x) b) - X * (o + X * (1 / 2 + X * c)) =
      (val (mul64M m (extM m x) b) - X * val b) + X * (val b - (o + val p2)) +
        X * (val p2 - X * val a) + X * X * (val a - (1 / 2 + val p1)) +
        X * X * (val p1 - X * c) := by ring
  rw [e]
  have t1 := abs_add_le (val (mul64M m (extM m x) b) - X * val b + X * (val b - (o + val p2)) +
    X * (val p2 - X * val a) + X * X * (val a - (1 / 2 + val p1))) (X * X * (val p1 - X * c))
  have t2 := abs_add_le (val (mul64M m (extM m x) b) - X * val b + X * (val b - (o + val p2)) +
    X * (val p2 - X * val a)) (X * X * (val a - (1 / 2 + val p1)))
  have t3 := abs_add_le (val (mul64M m (extM m x) b) - X * val b + X * (val b - (o + val p2)))
    (X * (val p2 - X * val a))
  have t4 := abs_add_le (val (mul64M m (extM m x) b) - X * val b) (X * (val b - (o + val p2)))
  have hXX : |X * X| ≤ |X| / 2 ^ 10 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hX (abs_nonneg X); linarith only [this, ht0, ht1]
  have m1 : |X * (val b - (o + val p2))| ≤ |X| * (1 / 2 ^ 52 * (1 + 1 / 2 ^ 8) + t) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
  have m2 : |X * (val p2 - X * val a)| ≤ |X| * (1 / 2 ^ 52 * |X| + t) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp21 (abs_nonneg _)
  have m3 : |X * X * (val a - (1 / 2 + val p1))| ≤ |X| / 2 ^ 10 * (1 / 2 ^ 52 + t) := by
    rw [abs_mul]; exact mul_le_mul hXX ha1 (abs_nonneg _) (by positivity)
  have m4 : |X * X * (val p1 - X * c)| ≤ |X| / 2 ^ 10 * (1 / 2 ^ 52 * |X| + t) := by
    rw [abs_mul]; exact mul_le_mul hXX hp11 (abs_nonneg _) (by positivity)
  have hX0 : 0 ≤ |X| := abs_nonneg X
  have q1 : |X| * (1 / 2 ^ 52 * |X|) ≤ |X| * (1 / 2 ^ 62) := by
    refine mul_le_mul_of_nonneg_left ?_ hX0; linarith only [hX, ht0, ht1]
  have q2 : |X| / 2 ^ 10 * (1 / 2 ^ 52 * |X|) ≤ |X| * (1 / 2 ^ 72) := by
    have : |X| / 2 ^ 10 * (1 / 2 ^ 52 * |X|) = |X| * (|X| / 2 ^ 62) := by ring
    rw [this]; refine mul_le_mul_of_nonneg_left ?_ hX0; linarith only [hX, ht0, ht1]
  have q3 : |X| ≤ 1 := hXa
  have qt1 : |X| * t ≤ t / 2 ^ 10 := by
    have := mul_le_mul_of_nonneg_right hX ht0; linarith only [this, ht0, ht1]
  have qt2 : |X| / 2 ^ 10 * t ≤ t / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_right hX ht0; linarith only [this, ht0, ht1]
  linarith only [t1, t2, t3, t4, hy1, m1, m2, m3, m4, q1, q2, q3, hX0, qt1, qt2, ht0, ht0, ht1]

/-- The rounding errors with FMA. -/
private theorem small_round_f (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hX : |F32.val x| ≤ 1 / 2 ^ 10) :
    Fin64 (em1SmallM m true (extM m x)) ∧
      |val (em1SmallM m true (extM m x)) -
          F32.val x * (1 + 1 / 2 ^ 30 + F32.val x * (1 / 2 + F32.val x * ((c3Q : ℚ) : ℝ)))| ≤
        |F32.val x| * (3 / 2 ^ 51) + 3 * (2 * η) := by
  obtain ⟨fx, vx⟩ := extM_spec m hx
  obtain ⟨fc, vc⟩ := wC3_spec
  obtain ⟨fh, vh⟩ := wHalf_spec
  obtain ⟨f1, v1⟩ := wOneP_spec
  obtain ⟨t, ht, ht0, ht1⟩ : ∃ t : ℝ, 2 * η = t ∧ 0 ≤ t ∧ t ≤ 1 / 2 ^ 60 :=
    ⟨_, rfl, by positivity, by norm_num⟩
  rw [ht]
  set X := F32.val x
  generalize hoe : (1 + 1 / 2 ^ 30 : ℝ) = o at v1 ⊢
  have ho0 : 0 < o := by rw [← hoe]; norm_num
  set c : ℝ := ((c3Q : ℚ) : ℝ)
  have hc0 : 0 ≤ c := by simp only [c, c3Q]; norm_num
  have hc1 : c ≤ 1 / 5 := by simp only [c, c3Q]; norm_num
  obtain ⟨hX1, hX2⟩ := abs_le.1 hX
  have hXa : |X| ≤ 1 := hX.trans (by norm_num)
  have hxa : |val (extM m x)| ≤ 1 / 2 ^ 10 := by rw [vx]; exact hX
  have hca : |val (f64w wC3)| ≤ 1 / 5 := by rw [vc, abs_of_nonneg hc0]; exact hc1
  have hha : |val (f64w wHalf)| ≤ 1 / 2 := by rw [vh]; norm_num
  have h1a : |val (f64w wOneP)| ≤ 2 := by rw [v1, abs_of_pos ho0, ← hoe]; norm_num
  -- a = fma(x, c, 1/2), b = fma(x, a, 1′), y = x·b
  obtain ⟨fa, ea, -⟩ := rm_fma m fx fc fh hxa hca hha (by norm_num)
  set a := fma64M m (extM m x) (f64w wC3) (f64w wHalf)
  rw [vx, vc, vh, two_u, ht] at ea
  have hA : |X * c + 1 / 2| ≤ 1 / 2 + 1 / 2 ^ 12 := by
    have : |X * c| ≤ 1 / 2 ^ 12 := by
      rw [abs_mul, abs_of_nonneg hc0]
      calc |X| * c ≤ 1 / 2 ^ 10 * (1 / 5) := mul_le_mul hX hc1 hc0 (by norm_num)
        _ ≤ 1 / 2 ^ 12 := by norm_num
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [this, ht0, ht1]
  have ha1 : |val a - (X * c + 1 / 2)| ≤ 1 / 2 ^ 52 + t := by
    have := mul_le_mul_of_nonneg_left (hA.trans (by norm_num : (1 : ℝ) / 2 + 1 / 2 ^ 12 ≤ 1))
      (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [ea, this, ht0, ht1]
  have ha : |val a| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val a) (X * c + 1 / 2)
    linarith only [this, ha1, hA, ht0, ht1]
  obtain ⟨fb, eb, -⟩ := rm_fma m fx fa f1 hxa ha h1a (by norm_num)
  set b := fma64M m (extM m x) a (f64w wOneP)
  rw [vx, v1, two_u, ht] at eb
  have hB : |X * val a + o| ≤ 1 + 1 / 2 ^ 9 := by
    have : |X * val a| ≤ 1 / 2 ^ 10 := by
      rw [abs_mul]; calc |X| * |val a| ≤ 1 / 2 ^ 10 * 1 := mul_le_mul hX ha (abs_nonneg _) (by norm_num)
        _ = 1 / 2 ^ 10 := by norm_num
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos ho0]; linarith only [this, hoe, ht0, ht1]
  have hb1 : |val b - (X * val a + o)| ≤ 1 / 2 ^ 52 * (1 + 1 / 2 ^ 9) + t := by
    have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [eb, this, ht0, ht1]
  have hb : |val b| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val b) (X * val a + o)
    linarith only [this, hb1, hB, ht0, ht1]
  obtain ⟨fy, ey, -⟩ := rm_mul m fx fb hxa hb (by norm_num)
  rw [vx, two_u, ht] at ey
  refine ⟨fy, ?_⟩
  show |val (mul64M m (extM m x) b) - _| ≤ _
  have hy1 : |val (mul64M m (extM m x) b) - X * val b| ≤ 1 / 2 ^ 52 * (2 * |X|) + t := by
    have : |X * val b| ≤ 2 * |X| := by
      rw [abs_mul, mul_comm 2]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
    have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
    linarith only [ey, this, ht0, ht1]
  have e : val (mul64M m (extM m x) b) - X * (o + X * (1 / 2 + X * c)) =
      (val (mul64M m (extM m x) b) - X * val b) + X * (val b - (X * val a + o)) +
        X * X * (val a - (X * c + 1 / 2)) := by ring
  rw [e]
  have t1 := abs_add_le (val (mul64M m (extM m x) b) - X * val b + X * (val b - (X * val a + o)))
    (X * X * (val a - (X * c + 1 / 2)))
  have t2 := abs_add_le (val (mul64M m (extM m x) b) - X * val b) (X * (val b - (X * val a + o)))
  have hXX : |X * X| ≤ |X| / 2 ^ 10 := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hX (abs_nonneg X); linarith only [this, ht0, ht1]
  have m1 : |X * (val b - (X * val a + o))| ≤
      |X| * (1 / 2 ^ 52 * (1 + 1 / 2 ^ 9) + t) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb1 (abs_nonneg _)
  have m2 : |X * X * (val a - (X * c + 1 / 2))| ≤ |X| / 2 ^ 10 * (1 / 2 ^ 52 + t) := by
    rw [abs_mul]; exact mul_le_mul hXX ha1 (abs_nonneg _) (by positivity)
  have hX0 : 0 ≤ |X| := abs_nonneg X
  have q3 : |X| ≤ 1 := hXa
  have qt1 : |X| * t ≤ t / 2 ^ 10 := by
    have := mul_le_mul_of_nonneg_right hX ht0; linarith only [this, ht0, ht1]
  have qt2 : |X| / 2 ^ 10 * t ≤ t / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_right hX ht0; linarith only [this, ht0, ht1]
  linarith only [t1, t2, hy1, m1, m2, q3, hX0, qt1, qt2, ht0, ht0, ht1]

/-- The rounding errors, against the real polynomial `P = X·(1 + 2^-30 + X·(1/2 + X·c))`. -/
private theorem small_round (m : Mode) (fma : Bool) {x : Binary32} (hx : F32.Fin32 x)
    (hX : |F32.val x| ≤ 1 / 2 ^ 10) :
    Fin64 (em1SmallM m fma (extM m x)) ∧
      |val (em1SmallM m fma (extM m x)) -
          F32.val x * (1 + 1 / 2 ^ 30 + F32.val x * (1 / 2 + F32.val x * ((c3Q : ℚ) : ℝ)))| ≤
        |F32.val x| * (3 / 2 ^ 51) + 3 * (2 * η) := by
  cases fma
  · exact small_round_nf m hx hX
  · exact small_round_f m hx hX

/-- **The polynomial against `e^x - 1`**, in any mode, with or without FMA. -/
theorem em1SmallM_err (m : Mode) (fma : Bool) {x : Binary32} (hx : F32.Fin32 x)
    (hx0 : F32.val x ≠ 0) (hX : |F32.val x| ≤ 1 / 2 ^ 10) :
    Fin64 (em1SmallM m fma (extM m x)) ∧
      |val (em1SmallM m fma (extM m x)) - (Real.exp (F32.val x) - 1)| ≤
        1 / 2 ^ 29 * |Real.exp (F32.val x) - 1| := by
  obtain ⟨fy, ey⟩ := small_round m fma hx hX
  refine ⟨fy, ?_⟩
  set X := F32.val x
  set c : ℝ := ((c3Q : ℚ) : ℝ)
  have hXa : |X| ≤ 1 := hX.trans (by norm_num)
  have hX0 : 0 ≤ |X| := abs_nonneg X
  -- `|X| ≥ 2^-149`: a nonzero binary32
  have hmin : 1 / 2 ^ 149 ≤ |X| := min_le_abs32 hx hx0
  have hT := expm1_taylor3 hXa
  have hc : |c - 1 / 6| ≤ 1 / 2 ^ 56 := by simp only [c, c3Q]; norm_num
  have hG := abs_expm1_ge hXa
  -- `P - (e^X - 1) = X³(c - 1/6) - (e^X - 1 - T3)`
  have e : X * (1 + 1 / 2 ^ 30 + X * (1 / 2 + X * c)) - (Real.exp X - 1) =
      X / 2 ^ 30 + (X ^ 3 * (c - 1 / 6) - (Real.exp X - 1 - (X + X ^ 2 / 2 + X ^ 3 / 6))) := by ring
  have hX3 : |X ^ 3| ≤ |X| / 2 ^ 20 := by
    rw [abs_pow, pow_succ, pow_two]
    have h1 : |X| * |X| ≤ 1 / 2 ^ 20 := by
      have := mul_le_mul hX hX hX0 (by norm_num); linarith only [this]
    have := mul_le_mul_of_nonneg_right h1 hX0; linarith only [this]
  have hX4 : |X| ^ 4 ≤ |X| / 2 ^ 30 := by
    have h1 : |X| ^ 3 ≤ 1 / 2 ^ 30 := by
      have := pow_le_pow_left₀ hX0 hX 3; linarith only [this]
    have : |X| ^ 4 = |X| * |X| ^ 3 := by ring
    rw [this]; have := mul_le_mul_of_nonneg_left h1 hX0; linarith only [this]
  have hP : |X * (1 + 1 / 2 ^ 30 + X * (1 / 2 + X * c)) - (Real.exp X - 1)| ≤ |X| / 2 ^ 30 + |X| / 2 ^ 34 := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 30)]
    have hs : |X ^ 3 * (c - 1 / 6) - (Real.exp X - 1 - (X + X ^ 2 / 2 + X ^ 3 / 6))| ≤ |X| / 2 ^ 34 := by
      refine (abs_sub _ _).trans ?_
      have m1 : |X ^ 3 * (c - 1 / 6)| ≤ |X| / 2 ^ 20 * (1 / 2 ^ 56) := by
        rw [abs_mul]; exact mul_le_mul hX3 hc (abs_nonneg _) (by positivity)
      have m2 : |X| ^ 4 * (5 / 96) ≤ |X| / 2 ^ 30 * (5 / 96) :=
        mul_le_mul_of_nonneg_right hX4 (by norm_num)
      linarith only [m1, m2, hT, hX0]
    linarith only [hs]
  have hη : 3 * (2 * η) ≤ |X| / 2 ^ 900 := by
    have := div_le_div_of_nonneg_right hmin (by positivity : (0 : ℝ) ≤ 2 ^ 900)
    have e2 : (1 : ℝ) / 2 ^ 149 / 2 ^ 900 = 1 / 2 ^ 1049 := by norm_num
    have e3 : 3 * (2 * η) ≤ 1 / 2 ^ 1049 := by norm_num
    linarith only [this, e2, e3]
  have h1 := abs_sub_le (val (em1SmallM m fma (extM m x))) (X * (1 + 1 / 2 ^ 30 + X * (1 / 2 + X * c)))
    (Real.exp X - 1)
  have hG' : |X| * (1 - 1 / 2 ^ 10) ≤ |Real.exp X - 1| := by
    have : |X| * (1 - 1 / 2 ^ 10) ≤ |X| * (1 - |X|) :=
      mul_le_mul_of_nonneg_left (by linarith only [hX]) hX0
    linarith only [this, hG]
  linarith only [h1, ey, hP, hη, hG', hX0]

end Mathri.Expm1
