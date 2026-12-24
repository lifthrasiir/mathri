/-
The low part of a `ddAdd` of the fast paths of the correctly rounded binary64 `tgamma`, bounded
against its high part (`fd_add_lo`).
-/
module

public import Mathri.Lgamma.F64.CR.FastDD
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma

set_option exponentiation.threshold 2000

private theorem lo_abs {x y e : ℝ} (h : |x - y| ≤ e) : |x| ≤ |y| + e := by
  have := abs_sub_abs_le_abs_sub x y
  linarith only [this, h]

/-- **The low part of a sum** of double-doubles, against its high part. -/
theorem fd_add_lo {a b : Binary64 × Binary64} (fa : Fin64 a.1) (fal : Fin64 a.2) (fb : Fin64 b.1)
    (fbl : Fin64 b.2) (ha : |val a.1| ≤ 2 ^ 400) (hal : |val a.2| ≤ 1) (hb : |val b.1| ≤ 2 ^ 400)
    (hbl : |val b.2| ≤ 1) :
    |val (ddAdd a b).2| ≤
      1 / 2 ^ 51 * |val (ddAdd a b).1| + 1 / 2 ^ 49 * (|val a.2| + |val b.2|) + 1 / 2 ^ 900 := by
  have big : (2 : ℝ) ^ 400 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, g2, v1, hx⟩ := t2s_spec fa fb (ha.trans big) (hb.trans big)
  set s := t2s a.1 b.1 with hs
  have e : ddAdd a b = f2s s.1 (s.2 + (a.2 + b.2)) := rfl
  set l := |val a.2| + |val b.2| with hl
  have l0 : 0 ≤ l := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have l2 : l ≤ 2 := by linarith only [hal, hbl, hl]
  have hab : |val a.2 + val b.2| ≤ l := abs_add_le _ _
  have p900 : (4 : ℝ) ≤ 2 ^ 1000 := by norm_num
  obtain ⟨fw1, -, ew⟩ := op_add fal fbl (by linarith only [hab, l2, p900])
  set w := a.2 + b.2 with hw
  have hX : |val a.1 + val b.1| ≤ 2 ^ 401 := by
    have h1 := abs_add_le (val a.1) (val b.1)
    have h2 : (2 : ℝ) ^ 401 = 2 ^ 400 + 2 ^ 400 := by norm_num
    linarith only [h1, h2, ha, hb]
  have hs1 := rerr (val a.1 + val b.1)
  rw [← v1] at hs1
  have hs2 : |val s.2| ≤ 1 / 2 ^ 53 * |val a.1 + val b.1| + 1 / 2 ^ 1000 := by
    have e2 : val s.2 = val a.1 + val b.1 - val s.1 := by linarith only [hx]
    rw [e2, abs_sub_comm]; exact hs1
  have hS1 : |val s.1| ≤ 2 ^ 402 := by
    have h1 := abs_le_of_sub hs1
    have h2 : (2 : ℝ) ^ 401 + 1 / 2 ^ 53 * 2 ^ 401 + 1 / 2 ^ 1000 ≤ 2 ^ 402 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [h1, h2, h3, hX]
  have hS2 : |val s.2| ≤ 2 ^ 400 := by
    have h2 : (1 : ℝ) / 2 ^ 53 * 2 ^ 401 + 1 / 2 ^ 1000 ≤ 2 ^ 400 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [hs2, h2, h3]
  have hW : |val w| ≤ 101 / 100 * l + 1 / 2 ^ 1000 := by
    have h1 := abs_le_of_sub ew
    have h2 := mul_le_mul_of_nonneg_left hab (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h3 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) + 1 / 2 ^ 53 ≤ 101 / 100 by norm_num) l0
    linarith only [h1, h2, h3, hab]
  have hsw : |val s.2 + val w| ≤ 2 ^ 401 := by
    have h1 := abs_add_le (val s.2) (val w)
    have h2 : (2 : ℝ) ^ 400 + (101 / 100 * 2 + 1 / 2 ^ 1000) ≤ 2 ^ 401 := by norm_num
    linarith only [h1, h2, hS2, hW, l2]
  obtain ⟨fy, -, ey⟩ := op_add g2 fw1
    (hsw.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  set y := s.2 + w with hy
  have hY : |val y| ≤ 1 / 2 ^ 52 * |val a.1 + val b.1| + 102 / 100 * l + 1 / 2 ^ 950 := by
    have h1 := abs_le_of_sub ey
    have h2 := abs_add_le (val s.2) (val w)
    have c1 : (1 + 1 / 2 ^ 53 : ℝ) * (1 / 2 ^ 53) ≤ 1 / 2 ^ 52 := by norm_num
    have c2 : (1 + 1 / 2 ^ 53 : ℝ) * (101 / 100) ≤ 102 / 100 := by norm_num
    have c3 : (1 + 1 / 2 ^ 53 : ℝ) * (1 / 2 ^ 1000 + 1 / 2 ^ 1000) + 1 / 2 ^ 1000 ≤
        1 / 2 ^ 950 := by norm_num
    have m1 := mul_le_mul_of_nonneg_right c1 (abs_nonneg (val a.1 + val b.1))
    have m2 := mul_le_mul_of_nonneg_right c2 l0
    have h3 : |val y| ≤ (1 + 1 / 2 ^ 53) * |val s.2 + val w| + 1 / 2 ^ 1000 := by
      linarith only [h1]
    have h4 : |val s.2 + val w| ≤ 1 / 2 ^ 53 * |val a.1 + val b.1| + 101 / 100 * l +
        (1 / 2 ^ 1000 + 1 / 2 ^ 1000) := by
      linarith only [h2, hs2, hW]
    have m3 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 53 by positivity)
    have e3 : (1 + 1 / 2 ^ 53) * (1 / 2 ^ 53 * |val a.1 + val b.1| + 101 / 100 * l +
        (1 / 2 ^ 1000 + 1 / 2 ^ 1000)) =
        (1 + 1 / 2 ^ 53) * (1 / 2 ^ 53) * |val a.1 + val b.1| +
          (1 + 1 / 2 ^ 53) * (101 / 100) * l +
          (1 + 1 / 2 ^ 53) * (1 / 2 ^ 1000 + 1 / 2 ^ 1000) := by ring
    linarith only [h3, m3, e3, m1, m2, c3]
  have hY9 : |val y| ≤ 2 ^ 900 := by
    have h2 : (1 : ℝ) / 2 ^ 52 * 2 ^ 401 + 102 / 100 * 2 + 1 / 2 ^ 950 ≤ 2 ^ 900 := by norm_num
    have h3 := mul_le_mul_of_nonneg_left hX (show (0 : ℝ) ≤ 1 / 2 ^ 52 by norm_num)
    linarith only [hY, h2, h3, l2]
  obtain ⟨-, -, vh, -, hlo⟩ := f2s_err g1 fy
    (hS1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hY9
  rw [e]
  set H := val (f2s s.1 y).1 with hH
  -- `|s1 + y|` and `|a1 + b1|` against the high part
  have hZH : |val s.1 + val y| ≤ (1 + 1 / 2 ^ 51) * |H| + 1 / 2 ^ 950 := by
    have h1 := rerr (val s.1 + val y)
    rw [← vh, abs_sub_comm] at h1
    have h2 := lo_abs h1
    set z := |val s.1 + val y|
    have z0 : 0 ≤ z := abs_nonneg _
    have c1 : (1 : ℝ) ≤ (1 + 1 / 2 ^ 51) * (1 - 1 / 2 ^ 53) := by norm_num
    have c2 : (1 + 1 / 2 ^ 51 : ℝ) * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 950 := by norm_num
    have m1 := mul_le_mul_of_nonneg_right c1 z0
    have h3 : (1 - 1 / 2 ^ 53) * z ≤ |H| + 1 / 2 ^ 1000 := by linarith only [h2]
    have m2 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 51 by positivity)
    have e3 : (1 + 1 / 2 ^ 51) * (1 - 1 / 2 ^ 53) * z =
        (1 + 1 / 2 ^ 51) * ((1 - 1 / 2 ^ 53) * z) := by ring
    have e4 : (1 + 1 / 2 ^ 51) * (|H| + 1 / 2 ^ 1000) =
        (1 + 1 / 2 ^ 51) * |H| + (1 + 1 / 2 ^ 51) * (1 / 2 ^ 1000) := by ring
    linarith only [m1, m2, e3, e4, c2]
  have hA : |val a.1 + val b.1| ≤ 101 / 100 * |val s.1 + val y| + 2 * l + 1 / 2 ^ 900 := by
    have h1 : |val a.1 + val b.1| ≤ |val s.1 + val y| + |val y - val s.2| := by
      have := abs_sub (val s.1 + val y) (val y - val s.2)
      rwa [show val s.1 + val y - (val y - val s.2) = val a.1 + val b.1 by
        linarith only [hx]] at this
    have h2 : |val y - val s.2| ≤ |val y| + |val s.2| := abs_sub _ _
    set X := |val a.1 + val b.1|
    have X0 : 0 ≤ X := abs_nonneg _
    have c1 : (1 : ℝ) / 2 ^ 52 + 1 / 2 ^ 53 ≤ 1 / 2 ^ 50 := by norm_num
    have m1 := mul_le_mul_of_nonneg_right c1 X0
    have h3 : (1 - 1 / 2 ^ 50) * X ≤
        |val s.1 + val y| + 102 / 100 * l + (1 / 2 ^ 950 + 1 / 2 ^ 1000) := by
      linarith only [h1, h2, hY, hs2, m1]
    have c2 : (1 : ℝ) ≤ 101 / 100 * (1 - 1 / 2 ^ 50) := by norm_num
    have m2 := mul_le_mul_of_nonneg_right c2 X0
    have m3 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 101 / 100 by positivity)
    have c3 : (101 : ℝ) / 100 * (1 / 2 ^ 950 + 1 / 2 ^ 1000) ≤ 1 / 2 ^ 900 := by norm_num
    have c4 := mul_le_mul_of_nonneg_right
      (show (101 : ℝ) / 100 * (102 / 100) ≤ 2 by norm_num) l0
    have e3 : 101 / 100 * (1 - 1 / 2 ^ 50) * X = 101 / 100 * ((1 - 1 / 2 ^ 50) * X) := by ring
    have e4 : 101 / 100 * (|val s.1 + val y| + 102 / 100 * l + (1 / 2 ^ 950 + 1 / 2 ^ 1000)) =
        101 / 100 * |val s.1 + val y| + 101 / 100 * (102 / 100) * l +
          101 / 100 * (1 / 2 ^ 950 + 1 / 2 ^ 1000) := by ring
    linarith only [m2, m3, c3, c4, e3, e4]
  -- assemble
  set z := |val s.1 + val y|
  have z0 : 0 ≤ z := abs_nonneg _
  have H0 : 0 ≤ |H| := abs_nonneg _
  have h5 : |val (f2s s.1 y).2| ≤
      (1 / 2 ^ 52 + 1 / 2 ^ 101) * z + 1 / 2 ^ 50 * l + 1 / 2 ^ 940 := by
    have m1 := mul_le_mul_of_nonneg_left hA (show (0 : ℝ) ≤ 1 / 2 ^ 51 * (1 / 2 ^ 52) by
      positivity)
    have c1 : (1 : ℝ) / 2 ^ 51 * (1 / 2 ^ 52) * (101 / 100) ≤ 1 / 2 ^ 101 := by norm_num
    have m2 := mul_le_mul_of_nonneg_right c1 z0
    have c2 : (1 : ℝ) / 2 ^ 51 * (1 / 2 ^ 52) * 2 + 1 / 2 ^ 51 * (102 / 100) ≤ 1 / 2 ^ 50 := by
      norm_num
    have m3 := mul_le_mul_of_nonneg_right c2 l0
    have c3 : (1 : ℝ) / 2 ^ 51 * (1 / 2 ^ 52) * (1 / 2 ^ 900) + 1 / 2 ^ 51 * (1 / 2 ^ 950) +
        1 / 2 ^ 990 ≤ 1 / 2 ^ 940 := by norm_num
    have m4 := mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have e3 : 1 / 2 ^ 51 * (1 / 2 ^ 52 * |val a.1 + val b.1| + 102 / 100 * l + 1 / 2 ^ 950) =
        1 / 2 ^ 51 * (1 / 2 ^ 52) * |val a.1 + val b.1| + 1 / 2 ^ 51 * (102 / 100) * l +
          1 / 2 ^ 51 * (1 / 2 ^ 950) := by ring
    have e4 : 1 / 2 ^ 51 * (1 / 2 ^ 52) * (101 / 100 * z + 2 * l + 1 / 2 ^ 900) =
        1 / 2 ^ 51 * (1 / 2 ^ 52) * (101 / 100) * z + 1 / 2 ^ 51 * (1 / 2 ^ 52) * 2 * l +
          1 / 2 ^ 51 * (1 / 2 ^ 52) * (1 / 2 ^ 900) := by ring
    linarith only [hlo, m1, m2, m3, m4, e3, e4, c3]
  have m5 := mul_le_mul_of_nonneg_left hZH
    (show (0 : ℝ) ≤ 1 / 2 ^ 52 + 1 / 2 ^ 101 by positivity)
  have c6 : (1 / 2 ^ 52 + 1 / 2 ^ 101 : ℝ) * (1 + 1 / 2 ^ 51) ≤ 1 / 2 ^ 51 := by norm_num
  have m6 := mul_le_mul_of_nonneg_right c6 H0
  have c7 : (1 / 2 ^ 52 + 1 / 2 ^ 101 : ℝ) * (1 / 2 ^ 950) + 1 / 2 ^ 940 ≤ 1 / 2 ^ 900 := by
    norm_num
  have m7 : 1 / 2 ^ 50 * l ≤ 1 / 2 ^ 49 * l :=
    mul_le_mul_of_nonneg_right (by norm_num) l0
  have e5 : (1 / 2 ^ 52 + 1 / 2 ^ 101) * ((1 + 1 / 2 ^ 51) * |H| + 1 / 2 ^ 950) =
      (1 / 2 ^ 52 + 1 / 2 ^ 101) * (1 + 1 / 2 ^ 51) * |H| +
        (1 / 2 ^ 52 + 1 / 2 ^ 101) * (1 / 2 ^ 950) := by ring
  linarith only [h5, m5, m6, m7, c7, e5]

end Mathri.Tgamma
