/-
The small path of the CellPoly `log1pf` in any rounding mode (`lpPolyM_spec`): for
`2^-25 ≤ |x| < 2^-13`, `X + (X·X)·(-1/2 + X·(c3 + X·(-1/4)))` is within `4·2^-52·|x|` of
`log(1 + x)`: the series to `x⁴` is within `2·|x|⁵ ≤ 2·2^-52·|x|`, the last addition within
`(1 + 2^-13)·2^-52·|x|`, and the other roundings within `2^-52·x²`. Also `|y|` from its word
(`lpAbsD_spec`).
-/
module

public import Mathri.Log1p.F32.CR.Fn
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.Log1p.Real
import Mathri.F64.Abs
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Asinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- `|y|` from the word of `y`. -/
theorem lpAbsD_spec {y : Binary64} (hy : Fin64 y) : Fin64 (lpAbsD y) ∧ val (lpAbsD y) = |val y| := by
  have hw := toNatBits_lt64 y
  have c : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  have e : lpAbsD y = ExecFloat.Binary.abs y := by
    unfold lpAbsD
    rw [abs_eq_word, BitVec.toNat_and, c, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw]
  rw [e]; exact ⟨abs_fin hy, val_abs hy⟩

private theorem c3_spec : Fin64 (f64w wC3) ∧ |val (f64w wC3) - 1 / 3| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := wC3) (q := 6004799503160661 / 18014398509481984)
    (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [v]; norm_num [abs_le]

private theorem mhalf_spec : Fin64 (f64w wMHalf) ∧ val (f64w wMHalf) = -(1 / 2) := by
  obtain ⟨f, v⟩ := of_decodes (w := wMHalf) (q := -(1 / 2)) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem mquart_spec : Fin64 (f64w wMQuart) ∧ val (f64w wMQuart) = -(1 / 4) := by
  obtain ⟨f, v⟩ := of_decodes (w := wMQuart) (q := -(1 / 4)) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- The error terms of the small path, added up. -/
private theorem lp_asm {x a c r1 r2 r3 r4 s q y F : ℝ} (had : a = |x|) (h0 : 1 / 2 ^ 25 ≤ a)
    (h1 : a < 1 / 2 ^ 13) (ec : |c - 1 / 3| ≤ 1 / 2 ^ 54)
    (e1 : |r1 - x * -(1 / 4)| ≤ a / 4 / 2 ^ 52 + 1 / 2 ^ 1000)
    (e2 : |r2 - (c + r1)| ≤ 35 / 100 / 2 ^ 52 + 1 / 2 ^ 1000)
    (e3 : |r3 - x * r2| ≤ a * (36 / 100) / 2 ^ 52 + 1 / 2 ^ 1000)
    (e4 : |r4 - (-(1 / 2) + r3)| ≤ 51 / 100 / 2 ^ 52 + 1 / 2 ^ 1000) (b4 : |r4| ≤ 52 / 100)
    (es : |s - x * x| ≤ a * a / 2 ^ 52 + 1 / 2 ^ 1000)
    (eq : |q - s * r4| ≤ (a * a + a * a / 2 ^ 52 + 1 / 2 ^ 1000) * (52 / 100) / 2 ^ 52 +
      1 / 2 ^ 1000)
    (ey : |y - (x + q)| ≤ a * (1 + 1 / 2 ^ 13) / 2 ^ 52 + 1 / 2 ^ 1000)
    (hser : |F - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)| ≤ 2 * |x| ^ 5) :
    |y - F| ≤ 4 / 2 ^ 52 * a := by
  have ha0 : 0 ≤ a := by rw [had]; exact abs_nonneg x
  have b1 : a * a ≤ a / 2 ^ 13 := by nlinarith only [h1, ha0]
  have hα1 : a * a ≤ 1 := by nlinarith only [h1, ha0]
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ a / 2 ^ 900 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith only [h0]
  have T2 : |(s - x * x) * r4| ≤ (a * a / 2 ^ 52 + 1 / 2 ^ 1000) * (52 / 100) := by
    rw [abs_mul]; exact mul_le_mul es b4 (abs_nonneg _) (by positivity)
  have T3 : |x * x * (r4 - (-(1 / 2) + r3))| ≤ a * a * (51 / 100 / 2 ^ 52 + 1 / 2 ^ 1000) := by
    rw [abs_mul, abs_mul, ← had]; exact mul_le_mul_of_nonneg_left e4 (by positivity)
  have T4 : |x * x * (r3 - x * r2)| ≤ a * a * (a * (36 / 100) / 2 ^ 52 + 1 / 2 ^ 1000) := by
    rw [abs_mul, abs_mul, ← had]; exact mul_le_mul_of_nonneg_left e3 (by positivity)
  have T5 : |x * x * x * (r2 - (c + r1))| ≤ a * a * a * (35 / 100 / 2 ^ 52 + 1 / 2 ^ 1000) := by
    rw [abs_mul, abs_mul, abs_mul, ← had]; exact mul_le_mul_of_nonneg_left e2 (by positivity)
  have T6 : |x * x * x * (r1 - x * -(1 / 4))| ≤ a * a * a * (a / 4 / 2 ^ 52 + 1 / 2 ^ 1000) := by
    rw [abs_mul, abs_mul, abs_mul, ← had]; exact mul_le_mul_of_nonneg_left e1 (by positivity)
  have T7 : |x * x * x * (c - 1 / 3)| ≤ a * a * a * (1 / 2 ^ 54) := by
    rw [abs_mul, abs_mul, abs_mul, ← had]; exact mul_le_mul_of_nonneg_left ec (by positivity)
  have key : y - F = (y - (x + q)) + (q - s * r4) + (s - x * x) * r4 +
      x * x * (r4 - (-(1 / 2) + r3)) + x * x * (r3 - x * r2) + x * x * x * (r2 - (c + r1)) +
      x * x * x * (r1 - x * -(1 / 4)) + x * x * x * (c - 1 / 3) -
      (F - (x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4)) := by ring
  rw [key]
  have b3 : a * a * a ≤ a / 2 ^ 26 := by
    have : a * a ≤ 1 / 2 ^ 26 := by nlinarith only [h1, ha0]
    nlinarith only [this, ha0]
  have b4' : a * a * a * a ≤ a / 2 ^ 39 := by
    have : a * a * a ≤ 1 / 2 ^ 39 := by
      have : a * a ≤ 1 / 2 ^ 26 := by nlinarith only [h1, ha0]
      nlinarith only [this, ha0, h1]
    nlinarith only [this, ha0]
  have b5 : |x| ^ 5 ≤ a / 2 ^ 52 := by
    rw [← had]
    have : a ^ 4 ≤ (1 / 2 ^ 13) ^ 4 := pow_le_pow_left₀ ha0 h1.le 4
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) ha0
  have hα : (0 : ℝ) ≤ a * a := by positivity
  have hα3 : (0 : ℝ) ≤ a * a * a := by positivity
  have hα3' : a * a * a ≤ 1 := by nlinarith only [b3, h1, ha0]
  have i0 := abs_le.1 ey
  have i1 := abs_le.1 eq
  have i2 := abs_le.1 T2
  have i3 := abs_le.1 T3
  have i4 := abs_le.1 T4
  have i5 := abs_le.1 T5
  have i6 := abs_le.1 T6
  have i7 := abs_le.1 T7
  have i8 := abs_le.1 hser
  rw [abs_le]
  constructor <;>
    linarith only [i0.1, i0.2, i1.1, i1.2, i2.1, i2.2, i3.1, i3.2, i4.1, i4.2, i5.1, i5.2, i6.1,
      i6.2, i7.1, i7.2, i8.1, i8.2, b1, b3, b4', b5, hη, hα, hα1, hα3, hα3', ha0]

/-- **The small path in any mode.** -/
theorem lpPolyM_spec (m : Mode) {X : Binary64} (hX : Fin64 X) (h0 : 1 / 2 ^ 25 ≤ |val X|)
    (h1 : |val X| < 1 / 2 ^ 13) :
    Fin64 (lpPolyM m X) ∧
      |val (lpPolyM m X) - Real.log (1 + val X)| ≤ 4 / 2 ^ 52 * |val X| := by
  obtain ⟨fc, ec⟩ := c3_spec
  obtain ⟨fh, vh⟩ := mhalf_spec
  obtain ⟨fq4, vq4⟩ := mquart_spec
  set x := val X with hxd
  set a := |x| with had
  have ha0 : 0 ≤ a := abs_nonneg x
  have hx2 : x * x = a * a := by rw [had, ← abs_mul, abs_mul_self]
  have b1 : a * a ≤ a / 2 ^ 13 := by nlinarith only [h1, ha0]
  have hα1 : a * a ≤ 1 := by nlinarith only [h1, ha0]
  set c := val (f64w wC3) with hcd
  have hc : |c| ≤ 34 / 100 := by
    have := abs_le.1 ec; rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  -- r1 = X·(-1/4)
  have h10 : |x * val (f64w wMQuart)| ≤ a / 4 := by
    rw [vq4, abs_mul, ← had]; norm_num; linarith only
  obtain ⟨f1, e1, b1'⟩ := mulS m hX fq4 h10 (by linarith only [h1, ha0])
  set r1 := ExecFloat.Binary.mul X (f64w wMQuart) m
  -- r2 = c3 + r1
  have h20 : |c + val r1| ≤ 35 / 100 := by
    have := abs_add_le c (val r1); linarith only [this, hc, b1', h1, ha0]
  obtain ⟨f2, e2, b2'⟩ := addS m fc f1 h20 (by norm_num)
  set r2 := ExecFloat.Binary.add (f64w wC3) r1 m
  have b2 : |val r2| ≤ 36 / 100 := by linarith only [b2']
  -- r3 = X·r2
  have h30 : |x * val r2| ≤ a * (36 / 100) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left b2 ha0
  obtain ⟨f3, e3, b3'⟩ := mulS m hX f2 h30 (by nlinarith only [h1, ha0])
  set r3 := ExecFloat.Binary.mul X r2 m
  -- r4 = -1/2 + r3
  have h40 : |val (f64w wMHalf) + val r3| ≤ 51 / 100 := by
    rw [vh]
    have := abs_add_le (-(1 / 2) : ℝ) (val r3)
    rw [abs_neg, abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at this
    linarith only [this, b3', h1, ha0]
  obtain ⟨f4, e4, b4'⟩ := addS m fh f3 h40 (by norm_num)
  set r4 := ExecFloat.Binary.add (f64w wMHalf) r3 m
  have b4 : |val r4| ≤ 52 / 100 := by linarith only [b4']
  -- s = X·X
  obtain ⟨fs, es, bs⟩ := mulS m hX hX (S := a * a) (by rw [abs_mul, ← had]) (by linarith only [hα1])
  set s := ExecFloat.Binary.mul X X m
  -- q = s·r4
  have hq0 : |val s * val r4| ≤ (a * a + a * a / 2 ^ 52 + 1 / 2 ^ 1000) * (52 / 100) := by
    rw [abs_mul]; exact mul_le_mul bs b4 (abs_nonneg _) (by positivity)
  obtain ⟨fq, eq, bq⟩ := mulS m fs f4 hq0 (by linarith only [hα1])
  set q := ExecFloat.Binary.mul s r4 m
  have hη : (1 : ℝ) / 2 ^ 1000 ≤ a / 2 ^ 900 := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith only [h0]
  -- y = X + q
  have hy0 : |x + val q| ≤ a * (1 + 1 / 2 ^ 13) := by
    have := abs_add_le x (val q)
    linarith only [this, bq, b1, hη, hα1]
  obtain ⟨fy, ey, -⟩ := addS m hX fq hy0 (by linarith only [h1, ha0])
  refine ⟨fy, ?_⟩
  have hdef : lpPolyM m X = ExecFloat.Binary.add X q m := rfl
  rw [hdef]
  exact lp_asm rfl h0 h1 ec (by rw [vq4] at e1; exact e1) e2 e3 (by rw [vh] at e4; exact e4) b4
    es eq ey
    (log1p_ser4 (by linarith only [h1]))

end Mathri.Log1p
