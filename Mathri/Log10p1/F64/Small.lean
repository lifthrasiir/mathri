/-
**The series of the binary64 `log10p1` for `2^-480 ≤ |x| < 2^-30`** (`smallT_spec`): `rh + tl` within
`2^-80·|F|` of `F = log10(1 + x)`, `|tl| ≤ 2^-25·|F|`, with or without FMA.

With `a = |x|`: the series to degree 3 is within `0.44·a⁴/(1 - a)` of `F`, the coefficients add
`a·2^-110 + a²·2^-56 + a³·2^-56`, and the roundings about `u·a²` (`small_real`); `|F| ≥ 0.43·a`.
-/
module

public import Mathri.Log10p1.F64.Fn
import Mathri.Real.Log2
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A rounded product, with its error. -/
theorem rmul {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 64) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ u * |val a * val b| + η := by
  obtain ⟨f, v⟩ := mul_ok fa fb h
  exact ⟨f, v ▸ roundAt_err _⟩

/-- A rounded sum, with its error. -/
theorem radd {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 64) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ u * |val a + val b| + η := by
  obtain ⟨f, v⟩ := add_ok fa fb h
  exact ⟨f, v ▸ roundAt_err _⟩

theorem u_val : u = 1 / 2 ^ 53 := by norm_num [u]

theorem η_small : η ≤ 1 / 2 ^ 1000 := by
  show (2 : ℝ) ^ (-1075 : ℤ) ≤ 1 / 2 ^ 1000; norm_num

/-- `|log(1 + x)| ≥ a·(1 - 2a)` for `|x| = a ≤ 1/2`. -/
theorem log1p_ge {x : ℝ} (hx : |x| ≤ 1 / 2) : |x| - 2 * |x| ^ 2 ≤ |Real.log (1 + x)| := by
  have hw : |x| < 1 := by linarith only [hx]
  have h := Mathri.Real.log_one_add_taylor hw 1
  simp only [Finset.sum_range_one] at h
  norm_num at h
  have k : |x| ^ 2 / (1 - |x|) ≤ 2 * |x| ^ 2 := by
    rw [div_le_iff₀ (by linarith only [hx])]; nlinarith only [hx, abs_nonneg x, sq_nonneg |x|]
  have := abs_sub_abs_le_abs_sub x (Real.log (1 + x))
  rw [abs_sub_comm, ← sq_abs] at h
  linarith only [this, h, k]

/-- The real core of the series. -/
theorem small_real {x c C1h C1l C2 C3 rh g s p v w tl : ℝ}
    (ha0 : 1 / 2 ^ 480 ≤ |x|) (ha1 : |x| ≤ 1 / 2 ^ 30)
    (hc1 : |c - (C1h + C1l)| ≤ 1 / 2 ^ 110) (hc2 : |-c / 2 - C2| ≤ 1 / 2 ^ 56)
    (hc3 : |c / 3 - C3| ≤ 1 / 2 ^ 56) (hc : 4342944819 / 10 ^ 10 < c) (hc' : c < 4342944820 / 10 ^ 10)
    (hC1h : |C1h| ≤ 44 / 100) (hC1l : |C1l| ≤ 1 / 2 ^ 56) (hC2 : |C2| ≤ 22 / 100)
    (hC3 : |C3| ≤ 15 / 100) (hη : η ≤ 1 / 2 ^ 1000)
    (erh : |rh - x * C1h| ≤ 1 / 2 ^ 53 * |x * C1h| + η)
    (eg : |g - x * C3| ≤ 1 / 2 ^ 53 * |x * C3| + η) (es : |s - (C2 + g)| ≤ 1 / 2 ^ 53 * |C2 + g| + η)
    (ep : |p - x * s| ≤ 1 / 2 ^ 53 * |x * s| + η) (ev : |v - (C1l + p)| ≤ 1 / 2 ^ 53 * |C1l + p| + η)
    (ew : |w - x * v| ≤ 1 / 2 ^ 53 * |x * v| + η)
    (et : |tl - ((x * C1h - rh) + w)| ≤ 1 / 2 ^ 53 * |(x * C1h - rh) + w| + η) :
    |rh + tl - c * Real.log (1 + x)| ≤ |c * Real.log (1 + x)| / 2 ^ 80 ∧
      |tl| ≤ |c * Real.log (1 + x)| / 2 ^ 25 := by
  set A := |x| with hA
  have hA0 : 0 ≤ A := abs_nonneg x
  have hηA : η ≤ A / 2 ^ 520 := by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 480 / 2 ^ 520 := by norm_num
    linarith only [hη, this, div_le_div_of_nonneg_right ha0 (by norm_num : (0 : ℝ) ≤ 2 ^ 520)]
  have hA2 : A ^ 2 ≤ A / 2 ^ 30 := by
    rw [sq]; have := mul_le_mul_of_nonneg_left ha1 hA0; linarith only [this]
  have hA3 : A ^ 3 ≤ A / 2 ^ 60 := by
    rw [pow_succ]; have := mul_le_mul_of_nonneg_right hA2 hA0
    have k : A / 2 ^ 30 * A ≤ A / 2 ^ 30 * (1 / 2 ^ 30) := mul_le_mul_of_nonneg_left ha1 (by positivity)
    linarith only [this, k]
  have hA4 : A ^ 4 ≤ A / 2 ^ 90 := by
    rw [pow_succ]; have := mul_le_mul_of_nonneg_right hA3 hA0
    have k : A / 2 ^ 60 * A ≤ A / 2 ^ 60 * (1 / 2 ^ 30) := mul_le_mul_of_nonneg_left ha1 (by positivity)
    linarith only [this, k]
  -- products with `x`
  have mx : ∀ {z b : ℝ}, |z| ≤ b → |x * z| ≤ A * b := fun hz => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz hA0
  -- g
  have bxC3 : |x * C3| ≤ A * (15 / 100) := mx hC3
  have bg : |g| ≤ 16 / 100 * A := by
    have := abs_sub_abs_le_abs_sub g (x * C3); nlinarith only [this, eg, bxC3, hηA, hA0]
  -- s
  have bC2g : |C2 + g| ≤ 23 / 100 := by
    have := abs_add_le C2 g; nlinarith only [this, hC2, bg, ha1, hA0]
  have bs : |s| ≤ 24 / 100 := by
    have := abs_sub_abs_le_abs_sub s (C2 + g); nlinarith only [this, es, bC2g, hη]
  -- p
  have bxs : |x * s| ≤ A * (24 / 100) := mx bs
  have bp : |p| ≤ 25 / 100 * A := by
    have := abs_sub_abs_le_abs_sub p (x * s); nlinarith only [this, ep, bxs, hηA, hA0]
  -- v
  have bC1lp : |C1l + p| ≤ 1 / 2 ^ 56 + 25 / 100 * A := by
    have := abs_add_le C1l p; linarith only [this, hC1l, bp]
  have bv : |v| ≤ 1 / 2 ^ 55 + 26 / 100 * A := by
    have := abs_sub_abs_le_abs_sub v (C1l + p)
    nlinarith only [this, ev, bC1lp, hη, hA0, ha1]
  -- w
  have bxv : |x * v| ≤ A * (1 / 2 ^ 55 + 26 / 100 * A) := mx bv
  have bw : |w| ≤ A / 2 ^ 31 := by
    have := abs_sub_abs_le_abs_sub w (x * v)
    nlinarith only [this, ew, bxv, hηA, hA0, ha1, hA2]
  -- rl
  have bxC1h : |x * C1h| ≤ A * (44 / 100) := mx hC1h
  have brl : |x * C1h - rh| ≤ A / 2 ^ 53 := by
    rw [abs_sub_comm]; nlinarith only [erh, bxC1h, hηA, hA0]
  have brw : |(x * C1h - rh) + w| ≤ A / 2 ^ 53 + A / 2 ^ 31 := by
    have := abs_add_le (x * C1h - rh) w; linarith only [this, brl, bw]
  -- the series
  have hL := Mathri.Real.log_one_add_taylor (w := x) (by linarith only [ha1]) 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hL
  norm_num at hL
  have hT : |x| ^ 4 / (1 - |x|) ≤ 2 * (A / 2 ^ 90) := by
    rw [← hA, div_le_iff₀ (by linarith only [ha1])]; nlinarith only [hA4, ha1, hA0]
  set L := Real.log (1 + x)
  have hLge := log1p_ge (x := x) (by linarith only [ha1])
  rw [← hA] at hLge
  have hcL : |c * L| = c * |L| := by rw [abs_mul, abs_of_pos (by linarith only [hc])]
  have hcL0 : 4342944819 / 10 ^ 10 * (A - 2 * A ^ 2) ≤ |c * L| := by
    rw [hcL]; nlinarith only [hLge, hc, hA2, hA0, ha1]
  -- the identity
  have key : rh + tl - c * L =
      (tl - ((x * C1h - rh) + w)) + (w - x * v) + x * (v - (C1l + p)) + x * (p - x * s) +
      x * x * (s - (C2 + g)) + x * x * (g - x * C3) + x * (C1h + C1l - c) + x * x * (C2 - -c / 2) +
      x * x * x * (C3 - c / 3) + c * ((x - x ^ 2 / 2 + x ^ 3 / 3) - L) := by ring
  have hxx : |x * x| = A ^ 2 := by rw [abs_mul, sq]
  have hxxx : |x * x * x| = A ^ 3 := by rw [abs_mul, abs_mul, pow_succ, sq]
  have mxx : ∀ {z b : ℝ}, |z| ≤ b → |x * x * z| ≤ A ^ 2 * b := fun hz => by
    rw [abs_mul, hxx]; exact mul_le_mul_of_nonneg_left hz (sq_nonneg A)
  have t1 : |x * (v - (C1l + p))| ≤ A * (1 / 2 ^ 53 * (1 / 2 ^ 56 + 25 / 100 * A) + η) :=
    mx (by linarith only [ev, bC1lp])
  have t2 : |x * (p - x * s)| ≤ A * (1 / 2 ^ 53 * (A * (24 / 100)) + η) :=
    mx (by nlinarith only [ep, bxs])
  have t3 : |x * x * (s - (C2 + g))| ≤ A ^ 2 * (1 / 2 ^ 53 * (23 / 100) + η) :=
    mxx (by nlinarith only [es, bC2g])
  have t4 : |x * x * (g - x * C3)| ≤ A ^ 2 * (1 / 2 ^ 53 * (A * (15 / 100)) + η) :=
    mxx (by nlinarith only [eg, bxC3])
  have t5 : |x * (C1h + C1l - c)| ≤ A * (1 / 2 ^ 110) :=
    mx (by rw [abs_sub_comm, show c - (C1h + C1l) = c - (C1h + C1l) from rfl]; exact hc1)
  have t6 : |x * x * (C2 - -c / 2)| ≤ A ^ 2 * (1 / 2 ^ 56) :=
    mxx (by rw [abs_sub_comm]; exact hc2)
  have t7 : |x * x * x * (C3 - c / 3)| ≤ A ^ 3 * (1 / 2 ^ 56) := by
    rw [abs_mul, hxxx]; exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hc3)
      (pow_nonneg hA0 3)
  have t8 : |c * ((x - x ^ 2 / 2 + x ^ 3 / 3) - L)| ≤ 45 / 100 * (2 * (A / 2 ^ 90)) := by
    rw [abs_mul, abs_of_pos (by linarith only [hc]),
      show (x - x ^ 2 / 2 + x ^ 3 / 3) - L = -(L - (x + -x ^ 2 / 2 + x ^ 3 / 3)) by ring, abs_neg]
    have := hL.trans hT
    have h0 := abs_nonneg (L - (x + -x ^ 2 / 2 + x ^ 3 / 3))
    have : c * |L - (x + -x ^ 2 / 2 + x ^ 3 / 3)| ≤ 45 / 100 * |L - (x + -x ^ 2 / 2 + x ^ 3 / 3)| :=
      mul_le_mul_of_nonneg_right (by linarith only [hc']) h0
    nlinarith only [this, ‹|L - _| ≤ 2 * (A / 2 ^ 90)›]
  have t9 : |w - x * v| ≤ 1 / 2 ^ 53 * (A * (1 / 2 ^ 55 + 26 / 100 * A)) + η := by
    nlinarith only [ew, bxv]
  have t10 : |tl - ((x * C1h - rh) + w)| ≤ 1 / 2 ^ 53 * (A / 2 ^ 53 + A / 2 ^ 31) + η := by
    nlinarith only [et, brw]
  have s1 := abs_add_le (tl - ((x * C1h - rh) + w)) (w - x * v)
  have s2 := abs_add_le ((tl - ((x * C1h - rh) + w)) + (w - x * v)) (x * (v - (C1l + p)))
  have s3 := abs_add_le ((tl - ((x * C1h - rh) + w)) + (w - x * v) + x * (v - (C1l + p)))
    (x * (p - x * s))
  have s4 := abs_add_le ((tl - ((x * C1h - rh) + w)) + (w - x * v) + x * (v - (C1l + p)) +
    x * (p - x * s)) (x * x * (s - (C2 + g)))
  have s5 := abs_add_le ((tl - ((x * C1h - rh) + w)) + (w - x * v) + x * (v - (C1l + p)) +
    x * (p - x * s) + x * x * (s - (C2 + g))) (x * x * (g - x * C3))
  have s6 := abs_add_le ((tl - ((x * C1h - rh) + w)) + (w - x * v) + x * (v - (C1l + p)) +
    x * (p - x * s) + x * x * (s - (C2 + g)) + x * x * (g - x * C3)) (x * (C1h + C1l - c))
  have s7 := abs_add_le ((tl - ((x * C1h - rh) + w)) + (w - x * v) + x * (v - (C1l + p)) +
    x * (p - x * s) + x * x * (s - (C2 + g)) + x * x * (g - x * C3) + x * (C1h + C1l - c))
    (x * x * (C2 - -c / 2))
  have s8 := abs_add_le ((tl - ((x * C1h - rh) + w)) + (w - x * v) + x * (v - (C1l + p)) +
    x * (p - x * s) + x * x * (s - (C2 + g)) + x * x * (g - x * C3) + x * (C1h + C1l - c) +
    x * x * (C2 - -c / 2)) (x * x * x * (C3 - c / 3))
  have s9 := abs_add_le ((tl - ((x * C1h - rh) + w)) + (w - x * v) + x * (v - (C1l + p)) +
    x * (p - x * s) + x * x * (s - (C2 + g)) + x * x * (g - x * C3) + x * (C1h + C1l - c) +
    x * x * (C2 - -c / 2) + x * x * x * (C3 - c / 3)) (c * ((x - x ^ 2 / 2 + x ^ 3 / 3) - L))
  rw [← key] at s9
  -- expand the products of `A` into `A`, `A²`, `A³` terms
  have q1 : A * (1 / 2 ^ 53 * (1 / 2 ^ 56 + 25 / 100 * A) + η) =
      A / 2 ^ 109 + 25 / 100 / 2 ^ 53 * A ^ 2 + A * η := by ring
  have q2 : A * (1 / 2 ^ 53 * (A * (24 / 100)) + η) = 24 / 100 / 2 ^ 53 * A ^ 2 + A * η := by ring
  have q3 : A ^ 2 * (1 / 2 ^ 53 * (23 / 100) + η) = 23 / 100 / 2 ^ 53 * A ^ 2 + A ^ 2 * η := by ring
  have q4 : A ^ 2 * (1 / 2 ^ 53 * (A * (15 / 100)) + η) =
      15 / 100 / 2 ^ 53 * A ^ 3 + A ^ 2 * η := by ring
  have q9 : 1 / 2 ^ 53 * (A * (1 / 2 ^ 55 + 26 / 100 * A)) = A / 2 ^ 108 + 26 / 100 / 2 ^ 53 * A ^ 2 := by
    ring
  have hAη : A * η ≤ A / 2 ^ 1000 := by
    have := mul_le_mul_of_nonneg_left hη hA0; linarith only [this]
  have hA2η : A ^ 2 * η ≤ A / 2 ^ 1000 := by
    have := mul_le_mul_of_nonneg_left hη (sq_nonneg A)
    have k : A ^ 2 * (1 / 2 ^ 1000) ≤ A / 2 ^ 30 * (1 / 2 ^ 1000) :=
      mul_le_mul_of_nonneg_right hA2 (by norm_num)
    linarith only [this, k, hA0]
  have hfin : |rh + tl - c * L| ≤ A / 2 ^ 82 := by
    linarith only [s1, s2, s3, s4, s5, s6, s7, s8, s9, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10,
      q1, q2, q3, q4, q9, hAη, hA2η, hA2, hA3, hηA, hA0]
  have hcLA : A / 2 ^ 2 ≤ |c * L| := by nlinarith only [hcL0, hA2, hA0]
  constructor
  · linarith only [hfin, hcLA]
  · have := abs_sub_abs_le_abs_sub tl ((x * C1h - rh) + w)
    nlinarith only [this, t10, brw, hcLA, hηA, hA0]

end Mathri.Log10p1

namespace Mathri.Log10p1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem l10p1_eq' (x : ℝ) : l10p1 x = 1 / Real.log 10 * Real.log (1 + x) := by
  unfold l10p1 Real.logb; ring

set_option maxRecDepth 8000 in
/-- **The series**, on `2^-480 ≤ |x| ≤ 2^-30`. -/
theorem smallT_spec (nf : Bool) {x : Binary64} (hx : Fin64 x) (h0 : 1 / 2 ^ 480 ≤ |val x|)
    (h1 : |val x| ≤ 1 / 2 ^ 30) :
    Fin64 (smallT nf x).1 ∧ Fin64 (smallT nf x).2 ∧
      |val (smallT nf x).1 + val (smallT nf x).2 - l10p1 (val x)| ≤ |l10p1 (val x)| / 2 ^ 80 ∧
      |val (smallT nf x).2| ≤ |l10p1 (val x)| / 2 ^ 25 := by
  obtain ⟨⟨f1h, v1h⟩, ⟨f1l, v1l⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, -⟩ := consts_spec
  have hη := η_small
  have hc := c_mem
  have c1 := c1_near; have c2 := c2_near; have c3 := c3_near
  push_cast at c1 c2 c3
  have bC1h : |val (d64 wC1h)| ≤ 44 / 100 := by rw [v1h, abs_le]; push_cast; constructor <;> norm_num
  have bC1l : |val (d64 wC1l)| ≤ 1 / 2 ^ 56 := by rw [v1l, abs_le]; push_cast; constructor <;> norm_num
  have bC2 : |val (d64 wC2d)| ≤ 22 / 100 := by rw [v2, abs_le]; push_cast; constructor <;> norm_num
  have bC3 : |val (d64 wC3d)| ≤ 15 / 100 := by rw [v3, abs_le]; push_cast; constructor <;> norm_num
  have hX1 : |val x| ≤ 1 := by linarith only [h1]
  have mb : ∀ {a : ℝ}, |a| ≤ 1 → |val x * a| ≤ 1 := fun {a} ha => by
    rw [abs_mul]; nlinarith only [ha, hX1, abs_nonneg (val x), abs_nonneg a]
  have lb : ∀ {a : ℝ}, |a| ≤ 1 → |a| ≤ 2 ^ 64 := fun {a} ha => ha.trans (by norm_num)
  -- rh and the exact low part
  have z484 : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by norm_num
  have z500 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_num
  have z1000 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_num
  have vC : val (d64 wC1h) = 7823553867474190 / 2 ^ 54 := by rw [v1h]; push_cast; ring
  obtain ⟨frh, ffm, vfm⟩ := fmsN_spec nf hx f1h
    (by rw [z484]; exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 484 ≤ 1 / 2 ^ 480) h0) (by rw [z500]; exact hX1.trans (by norm_num : (1 : ℝ) ≤ 2 ^ 500))
    (by rw [z484, vC, abs_of_pos (by norm_num)]
        exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 484 ≤ 1 / 4) (by norm_num))
    (by rw [z500, vC, abs_of_pos (by norm_num)]
        exact le_trans (by norm_num : (7823553867474190 : ℝ) / 2 ^ 54 ≤ 1) (by norm_num))
    (by rw [z1000]; linarith only [mb (show |val (d64 wC1h)| ≤ 1 by linarith only [bC1h])])
  have erh := roundAt_err (val x * val (d64 wC1h))
  rw [← mul_val frh, u_val] at erh
  -- the tail
  obtain ⟨fg, eg⟩ := rmul hx f3 (lb (mb (by linarith only [bC3])))
  rw [u_val] at eg
  have bg : |val (x * d64 wC3d)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (x * d64 wC3d)) (val x * val (d64 wC3d))
    have k : |val x * val (d64 wC3d)| ≤ 1 / 4 := by
      rw [abs_mul]; nlinarith only [bC3, hX1, abs_nonneg (val x), abs_nonneg (val (d64 wC3d))]
    nlinarith only [‹|val (x * d64 wC3d)| - _ ≤ _›, eg, k, hη]
  obtain ⟨fs, es⟩ := radd f2 fg (by have := abs_add_le (val (d64 wC2d)) (val (x * d64 wC3d)); linarith only [this, bC2, bg])
  rw [u_val] at es
  have bs : |val (d64 wC2d + x * d64 wC3d)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (d64 wC2d + x * d64 wC3d)) (val (d64 wC2d) + val (x * d64 wC3d))
    have k := abs_add_le (val (d64 wC2d)) (val (x * d64 wC3d))
    nlinarith only [this, es, k, bC2, bg, hη]
  have mb2 : ∀ {a : ℝ}, |a| ≤ 2 → |val x * a| ≤ 2 := fun {a} ha => by
    rw [abs_mul]; nlinarith only [ha, hX1, abs_nonneg (val x), abs_nonneg a]
  obtain ⟨fp, ep⟩ := rmul hx fs ((mb2 bs).trans (by norm_num))
  rw [u_val] at ep
  have bp : |val (x * (d64 wC2d + x * d64 wC3d))| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (x * (d64 wC2d + x * d64 wC3d))) (val x * val (d64 wC2d + x * d64 wC3d))
    have k := mb2 bs
    nlinarith only [this, ep, k, hη]
  obtain ⟨fv, ev⟩ := radd f1l fp (by have := abs_add_le (val (d64 wC1l)) (val (x * (d64 wC2d + x * d64 wC3d))); linarith only [this, bC1l, bp])
  rw [u_val] at ev
  have bv : |val (d64 wC1l + x * (d64 wC2d + x * d64 wC3d))| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val (d64 wC1l + x * (d64 wC2d + x * d64 wC3d)))
      (val (d64 wC1l) + val (x * (d64 wC2d + x * d64 wC3d)))
    have k := abs_add_le (val (d64 wC1l)) (val (x * (d64 wC2d + x * d64 wC3d)))
    nlinarith only [this, ev, k, bC1l, bp, hη]
  have mb5 : ∀ {a : ℝ}, |a| ≤ 5 → |val x * a| ≤ 5 := fun {a} ha => by
    rw [abs_mul]; nlinarith only [ha, hX1, abs_nonneg (val x), abs_nonneg a]
  obtain ⟨fw, ew⟩ := rmul hx fv ((mb5 bv).trans (by norm_num))
  rw [u_val] at ew
  have bw : |val (x * (d64 wC1l + x * (d64 wC2d + x * d64 wC3d)))| ≤ 6 := by
    have := abs_sub_abs_le_abs_sub (val (x * (d64 wC1l + x * (d64 wC2d + x * d64 wC3d))))
      (val x * val (d64 wC1l + x * (d64 wC2d + x * d64 wC3d)))
    have k := mb5 bv
    nlinarith only [this, ew, k, hη]
  have bfm : |val (fmsN nf x (d64 wC1h) (x * d64 wC1h))| ≤ 1 := by
    rw [vfm, abs_sub_comm]
    have := mb (show |val (d64 wC1h)| ≤ 1 by linarith only [bC1h])
    nlinarith only [erh, this, hη]
  obtain ⟨ft, et⟩ := radd ffm fw (by have := abs_add_le (val (fmsN nf x (d64 wC1h) (x * d64 wC1h))) (val (x * (d64 wC1l + x * (d64 wC2d + x * d64 wC3d)))); linarith only [this, bfm, bw])
  rw [vfm, u_val] at et
  refine ⟨frh, ft, ?_⟩
  have c1' : |1 / Real.log 10 - (val (d64 wC1h) + val (d64 wC1l))| ≤ 1 / 2 ^ 110 := by
    rw [v1h, v1l]; push_cast; exact c1
  have c2' : |-(1 / Real.log 10) / 2 - val (d64 wC2d)| ≤ 1 / 2 ^ 56 := by rw [v2]; push_cast; exact c2
  have c3' : |1 / Real.log 10 / 3 - val (d64 wC3d)| ≤ 1 / 2 ^ 56 := by rw [v3]; push_cast; exact c3
  rw [l10p1_eq']
  exact small_real h0 h1 c1' c2' c3' hc.1 hc.2 bC1h bC1l bC2 bC3 hη erh eg es ep ev ew et

end Mathri.Log10p1
