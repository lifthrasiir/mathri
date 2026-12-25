/-
The binary64 values of the binary32 programs, in round-to-nearest, from any `e^x` (`E`)
within one ulp, each within `2^-26` relatively of the exact value
for a binary32 `x`, far less than the half ulp that a faithful rounding leaves
(`log1mexp` and `log1pmx` in `Mathri.Special.Exprel.F32.P0.ErrLog`):

* `sqQ y = y/(√(1 + y) + 1)`;
* `exQ E y = (E(y) - 1)/y`, `-1/y` below `-64`, and `1 + y(1/2 + y/6)` for `|y| < 2^-16`.
-/
module

public import Mathri.Special.Logistic.F64.Err
public import Mathri.Special.Exprel.Real
import Mathri.F64.EFT
import Mathri.F32.EFT
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.F64 Mathri.Special.Logistic FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Coarse errors -/

/-- A quotient of values within `2^-29`: within `2^-26`. -/
theorem quotG {n d n' d' q : ℝ} (hd : d ≠ 0) (h1 : |n' - n| ≤ 1 / 2 ^ 29 * |n|)
    (h2 : |d' - d| ≤ 1 / 2 ^ 29 * |d|) (hq : |q - n' / d'| ≤ 1 / 2 ^ 29 * |n' / d'|) :
    |q - n / d| ≤ 1 / 2 ^ 26 * |n / d| := by
  have dp := abs_pos.2 hd
  have d1 : 1 / 2 * |d| ≤ |d'| := by
    have := abs_sub_abs_le_abs_sub d d'
    rw [abs_sub_comm] at this; norm_num at h2; linarith only [this, h2, dp]
  have d'p : 0 < |d'| := by linarith only [d1, dp]
  have hd' : d' ≠ 0 := abs_pos.1 d'p
  have np := abs_nonneg n
  -- `|n'/d' - n/d| ≤ 2^-27·|n/d|`
  have e : n' / d' - n / d = ((n' - n) * d - n * (d' - d)) / (d' * d) := by field_simp; ring
  have m1 : |(n' - n) * d - n * (d' - d)| ≤ 1 / 2 ^ 28 * (|n| * |d|) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul_of_nonneg_right h1 dp.le
    have a2 := mul_le_mul_of_nonneg_left h2 np
    norm_num at a1 a2 ⊢; linarith only [a1, a2]
  have key : |n' / d' - n / d| ≤ 1 / 2 ^ 27 * |n / d| := by
    rw [e, abs_div, abs_mul, abs_div, div_le_iff₀ (mul_pos d'p dp)]
    have e2 : 1 / 2 ^ 27 * (|n| / |d|) * (|d'| * |d|) = 1 / 2 ^ 27 * (|n| * |d'|) := by
      field_simp
    rw [e2]
    have := mul_le_mul_of_nonneg_left d1 np
    norm_num at m1 this ⊢; linarith only [m1, this]
  have h3 := abs_sub_abs_le_abs_sub (n' / d') (n / d)
  have h4 := abs_sub_le q (n' / d') (n / d)
  have := abs_nonneg (n / d)
  norm_num at key hq ⊢
  linarith only [h3, h4, key, hq, this]

/-- A rounding of a value up to `4`: within `2^-50`. -/
theorem round_abs {z : ℝ} (h : |z| ≤ 4) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 50 := by
  have := roundAt_err z
  have e : η ≤ 1 / 2 ^ 60 := by norm_num [η]
  rw [u_val] at this
  norm_num at this e ⊢; linarith only [this, e, h]

theorem small_le {z : ℝ} (h : |z| ≤ 4) : |z| ≤ 2 ^ (1023 : ℤ) := by
  rw [two_1023]; exact h.trans (by norm_num)

theorem add_abs {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h : |val a + val b| ≤ 4) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 50 := by
  have hf := add_fin ha hb (small_le h)
  exact ⟨hf, by rw [add_val hf]; exact round_abs h⟩

theorem sub_abs {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h : |val a - val b| ≤ 4) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ 1 / 2 ^ 50 := by
  have hf := sub_fin ha hb (small_le h)
  exact ⟨hf, by rw [sub_val hf]; exact round_abs h⟩

theorem mul_abs' {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h : |val a * val b| ≤ 4) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ 50 := by
  have hf := mul_fin ha hb (small_le h)
  exact ⟨hf, by rw [mul_val hf]; exact round_abs h⟩

theorem mul_rel {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h0 : 1 / 2 ^ 1000 ≤ |val a * val b|)
    (h1 : |val a * val b| ≤ 2 ^ 1023) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ 101 / 100 / 2 ^ 53 * |val a * val b| := by
  have hf := mul_fin ha hb (by rw [two_1023]; exact h1)
  exact ⟨hf, by rw [mul_val hf]; exact round_rel h0⟩

theorem inv_pow_le {m n : ℕ} (h : m ≤ n) : (1 : ℝ) / 2 ^ n ≤ 1 / 2 ^ m :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-! ## The constants -/

def w16 : Nat := 0x3ef0000000000000
def wM16 : Nat := 0xbef0000000000000
def wThird : Nat := 0x3fd5555555555555
def wSixth : Nat := 0x3fc5555555555555
def wM64 : Nat := 0xc050000000000000

theorem third_spec : Fin64 (f64w wThird) ∧ |val (f64w wThird) - 1 / 3| ≤ 1 / 2 ^ 50 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wThird) (q := 6004799503160661 / 2 ^ 54) (by decide +kernel)
  refine ⟨h1, ?_⟩
  rw [show val (f64w wThird) = _ from h2, abs_le]; push_cast; constructor <;> norm_num
theorem sixth_spec : Fin64 (f64w wSixth) ∧ |val (f64w wSixth) - 1 / 6| ≤ 1 / 2 ^ 50 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := wSixth) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  refine ⟨h1, ?_⟩
  rw [show val (f64w wSixth) = _ from h2, abs_le]; push_cast; constructor <;> norm_num
theorem mone_spec : Fin64 (f64w 0xbff0000000000000) ∧ val (f64w 0xbff0000000000000) = -1 := by
  obtain ⟨h1, h2⟩ := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨h1, by rw [show val (f64w 0xbff0000000000000) = _ from h2]; norm_num⟩

/-! ## `sqrt1pm1` -/

/-- `y/(√(1 + y) + 1)`. -/
def sqQ (y : Binary64) : Binary64 :=
  y / (ExecFloat.Binary.sqrt (f64w 0x3ff0000000000000 + y) + f64w 0x3ff0000000000000)

/-- A binary32 above `-1` is `2^-24` above it at least. -/
theorem gap_m1 {x : ℝ} (hg : F32.OnGrid x) (h : -1 < x) : 1 / 2 ^ 24 ≤ 1 + x := by
  by_cases h2 : x ≤ -(1 / 2)
  · obtain ⟨n, hn⟩ := F32.exists_int_of_le hg (-1) (by
      rw [abs_of_neg (by linarith only [h2])]; norm_num; linarith only [h2])
    have e : 1 + x = ((2 ^ 24 + n : ℤ) : ℝ) * (1 / 2 ^ 24) := by rw [hn]; push_cast; norm_num; ring
    have hp : (0 : ℤ) < 2 ^ 24 + n := by
      have : 0 < 1 + x := by linarith only [h]
      rw [e] at this; exact_mod_cast pos_of_mul_pos_left this (by positivity)
    have h1 : (1 : ℝ) ≤ ((2 ^ 24 + n : ℤ) : ℝ) := by exact_mod_cast hp
    rw [e]
    have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24)
    linarith only [this]
  · push Not at h2; norm_num; linarith only [h2]

theorem sqQ_spec {y : Binary64} (hy : Fin64 y) (hg : F32.OnGrid (val y)) (h1 : -1 ≤ val y)
    (h0 : 1 / 2 ^ 149 ≤ |val y|) (h2 : |val y| ≤ 2 ^ 128) :
    Fin64 (sqQ y) ∧ |val (sqQ y) - sqrt1pm1 (val y)| ≤ 1 / 2 ^ 26 * |sqrt1pm1 (val y)| := by
  obtain ⟨o1, o2⟩ := one_spec
  have a0 : 0 ≤ 1 + val y := by linarith only [h1]
  have ahi : 1 + val y ≤ 2 ^ 129 := by
    have := (abs_le.1 h2).2
    have e : (1 : ℝ) + 2 ^ 128 ≤ 2 ^ 129 := by norm_num
    linarith only [this, e]
  have wf : Fin64 (f64w 0x3ff0000000000000 + y) := add_fin o1 hy (by
    rw [o2, two_1023, abs_of_nonneg a0]; exact ahi.trans (by norm_num))
  have wv := add_val wf
  rw [o2] at wv
  set w := f64w 0x3ff0000000000000 + y
  set a := 1 + val y with had
  set s := Real.sqrt a with hsd
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s * s = a := Real.mul_self_sqrt a0
  have shi : s ≤ 2 ^ 65 := by
    rw [hsd, show (2 : ℝ) ^ 65 = Real.sqrt (2 ^ 65 * 2 ^ 65) from (Real.sqrt_mul_self (by positivity)).symm]
    exact Real.sqrt_le_sqrt (ahi.trans (by norm_num))
  -- `|√w - s| ≤ 2^-50(s + 1)`, `w ≥ 0`
  have key : 0 ≤ val w ∧ |Real.sqrt (val w) - s| ≤ 1 / 2 ^ 50 * (s + 1) := by
    rcases eq_or_lt_of_le a0 with h | h
    · have hw : val w = 0 := by
        rw [wv, ← h]; exact roundAt_of_onGrid ⟨0, 0, by norm_num, by norm_num, by norm_num⟩
      have hs : s = 0 := by rw [hsd, ← h, Real.sqrt_zero]
      rw [hw, hs, Real.sqrt_zero]; norm_num
    · have hge := gap_m1 hg (by linarith only [h, had])
      have hr := round_rel (z := a) (by
        rw [abs_of_pos h]; exact (inv_pow_le (by norm_num)).trans hge)
      rw [← wv, abs_of_pos h] at hr
      obtain ⟨r1, r2⟩ := abs_le.1 hr
      norm_num at r1 r2
      have w0 : 0 ≤ val w := by linarith only [r1, h]
      have sp : 0 < s := Real.sqrt_pos.2 h
      have t0 := Real.sqrt_nonneg (val w)
      have tt := Real.mul_self_sqrt w0
      set t := Real.sqrt (val w)
      refine ⟨w0, ?_⟩
      have e : (t - s) * (t + s) = val w - a := by rw [← tt, ← ss]; ring
      have m : |t - s| * s ≤ 1 / 2 ^ 50 * s * s := by
        have h3 : |t - s| * (t + s) = |val w - a| := by
          rw [← e, abs_mul, abs_of_nonneg (by linarith only [t0, sp] : 0 ≤ t + s)]
        have h4 : |t - s| * s ≤ |t - s| * (t + s) :=
          mul_le_mul_of_nonneg_left (by linarith only [t0]) (abs_nonneg _)
        rw [h3] at h4
        refine h4.trans (hr.trans ?_)
        rw [mul_assoc, ss]
        exact mul_le_mul_of_nonneg_right (by norm_num) a0
      have := le_of_mul_le_mul_right m sp
      norm_num at this ⊢; linarith only [this]
  obtain ⟨w0, kt⟩ := key
  have tf := sqrt_fin wf w0
  have tv := sqrt_val wf w0
  have t0 := Real.sqrt_nonneg (val w)
  set t := Real.sqrt (val w)
  have re := roundAt_err t
  rw [← tv, u_val, abs_of_nonneg t0] at re
  have hη : η ≤ 1 / 2 ^ 60 := by norm_num [η]
  set T := ExecFloat.Binary.sqrt w
  obtain ⟨k1, k2⟩ := abs_le.1 kt
  obtain ⟨e1, e2⟩ := abs_le.1 re
  norm_num at k1 k2 e1 e2 hη
  have b1 : 1 / 2 ≤ val T + 1 := by linarith only [k1, k2, e1, e2, hη, s0]
  have b2 : val T + 1 ≤ 2 ^ 67 := by
    norm_num at shi ⊢; linarith only [k1, k2, e1, e2, hη, s0, shi]
  obtain ⟨df, dv⟩ := add_rel tf o1
    (by rw [o2, abs_of_pos (by linarith only [b1])]; exact le_trans (by norm_num) b1)
    (by rw [o2, abs_of_pos (by linarith only [b1])]; exact b2.trans (by norm_num))
  rw [o2, abs_of_pos (by linarith only [b1] : 0 < val T + 1)] at dv
  set D := T + f64w 0x3ff0000000000000
  obtain ⟨d1, d2⟩ := abs_le.1 dv
  norm_num at d1 d2
  have hd : |val D - (s + 1)| ≤ 1 / 2 ^ 29 * |s + 1| := by
    rw [abs_of_pos (by linarith only [s0] : 0 < s + 1), abs_le]
    norm_num; constructor <;> linarith only [k1, k2, e1, e2, hη, s0, d1, d2]
  have D0 : 1 / 4 ≤ val D := by linarith only [d1, b1]
  have D1 : val D ≤ 2 ^ 68 := by norm_num at b2 ⊢; linarith only [d2, b2]
  have Dp : 0 < val D := by linarith only [D0]
  obtain ⟨qf, qv⟩ := div_rel hy df Dp.ne'
    (by rw [abs_div, abs_of_pos Dp, le_div_iff₀ Dp]
        have := mul_le_mul_of_nonneg_left D1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
        exact this.trans (le_trans (by norm_num) h0))
    (by rw [abs_div, abs_of_pos Dp, div_le_iff₀ Dp]
        have := mul_le_mul_of_nonneg_left D0 (by positivity : (0 : ℝ) ≤ 2 ^ 1023)
        exact h2.trans (le_trans (by norm_num) this))
  refine ⟨qf, ?_⟩
  rw [sqrt1pm1_eq h1]
  exact quotG (by linarith only [s0]) (by rw [sub_self, abs_zero]; positivity) hd
    (qv.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))

/-! ## `exprel` -/

/-- `(E(y) - 1)/y`, `-1/y` below `-64`, `1 + y(1/2 + y/6)` for `|y| < 2^-16`. -/
def exQ (E : Binary64 → Binary64) (y : Binary64) : Binary64 :=
  if decide (y < f64w wM64) then f64w 0xbff0000000000000 / y
  else if (if decide (f64w wM16 < y) then decide (y < f64w w16) else false) then
    f64w 0x3ff0000000000000 + y * (f64w 0x3fe0000000000000 + y * f64w wSixth)
  else (E y - f64w 0x3ff0000000000000) / y

theorem lt_w {y : Binary64} (hy : Fin64 y) {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    y < f64w w ↔ val y < (q : ℝ) := by
  obtain ⟨h1, h2⟩ := of_decodes h
  rw [lt_iff hy h1, h2]

theorem w_lt {y : Binary64} (hy : Fin64 y) {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    f64w w < y ↔ (q : ℝ) < val y := by
  obtain ⟨h1, h2⟩ := of_decodes h
  rw [lt_iff h1 hy, h2]

theorem d16 : decodes w16 (1 / 2 ^ 16) = true := by decide +kernel
theorem dM16 : decodes wM16 (-(1 / 2 ^ 16)) = true := by decide +kernel
theorem dM64 : decodes wM64 (-64) = true := by decide +kernel

theorem exNear {y : Binary64} (hy : Fin64 y) (h : |val y| ≤ 1 / 2 ^ 16) :
    Fin64 (f64w 0x3ff0000000000000 + y * (f64w 0x3fe0000000000000 + y * f64w wSixth)) ∧
      |val (f64w 0x3ff0000000000000 + y * (f64w 0x3fe0000000000000 + y * f64w wSixth)) -
        exprel (val y)| ≤ 1 / 2 ^ 26 * |exprel (val y)| := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨h1, h2⟩ := half_spec
  obtain ⟨c1, c2⟩ := sixth_spec
  have n1 := exprel_near h
  have n2 := exprel_near_ge h
  set x := val y
  set c := val (f64w wSixth)
  have hx : |x| ≤ 1 := h.trans (by norm_num)
  have cb : |c| ≤ 1 := by
    have := abs_le.1 c2; rw [abs_le]; norm_num at this ⊢; constructor <;> linarith only [this.1, this.2]
  have p1 : |x * c| ≤ 1 := by rw [abs_mul]; exact (mul_le_mul hx cb (abs_nonneg _) zero_le_one).trans (by norm_num)
  obtain ⟨mf, mv⟩ := mul_abs' hy c1 (p1.trans (by norm_num))
  set m := val (y * f64w wSixth)
  have m1 := abs_le.1 mv
  have p1' := abs_le.1 p1
  norm_num at m1
  obtain ⟨af, av⟩ := add_abs h1 mf (by
    rw [h2, abs_le]; constructor <;> linarith only [m1.1, m1.2, p1'.1, p1'.2])
  rw [h2] at av
  set a := val (f64w 0x3fe0000000000000 + y * f64w wSixth)
  have a1 := abs_le.1 av
  norm_num at a1
  have ab : |a| ≤ 2 := by
    rw [abs_le]; constructor <;> linarith only [m1.1, m1.2, p1'.1, p1'.2, a1.1, a1.2]
  have p2 : |x * a| ≤ 2 := by
    rw [abs_mul]
    calc |x| * |a| ≤ 1 * 2 := mul_le_mul hx ab (abs_nonneg _) (by norm_num)
      _ = 2 := by norm_num
  obtain ⟨bf, bv⟩ := mul_abs' hy af (p2.trans (by norm_num))
  set b := val (y * (f64w 0x3fe0000000000000 + y * f64w wSixth))
  have b1 := abs_le.1 bv
  have p2' := abs_le.1 p2
  norm_num at b1
  obtain ⟨rf, rv⟩ := add_abs o1 bf (by
    rw [o2, abs_le]; constructor <;> linarith only [b1.1, b1.2, p2'.1, p2'.2])
  rw [o2] at rv
  refine ⟨rf, ?_⟩
  -- `x·a` against `x(1/2 + x/6)`
  have d1 : |a - (1 / 2 + x / 6)| ≤ 1 / 2 ^ 48 := by
    have hc : |x * c - x / 6| ≤ 1 / 2 ^ 50 := by
      rw [show x * c - x / 6 = x * (c - 1 / 6) by ring, abs_mul]
      calc |x| * |c - 1 / 6| ≤ 1 * (1 / 2 ^ 50) := mul_le_mul hx c2 (abs_nonneg _) (by norm_num)
        _ = _ := one_mul _
    have := abs_le.1 hc
    norm_num at this
    rw [abs_le]; norm_num; constructor <;> linarith only [this.1, this.2, a1.1, a1.2, m1.1, m1.2]
  have d2 : |x * a - x * (1 / 2 + x / 6)| ≤ 1 / 2 ^ 48 := by
    rw [← mul_sub, abs_mul]
    calc |x| * |a - (1 / 2 + x / 6)| ≤ 1 * (1 / 2 ^ 48) :=
          mul_le_mul hx d1 (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  rw [abs_of_pos (by linarith only [n2] : 0 < exprel x), abs_le]
  have r1 := abs_le.1 rv
  have r2 := abs_le.1 d2
  have r3 := abs_le.1 n1
  norm_num at r1 r2 r3 ⊢
  constructor <;> linarith only [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2, b1.1, b1.2, n2]

theorem exQ_spec {E : Binary64 → Binary64} (hE : Mathri.Exp.ExpSpec64 E 0) {y : Binary64}
    (hy : Fin64 y) (h1 : val y ≤ 94) (h2 : |val y| ≤ 2 ^ 128) :
    Fin64 (exQ E y) ∧ |val (exQ E y) - exprel (val y)| ≤ 1 / 2 ^ 26 * |exprel (val y)| := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨n1, n2⟩ := mone_spec
  have c1 := lt_w hy dM64
  have c2 := w_lt hy dM16
  have c3 := lt_w hy d16
  push_cast at c1 c2 c3
  unfold exQ
  simp only [c1, c2, c3, decide_eq_true_eq]
  by_cases k1 : val y < -64
  · simp only [k1, ite_true]
    have y0 : val y ≠ 0 := by linarith only [k1]
    have yp : 64 < |val y| := by rw [abs_of_neg (by linarith only [k1])]; linarith only [k1]
    obtain ⟨qf, qv⟩ := div_rel n1 hy y0
      (by rw [n2, abs_div, abs_neg, abs_one, le_div_iff₀ (by linarith only [yp])]
          have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
          exact this.trans (by norm_num))
      (by rw [n2, abs_div, abs_neg, abs_one, div_le_iff₀ (by linarith only [yp])]
          have := mul_le_mul_of_nonneg_left yp.le (by positivity : (0 : ℝ) ≤ 2 ^ 1023)
          exact le_trans (by norm_num) this)
    rw [n2] at qv
    refine ⟨qf, ?_⟩
    unfold exprel
    rw [ite_eq_right y0]
    have hs := exp_le_two_pow (x := val y) 40 (by push_cast; linarith only [k1])
    have hp := Real.exp_pos (val y)
    norm_num at hs
    refine quotG y0 ?_ (by rw [sub_self, abs_zero]; positivity)
      (qv.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))
    rw [abs_of_neg (by linarith only [hp] : -1 - (Real.exp (val y) - 1) < 0),
      abs_of_neg (by linarith only [hs] : Real.exp (val y) - 1 < 0)]
    norm_num; linarith only [hs, hp]
  simp only [k1, ite_false]
  by_cases k2 : -(1 / 2 ^ 16) < val y ∧ val y < 1 / 2 ^ 16
  · simp only [k2.1, k2.2, ite_true, decide_true]
    exact exNear hy (abs_le.2 ⟨k2.1.le, k2.2.le⟩)
  · have k3 : ¬ (if -(1 / 2 ^ 16) < val y then decide (val y < 1 / 2 ^ 16) else false) = true := by
      intro hc
      by_cases h : -(1 / 2 ^ 16) < val y
      · rw [ite_eq_left h, decide_eq_true_eq] at hc; exact k2 ⟨h, hc⟩
      · rw [ite_eq_right h] at hc; exact absurd hc (by decide)
    rw [ite_eq_right k3]
    have yp : 1 / 2 ^ 16 ≤ |val y| := by
      by_contra hc
      push Not at hc
      exact k2 (abs_lt.1 hc)
    have y0 : val y ≠ 0 := by
      intro h; rw [h, abs_zero] at yp; norm_num at yp
    have ylo := not_lt.1 k1
    obtain ⟨ef, ev, -, -⟩ := exp_rel hE hy (abs_le.2 ⟨by linarith only [ylo], by linarith only [h1]⟩)
    have hr := expm1_rel yp
    have hp := Real.exp_pos (val y)
    have hhi := exp_le_two_pow' (x := val y) 140 (by norm_num; linarith only [h1])
    have hA : 1 / 2 ^ 20 ≤ |Real.exp (val y) - 1| := by
      by_cases h : |val y| ≤ 1
      · have := abs_expm1_ge h; norm_num at yp ⊢; linarith only [this, yp]
      · push Not at h
        rcases lt_abs.1 h with h | h
        · have := Real.add_one_le_exp (val y)
          rw [abs_of_nonneg (by linarith only [this, h])]; norm_num; linarith only [this, h]
        · have h4 := Real.exp_le_exp.2 (by linarith only [h] : val y ≤ -1)
          have h5 := Real.exp_neg_one_lt_d9
          rw [abs_of_nonpos (by linarith only [h4, h5])]; norm_num; linarith only [h4, h5]
    set A := Real.exp (val y)
    set e := val (E y)
    have m1 := abs_sub_abs_le_abs_sub (A - 1) (e - 1)
    have m2 := abs_sub_abs_le_abs_sub (e - 1) (A - 1)
    rw [show A - 1 - (e - 1) = -(e - A) by ring, abs_neg] at m1
    rw [show e - 1 - (A - 1) = e - A by ring] at m2
    have A1 : |A - 1| ≤ 2 ^ 141 := by
      rw [abs_le]; norm_num at hhi ⊢; constructor <;> linarith only [hhi, hp]
    norm_num at ev hr hA A1
    obtain ⟨nf, nv⟩ := sub_rel ef o1
      (by rw [o2]; exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 21)
            (by norm_num; linarith only [m1, ev, hr, hA]))
      (by rw [o2]; exact le_trans (by linarith only [m2, ev, hr, A1] : |e - 1| ≤ 2 ^ 142)
            (by norm_num))
    rw [o2] at nv
    set n' := val (E y - f64w 0x3ff0000000000000)
    norm_num at nv
    have hn : |n' - (A - 1)| ≤ 1 / 2 ^ 29 * |A - 1| := by
      have := abs_sub_le n' (e - 1) (A - 1)
      rw [show e - 1 - (A - 1) = e - A by ring] at this
      norm_num; linarith only [this, nv, ev, hr, m2, hp, hA]
    have hn1 : 1 / 2 ^ 21 ≤ |n'| := by
      have := abs_sub_abs_le_abs_sub (A - 1) n'
      rw [abs_sub_comm (A - 1) n'] at this
      norm_num at hn ⊢; linarith only [this, hn, hA]
    have hn2 : |n'| ≤ 2 ^ 143 := by
      have := abs_sub_abs_le_abs_sub n' (A - 1)
      norm_num at hn ⊢; linarith only [this, hn, A1]
    have yq : 0 < |val y| := abs_pos.2 y0
    obtain ⟨qf, qv⟩ := div_rel nf hy y0
      (by rw [abs_div, le_div_iff₀ yq]
          have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1000)
          exact this.trans (le_trans (by norm_num) hn1))
      (by rw [abs_div, div_le_iff₀ yq]
          have := mul_le_mul_of_nonneg_left yp (by positivity : (0 : ℝ) ≤ 2 ^ 1023)
          exact hn2.trans (le_trans (by norm_num) this))
    refine ⟨qf, ?_⟩
    unfold exprel
    rw [ite_eq_right y0]
    exact quotG y0 hn (by rw [sub_self, abs_zero]; positivity)
      (qv.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))

end Mathri.Special.Exprel
