/-
`1 - e^y` in every rounding mode for `-82 < y < 0` (`lmD`, `lmD_rel`), a polynomial above `-2^-10`,
within `2^-41` relatively; and the quotient of two values each within `δ` (`quot_relD`). For
`Mathri.Special.Exprel.F32.IN.AnyMode`.
-/
module

public import Mathri.IR.Mode64
public import Mathri.F64.Ops
import Mathri.Special.Logistic.F32.IN.LogM
import Mathri.F64.ModeDD
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Exprel.F32.IN.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Logistic

set_option exponentiation.threshold 2000

/-- `-2^-10`, `1/2`, `1/6`, `1/24`, `1` and `-1`. -/
def wSmall : Nat := 0xbf50000000000000
def wC2 : Nat := 0x3fe0000000000000
def wC3 : Nat := 0x3fc5555555555555
def wC4 : Nat := 0x3fa5555555555555
def wOne : Nat := 0x3ff0000000000000
def wNeg : Nat := 0xbff0000000000000

/-- `1 + y(1/2 + y(1/6 + y/24))`. -/
noncomputable def lmP (m : Mode) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.add (d64 wOne) (ExecFloat.Binary.mul y (ExecFloat.Binary.add (d64 wC2)
    (ExecFloat.Binary.mul y (ExecFloat.Binary.add (d64 wC3)
      (ExecFloat.Binary.mul y (d64 wC4) m) m) m) m) m) m

/-- `1 - e^y`. -/
noncomputable def lmD (m : Mode) (y e : Binary64) : Binary64 :=
  if d64 wSmall < y then
    ExecFloat.Binary.mul (ExecFloat.Binary.mul (d64 wNeg) y m) (lmP m y) m
  else ExecFloat.Binary.sub (d64 wOne) e m

/-- A quotient of two values each within `δ`. -/
theorem quot_relD {N D n d δ : ℝ} (N0 : 0 < N) (D0 : 0 < D) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1 / 4)
    (hn : |n - N| ≤ δ * N) (hd : |d - D| ≤ δ * D) :
    0 < d ∧ |n / d - N / D| ≤ 3 * δ * (N / D) := by
  have kD := mul_le_mul_of_nonneg_right δ1 D0.le
  obtain ⟨d1, -⟩ := abs_le.1 hd
  have dh : 3 / 4 * D ≤ d := by linarith only [d1, kD]
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) dh
  refine ⟨d0, ?_⟩
  rw [div_sub_div _ _ d0.ne' D0.ne', abs_div, abs_of_pos (mul_pos d0 D0),
    div_le_iff₀ (mul_pos d0 D0)]
  have t : |n * D - d * N| ≤ 2 * δ * (N * D) := by
    have e : n * D - d * N = (n - N) * D - (d - D) * N := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos D0, abs_of_pos N0]
    have a := mul_le_mul_of_nonneg_right hn D0.le
    have b := mul_le_mul_of_nonneg_right hd N0.le
    linarith only [a, b]
  refine t.trans ?_
  have r : 3 * δ * (N / D) * (d * D) = 3 * δ * N * d := by field_simp
  rw [r]
  have := mul_le_mul_of_nonneg_left dh (show (0 : ℝ) ≤ 3 * δ * N by positivity)
  have p : 0 ≤ δ * (N * D) := by positivity
  linarith only [this, p]

theorem cst {w : Nat} {q : ℚ} (h : Mathri.F64.decodes w q = true) :
    Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ) := Mathri.F64.of_decodes h

/-- `q·y + c`-steps: a sum of a constant and a small product. -/
private theorem horner (m : Mode) {y c q : Binary64} (fy : Fin64 y) (fc : Fin64 c) (fq : Fin64 q)
    {Q : ℝ} (hy : |val y| ≤ 1 / 2 ^ 10) (hc : |val c| ≤ 1) (hq : |val q| ≤ 1)
    (hQ : |val q - Q| ≤ 1 / 2 ^ 50) :
    Fin64 (ExecFloat.Binary.add c (ExecFloat.Binary.mul y q m) m) ∧
    |val (ExecFloat.Binary.add c (ExecFloat.Binary.mul y q m) m) - (val c + val y * Q)| ≤
      1 / 2 ^ 50 ∧
    |val (ExecFloat.Binary.add c (ExecFloat.Binary.mul y q m) m) - val c| ≤ 1 / 2 ^ 9 := by
  have p1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have big : (2 : ℝ) ≤ 2 ^ 1010 := by
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 1010 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have pq : |val y * val q| ≤ 1 / 2 ^ 10 := by
    rw [abs_mul]
    refine le_trans (mul_le_mul hy hq (abs_nonneg _) (by positivity)) (by rw [mul_one])
  have n10 : (1 : ℝ) / 2 ^ 10 ≤ 1 := by norm_num
  obtain ⟨fp, ep⟩ := mul_errM m fy fq (pq.trans (n10.trans (le_trans one_le_two big)))
  have ep' : |val (ExecFloat.Binary.mul y q m) - val y * val q| ≤ 1 / 2 ^ 59 := by
    have a := div_le_div_of_nonneg_right pq (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have n : (1 : ℝ) / 2 ^ 10 / 2 ^ 52 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 59 := by norm_num
    linarith only [ep, a, n, p1000]
  set p := ExecFloat.Binary.mul y q m
  have pb : |val p| ≤ 1 / 2 ^ 10 + 1 / 2 ^ 59 := by
    have := abs_sub_abs_le_abs_sub (val p) (val y * val q)
    linarith only [this, ep', pq]
  have n9 : (1 : ℝ) / 2 ^ 10 + 1 / 2 ^ 59 ≤ 1 / 2 ^ 9 - 1 / 2 ^ 20 := by norm_num
  have sb : |val c + val p| ≤ 3 / 2 := by
    refine (abs_add_le _ _).trans ?_
    have : (1 : ℝ) / 2 ^ 9 - 1 / 2 ^ 20 ≤ 1 / 2 := by norm_num
    linarith only [hc, pb, n9, this]
  obtain ⟨fs, es⟩ := add_errM m fc fp (sb.trans (le_trans (by norm_num) big))
  have es' : |val (ExecFloat.Binary.add c p m) - (val c + val p)| ≤ 1 / 2 ^ 51 := by
    have a := div_le_div_of_nonneg_right sb (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have n : (3 : ℝ) / 2 / 2 ^ 52 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [es, a, n, p1000]
  set s := ExecFloat.Binary.add c p m
  obtain ⟨a1, a2⟩ := abs_le.1 es'
  obtain ⟨b1, b2⟩ := abs_le.1 ep'
  refine ⟨fs, ?_, ?_⟩
  · have yQ : |val y * val q - val y * Q| ≤ 1 / 2 ^ 60 := by
      rw [← mul_sub, abs_mul]
      refine le_trans (mul_le_mul hy hQ (abs_nonneg _) (by positivity)) (le_of_eq ?_)
      rw [div_mul_div_comm, one_mul, ← pow_add]
    obtain ⟨c1, c2⟩ := abs_le.1 yQ
    have n : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 59 + 1 / 2 ^ 60 ≤ 1 / 2 ^ 50 := by norm_num
    rw [abs_le]
    constructor <;> linarith only [a1, a2, b1, b2, c1, c2, n]
  · obtain ⟨d1, d2⟩ := abs_le.1 pb
    have n : (1 : ℝ) / 2 ^ 51 + (1 / 2 ^ 10 + 1 / 2 ^ 59) ≤ 1 / 2 ^ 9 := by norm_num
    rw [abs_le]
    constructor <;> linarith only [a1, a2, d1, d2, n]

/-- `1 - e^y` within `2^-41`, relatively, for `-82 ≤ y < 0`. -/
theorem lmD_rel (m : Mode) {y : Binary64} (fy : Fin64 y) (y0 : val y < 0)
    (ymin : 1 / 2 ^ 149 ≤ -val y) {e : Binary64} (fe : Fin64 e)
    (he : |val e - Real.exp (val y)| ≤ 15 / 4 / 2 ^ 53 * Real.exp (val y)) :
    Fin64 (lmD m y e) ∧
      |val (lmD m y e) - (1 - Real.exp (val y))| ≤ 1 / 2 ^ 41 * (1 - Real.exp (val y)) := by
  set t := val y with ht
  have E0 := Real.exp_pos t
  have E1 : Real.exp t < 1 := Real.exp_lt_one_iff.2 y0
  obtain ⟨sf, sv⟩ := cst (w := wSmall) (q := -(1 / 2 ^ 10)) (by decide +kernel)
  obtain ⟨of1, ov⟩ := cst (w := wOne) (q := 1) (by decide +kernel)
  obtain ⟨nf, nv⟩ := cst (w := wNeg) (q := -1) (by decide +kernel)
  push_cast at sv ov nv
  have hlt := Mathri.F64.lt_iff sf fy
  rw [sv, ← ht] at hlt
  have big : ∀ z : ℝ, |z| ≤ 100 → |z| ≤ 2 ^ 1010 := fun z h =>
    h.trans (le_trans (by norm_num : (100 : ℝ) ≤ 2 ^ 7)
      (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  unfold lmD
  by_cases hs : d64 wSmall < y
  · rw [ite_eq_left hs]
    have ts : -(1 / 2 ^ 10) < t := hlt.1 hs
    have ay : |t| ≤ 1 / 2 ^ 10 := by rw [abs_of_neg y0]; linarith only [ts]
    obtain ⟨f2, v2⟩ := cst (w := wC2) (q := 1 / 2) (by decide +kernel)
    obtain ⟨f3, v3⟩ := cst (w := wC3) (q := 6004799503160661 / 36028797018963968)
      (by decide +kernel)
    obtain ⟨f4, v4⟩ := cst (w := wC4) (q := 6004799503160661 / 144115188075855872)
      (by decide +kernel)
    push_cast at v2 v3 v4
    have e3 : |val (d64 wC3) - 1 / 6| ≤ 1 / 2 ^ 55 := by rw [v3, abs_le]; norm_num
    have e4 : |val (d64 wC4) - 1 / 24| ≤ 1 / 2 ^ 55 := by rw [v4, abs_le]; norm_num
    have n55 : (1 : ℝ) / 2 ^ 55 ≤ 1 / 2 ^ 50 := by norm_num
    obtain ⟨g1, h1, k1⟩ := horner m (Q := 1 / 24) fy f3 f4 (by rw [← ht]; exact ay)
      (by rw [v3]; norm_num) (by rw [v4]; norm_num) (e4.trans n55)
    set q1 := ExecFloat.Binary.add (d64 wC3) (ExecFloat.Binary.mul y (d64 wC4) m) m
    have h1' : |val q1 - (1 / 6 + t * (1 / 24))| ≤ 1 / 2 ^ 49 := by
      obtain ⟨a1, a2⟩ := abs_le.1 h1
      obtain ⟨b1, b2⟩ := abs_le.1 e3
      rw [← ht] at a1 a2
      have n : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 55 ≤ 1 / 2 ^ 49 := by norm_num
      rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, n]
    have q1b : |val q1| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (val q1) (val (d64 wC3))
      have c : |val (d64 wC3)| ≤ 1 / 5 := by rw [v3]; norm_num
      have n : (1 : ℝ) / 2 ^ 9 + 1 / 5 ≤ 1 := by norm_num
      linarith only [this, c, k1, n]
    -- the second and third steps lose nothing: the error is multiplied by `y`
    have step : ∀ (c q : Binary64) (Q δ : ℝ), Fin64 c → Fin64 q → |val c| ≤ 1 → |val q| ≤ 1 →
        |val q - Q| ≤ δ → δ ≤ 1 / 2 ^ 44 →
        Fin64 (ExecFloat.Binary.add c (ExecFloat.Binary.mul y q m) m) ∧
        |val (ExecFloat.Binary.add c (ExecFloat.Binary.mul y q m) m) - (val c + t * Q)| ≤
          1 / 2 ^ 50 + 1 / 2 ^ 54 ∧
        |val (ExecFloat.Binary.add c (ExecFloat.Binary.mul y q m) m) - val c| ≤ 1 / 2 ^ 9 := by
      intro c q Q δ fc fq hc hq hQ hδ
      obtain ⟨g, h, k⟩ := horner m (Q := val q) fy fc fq (by rw [← ht]; exact ay) hc hq
        (by rw [sub_self, abs_zero]; positivity)
      refine ⟨g, ?_, k⟩
      have yQ : |t * val q - t * Q| ≤ 1 / 2 ^ 54 := by
        rw [← mul_sub, abs_mul]
        refine le_trans (mul_le_mul ay (hQ.trans hδ) (abs_nonneg _) (by positivity)) (le_of_eq ?_)
        rw [div_mul_div_comm, one_mul, ← pow_add]
      obtain ⟨a1, a2⟩ := abs_le.1 h
      obtain ⟨b1, b2⟩ := abs_le.1 yQ
      rw [← ht] at a1 a2
      rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2]
    obtain ⟨g2, h2, k2⟩ := step (d64 wC2) q1 _ _ f2 g1 (by rw [v2]; norm_num) q1b h1'
      (by norm_num)
    set q2 := ExecFloat.Binary.add (d64 wC2) (ExecFloat.Binary.mul y q1 m) m
    have q2b : |val q2| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (val q2) (val (d64 wC2))
      have c : |val (d64 wC2)| ≤ 1 / 2 := by rw [v2]; norm_num
      have n : (1 : ℝ) / 2 ^ 9 + 1 / 2 ≤ 1 := by norm_num
      linarith only [this, c, k2, n]
    have n44 : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 54 ≤ 1 / 2 ^ 44 := by norm_num
    obtain ⟨g3, h3, k3⟩ := step (d64 wOne) q2 _ _ of1 g2 (by rw [ov, abs_one]) q2b h2 n44
    have hP : lmP m y = ExecFloat.Binary.add (d64 wOne) (ExecFloat.Binary.mul y q2 m) m := rfl
    rw [← hP] at g3 h3 k3
    set p := lmP m y
    rw [ov, v2] at h3
    rw [ov] at k3
    set P : ℝ := 1 + t * (1 / 2 + t * (1 / 6 + t * (1 / 24))) with hPP
    obtain ⟨c1, c2⟩ := abs_le.1 k3
    have n9 : (1 : ℝ) / 2 ^ 9 ≤ 1 / 100 := by norm_num
    have pl : 99 / 100 ≤ val p := by linarith only [c1, n9]
    have pu : val p ≤ 101 / 100 := by linarith only [c2, n9]
    have N0 : 0 ≤ -t := by linarith only [y0]
    have m1 : val (d64 wNeg) * val y = -t := by rw [nv, ← ht]; ring
    have gN : OnGrid (-t) := ht ▸ onGrid_neg (onGrid_val fy)
    have n10 : (1 : ℝ) / 2 ^ 10 ≤ 100 := by norm_num
    obtain ⟨mf, mv⟩ := mulM_spec m nf fy (by
      rw [m1, two_1023, abs_of_nonneg N0]
      exact (show -t ≤ 2 ^ 1 by
        have : (1 : ℝ) / 2 ^ 10 ≤ 2 ^ 1 := by norm_num
        linarith only [ts, this]).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have mx : val (ExecFloat.Binary.mul (d64 wNeg) y m) = -t := by
      rw [mv, m1]
      obtain ⟨a, b⟩ := roundAtM_between m gN gN (z := -t) le_rfl le_rfl
      exact le_antisymm b a
    set M := ExecFloat.Binary.mul (d64 wNeg) y m
    have ta : -t ≤ 1 / 2 ^ 10 := by linarith only [ts]
    have Np0 : 0 ≤ -t * val p := mul_nonneg N0 (le_trans (by norm_num) pl)
    have Npu : -t * val p ≤ 1 := by
      have := mul_le_mul ta pu (le_trans (by norm_num) pl) (by positivity)
      exact this.trans (by norm_num)
    obtain ⟨df, de⟩ := mul_errM m mf g3 (by
      rw [mx, abs_of_nonneg Np0]
      exact Npu.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
    rw [mx] at de
    have Nl : 1 / 2 ^ 900 ≤ -t * val p := by
      have a : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 149 * (99 / 100) := by
        rw [show (2 : ℝ) ^ 900 = 2 ^ 149 * 2 ^ 751 by rw [← pow_add], ← div_div,
          div_eq_mul_one_div]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have : (1 : ℝ) / 2 ^ 751 ≤ 1 / 2 ^ 1 :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
        exact this.trans (by norm_num)
      exact a.trans (mul_le_mul ymin pl (by norm_num) N0)
    have de' := rel_of_errM de Nl
    refine ⟨df, ?_⟩
    set d := ExecFloat.Binary.mul M p m
    -- the series
    have hb := Real.exp_bound (x := t) (ay.trans (by norm_num)) (n := 5) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    set D := 1 - Real.exp t with hD
    have Dser : |D - -t * P| ≤ -t * (1 / 2 ^ 46) := by
      have e1 : D - -t * P =
          -(Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) := by
        rw [hD, hPP]; ring
      rw [e1, abs_neg]
      refine hb.trans ?_
      have a5 : |t| ^ 5 = -t * t ^ 4 := by
        rw [abs_of_neg y0]; ring
      have t4 : t ^ 4 ≤ 1 / 2 ^ 40 := by
        have h := pow_le_pow_left₀ (abs_nonneg t) ay 4
        rw [← abs_pow, abs_of_nonneg (by positivity)] at h
        exact h.trans (le_of_eq (by rw [div_pow, one_pow, ← pow_mul]))
      rw [a5, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ N0
      have n : (1 : ℝ) / 2 ^ 40 * (6 / 600) ≤ 1 / 2 ^ 46 := by norm_num
      have k := mul_le_mul_of_nonneg_right t4 (by norm_num : (0 : ℝ) ≤ 6 / 600)
      exact le_trans (le_of_eq_of_le (by norm_num) k) n
    have pP : |-t * val p - -t * P| ≤ -t * (1 / 2 ^ 49) := by
      rw [← mul_sub, abs_mul, abs_of_nonneg N0]
      refine mul_le_mul_of_nonneg_left ?_ N0
      have n : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 54 ≤ 1 / 2 ^ 49 := by norm_num
      exact h3.trans n
    have Dl : -t / 2 ≤ D := by
      have h1 := Real.exp_bound' (x := -t) N0 (ta.trans (by norm_num)) (n := 2) (by norm_num)
      norm_num [Finset.sum_range_succ, Nat.factorial] at h1
      have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have h3 := Real.add_one_le_exp (-t)
      have h4 := mul_le_mul_of_nonneg_left h3 E0.le
      rw [h2] at h4
      have k := mul_le_mul_of_nonneg_right (show 1 / 2 ≤ Real.exp t by
        have := Real.add_one_le_exp t
        have n : (1 : ℝ) / 2 ^ 10 ≤ 1 / 2 := by norm_num
        linarith only [this, ta, n]) N0
      rw [hD]; linarith only [h4, k]
    obtain ⟨a1, a2⟩ := abs_le.1 de'
    obtain ⟨b1, b2⟩ := abs_le.1 pP
    obtain ⟨c3, c4⟩ := abs_le.1 Dser
    have q := mul_le_mul_of_nonneg_left pu N0
    have q' := mul_le_mul_of_nonneg_left q (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
    have fin : -t * (1 / 2 ^ 51 * (101 / 100) + 1 / 2 ^ 49 + 1 / 2 ^ 46) ≤ -t * (1 / 2 ^ 42) :=
      mul_le_mul_of_nonneg_left (by norm_num) N0
    have last : -t * (1 / 2 ^ 42) ≤ 1 / 2 ^ 41 * D := by
      have := mul_le_mul_of_nonneg_left Dl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 41)
      refine le_trans (le_of_eq ?_) this
      ring
    rw [abs_le]
    constructor <;> linarith only [a1, a2, b1, b2, c3, c4, q', fin, last]
  · rw [ite_eq_right hs]
    have ts : t ≤ -(1 / 2 ^ 10) := not_lt.1 fun h => hs (hlt.2 h)
    have Dl : 1 / 1025 ≤ 1 - Real.exp t := by
      have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      have h3 := Real.add_one_le_exp (-t)
      have h4 := mul_le_mul_of_nonneg_left h3 E0.le
      rw [h2] at h4
      have k := mul_le_mul_of_nonneg_left
        (show 1 + 1 / 2 ^ 10 ≤ -t + 1 by linarith only [ts]) E0.le
      have n : (1 : ℝ) + 1 / 2 ^ 10 = 1025 / 1024 := by norm_num
      rw [n] at k
      linarith only [h4, k]
    obtain ⟨e1, e2⟩ := abs_le.1 he
    have kE := mul_le_mul_of_nonneg_right
      (by norm_num : (15 : ℝ) / 4 / 2 ^ 53 ≤ 1 / 2 ^ 51) E0.le
    have kE2 := mul_le_mul_of_nonneg_right
      (by norm_num : (15 : ℝ) / 4 / 2 ^ 53 ≤ 1 / 100) E0.le
    have el : 0 ≤ val e := by linarith only [e1, kE2, E0]
    have dz : 1 / 2000 ≤ 1 - val e := by
      have n : (15 : ℝ) / 4 / 2 ^ 53 * Real.exp t ≤ 1 / 100000 := by
        refine (mul_le_mul_of_nonneg_left E1.le (by positivity)).trans (by norm_num)
      linarith only [e2, n, Dl]
    obtain ⟨sf', se⟩ := sub_errM m of1 fe (by
      rw [ov]
      exact big _ (by
        rw [abs_of_nonneg (le_trans (by norm_num) dz)]
        linarith only [el]))
    rw [ov] at se
    have se' := rel_of_errM se (le_trans
      (show (1 : ℝ) / 2 ^ 900 ≤ 1 / 2000 from by
        refine one_div_le_one_div_of_le (by norm_num) ?_
        exact le_trans (by norm_num : (2000 : ℝ) ≤ 2 ^ 11)
          (pow_le_pow_right₀ (by norm_num) (by norm_num))) dz)
    refine ⟨sf', ?_⟩
    set d := ExecFloat.Binary.sub (d64 wOne) e m
    obtain ⟨a1, a2⟩ := abs_le.1 se'
    set D := 1 - Real.exp t with hD
    have D0 : 0 ≤ D := le_trans (by norm_num) Dl
    have k1 := mul_le_mul_of_nonneg_left (show 1 - val e ≤ D + 1 / 2 ^ 51 by
      have n : (1 : ℝ) / 2 ^ 51 * Real.exp t ≤ 1 / 2 ^ 51 :=
        mul_le_of_le_one_right (by positivity) E1.le
      rw [hD]; linarith only [e1, kE, n]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
    have k2 : (15 : ℝ) / 4 / 2 ^ 53 * Real.exp t ≤ 15 / 4 / 2 ^ 53 * (1025 * D) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [Dl, E1]
    have k3 : (15 : ℝ) / 4 / 2 ^ 53 * (1025 * D) + 1 / 2 ^ 51 * (D + 1 / 2 ^ 51) ≤
        1 / 2 ^ 41 * D := by
      have a : 15 / 4 / 2 ^ 53 * (1025 * D) = (15 / 4 / 2 ^ 53 * 1025) * D := by ring
      have b : (1 : ℝ) / 2 ^ 51 * (D + 1 / 2 ^ 51) = 1 / 2 ^ 51 * D + 1 / 2 ^ 51 / 2 ^ 51 := by
        ring
      have c : (1 : ℝ) / 2 ^ 51 / 2 ^ 51 ≤ 1 / 2 ^ 60 * D := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_left Dl (by positivity))
        norm_num
      have d : (15 / 4 / 2 ^ 53 * 1025 : ℝ) * D + 1 / 2 ^ 51 * D + 1 / 2 ^ 60 * D ≤
          1 / 2 ^ 41 * D := by
        rw [← add_mul, ← add_mul]
        exact mul_le_mul_of_nonneg_right (by norm_num) D0
      linarith only [a, b, c, d]
    rw [abs_le]
    have eD : val e - Real.exp t ≤ 15 / 4 / 2 ^ 53 * Real.exp t := by linarith only [e2]
    rw [hD] at *
    constructor <;> linarith only [a1, a2, e1, eD, k1, k2, k3]

end Mathri.Special.Exprel.F32.IN.AnyMode
