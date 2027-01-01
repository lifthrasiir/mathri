/-
`a v - b w` for the exact pairs `v + w = 1` (`diff_ok`): the products are exact, and one of the two tails is zero, so what is lost is far below
`a v + b w`, or relative to the difference.
-/
module

public import Mathri.Special.BetaincInv.F64.LresG
public import Mathri.Special.BetaincInv.F64.Goal
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BesselN.F64.OsAmp
import Mathri.F64.TwoProd
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

/-- **A product and its error**, exact but for what is far below. -/
theorem prod_ex (f : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (x0 : 1 / 2 ^ 330 ≤ val x) (x1 : val x ≤ 2 ^ 91) (y1 : |val y| ≤ 1) :
    Fin64 (x * y) ∧ Fin64 (mulE f x y (x * y)) ∧ val (x * y) = Model.roundAt fmt (val x * val y) ∧
      |val (x * y) - val x * val y| ≤ 1 / 2 ^ 53 * (val x * |val y|) + 1 / 2 ^ 1000 ∧
      |val (x * y) + val (mulE f x y (x * y)) - val x * val y| ≤ 1 / 2 ^ 496 := by
  have X0 : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have axy : |val x * val y| = val x * |val y| := by rw [abs_mul, abs_of_pos X0]
  have xy1 : val x * |val y| ≤ 2 ^ 91 := (mul_le_mul x1 y1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have b1 : (2 : ℝ) ^ 91 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨g1, g2, g3⟩ := op_mul fx fy (by rw [axy]; exact xy1.trans b1)
  rw [axy] at g3
  have fin : ∀ {E : ℝ}, |val (mulE f x y (x * y)) - (val x * val y - val (x * y))| ≤ E → E ≤ 1 / 2 ^ 496 → |val (x * y) + val (mulE f x y (x * y)) - val x * val y| ≤ 1 / 2 ^ 496 :=
    fun {E} h h' => by rw [show val (x * y) + val (mulE f x y (x * y)) - val x * val y = val (mulE f x y (x * y)) - (val x * val y - val (x * y)) by ring]; exact h.trans h'
  rcases le_or_gt (1 / 2 ^ 484) |val y| with c | c
  · have e1 : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by norm_num
    have p1 : (2 : ℝ) ^ 91 ≤ 2 ^ (500 : ℤ) := by norm_num
    have p2 : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
    obtain ⟨-, d1, d2⟩ := dkP_spec fx fy (by rw [e1, abs_of_pos X0]; exact le_trans (by norm_num) x0) (by rw [abs_of_pos X0]; exact x1.trans p1) (by rw [e1]; exact c)
      (y1.trans p2) (by rw [axy]; exact xy1.trans (by norm_num))
    suffices h : Fin64 (mulE f x y (x * y)) ∧ val (mulE f x y (x * y)) = val x * val y - val (x * y) from
      ⟨g1, h.1, g2, g3, fin (E := 0) (by rw [h.2, sub_self, abs_zero]) (by positivity)⟩
    cases f
    · exact ⟨d1, d2⟩
    · have k : val x * val y + val (-(x * y)) = val x * val y - val (x * y) := by rw [val_neg g1]; ring
      have b : |val x * val y + val (-(x * y))| ≤ 2 ^ 1000 := by
        rw [k, abs_sub_comm]; exact g3.trans (by linarith only [xy1, show (2 : ℝ) ^ 91 + 1 ≤ 2 ^ 1000 by norm_num, show (1 : ℝ) / 2 ^ 1000 ≤ 1 by norm_num])
      have F : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin g1) (b.trans big900)
      refine ⟨F, ?_⟩
      show val (ExecFloat.Binary.fma x y (-(x * y))) = _
      rw [fma_val F, k, ← d2]
      exact roundAt_of_onGrid (onGrid_val d1)
  · rcases le_or_gt (1 / 2 ^ 800) |val x * val y| with d | d
    · have p1 : (2 : ℝ) ^ 91 ≤ 2 ^ 900 := by norm_num
      have p2 : (1 : ℝ) ≤ 2 ^ 900 := by norm_num
      have ys : 1 / 2 ^ 900 ≤ |val y| := by
        rw [axy] at d
        have m := mul_le_mul_of_nonneg_right x1 (abs_nonneg (val y))
        linarith only [m, d, show (2 : ℝ) ^ 91 * (1 / 2 ^ 900) ≤ 1 / 2 ^ 800 by norm_num]
      obtain ⟨h1, h2⟩ := BesselN.F64.mulE_rel f fx fy (by rw [abs_of_pos X0]; exact le_trans (by norm_num) x0) (by rw [abs_of_pos X0]; exact x1.trans p1) ys (y1.trans p2) (le_trans (by norm_num) d)
        (by rw [axy]; exact xy1.trans p1)
      refine ⟨g1, h1, g2, g3, fin h2 ?_⟩
      rw [axy]
      have := mul_le_mul x1 c.le (abs_nonneg _) (by positivity)
      exact (add_le_add (div_le_div_of_nonneg_right this (by positivity)) le_rfl).trans (by norm_num)
    · obtain ⟨-, h2, h3, h4⟩ := mulE_tiny f fx fy (M := 2 ^ 100) (by norm_num) (by norm_num) (by rw [abs_of_pos X0]; exact x1.trans (by norm_num)) (y1.trans (by norm_num))
        (d.le.trans (by norm_num))
      refine ⟨g1, h3, g2, g3, (abs_sub _ _).trans ?_⟩
      have := abs_add_le (val (x * y)) (val (mulE f x y (x * y)))
      have n : (3 : ℝ) * 2 ^ 100 / 2 ^ 890 + 2 ^ 100 / 2 ^ 874 + 1 / 2 ^ 800 ≤ 1 / 2 ^ 496 := by norm_num
      linarith only [this, h2, h4, d, n]

private theorem zero_mulr {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : val y = 0) : val (x * y) = 0 := by
  obtain ⟨-, g, -⟩ := op_mul fx fy (by rw [h, mul_zero, abs_zero]; positivity)
  rw [g, h, mul_zero]
  exact roundAt_of_onGrid ⟨0, 0, by norm_num, by norm_num, by norm_num⟩

/-- An exact sum of two doubles. -/
private theorem ts {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 100) (hb : |val b| ≤ 2 ^ 100) {s : Pair} (e : t2s a b = s) :
    Fin64 s.1 ∧ Fin64 s.2 ∧ val s.1 = Model.roundAt fmt (val a + val b) ∧ val s.1 + val s.2 = val a + val b ∧ |val s.2| ≤ (1 + 1 / 2 ^ 50) / 2 ^ 53 * |val a + val b| := by
  obtain ⟨f1, f2, v, k⟩ := t2s_spec fa fb (ha.trans (by norm_num)) (hb.trans (by norm_num))
  have n : |val (t2s a b).2| ≤ |val (t2s a b).1| / 2 ^ 53 := (Dw.two fa fb (ha.trans (by norm_num)) (hb.trans (by norm_num))).2
  rw [e] at *
  refine ⟨f1, f2, v, k, ?_⟩
  have := abs_sub (val a + val b) (val s.2)
  rw [show val a + val b - val s.2 = val s.1 by linarith only [k]] at this
  linarith only [this, n, abs_nonneg (val a + val b)]

/-- An exact sum with bounds, in units of `B`. -/
private theorem tb {a b : Binary64} {B m n : ℝ} (B0 : 0 < B) (hB : B * 200 ≤ 2 ^ 100) (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ m * B) (hb : |val b| ≤ n * B)
    (hm : m ≤ 100) (hn : n ≤ 100) {s0 s1 : Binary64} (e : t2s a b = (s0, s1)) :
    Fin64 s0 ∧ Fin64 s1 ∧ val s0 = Model.roundAt fmt (val a + val b) ∧ val s0 + val s1 = val a + val b ∧ |val s1| ≤ (1 + 1 / 2 ^ 50) / 2 ^ 53 * |val a + val b| ∧
      |val s0| ≤ (m + n + 1) * B ∧ |val s1| ≤ B := by
  have h1 := mul_le_mul_of_nonneg_right hm B0.le
  have h2 := mul_le_mul_of_nonneg_right hn B0.le
  obtain ⟨f1, f2, v, k, r⟩ := ts fa fb (by linarith only [ha, h1, hB, B0]) (by linarith only [hb, h2, hB, B0]) e
  simp only at f1 f2 v k r
  have t := abs_add_le (val a) (val b)
  have sb : |val s1| ≤ B := by linarith only [r, t, ha, hb, h1, h2, B0]
  refine ⟨f1, f2, v, k, r, ?_, sb⟩
  have := abs_sub (val a + val b) (val s1)
  rw [show val a + val b - val s1 = val s0 by linarith only [k]] at this
  linarith only [this, t, ha, hb, sb]

/-- A rounded sum with bounds, in units of `B`. -/
private theorem ab {a b : Binary64} {B m n : ℝ} (B1 : 1 ≤ B) (hB : B * 200 ≤ 2 ^ 100) (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ m * B) (hb : |val b| ≤ n * B)
    (hm : m ≤ 90) (hn : n ≤ 90) : Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 1000 ∧ |val (a + b)| ≤ (m + n + 1) * B := by
  have h1 := mul_le_mul_of_nonneg_right hm (by linarith only [B1] : 0 ≤ B)
  have h2 := mul_le_mul_of_nonneg_right hn (by linarith only [B1] : 0 ≤ B)
  have t := abs_add_le (val a) (val b)
  obtain ⟨f, -, e⟩ := op_add fa fb (by linarith only [t, ha, hb, h1, h2, hB, B1, show (2 : ℝ) ^ 100 ≤ 2 ^ 1000 by norm_num])
  refine ⟨f, e, ?_⟩
  have := abs_sub_abs_le_abs_sub (val (a + b)) (val a + val b)
  linarith only [this, e, t, ha, hb, h1, h2, B1, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 by norm_num]

private theorem tr {x y e m : ℝ} (h : |x - y| ≤ e) (hy : |y| ≤ m) : |x| ≤ m + e := by
  have := abs_sub_abs_le_abs_sub x y; linarith only [this, h, hy]

/-- The sums, in real numbers. -/
private theorem chain {p q e g r x rr S0 S1 T0 T1 U0 U1 Z0 Z1 c1 c2 c3 Y0 Y1 G0 G1 L M D τ κ : ℝ} (M0 : 0 ≤ M) (τ0 : 0 ≤ τ) (hκ : κ = (1 + 1 / 2 ^ 50) / 2 ^ 53)
    (he : |e - g| ≤ 1 / 2 ^ 53 * M + 3 * τ) (hr : |r| ≤ (1 + 1 / 2 ^ 50) / 2 ^ 53 * M + τ) (hx : |x| ≤ 1 / 2 ^ 106 * M + 3 * τ)
    (hrr : |rr - x| ≤ 1 / 2 ^ 53 * |x| + τ) (ex : |p - q + (e - g) + r + x - D| ≤ 4 * τ)
    (s : S0 + S1 = p - q) (s1 : |S1| ≤ κ * |p - q|) (s2 : S1 = 0 ∨ M ≤ 4 * |p - q| + 4 * τ) (t : T0 + T1 = e - g) (t1 : |T1| ≤ κ * |e - g|)
    (u : U0 + U1 = T0 + r) (u1 : |U1| ≤ κ * |T0 + r|) (z : Z0 + Z1 = S0 + U0) (z1 : |Z1| ≤ κ * |S0 + U0|) (h1 : |c1 - (T1 + U1)| ≤ 1 / 2 ^ 53 * |T1 + U1| + τ)
    (h2 : |c2 - (c1 + rr)| ≤ 1 / 2 ^ 53 * |c1 + rr| + τ) (h3 : |c3 - (S1 + c2)| ≤ 1 / 2 ^ 53 * |S1 + c2| + τ) (y : Y0 + Y1 = Z1 + c3) (y1 : |Y1| ≤ κ * |Z1 + c3|)
    (w : G0 + G1 = Z0 + Y0) (w1 : |G1| ≤ κ * |Z0 + Y0|) (h4 : |L - (G1 + Y1)| ≤ 1 / 2 ^ 53 * |G1 + Y1| + τ) :
    |G0 + L - D| ≤ 1 / 2 ^ 103 * |D| + 1 / 2 ^ 155 * M + 60 * τ := by
  subst hκ
  have D0 := abs_nonneg D
  have T1b : |T1| ≤ (1 + 1 / 2 ^ 49) / 2 ^ 106 * M + τ := t1.trans (by linarith only [he, M0, τ0])
  have Tr : |T0 + r| ≤ (2 + 1 / 2 ^ 48) / 2 ^ 53 * M + 5 * τ := by
    have := abs_add_three (e - g) (-T1) r
    rw [abs_neg, show e - g + -T1 + r = T0 + r by linarith only [t]] at this
    linarith only [this, he, T1b, hr, M0, τ0]
  have U1b : |U1| ≤ (2 + 1 / 2 ^ 47) / 2 ^ 106 * M + τ := u1.trans (by linarith only [Tr, M0, τ0])
  have TU : |T1 + U1| ≤ (3 + 1 / 2 ^ 46) / 2 ^ 106 * M + 2 * τ := (abs_add_le _ _).trans (by linarith only [T1b, U1b, M0])
  have c1b := tr h1 TU
  have rrb := tr hrr hx
  have CR : |c1 + rr| ≤ (4 + 1 / 2 ^ 45) / 2 ^ 106 * M + 8 * τ := (abs_add_le _ _).trans (by linarith only [c1b, rrb, TU, hx, M0, τ0])
  have c2b := tr h2 CR
  -- `p - q`
  have PQ : |p - q| ≤ |D| + (2 + 1 / 2 ^ 40) / 2 ^ 53 * M + 11 * τ := by
    have h := abs_add_three (p - q + (e - g) + r + x - D) D (-(e - g))
    have h' := abs_add_three (p - q + (e - g) + r + x - D + D + -(e - g)) (-r) (-x)
    rw [abs_neg] at h; rw [abs_neg, abs_neg, show p - q + (e - g) + r + x - D + D + -(e - g) + -r + -x = p - q by ring] at h'
    linarith only [h, h', ex, he, hr, hx, M0, τ0]
  have S1b : |S1| ≤ 1 / 2 ^ 53 * (101 / 100 * |D| + 12 * τ) := by
    rcases s2 with c | c
    · rw [c, abs_zero]; positivity
    · linarith only [s1, PQ, c, M0, τ0, D0]
  have SU : |S0 + U0| ≤ (1 + 1 / 2 ^ 40) * |D| + 8 / 2 ^ 106 * M + 10 * τ := by
    have h := abs_add_three (p - q + (e - g) + r + x - D) D (-S1)
    have h' := abs_add_three (p - q + (e - g) + r + x - D + D + -S1) (-(T1 + U1)) (-x)
    rw [abs_neg] at h; rw [abs_neg, abs_neg, show p - q + (e - g) + r + x - D + D + -S1 + -(T1 + U1) + -x = S0 + U0 by linarith only [s, t, u]] at h'
    linarith only [h, h', ex, S1b, TU, hx, M0, τ0, D0]
  have SC : |S1 + c2| ≤ 1 / 2 ^ 53 * (101 / 100 * |D|) + (5 / 2 ^ 106 * M + 11 * τ) := (abs_add_le _ _).trans (by linarith only [S1b, c2b, CR, M0, τ0])
  have c3b := tr h3 SC
  have ZC : |Z1 + c3| ≤ 1 / 2 ^ 53 * (21 / 10 * |D|) + (6 / 2 ^ 106 * M + 14 * τ) := (abs_add_le _ _).trans (by linarith only [z1, SU, c3b, SC, M0, τ0, D0])
  have ZY : |Z0 + Y0| ≤ 11 / 10 * |D| + 20 / 2 ^ 106 * M + 40 * τ := by
    have h := abs_add_three (S0 + U0) c3 (-Y1)
    rw [abs_neg, show S0 + U0 + c3 + -Y1 = Z0 + Y0 by linarith only [z, y]] at h
    linarith only [h, SU, c3b, SC, y1, ZC, M0, τ0, D0]
  have GY : |G1 + Y1| ≤ 1 / 2 ^ 53 * (12 / 10 * |D| + 27 / 2 ^ 106 * M + 55 * τ) := (abs_add_le _ _).trans (by linarith only [w1, y1, ZY, ZC, M0, τ0, D0])
  have e1 := abs_add_three (L - (G1 + Y1)) (c3 - (S1 + c2)) (c2 - (c1 + rr))
  have e2 := abs_add_three (c1 - (T1 + U1)) (rr - x) (p - q + (e - g) + r + x - D)
  have e3 := abs_add_le (L - (G1 + Y1) + (c3 - (S1 + c2)) + (c2 - (c1 + rr))) (c1 - (T1 + U1) + (rr - x) + (p - q + (e - g) + r + x - D))
  rw [show L - (G1 + Y1) + (c3 - (S1 + c2)) + (c2 - (c1 + rr)) + (c1 - (T1 + U1) + (rr - x) + (p - q + (e - g) + r + x - D)) = G0 + L - D by
    linarith only [s, t, u, z, y, w]] at e3
  linarith only [e1, e2, e3, h1, h2, h3, h4, hrr, ex, GY, SC, CR, TU, hx, M0, τ0, D0]

/-- What `diffT` gives for a difference `D` of products of the sum `M`. -/
def DfOk (D M : ℝ) (r : Binary64 × Binary64 × Unit) : Prop :=
  ∃ N, Dw 0 (r.1, r.2.1) N ∧ |N - D| ≤ 1 / 2 ^ 103 * |D| + 1 / 2 ^ 155 * M + 1 / 2 ^ 490

/-- **The difference.** -/
theorem diff_ok (f : Bool) {a b vh vl wh wl : Binary64} (fa : Fin64 a) (fb : Fin64 b) (a0 : 1 / 2 ^ 330 ≤ val a) (a1 : val a ≤ 2 ^ 91) (b0 : 1 / 2 ^ 330 ≤ val b) (b1 : val b ≤ 2 ^ 91)
    (g1 : Fin64 vh) (g2 : Fin64 vl) (g3 : Fin64 wh) (g4 : Fin64 wl) (v0 : 0 ≤ val vh) (v1 : val vh ≤ 1) (w0 : 0 ≤ val wh) (w1 : val wh ≤ 1)
    (nv : |val vl| ≤ val vh / 2 ^ 53) (nw : |val wl| ≤ val wh / 2 ^ 53) (z : val vl = 0 ∨ val wl = 0) :
    DfOk (val a * (val vh + val vl) - val b * (val wh + val wl)) (val a * val vh + val b * val wh) (diffT f a b vh vl wh wl) := by
  have A0 : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have B0 : 0 < val b := lt_of_lt_of_le (by positivity) b0
  have n53 : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → v / 2 ^ 53 ≤ 1 := fun {v} h h' => (div_le_self h (by norm_num)).trans h'
  obtain ⟨p1, p2, p3, p4, p5⟩ := prod_ex f fa g1 a0 a1 (by rw [abs_of_nonneg v0]; exact v1)
  obtain ⟨q1, q2, q3, q4, q5⟩ := prod_ex f fb g3 b0 b1 (by rw [abs_of_nonneg w0]; exact w1)
  obtain ⟨r1, r2, r3, r4, r5⟩ := prod_ex f fa g2 a0 a1 (nv.trans (n53 v0 v1))
  obtain ⟨s1, s2, s3, s4, s5⟩ := prod_ex f fb g4 b0 b1 (nw.trans (n53 w0 w1))
  have zv := zero_mulr fa g2
  have zw := zero_mulr fb g4
  have avh := mul_nonneg A0.le v0
  have bwh := mul_nonneg B0.le w0
  have avl : val a * |val vl| ≤ 1 / 2 ^ 53 * (val a * val vh) := by have := mul_le_mul_of_nonneg_left nv A0.le; linarith only [this]
  have bwl : val b * |val wl| ≤ 1 / 2 ^ 53 * (val b * val wh) := by have := mul_le_mul_of_nonneg_left nw B0.le; linarith only [this]
  rw [abs_of_nonneg v0] at p4
  rw [abs_of_nonneg w0] at q4
  have M1 : val a * val vh + val b * val wh ≤ 2 ^ 92 := by
    have h1 := mul_le_mul a1 v1 v0 (by positivity)
    have h2 := mul_le_mul b1 w1 w0 (by positivity)
    linarith only [h1, h2, show (2 : ℝ) ^ 92 = 2 * 2 ^ 91 by norm_num]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = 1 / 2 ^ 496 := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [hτ]; positivity
  have ητ : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * τ := by rw [hτ]; norm_num
  have τ1 : τ ≤ 1 / 2 ^ 400 := by rw [hτ]; norm_num
  rw [← hτ] at p5 q5 r5 s5
  have m1 : |val a * val vl| = val a * |val vl| := by rw [abs_mul, abs_of_pos A0]
  have m2 : |val b * val wl| = val b * |val wl| := by rw [abs_mul, abs_of_pos B0]
  have big : (2 : ℝ) ^ 92 * 8 ≤ 2 ^ 100 ∧ (2 : ℝ) ^ 100 ≤ 2 ^ 1000 ∧ (1 : ℝ) ≤ 2 ^ 92 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have uniq : ∀ {x : ℝ}, OnGrid x → Model.roundAt fmt x = x := fun {x} h => roundAt_of_onGrid h
  -- the tails: one of the products is zero
  obtain ⟨u1, u2, -⟩ := op_sub r1 s1 (by
    have h1 := abs_le.1 r4; have h2 := abs_le.1 s4
    have k1 := abs_le.1 m1.le; have k2 := abs_le.1 m2.le
    exact abs_le.2 ⟨by linarith only [h1.1, h2.2, k1.1, k2.2, avl, bwl, M1, big.1, big.2.1, big.2.2, ητ, τ1, avh, bwh], by linarith only [h1.2, h2.1, k1.2, k2.1, avl, bwl, M1, big.1, big.2.1, big.2.2, ητ, τ1, avh, bwh]⟩)
  have u2' : val (a * vl - b * wl) = val (a * vl) - val (b * wl) := by
    rw [u2]
    rcases z with h | h
    · rw [zv h, zero_sub]; exact uniq (onGrid_neg (onGrid_val s1))
    · rw [zw h, sub_zero]; exact uniq (onGrid_val r1)
  obtain ⟨eP, heP⟩ : ∃ e, e = val (a * vh) + val (mulE f a vh (a * vh)) - val a * val vh := ⟨_, rfl⟩
  obtain ⟨eQ, heQ⟩ : ∃ e, e = val (b * wh) + val (mulE f b wh (b * wh)) - val b * val wh := ⟨_, rfl⟩
  obtain ⟨eR, heR⟩ : ∃ e, e = val (a * vl) + val (mulE f a vl (a * vl)) - val a * val vl := ⟨_, rfl⟩
  obtain ⟨eS, heS⟩ : ∃ e, e = val (b * wl) + val (mulE f b wl (b * wl)) - val b * val wl := ⟨_, rfl⟩
  rw [← heP] at p5; rw [← heQ] at q5; rw [← heR] at r5; rw [← heS] at s5
  obtain ⟨M, hM⟩ : ∃ M, M = val a * val vh + val b * val wh := ⟨_, rfl⟩
  have M0 : 0 ≤ M := by rw [hM]; positivity
  have Q92 : (2 : ℝ) ^ 92 * 4 ≤ 2 ^ 100 := by norm_num
  have Q0 : (4 : ℝ) ≤ 2 ^ 92 := by norm_num
  have ηp : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  rw [← hM] at M1
  -- the four products
  have p4' := abs_le.1 p4; have q4' := abs_le.1 q4; have r4' := abs_le.1 r4; have s4' := abs_le.1 s4
  have p5' := abs_le.1 p5; have q5' := abs_le.1 q5; have r5' := abs_le.1 r5; have s5' := abs_le.1 s5
  have m1' := abs_le.1 (m1.le.trans avl); have m2' := abs_le.1 (m2.le.trans bwl)
  have xl : |val (a * vl)| ≤ (1 + 1 / 2 ^ 50) / 2 ^ 53 * (val a * val vh) + 1 / 2 ^ 1000 := by
    have := abs_sub_abs_le_abs_sub (val (a * vl)) (val a * val vl); rw [m1] at this; linarith only [this, r4, avl, avh]
  have yl : |val (b * wl)| ≤ (1 + 1 / 2 ^ 50) / 2 ^ 53 * (val b * val wh) + 1 / 2 ^ 1000 := by
    have := abs_sub_abs_le_abs_sub (val (b * wl)) (val b * val wl); rw [m2] at this; linarith only [this, s4, bwl, bwh]
  have k1 : |val (mulE f a vl (a * vl))| ≤ 1 / 2 ^ 106 * (val a * val vh) + 1 / 2 ^ 1000 + τ :=
    abs_le.2 ⟨by linarith only [heR, r5'.1, r4'.2, avl], by linarith only [heR, r5'.2, r4'.1, avl]⟩
  have k2 : |val (mulE f b wl (b * wl))| ≤ 1 / 2 ^ 106 * (val b * val wh) + 1 / 2 ^ 1000 + τ :=
    abs_le.2 ⟨by linarith only [heS, s5'.1, s4'.2, bwl], by linarith only [heS, s5'.2, s4'.1, bwl]⟩
  have ek : ∀ {A B C : ℝ}, |A| ≤ B → B ≤ C → |A| ≤ C := fun h h' => h.trans h'
  have xx : |val (mulE f a vl (a * vl)) - val (mulE f b wl (b * wl))| ≤ 1 / 2 ^ 106 * M + 3 * τ := (abs_sub _ _).trans (by linarith only [k1, k2, hM, ητ, τ0])
  obtain ⟨rr1, -, rr3⟩ := op_sub r2 s2 (xx.trans (by linarith only [M1, big.2.1, Q92, Q0, τ1, M0]))
  have hr : |val (a * vl - b * wl)| ≤ (1 + 1 / 2 ^ 50) / 2 ^ 53 * M + τ := by rw [u2']; exact (abs_sub _ _).trans (by linarith only [xl, yl, hM, ητ, τ0])
  have he : |val (mulE f a vh (a * vh)) - val (mulE f b wh (b * wh))| ≤ 1 / 2 ^ 53 * M + 3 * τ :=
    abs_le.2 ⟨by linarith only [heP, heQ, p5'.1, q5'.2, p4'.2, q4'.1, hM, ητ, τ0], by linarith only [heP, heQ, p5'.2, q5'.1, p4'.1, q4'.2, hM, ητ, τ0]⟩
  have e1 : |val (mulE f a vh (a * vh))| ≤ 2 ^ 92 := abs_le.2 ⟨by linarith only [heP, p5'.1, p4'.2, hM, ητ, τ1, M1, bwh, Q0, avh], by linarith only [heP, p5'.2, p4'.1, hM, ητ, τ1, M1, bwh, Q0, avh]⟩
  have e2 : |val (mulE f b wh (b * wh))| ≤ 2 ^ 92 := abs_le.2 ⟨by linarith only [heQ, q5'.1, q4'.2, hM, ητ, τ1, M1, avh, Q0, bwh], by linarith only [heQ, q5'.2, q4'.1, hM, ητ, τ1, M1, avh, Q0, bwh]⟩
  have pb : |val (a * vh)| ≤ 2 ^ 92 * 2 := abs_le.2 ⟨by linarith only [p4'.1, hM, ητ, τ1, M1, avh, bwh, Q0], by linarith only [p4'.2, hM, ητ, τ1, M1, avh, bwh, Q0]⟩
  have qb : |val (b * wh)| ≤ 2 ^ 92 * 2 := abs_le.2 ⟨by linarith only [q4'.1, hM, ητ, τ1, M1, avh, bwh, Q0], by linarith only [q4'.2, hM, ητ, τ1, M1, avh, bwh, Q0]⟩
  have nq := val_neg q1
  have ng := val_neg q2
  have c92 : (2 : ℝ) ^ 92 * 2 ≤ 2 ^ 100 := by linarith only [Q92, Q0]
  have b92 : (2 : ℝ) ^ 92 ≤ 2 ^ 100 := by linarith only [Q92, Q0]
  -- the heads cancel only without an error
  have st : Model.roundAt fmt (val (a * vh) - val (b * wh)) = val (a * vh) - val (b * wh) ∨ M ≤ 4 * |val (a * vh) - val (b * wh)| + 4 * τ := by
    by_cases c1 : val (a * vh) ≤ 2 * val (b * wh)
    · by_cases c2 : val (b * wh) ≤ 2 * val (a * vh)
      · exact .inl (sterbenz (onGrid_val p1) (onGrid_val q1) c1 c2)
      · refine .inr ?_
        have := neg_abs_le (val (a * vh) - val (b * wh))
        linarith only [this, c2, p4'.1, q4'.1, hM, ητ, τ0, avh, bwh]
    · refine .inr ?_
      have := le_abs_self (val (a * vh) - val (b * wh))
      linarith only [this, c1, p4'.1, q4'.1, hM, ητ, τ0, avh, bwh]
  unfold diffT
  refine sg_bd fun p hp => sg_bd fun q hq => sg_bd fun e he' => sg_bd fun g hg => sg_bd fun x1 hx1 => sg_bd fun x2 hx2 => sg_bd fun r hr' => sg_bd fun rr hrr' =>
    sg_bd fun nq' hnq => sg_bd fun ng' hng => pr_bd fun S0 S1 hS => pr_bd fun T0 T1 hT => pr_bd fun U0 U1 hU => pr_bd fun Z0 Z1 hZ => pr_bd fun Y0 Y1 hY => pr_bd fun G0 G1 hG =>
    pr_bd fun N0 N1 hN => ?_
  subst hx1 hx2
  rw [← hr'] at hr u1 u2'
  rw [← hrr'] at rr3 rr1
  subst hp hq
  rw [← he'] at he e1 p2 heP
  rw [← hg] at he e2 q2 ng heQ
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 ^ 92 := ⟨_, rfl⟩
  have B2 : B * 200 ≤ 2 ^ 100 := by rw [hB]; norm_num
  rw [← hB] at Q0 M1 e1 e2 pb qb
  have B1 : 1 ≤ B := by linarith only [Q0]
  have B0 : 0 < B := by linarith only [B1]
  have ηt : (1 : ℝ) / 2 ^ 1000 ≤ τ := by linarith only [ητ, τ0]
  rw [← hnq] at nq
  rw [← hng] at ng
  have xx' : |val (mulE f a vl (a * vl)) - val (mulE f b wl (b * wl))| ≤ 1 / 2 * B := xx.trans (by linarith only [M1, τ1, B1, show (1 : ℝ) / 2 ^ 400 ≤ 1 / 100 by norm_num])
  have rrB : |val rr| ≤ 1 * B := by
    have := abs_sub_abs_le_abs_sub (val rr) (val (mulE f a vl (a * vl)) - val (mulE f b wl (b * wl)))
    linarith only [this, rr3, xx', B1, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 4 by norm_num]
  have rB : |val r| ≤ 1 * B := hr.trans (by linarith only [M1, τ1, B1, show (1 : ℝ) / 2 ^ 400 ≤ 1 / 100 by norm_num])
  obtain ⟨s1a, s1b, sv, s, se, sB, sB'⟩ := tb B0 B2 p1 (by rw [hnq]; exact neg_fin q1) (m := 2) (n := 2) (by linarith only [pb]) (by rw [nq, abs_neg]; linarith only [qb]) (by norm_num) (by norm_num) hS
  obtain ⟨t1a, t1b, -, t, te, tB, tB'⟩ := tb B0 B2 p2 (by rw [hng]; exact neg_fin q2) (m := 1) (n := 1) (by linarith only [e1]) (by rw [ng, abs_neg]; linarith only [e2]) (by norm_num) (by norm_num) hT
  obtain ⟨u1a, u1b, -, u, ue, uB, uB'⟩ := tb B0 B2 t1a u1 tB rB (by norm_num) (by norm_num) hU
  obtain ⟨z1a, z1b, -, zz, ze, zB, zB'⟩ := tb B0 B2 s1a u1a sB uB (by norm_num) (by norm_num) hZ
  obtain ⟨c1a, c1e, c1B⟩ := ab B1 B2 t1b u1b (m := 1) (n := 1) (by linarith only [tB']) (by linarith only [uB']) (by norm_num) (by norm_num)
  obtain ⟨c2a, c2e, c2B⟩ := ab B1 B2 c1a rr1 c1B rrB (by norm_num) (by norm_num)
  obtain ⟨c3a, c3e, c3B⟩ := ab B1 B2 s1b c2a (m := 1) (by linarith only [sB']) c2B (by norm_num) (by norm_num)
  obtain ⟨y1a, y1b, -, y, ye, yB, yB'⟩ := tb B0 B2 z1b c3a (m := 1) (by linarith only [zB']) c3B (by norm_num) (by norm_num) hY
  obtain ⟨g1a, g1b, -, w, we, gB, gB'⟩ := tb B0 B2 z1a y1a zB yB (by norm_num) (by norm_num) hG
  obtain ⟨l1a, l1e, l1B⟩ := ab B1 B2 g1b y1b (m := 1) (n := 1) (by linarith only [gB']) (by linarith only [yB']) (by norm_num) (by norm_num)
  obtain ⟨nD, -⟩ := Dw.two g1a l1a (gB.trans (by linarith only [B2, B0, show (2 : ℝ) ^ 100 ≤ 2 ^ 900 by norm_num])) (l1B.trans (by linarith only [B2, B0, show (2 : ℝ) ^ 100 ≤ 2 ^ 900 by norm_num]))
  refine ⟨_, by rw [← show t2s G0 (G1 + Y1) = (N0, N1) from hN]; exact nD, ?_⟩
  obtain ⟨D, hD⟩ : ∃ D, D = val a * (val vh + val vl) - val b * (val wh + val wl) := ⟨_, rfl⟩
  rw [nq, ← sub_eq_add_neg] at sv s se
  rw [ng, ← sub_eq_add_neg] at t te
  rw [← hD, ← hM]
  have fin := chain (x := val (mulE f a vl (a * vl)) - val (mulE f b wl (b * wl))) (D := D) M0 τ0.le rfl he hr xx (rr3.trans (by linarith only [ηt]))
    (abs_le.2 ⟨by linarith only [hD, u2', heP, heQ, heR, heS, p5'.1, q5'.2, r5'.1, s5'.2], by linarith only [hD, u2', heP, heQ, heR, heS, p5'.2, q5'.1, r5'.2, s5'.1]⟩)
    s se (st.imp (fun h => by linarith only [s, sv, h]) id) t te u ue zz ze (c1e.trans (by linarith only [ηt])) (c2e.trans (by linarith only [ηt])) (c3e.trans (by linarith only [ηt]))
    y ye w we (l1e.trans (by linarith only [ηt]))
  refine fin.trans ?_
  have : 60 * τ ≤ 1 / 2 ^ 490 := by rw [hτ]; norm_num
  linarith only [this]

end Mathri.Special.BetaincInv.F64
