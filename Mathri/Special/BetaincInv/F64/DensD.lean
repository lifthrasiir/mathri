/-
`d = (a+b) x - a` in the density, as `b x - a (1-x)` with the errors of the products (`dd_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.LresG
public import Mathri.Special.BetaincInv.F64.IrA
public import Mathri.Special.BetaincInv.F64.Goal
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BesselN.F64.OsAmp
import Mathri.F64.TwoProd
import Mathri.Special.F64.Plain
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

set_option maxRecDepth 4000 in
/-- **A product and its error**, for factors up to `2^128`. -/
theorem prod_ex' (f : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (x0 : 1 / 2 ^ 330 ≤ val x) (x1 : val x ≤ 2 ^ 128) (y1 : |val y| ≤ 1) :
    Fin64 (x * y) ∧ Fin64 (mulE f x y (x * y)) ∧ val (x * y) = Model.roundAt fmt (val x * val y) ∧
      |val (x * y) - val x * val y| ≤ 1 / 2 ^ 53 * (val x * |val y|) + 1 / 2 ^ 1000 ∧
      |val (x * y) + val (mulE f x y (x * y)) - val x * val y| ≤ 1 / 2 ^ 440 := by
  have X0 : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have axy : |val x * val y| = val x * |val y| := by rw [abs_mul, abs_of_pos X0]
  have xy1 : val x * |val y| ≤ 2 ^ 128 := (mul_le_mul x1 y1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have b1 : (2 : ℝ) ^ 128 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨g1, g2, g3⟩ := op_mul fx fy (by rw [axy]; exact xy1.trans b1)
  rw [axy] at g3
  have fin : ∀ {E : ℝ}, |val (mulE f x y (x * y)) - (val x * val y - val (x * y))| ≤ E → E ≤ 1 / 2 ^ 440 → |val (x * y) + val (mulE f x y (x * y)) - val x * val y| ≤ 1 / 2 ^ 440 :=
    fun {E} h h' => by rw [show val (x * y) + val (mulE f x y (x * y)) - val x * val y = val (mulE f x y (x * y)) - (val x * val y - val (x * y)) by ring]; exact h.trans h'
  rcases le_or_gt (1 / 2 ^ 484) |val y| with c | c
  · have e1 : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by norm_num
    have p1 : (2 : ℝ) ^ 128 ≤ 2 ^ (500 : ℤ) := by norm_num
    have p2 : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
    obtain ⟨-, d1, d2⟩ := dkP_spec fx fy (by rw [e1, abs_of_pos X0]; exact le_trans (by norm_num) x0) (by rw [abs_of_pos X0]; exact x1.trans p1) (by rw [e1]; exact c)
      (y1.trans p2) (by rw [axy]; exact xy1.trans (by norm_num))
    suffices h : Fin64 (mulE f x y (x * y)) ∧ val (mulE f x y (x * y)) = val x * val y - val (x * y) from
      ⟨g1, h.1, g2, g3, fin (E := 0) (by rw [h.2, sub_self, abs_zero]) (by positivity)⟩
    cases f
    · exact ⟨d1, d2⟩
    · have k : val x * val y + val (-(x * y)) = val x * val y - val (x * y) := by rw [val_neg g1]; ring
      have b : |val x * val y + val (-(x * y))| ≤ 2 ^ 1000 := by
        rw [k, abs_sub_comm]; exact g3.trans (by linarith only [xy1, show (2 : ℝ) ^ 128 + 1 ≤ 2 ^ 1000 by norm_num, show (1 : ℝ) / 2 ^ 1000 ≤ 1 by norm_num])
      have F : Fin64 (ExecFloat.Binary.fma x y (-(x * y))) := fma_fin fx fy (neg_fin g1) (b.trans big900)
      refine ⟨F, ?_⟩
      show val (ExecFloat.Binary.fma x y (-(x * y))) = _
      rw [fma_val F, k, ← d2]
      exact roundAt_of_onGrid (onGrid_val d1)
  · rcases le_or_gt (1 / 2 ^ 760) |val x * val y| with d | d
    · have p1 : (2 : ℝ) ^ 128 ≤ 2 ^ 900 := by norm_num
      have p2 : (1 : ℝ) ≤ 2 ^ 900 := by norm_num
      have ys : 1 / 2 ^ 900 ≤ |val y| := by
        rw [axy] at d
        have m := mul_le_mul_of_nonneg_right x1 (abs_nonneg (val y))
        linarith only [m, d, show (2 : ℝ) ^ 128 * (1 / 2 ^ 900) ≤ 1 / 2 ^ 760 by norm_num]
      obtain ⟨h1, h2⟩ := BesselN.F64.mulE_rel f fx fy (by rw [abs_of_pos X0]; exact le_trans (by norm_num) x0) (by rw [abs_of_pos X0]; exact x1.trans p1) ys (y1.trans p2) (le_trans (by norm_num) d)
        (by rw [axy]; exact xy1.trans p1)
      refine ⟨g1, h1, g2, g3, fin h2 ?_⟩
      rw [axy]
      have := mul_le_mul x1 c.le (abs_nonneg _) (by positivity)
      exact (add_le_add (div_le_div_of_nonneg_right this (by positivity)) le_rfl).trans (by norm_num)
    · obtain ⟨-, h2, h3, h4⟩ := mulE_tiny f fx fy (M := 2 ^ 130) (by norm_num) (by norm_num) (by rw [abs_of_pos X0]; exact x1.trans (by norm_num)) (y1.trans (by norm_num))
        (d.le.trans (by norm_num))
      refine ⟨g1, h3, g2, g3, (abs_sub _ _).trans ?_⟩
      have := abs_add_le (val (x * y)) (val (mulE f x y (x * y)))
      have n : (3 : ℝ) * 2 ^ 130 / 2 ^ 890 + 2 ^ 130 / 2 ^ 874 + 1 / 2 ^ 760 ≤ 1 / 2 ^ 440 := by norm_num
      linarith only [this, h2, h4, d, n]

/-- The exact sum, with the size of its error. -/
theorem t2s_any {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a| ≤ 2 ^ 900 ∧ |val b| ≤ 2 ^ 900) :
    Fin64 (t2s a b).1 ∧ (Fin64 (t2s a b).2 ∧ val (t2s a b).1 = Model.roundAt fmt (val a + val b)) ∧ val (t2s a b).1 + val (t2s a b).2 = val a + val b ∧
      |val (t2s a b).2| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 1000 := by
  obtain ⟨f1, f2, v, s⟩ := t2s_spec fa fb h.1 h.2
  refine ⟨f1, ⟨f2, v⟩, s, ?_⟩
  have := rerr (val a + val b)
  rw [← v] at this
  rwa [show val (t2s a b).2 = -(val (t2s a b).1 - (val a + val b)) by linarith only [s], abs_neg]

/-- The program's `d`. -/
def ddT (f : Bool) (a b x : Binary64) : Binary64 :=
  let y := (t2s (d64 0x3ff0000000000000) (-x)).1
  let yl := (t2s (d64 0x3ff0000000000000) (-x)).2
  let p1 := b * x
  let p2 := a * y
  (t2s p1 (-p2)).1 + ((t2s p1 (-p2)).2 + ((mulE f b x p1 - mulE f a y p2) - a * yl))

/-- **`d`**: relative to itself, and far below the two products. -/
theorem dd_ok (f : Bool) {a b x : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (a0 : 1 / 2 ^ 330 ≤ val a) (a1 : val a ≤ 2 ^ 128) (b0 : 1 / 2 ^ 330 ≤ val b)
    (b1 : val b ≤ 2 ^ 128) (x0 : 0 < val x) (x1 : val x ≤ 1 / 2) :
    Fin64 (ddT f a b x) ∧ |val (ddT f a b x) - ((val a + val b) * val x - val a)| ≤ 1001 / 1000 / 2 ^ 53 * |(val a + val b) * val x - val a| +
      1 / 2 ^ 102 * (val b * val x + val a * (1 - val x)) + 1 / 2 ^ 430 := by
  obtain ⟨o1, o2⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
  have A0 : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have B0 : 0 < val b := lt_of_lt_of_le (by positivity) b0
  have vn := val_neg fx
  have big : (2 : ℝ) ^ 128 * 64 ≤ 2 ^ 1000 ∧ (1 : ℝ) ≤ 2 ^ 128 := by constructor <;> norm_num
  have big9 : (2 : ℝ) ^ 128 * 64 ≤ 2 ^ 900 ∧ (1 : ℝ) ≤ 2 ^ 128 := by constructor <;> norm_num
  have tn : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 440 / 2 ^ 10 := by norm_num
  have t4 : (1 : ℝ) / 2 ^ 440 ≤ 1 / 2 ^ 200 := by norm_num
  have t4' : (1 : ℝ) / 2 ^ 430 = 1024 * (1 / 2 ^ 440) := by norm_num
  have tp : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  unfold ddT
  dsimp only
  obtain ⟨y1, y2, y3, y4⟩ := t2s_any o1 (neg_fin fx) (by
    rw [o2, vn, abs_neg, abs_one, abs_of_pos x0]; constructor <;> linarith only [x0, x1, big9])
  generalize t2s (d64 0x3ff0000000000000) (-x) = Y at *
  rw [o2, vn] at y3 y4
  have ya : |1 + -val x| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [x0, x1]
  have y5 : |val Y.2| ≤ 1001 / 1000 / 2 ^ 53 * (1 - val x) := by
    rw [abs_of_pos (by linarith only [x1] : 0 < 1 + -val x)] at y4; linarith only [y4, tn, t4, x1]
  have y6 := abs_le.1 y5
  have yp : 0 < val Y.1 := by linarith only [y3, y6.2, x1]
  have yq : val Y.1 ≤ 1 := by
    have : val Y.1 = Model.roundAt fmt (1 + -val x) := by rw [y2.2, o2, vn]
    rw [this]
    have k := Model.roundAt_mono fmt (show 1 + -val x ≤ (1 : ℝ) by linarith only [x0])
    rwa [roundAt_of_onGrid (show OnGrid (1 : ℝ) by simpa using onGrid_int 1 (by norm_num))] at k
  obtain ⟨p1, p2, -, p4, p5⟩ := prod_ex' f fb fx b0 b1 (by rw [abs_of_pos x0]; linarith only [x1])
  obtain ⟨q1, q2, -, q4, q5⟩ := prod_ex' f fa y1 a0 a1 (by rw [abs_of_pos yp]; exact yq)
  rw [abs_of_pos x0] at p4
  rw [abs_of_pos yp] at q4
  have X0 := mul_pos B0 x0
  have Y0 := mul_pos A0 (by linarith only [x1] : 0 < 1 - val x)
  obtain ⟨S, hS⟩ : ∃ S, S = val b * val x + val a * (1 - val x) := ⟨_, rfl⟩
  have X1 : val b * val x ≤ S := by linarith only [hS, Y0]
  have Y1 : val a * (1 - val x) ≤ S := by linarith only [hS, X0]
  have S0 : 0 < S := by linarith only [hS, X0, Y0]
  have S1 : S ≤ 2 ^ 128 * 2 := by
    have := mul_le_mul b1 x1 x0.le (by positivity)
    have := mul_le_mul a1 (by linarith only [x0] : 1 - val x ≤ 1) (by linarith only [x1]) (by positivity)
    linarith only [hS, this, ‹val b * val x ≤ _›, big]
  have ayl : |val a * val Y.2| ≤ 1001 / 1000 / 2 ^ 53 * S := by
    rw [abs_mul, abs_of_pos A0]
    have := mul_le_mul_of_nonneg_left y5 A0.le
    linarith only [this, Y1]
  have ayh : val a * val Y.1 ≤ 1001 / 1000 * S := by
    have e : val a * val Y.1 = val a * (1 - val x) - val a * val Y.2 := by rw [← mul_sub]; congr 1; linarith only [y3]
    have := (abs_le.1 ayl).1
    rw [e]; linarith only [this, Y1, S0]
  have sm : val b * val x + val a * val Y.1 ≤ 1001 / 1000 * S := by
    have e : val a * val Y.1 = val a * (1 - val x) - val a * val Y.2 := by rw [← mul_sub]; congr 1; linarith only [y3]
    have := (abs_le.1 ayl).1
    rw [e]; linarith only [this, hS, S0]
  have ident : (val a + val b) * val x - val a = val b * val x - val a * val Y.1 - val a * val Y.2 := by
    have : val a * val Y.1 + val a * val Y.2 = val a * (1 - val x) := by rw [← mul_add, y3]; ring
    linarith only [this]
  obtain ⟨D, hD⟩ : ∃ D, D = (val a + val b) * val x - val a := ⟨_, rfl⟩
  rw [← hS, ← hD]
  rw [← hD] at ident
  have vq := val_neg q1
  have P4 := abs_le.1 p4; have Q4 := abs_le.1 q4; have P5 := abs_le.1 p5; have Q5 := abs_le.1 q5
  have ayp := mul_pos A0 yp
  obtain ⟨d1, d2, d3, d4⟩ := t2s_any p1 (neg_fin q1) (by
    rw [vq, abs_neg, abs_le, abs_le]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [P4.1, P4.2, Q4.1, Q4.2, X0, X1, ayp, ayh, S1, S0, big9, tn, t4])
  generalize t2s (b * x) (-(a * Y.1)) = T at *
  rw [vq] at d3 d4
  have a1' := fun {u v : ℝ} => abs_add_le u v
  have m1 : |val (mulE f b x (b * x))| ≤ 1001 / 1000 / 2 ^ 53 * S + 2 * (1 / 2 ^ 440) := by
    rw [abs_le]; constructor <;> linarith only [P4.1, P4.2, P5.1, P5.2, X1, tn, S0]
  have m2 : |val (mulE f a Y.1 (a * Y.1))| ≤ 1002 / 1000 / 2 ^ 53 * S + 2 * (1 / 2 ^ 440) := by
    rw [abs_le]; constructor <;> linarith only [Q4.1, Q4.2, Q5.1, Q5.2, ayh, tn, S0]
  have dh : |val (b * x) + -val (a * Y.1)| ≤ |D| + 21 / 10 / 2 ^ 53 * S + 2 * (1 / 2 ^ 440) ∧ |val (b * x) + -val (a * Y.1)| ≤ 11 / 10 * S + 2 * (1 / 2 ^ 440) := by
    constructor
    · have c := abs_le.1 (le_refl |D|); have g := abs_le.1 ayl
      rw [abs_le]; constructor <;> linarith only [P4.1, P4.2, Q4.1, Q4.2, c.1, c.2, g.1, g.2, ident, sm, tn, S0]
    · rw [abs_le]; constructor <;> linarith only [P4.1, P4.2, Q4.1, Q4.2, X0, X1, ayp, ayh, tn, S0]
  -- the tail
  obtain ⟨f1, e1⟩ := Mathri.Special.F64.subN p2 q2 (X := val (mulE f b x (b * x))) (Y := val (mulE f a Y.1 (a * Y.1))) (ex := 0) (ey := 0)
    (by rw [sub_self, abs_zero]) (by rw [sub_self, abs_zero]) ((abs_sub _ _).trans (add_le_add m1 m2)) (by linarith only [S1, big, t4, S0])
  obtain ⟨f2, e2⟩ := Mathri.Special.F64.mulN fa y2.1 (X := val a) (Y := val Y.2) (ex := 0) (ey := 0) (A := val a) (B := |val Y.2|) (by rw [sub_self, abs_zero])
    (by rw [sub_self, abs_zero]) (abs_of_pos A0).le le_rfl (by
      rw [add_zero, add_zero, ← abs_of_pos A0, ← abs_mul]; linarith only [ayl, S1, big, S0])
  have e2' : |val (a * Y.2) - val a * val Y.2| ≤ 1002 / 1000 / 2 ^ 106 * S + 1 / 2 ^ 1000 := by
    refine e2.trans ?_
    rw [abs_mul, abs_of_pos A0] at ayl
    linarith only [ayl, S0]
  obtain ⟨f3, e3⟩ := Mathri.Special.F64.subN f1 f2 e1 e2' (A := 31 / 10 / 2 ^ 53 * S + 4 * (1 / 2 ^ 440)) (by
    refine (abs_sub _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_); linarith only [m1, m2, ayl, S0]) (by linarith only [S1, big, t4, S0, tn])
  have d4' : |val T.2| ≤ 12 / 10 / 2 ^ 53 * S + 1 / 2 ^ 440 := by linarith only [d4, dh.2, tn, S0]
  obtain ⟨f4, e4⟩ := Mathri.Special.F64.addN d2.1 f3 (X := val T.2) (ex := 0) (by rw [sub_self, abs_zero]) e3
    (A := 43 / 10 / 2 ^ 53 * S + 5 * (1 / 2 ^ 440)) (by
      refine (abs_add_le _ _).trans ((add_le_add d4' ((abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl))).trans ?_); linarith only [m1, m2, ayl, S0]) (by linarith only [S1, big, t4, S0, tn])
  have e4' : |val (T.2 + ((mulE f b x (b * x) - mulE f a Y.1 (a * Y.1)) - a * Y.2)) - (D - val T.1)| ≤ 15 / 2 ^ 106 * S + 3 * (1 / 2 ^ 440) := by
    have g := abs_le.1 e4
    rw [abs_le]; constructor <;> linarith only [g.1, g.2, P5.1, P5.2, Q5.1, Q5.2, ident, d3, tn, S0, tp]
  obtain ⟨f5, e5⟩ := Mathri.Special.F64.addN d1 f4 (X := val T.1) (ex := 0) (by rw [sub_self, abs_zero]) e4' (A := |D|) (by rw [add_sub_cancel]) (by
    have c : |D| ≤ S := by rw [hD, hS, abs_le]; constructor <;> linarith only [X0, Y0]
    linarith only [c, S1, big, t4, S0, tn])
  rw [add_sub_cancel] at e5
  refine ⟨f5, e5.trans ?_⟩
  rw [t4']
  linarith only [S0, tn, abs_nonneg D, tp]

end Mathri.Special.BetaincInv.F64
