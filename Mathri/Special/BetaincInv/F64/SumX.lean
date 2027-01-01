/-
A sum of five doubles `A - q - g - h - k` that may cancel to any depth: `q + g` and `h + k` are products `r₀ p` and `r₁ p` for a pair `r`. Each 2Sum is
exact without its error where its terms cancel (`Ts`), and where two errors remain the result is large beside them; so the result is exact or
nearly so, relatively (`sumX`).
-/
module

public import Mathri.Special.BetaincReg.F64.Dif
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64

set_option exponentiation.threshold 2000

private theorem T2 (a b : ℝ) : |a + b| ≤ |a| + |b| := abs_add_le a b

/-- What `t2s` gives, with the size of its first part. -/
private theorem hd {a b s e : ℝ} (h : Ts a b s e) : |s| ≤ 9 / 8 * (|a| + |b|) := by
  have h1 := T2 (a + b) (-e)
  rw [← h.sum, add_neg_cancel_right, abs_neg, h.sum] at h1
  have := h.err
  have := T2 a b
  linarith only [h1, ‹|e| ≤ _›, this, abs_nonneg s]

/-- Of the errors of the five steps those that are left are small beside the result, or all but one are zero. -/
private theorem left {A q g h k d0 d1 s0 s1 u0 u1 x0 x1 y0 y1 : ℝ} (D : Ts A (-q) d0 d1) (S : Ts g h s0 s1) (U : Ts d0 (-s0) u0 u1) (X : Ts s1 k x0 x1)
    (Y : Ts u0 (-x0) y0 y1) (hg : |g| ≤ |q| / 2 ^ 51) (hh : |h| ≤ |q| / 2 ^ 51) (hk : |k| ≤ |h| / 2 ^ 51)
    (hx : s1 = 0 → x1 = 0) :
    |d1| + |u1| + |x1| + |y1| ≤ |y0| / 2 ^ 48 ∨ d1 = 0 ∧ y1 = 0 ∧ (u1 = 0 ∨ x1 = 0) := by
  have s := hd S
  have x := hd X
  have e1 := D.err
  have e2 := S.err
  have e3 := U.err
  have e4 := X.err
  have e5 := Y.err
  have n0 := abs_nonneg d0
  have n1 := abs_nonneg s0
  have n2 := abs_nonneg u0
  have n3 := abs_nonneg x0
  have n4 := abs_nonneg y0
  have n5 := abs_nonneg q
  -- the last step large
  have last : (d1 = 0 ∨ |d1| ≤ |y0| / 2 ^ 50) → |u0| ≤ 4 * |y0| → |x0| ≤ 4 * |y0| → |d1| + |u1| + |x1| + |y1| ≤ |y0| / 2 ^ 48 := fun h1 h2 h3 => by
    have : |d1| ≤ |y0| / 2 ^ 50 := by
      rcases h1 with h1 | h1
      · rw [h1, abs_zero]; positivity
      · exact h1
    linarith only [this, h2, h3, e3, e4, e5, n4]
  rcases D.big with z1 | ⟨-, b2⟩
  · rcases Y.big with z5 | ⟨c1, c2⟩
    · by_cases z3 : u1 = 0
      · exact .inr ⟨z1, z5, .inl z3⟩
      by_cases z4 : x1 = 0
      · exact .inr ⟨z1, z5, .inr z4⟩
      -- both are left: then `x0` is far below `u0`
      left
      obtain ⟨-, b3⟩ := U.big.resolve_left z3
      rw [abs_neg] at b3
      have z2 : s1 ≠ 0 := fun h0 => z4 (hx h0)
      obtain ⟨b4, b5⟩ := S.big.resolve_left z2
      have x' : |x0| ≤ |u0| / 2 ^ 40 := by linarith only [x, e2, hk, b5, b3, n2]
      have y' : |u0| ≤ 2 * |y0| := by
        have h1 := T2 (y0 + y1) x0
        rw [Y.sum, neg_add_cancel_right] at h1
        have h2 := T2 y0 y1
        rw [Y.sum] at h2
        linarith only [h1, h2, x', e5, n2, n4]
      exact last (.inl z1) (by linarith only [y', n4]) (by linarith only [x', y', n4, n2])
    · rw [abs_neg] at c2
      exact .inl (last (.inl z1) c1 c2)
  · rw [abs_neg] at b2
    left
    have s' : |s0| ≤ |d0| / 2 ^ 40 := by linarith only [s, hg, hh, b2, n0]
    have x' : |x0| ≤ |d0| / 2 ^ 40 := by linarith only [x, e2, s', hk, hh, b2, n0]
    have u' : |d0| ≤ 2 * |u0| := by
      have h1 := T2 (u0 + u1) s0
      rw [U.sum, neg_add_cancel_right] at h1
      have h2 := T2 u0 u1
      rw [U.sum] at h2
      linarith only [h1, h2, s', e3, n0, n2]
    have y' : |u0| ≤ 2 * |y0| := by
      have h1 := T2 (y0 + y1) x0
      rw [Y.sum, neg_add_cancel_right] at h1
      have h2 := T2 y0 y1
      rw [Y.sum] at h2
      linarith only [h1, h2, x', u', e5, n2, n4]
    exact last (.inr (by linarith only [e1, u', y', n4])) (by linarith only [y', n4]) (by linarith only [x', u', y', n4, n2])

/-- 2Sum with a zero is exact. -/
private theorem t2s_zero {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hb : |val b| ≤ 2 ^ 899) (h : val a = 0) : val (t2s a b).2 = 0 := by
  have B : (2 : ℝ) ^ 899 ≤ 2 ^ 900 := by norm_num
  obtain ⟨-, -, v, e⟩ := t2s_spec fa fb (by rw [h, abs_zero]; positivity) (hb.trans B)
  rw [h, zero_add, roundAt_of_onGrid (onGrid_val fb)] at v
  rw [h, v] at e
  linarith only [e]

/-- The sum as the program has it. -/
def sumXF (A q g h k : Binary64) : Pair :=
  let d := t2s A (-q)
  let s := t2s g h
  let u := t2s d.1 (-s.1)
  let x := t2s s.2 k
  let y := t2s u.1 (-x.1)
  t2s y.1 ((y.2 + (u.2 + d.2)) - x.2)

/-- **The sum**, relatively to `2^-96`, however far it cancels. -/
theorem sumX {A q g h k : Binary64} (fA : Fin64 A) (fq : Fin64 q) (fg : Fin64 g) (fh : Fin64 h) (fk : Fin64 k) (hA : |val A| ≤ 2 ^ 850)
    (hq : |val q| ≤ 2 ^ 850) (hg : |val g| ≤ |val q| / 2 ^ 51) (hh : |val h| ≤ |val q| / 2 ^ 51) (hk : |val k| ≤ |val h| / 2 ^ 51) :
    Dw 16 (sumXF A q g h k) (val A - val q - val g - val h - val k) ∧ Nm (sumXF A q g h k) := by
  have B : (2 : ℝ) ^ 850 * 2 ^ 49 = 2 ^ 899 := by norm_num
  have B0 : (0 : ℝ) < 2 ^ 850 := by positivity
  have vq := val_neg fq
  have q0 := abs_nonneg (val q)
  -- the five steps
  obtain ⟨fd0, fd1, D⟩ := t2s_x fA (neg_fin fq) (by linarith only [hA, B, B0]) (by rw [vq, abs_neg]; linarith only [hq, B, B0])
  obtain ⟨fs0, fs1, S⟩ := t2s_x fg fh (by linarith only [hg, hq, B, B0, q0]) (by linarith only [hh, hq, B, B0, q0])
  have d8 := hd D
  have s8 := hd S
  rw [vq] at D d8
  rw [abs_neg] at d8
  have vs := val_neg fs0
  obtain ⟨fu0, fu1, U⟩ := t2s_x fd0 (neg_fin fs0) (by linarith only [d8, hA, hq, B, B0]) (by rw [vs, abs_neg]; linarith only [s8, hg, hh, hq, B, B0, q0])
  have u8 := hd U
  rw [vs] at U u8
  rw [abs_neg] at u8
  have s1' : |val (t2s g h).2| ≤ 2 ^ 850 := by linarith only [S.err, s8, hg, hh, hq, B0, q0, abs_nonneg (val (t2s g h).1)]
  have k' : |val k| ≤ 2 ^ 850 := by linarith only [hk, hh, hq, B0, q0, abs_nonneg (val h)]
  obtain ⟨fx0, fx1, X⟩ := t2s_x fs1 fk (by linarith only [s1', B, B0]) (by linarith only [k', B, B0])
  have x8 := hd X
  have vx := val_neg fx0
  obtain ⟨fy0, fy1, Y⟩ := t2s_x fu0 (neg_fin fx0) (by linarith only [u8, d8, s8, hA, hq, hg, hh, B, B0, q0]) (by
    rw [vx, abs_neg]; linarith only [x8, s1', k', B, B0])
  have y8 := hd Y
  rw [vx] at Y y8
  rw [abs_neg] at y8
  have L := left D S U X Y hg hh hk (fun h0 => t2s_zero fs1 fk (by linarith only [k', B, B0]) h0)
  unfold sumXF
  dsimp only
  have tot : val A - val q - val g - val h - val k = val (t2s (t2s (t2s A (-q)).1 (-(t2s g h).1)).1 (-(t2s (t2s g h).2 k).1)).1 +
      (val (t2s (t2s (t2s A (-q)).1 (-(t2s g h).1)).1 (-(t2s (t2s g h).2 k).1)).2 + (val (t2s (t2s A (-q)).1 (-(t2s g h).1)).2 +
        val (t2s A (-q)).2) - val (t2s (t2s g h).2 k).2) := by
    linarith only [D.sum, S.sum, U.sum, X.sum, Y.sum]
  rw [tot]
  have yb : |val (t2s (t2s (t2s A (-q)).1 (-(t2s g h).1)).1 (-(t2s (t2s g h).2 k).1)).1| ≤ 2 ^ 890 := by
    linarith only [y8, u8, d8, s8, x8, s1', k', hA, hq, hg, hh, B0, q0, (by norm_num : (2 : ℝ) ^ 850 * 2 ^ 40 = 2 ^ 890)]
  have ub : |val (t2s (t2s A (-q)).1 (-(t2s g h).1)).1| ≤ 2 ^ 880 := by
    linarith only [u8, d8, s8, hA, hq, hg, hh, B0, q0, (by norm_num : (2 : ℝ) ^ 850 * 2 ^ 30 = 2 ^ 880)]
  have xb : |val (t2s (t2s g h).2 k).1| ≤ 2 ^ 880 := by linarith only [x8, s1', k', B0, (by norm_num : (2 : ℝ) ^ 850 * 2 ^ 30 = 2 ^ 880)]
  have e1 := D.err
  have e2 := U.err
  have e3 := X.err
  have e4 := Y.err
  generalize t2s (t2s (t2s A (-q)).1 (-(t2s g h).1)).1 (-(t2s (t2s g h).2 k).1) = y at *
  generalize t2s (t2s A (-q)).1 (-(t2s g h).1) = u at *
  generalize t2s (t2s g h).2 k = x at *
  generalize t2s A (-q) = d at *
  clear D S U X Y tot vs vx vq d8 s8 x8 u8 y8
  -- the last three sums
  have y1b : |val y.2| ≤ 2 ^ 890 := by linarith only [e4, yb, abs_nonneg (val y.1)]
  have z0 := abs_nonneg (val y.1)
  have p1 := abs_nonneg (val d.2)
  have p2 := abs_nonneg (val u.2)
  have p3 := abs_nonneg (val x.2)
  have p4 := abs_nonneg (val y.2)
  have fin : Fin64 ((y.2 + (u.2 + d.2)) - x.2) → |val ((y.2 + (u.2 + d.2)) - x.2)| ≤ 2 ^ 890 →
      |val ((y.2 + (u.2 + d.2)) - x.2) - (val y.2 + (val u.2 + val d.2) - val x.2)| ≤ 1 / 2 ^ 96 * |val y.1 + (val y.2 + (val u.2 + val d.2) - val x.2)| →
      Dw 16 (t2s y.1 ((y.2 + (u.2 + d.2)) - x.2)) (val y.1 + (val y.2 + (val u.2 + val d.2) - val x.2)) ∧ Nm (t2s y.1 ((y.2 + (u.2 + d.2)) - x.2)) := fun f1 f2 f3 => by
    have B9 : (2 : ℝ) ^ 890 ≤ 2 ^ 900 := by norm_num
    obtain ⟨r, n⟩ := Dw.two fy0 f1 (yb.trans B9) (f2.trans B9)
    refine ⟨⟨r.fh, r.fl, r.sh, ?_⟩, n⟩
    have e := r.err
    rw [zero_div, zero_mul] at e
    have e' := abs_nonpos_iff.1 e
    rw [show val (t2s y.1 ((y.2 + (u.2 + d.2)) - x.2)).1 + val (t2s y.1 ((y.2 + (u.2 + d.2)) - x.2)).2 - (val y.1 + (val y.2 + (val u.2 + val d.2) - val x.2)) =
      val ((y.2 + (u.2 + d.2)) - x.2) - (val y.2 + (val u.2 + val d.2) - val x.2) by linarith only [e']]
    exact f3.trans (le_of_eq (by norm_num))
  rcases L with L | ⟨h1, h2, h3⟩
  · have C : (2 : ℝ) ^ 890 * 4 ≤ 2 ^ 1000 := by norm_num
    have b1 := T2 (val u.2) (val d.2)
    obtain ⟨f1, -, -, r1⟩ := add_rel fu1 fd1 (by linarith only [b1, L, yb, C, z0, p1, p2, p3, p4])
    have b2 := T2 (val y.2) (val (u.2 + d.2))
    have b3 := T2 (val (u.2 + d.2) - (val u.2 + val d.2)) (val u.2 + val d.2)
    rw [sub_add_cancel] at b3
    have t1 : |val (u.2 + d.2)| ≤ 9 / 8 * (|val u.2| + |val d.2|) := by linarith only [b1, b3, r1, p1, p2]
    obtain ⟨f2, -, -, r2⟩ := add_rel fy1 f1 (by linarith only [b2, t1, L, yb, C, z0, p1, p2, p3, p4])
    have b4 := T2 (val (y.2 + (u.2 + d.2)) - (val y.2 + val (u.2 + d.2))) (val y.2 + val (u.2 + d.2))
    rw [sub_add_cancel] at b4
    have t2 : |val (y.2 + (u.2 + d.2))| ≤ 9 / 7 * (|val y.2| + |val u.2| + |val d.2|) := by linarith only [b2, b4, r2, t1, p1, p2, p4]
    have b5 := abs_sub (val (y.2 + (u.2 + d.2))) (val x.2)
    obtain ⟨f3, r3⟩ := sub_rel f2 fx1 (by linarith only [b5, t2, L, yb, C, z0, p1, p2, p3, p4])
    have b6 := T2 (val (y.2 + (u.2 + d.2) - x.2) - (val (y.2 + (u.2 + d.2)) - val x.2)) (val (y.2 + (u.2 + d.2)) - val x.2)
    rw [sub_add_cancel] at b6
    refine fin f3 (by linarith only [b6, r3, b5, t2, L, yb, z0, p1, p2, p3, p4]) ?_
    have E := T2 (val (y.2 + (u.2 + d.2) - x.2) - (val (y.2 + (u.2 + d.2)) - val x.2)) ((val (y.2 + (u.2 + d.2)) - (val y.2 + val (u.2 + d.2))) + (val (u.2 + d.2) - (val u.2 + val d.2)))
    have E' := T2 (val (y.2 + (u.2 + d.2)) - (val y.2 + val (u.2 + d.2))) (val (u.2 + d.2) - (val u.2 + val d.2))
    rw [show val (y.2 + (u.2 + d.2) - x.2) - (val (y.2 + (u.2 + d.2)) - val x.2) + ((val (y.2 + (u.2 + d.2)) - (val y.2 + val (u.2 + d.2))) + (val (u.2 + d.2) - (val u.2 + val d.2))) =
      val (y.2 + (u.2 + d.2) - x.2) - (val y.2 + (val u.2 + val d.2) - val x.2) by ring] at E
    have G := T2 (val y.1 + (val y.2 + (val u.2 + val d.2) - val x.2)) (-(val y.2 + (val u.2 + val d.2) - val x.2))
    rw [add_neg_cancel_right, abs_neg] at G
    have G' := abs_sub (val y.2 + (val u.2 + val d.2)) (val x.2)
    have G2 := T2 (val y.2) (val u.2 + val d.2)
    linarith only [E, E', r1, r2, r3, b1, b2, b5, t1, t2, G, G', G2, L, z0, p1, p2, p3, p4]
  · have C : (2 : ℝ) ^ 890 ≤ 2 ^ (1023 : ℤ) := le_trans (by norm_num) big900
    have C2 : (2 : ℝ) ^ 880 * 2 ^ 10 = 2 ^ 890 := by norm_num
    have C0 : (0 : ℝ) < 2 ^ 880 := by positivity
    have ub' : |val u.2| ≤ 2 ^ 890 := by linarith only [e2, ub, C2, C0, abs_nonneg (val u.1)]
    have g1 : val (u.2 + d.2) = val u.2 ∧ Fin64 (u.2 + d.2) := by
      have f := add_fin fu1 fd1 (by rw [h1, add_zero]; exact ub'.trans C)
      exact ⟨by rw [add_exact f (by rw [h1, add_zero]; exact onGrid_val fu1), h1, add_zero], f⟩
    have g2 : val (y.2 + (u.2 + d.2)) = val u.2 ∧ Fin64 (y.2 + (u.2 + d.2)) := by
      have f := add_fin fy1 g1.2 (by rw [h2, zero_add, g1.1]; exact ub'.trans C)
      exact ⟨by rw [add_exact f (by rw [h2, zero_add]; exact onGrid_val g1.2), h2, zero_add, g1.1], f⟩
    have gr : OnGrid (val (y.2 + (u.2 + d.2)) - val x.2) := by
      rcases h3 with h3 | h3
      · rw [g2.1, h3, zero_sub]; exact onGrid_neg (onGrid_val fx1)
      · rw [h3, sub_zero]; exact onGrid_val g2.2
    have sz : |val u.2 - val x.2| ≤ 2 ^ 890 := by
      have := abs_sub (val u.2) (val x.2)
      linarith only [this, e2, e3, ub, xb, C2, C0]
    have f3 := sub_fin g2.2 fx1 (by rw [g2.1]; exact sz.trans C)
    have v3 := sub_exact f3 gr
    rw [g2.1] at v3
    refine fin f3 (by rw [v3]; exact sz) ?_
    rw [v3, h1, h2, zero_add, add_zero, sub_self, abs_zero]; positivity

end Mathri.Special.BetaincInv.F64
