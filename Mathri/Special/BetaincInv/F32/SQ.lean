/-
`smqF`, `a I` over the derivative: `b log(1-x)` from a rounded `1 - x` with its correction (`by_near`), and `S2`: the value is within `2^-26` of
`a I/dn a b x` in proportion (`s2_near`).
-/
module

public import Mathri.Special.BetaincInv.SReal
public import Mathri.Special.BetaincInv.F32.STree
import Mathri.Special.BetaincInv.F32.SExp
import Mathri.Special.BetaincReg.F32.Side
import Mathri.Special.BetaincReg.F32.LogArg
import Mathri.F64.Exact
import Mathri.F64.FastSum
import FloatLib.Floats.Formats.BinaryInterchange.Analysis.HalfUlp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32

/-- `X = x` and `Y = 1 - x`, one of them exact, the other rounded. -/
structure XYIn (X Y : Binary64) (x : ℝ) : Prop where
  fX : Fin64 X
  fY : Fin64 Y
  h : val X = x ∧ val Y = Model.roundAt fmt (1 - x) ∨ val Y = 1 - x ∧ val X = Model.roundAt fmt x

/-- The correction of `log Y`. -/
def cyF (X Y : Binary64) : Binary64 := if c64 wHalf < X then cN 0 else (cN 1 - Y) - X

variable {X Y : Binary64} {b x : ℝ}

private theorem big8 {z : ℝ} (h : |z| ≤ 8) : |z| ≤ 2 ^ (1023 : ℤ) := by
  refine h.trans ?_
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
  exact le_trans (by norm_num : (8 : ℝ) ≤ 2 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem rE (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1070 := by
  have := roundAt_err z
  have η1 : η ≤ 1 / 2 ^ 1070 := by norm_num [η]
  rw [show u = 1 / 2 ^ 53 by norm_num [u]] at this; linarith only [this, η1]

private theorem one_grid : OnGrid 1 := by have := onGrid_int 1 (by norm_num); rwa [Int.cast_one] at this

/-- Small `x`: `X` is `x`, and `Y + C` is `1 - x` but for the last bit of `C`. -/
theorem ly_lo (h : XYIn X Y x) (x0 : 0 < x) (x4 : x ≤ 1 / 4) :
    Fin64 (lgF Y (cyF X Y)) ∧ |val (lgF Y (cyF X Y)) - Real.log (1 - x)| ≤ 1150 / 2 ^ 52 * x + 1 / 2 ^ 1050 := by
  obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
  rw [Nat.cast_one] at v1
  obtain ⟨fh, vh⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  push_cast at vh
  have t2 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- `Y = roundAt (1 - x)` in both cases, and `1 - Y` is exact
  have hY : val Y = Model.roundAt fmt (1 - x) := by
    rcases h.h with ⟨-, y⟩ | ⟨y, -⟩
    · exact y
    · rw [← y, roundAt_of_onGrid (onGrid_val h.fY)]
  have r1 := rE (1 - x)
  rw [← hY, abs_of_pos (by linarith only [x4] : 0 < 1 - x)] at r1
  have y1 : val Y ≤ 1 := by
    have := Model.roundAt_mono fmt (by linarith only [x0] : 1 - x ≤ 1); rwa [← hY, roundAt_of_onGrid one_grid] at this
  obtain ⟨r2, r3⟩ := abs_le.1 r1
  have y2 : 1 / 2 ≤ val Y := by norm_num at r2 t2; linarith only [r2, t2, x4, x0]
  have fD := sub_fin f1 h.fY (big8 (by rw [v1, abs_le]; constructor <;> linarith only [y1, y2]))
  have vD : val (cN 1 - Y) = 1 - val Y := by rw [sub_val fD, v1]; exact sterbenz one_grid (onGrid_val h.fY) (by linarith only [y2]) (by linarith only [y1])
  have hX : val X = x := by
    rcases h.h with ⟨hx, -⟩ | ⟨y, hx⟩
    · exact hx
    · have g := onGrid_val fD
      rw [vD, y, sub_sub_cancel] at g
      rw [hx, roundAt_of_onGrid g]
  have cX : ¬ c64 wHalf < X := by rw [lt_iff fh h.fX, vh, hX]; exact not_lt.2 (by linarith only [x4])
  set e := 1 - val Y - x with he
  have e1 : |e| ≤ x := by
    have := Model.abs_roundAt_sub_le_abs_sub (fmt := fmt) (f := 1) ((onGrid_iff _).2 one_grid) (1 - x)
    rw [← hY, show (1 : ℝ) - (1 - x) = x by ring, abs_of_pos x0] at this
    rw [show e = -(val Y - (1 - x)) by rw [he]; ring, abs_neg]; exact this
  have e2 : |e| ≤ 1 / 2 ^ 52 := by
    rw [show e = -(val Y - (1 - x)) by rw [he]; ring, abs_neg]; refine r1.trans ?_; norm_num at t2 ⊢; linarith only [t2, x0]
  have fC := sub_fin fD h.fX (big8 (by rw [vD, hX]; exact e2.trans (by norm_num)))
  have rC := rE e
  rw [he, ← vD, ← hX, ← sub_val fC, vD, hX, ← he] at rC
  have eC : cyF X Y = cN 1 - Y - X := by rw [cyF, ite_eq_right cX]
  rw [eC]
  set C := val (cN 1 - Y - X) with hC
  have e0 := abs_nonneg e
  have C1 : |C| ≤ 2 * x + 1 / 2 ^ 1070 := by
    have := abs_sub_abs_le_abs_sub C e; linarith only [this, rC, e1, x0]
  have yp : 0 < val Y := by linarith only [y2]
  obtain ⟨F, k⟩ := lgF_near h.fY fC (le_trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num) y2) (by norm_num at C1 t2; linarith only [C1, t2, y2, x4, rC, e2, r2, r3])
  rw [← hC] at k
  refine ⟨F, ?_⟩
  have dv : ∀ z : ℝ, |z / val Y| ≤ 2 * |z| := fun z => by
    rw [abs_div, abs_of_pos yp, div_le_iff₀ yp]; have := mul_le_mul_of_nonneg_left y2 (abs_nonneg z); linarith only [this]
  -- the logarithm of `Y`
  have lY : |Real.log (val Y)| ≤ 4 * x := by
    rw [abs_of_nonpos (Real.log_nonpos yp.le y1)]
    have a1 := Real.one_sub_inv_le_log_of_pos yp
    have a2 : (val Y)⁻¹ - 1 = (1 - val Y) / val Y := by field_simp
    have a3 := dv (1 - val Y)
    rw [abs_of_nonneg (div_nonneg (by linarith only [y1]) yp.le), abs_of_nonneg (by linarith only [y1])] at a3
    have a4 := (abs_le.1 e1).2
    linarith only [a1, a2, a3, a4, he]
  have t0 : |-e / val Y| ≤ 1 / 2 := by refine (dv _).trans ?_; rw [abs_neg]; norm_num at e2 ⊢; linarith only [e2]
  have lt := log_two_terms t0
  have E : Real.log (1 - x) = Real.log (val Y) + Real.log (1 - -e / val Y) := by
    have : 1 - -e / val Y = (1 - x) / val Y := by rw [he]; field_simp; ring
    rw [this, Real.log_div (by linarith only [x4]) yp.ne']; ring
  have sq : (-e / val Y) ^ 2 ≤ 4 / 2 ^ 52 * x := by
    rw [← sq_abs, pow_two]
    have q := dv (-e)
    rw [abs_neg] at q
    refine (mul_le_mul q q (abs_nonneg _) (by positivity)).trans ?_
    have := mul_le_mul e2 e1 e0 (by positivity)
    linarith only [this]
  have s : val (lgF Y (cN 1 - Y - X)) - Real.log (1 - x) = (val (lgF Y (cN 1 - Y - X)) - (Real.log (val Y) + C / val Y)) + (C - e) / val Y - (Real.log (1 - -e / val Y) + -e / val Y) := by
    rw [E]; ring
  rw [s]
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have q1 := dv (C - e)
  have q2 := dv C
  have t3 : 100 * ((1 : ℝ) / 2 ^ 1070) ≤ 1 / 2 ^ 1060 := by norm_num
  have t4 : 100 * ((1 : ℝ) / 2 ^ 1060) ≤ 1 / 2 ^ 1050 := by norm_num
  have z0 : (0 : ℝ) < 1 / 2 ^ 1070 := by positivity
  generalize (1 : ℝ) / 2 ^ 1070 = z1 at *
  generalize (1 : ℝ) / 2 ^ 1060 = z2 at *
  generalize (1 : ℝ) / 2 ^ 1050 = z3 at *
  norm_num at k rC lt sq ⊢
  linarith only [k, rC, lt, sq, lY, q1, q2, C1, e1, x0, t3, t4, z0]

/-- The other `x`: the errors are absolute. -/
theorem ly_hi (h : XYIn X Y x) (x4 : 1 / 4 ≤ x) (x1 : x ≤ 1025 / 2048) :
    Fin64 (lgF Y (cyF X Y)) ∧ |val (lgF Y (cyF X Y)) - Real.log (1 - x)| ≤ 306 / 2 ^ 52 := by
  obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
  obtain ⟨f0, v0⟩ := cN_val (n := 0) (by norm_num)
  rw [Nat.cast_one] at v1
  rw [Nat.cast_zero] at v0
  have t2 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have rr : ∀ {z : ℝ}, |z| ≤ 1 → |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 52 := fun {z} hz => by
    refine (rE z).trans ?_; norm_num at t2 ⊢; linarith only [t2, hz]
  have a1 : |1 - x| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [x4, x1]
  have a2 : |x| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [x4, x1]
  have eXY : |val X - x| ≤ 1 / 2 ^ 52 ∧ |val Y - (1 - x)| ≤ 1 / 2 ^ 52 := by
    rcases h.h with ⟨hx, y⟩ | ⟨y, hx⟩
    · exact ⟨by rw [hx, sub_self, abs_zero]; positivity, by rw [y]; exact rr a1⟩
    · exact ⟨by rw [hx]; exact rr a2, by rw [y, sub_self, abs_zero]; positivity⟩
  obtain ⟨eX, eY⟩ := eXY
  obtain ⟨p1, p2⟩ := abs_le.1 eX
  obtain ⟨q1, q2⟩ := abs_le.1 eY
  norm_num at p1 p2 q1 q2
  have y2 : 49 / 100 ≤ val Y := by linarith only [q1, x1]
  have y3 : val Y ≤ 76 / 100 := by linarith only [q2, x4]
  have yp : 0 < val Y := by linarith only [y2]
  have hC : Fin64 (cyF X Y) ∧ |val (cyF X Y)| ≤ 5 / 2 ^ 52 := by
    unfold cyF
    split_ifs
    · exact ⟨f0, by rw [v0, abs_zero]; positivity⟩
    · have fD := sub_fin f1 h.fY (big8 (by rw [v1, abs_le]; constructor <;> linarith only [y3, y2]))
      have r1 := rr (z := 1 - val Y) (by rw [abs_le]; constructor <;> linarith only [y3, y2])
      rw [← v1, ← sub_val fD, v1] at r1
      obtain ⟨r2, r3⟩ := abs_le.1 r1
      norm_num at r2 r3
      have dx : |val (cN 1 - Y) - val X| ≤ 3 / 2 ^ 52 := by norm_num; rw [abs_le]; constructor <;> linarith only [r2, r3, p1, p2, q1, q2]
      have fC := sub_fin fD h.fX (big8 (dx.trans (by norm_num)))
      have r4 := rE (val (cN 1 - Y) - val X)
      rw [← sub_val fC] at r4
      have := abs_sub_abs_le_abs_sub (val (cN 1 - Y - X)) (val (cN 1 - Y) - val X)
      refine ⟨fC, ?_⟩
      norm_num at r4 dx t2 ⊢; linarith only [r4, this, dx, t2]
  obtain ⟨fC, C1⟩ := hC
  obtain ⟨F, k⟩ := lgF_near h.fY fC (le_trans (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; norm_num) y2) (C1.trans (le_trans (by norm_num) y2))
  refine ⟨F, ?_⟩
  have lY : |Real.log (val Y)| ≤ 1041 / 1000 := by
    have a1 := Real.one_sub_inv_le_log_of_pos yp
    have a2 := Real.log_nonpos yp.le (by linarith only [y3] : val Y ≤ 1)
    have a3 : (val Y)⁻¹ ≤ 100 / 49 := by rw [inv_le_comm₀ yp (by norm_num)]; norm_num; exact y2
    rw [abs_of_nonpos a2]; linarith only [a1, a3]
  have lp := log_lip (m := 49 / 100) (s := val Y) (t := 1 - x) (by norm_num) y2 (by linarith only [x1])
  have dC : |val (cyF X Y) / val Y| ≤ 11 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos yp, div_le_iff₀ yp]; refine C1.trans ?_; norm_num; linarith only [y2]
  have t3 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have s1 := abs_add_three (val (lgF Y (cyF X Y)) - (Real.log (val Y) + val (cyF X Y) / val Y)) (Real.log (val Y) - Real.log (1 - x)) (val (cyF X Y) / val Y)
  rw [show val (lgF Y (cyF X Y)) - (Real.log (val Y) + val (cyF X Y) / val Y) + (Real.log (val Y) - Real.log (1 - x)) + val (cyF X Y) / val Y =
    val (lgF Y (cyF X Y)) - Real.log (1 - x) by ring] at s1
  generalize (1 : ℝ) / 2 ^ 1060 = z at *
  norm_num at k lp dC t3 eY ⊢; linarith only [k, lp, dC, t3, eY, s1, lY]

/-- **`-b log(1-x)`.** -/
theorem by_near {B : Binary64} (hB : Fin64 B ∧ val B = b) (h : XYIn X Y x) (b0 : 0 < b) (x0 : 1 / 2 ^ 149 ≤ x) (x1 : x ≤ 1025 / 2048) (bx : b * x ≤ 3075 / 1024)
    (l1 : 0 ≤ -(b * Real.log (1 - x))) (l2 : -(b * Real.log (1 - x)) ≤ 301 / 100) :
    Fin64 (-B * lgF Y (cyF X Y)) ∧ |val (-B * lgF Y (cyF X Y)) - -(b * Real.log (1 - x))| ≤ 3800 / 2 ^ 52 := by
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have k : Fin64 (lgF Y (cyF X Y)) ∧ b * |val (lgF Y (cyF X Y)) - Real.log (1 - x)| ≤ 3700 / 2 ^ 52 := by
    rcases le_total x (1 / 4) with c | c
    · obtain ⟨F, k⟩ := ly_lo h xp c
      refine ⟨F, (mul_le_mul_of_nonneg_left k b0.le).trans ?_⟩
      have b1 : b ≤ 2 ^ 151 := by
        have := mul_le_mul_of_nonneg_left x0 b0.le
        norm_num at this ⊢; linarith only [this, bx]
      have := mul_le_mul_of_nonneg_right b1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1050)
      have t : (2 : ℝ) ^ 151 * (1 / 2 ^ 1050) ≤ 1 / 2 ^ 80 := by norm_num
      generalize (1 : ℝ) / 2 ^ 1050 = z at *
      norm_num at t this ⊢; linarith only [this, t, bx]
    · obtain ⟨F, k⟩ := ly_hi h c x1
      refine ⟨F, (mul_le_mul_of_nonneg_left k b0.le).trans ?_⟩
      have := mul_le_mul_of_nonneg_left c b0.le
      norm_num; linarith only [this, bx]
  obtain ⟨F, k⟩ := k
  set t := -(b * Real.log (1 - x)) with ht
  have fN := neg_fin hB.1
  have vN := val_neg hB.1
  rw [hB.2] at vN
  have e : |val (-B) * val (lgF Y (cyF X Y)) - t| ≤ 3700 / 2 ^ 52 := by
    rw [vN, ht, show -b * val (lgF Y (cyF X Y)) - -(b * Real.log (1 - x)) = -(b * (val (lgF Y (cyF X Y)) - Real.log (1 - x))) by ring, abs_neg, abs_mul, abs_of_pos b0]
    exact k
  have ta : |t| ≤ 301 / 100 := by rw [abs_of_nonneg l1]; exact l2
  have s := abs_sub_abs_le_abs_sub (val (-B) * val (lgF Y (cyF X Y))) t
  have w : |val (-B) * val (lgF Y (cyF X Y))| ≤ 4 := by norm_num at e; linarith only [s, e, ta]
  have f := mul_fin fN F (big8 (w.trans (by norm_num)))
  refine ⟨f, ?_⟩
  have r := rE (val (-B) * val (lgF Y (cyF X Y)))
  rw [← mul_val f] at r
  have q := abs_sub_le (val (-B * lgF Y (cyF X Y))) (val (-B) * val (lgF Y (cyF X Y))) t
  have t2 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 1070 = z at *
  generalize |val (-B) * val (lgF Y (cyF X Y))| = w' at *
  norm_num at e r t2 ⊢; linarith only [e, r, q, t2, w]

/-- **S2.** -/
theorem s2_near (f : Bool) {A B : Binary64} {a : ℝ} (h : SAr A B X a b x) (hxy : XYIn X Y x) :
    Fin64 (smqF B X Y (cN 1 + treeF f A B X)) ∧ |val (smqF B X Y (cN 1 + treeF f A B X)) - qr a b x| ≤ 1 / 2 ^ 26 * qr a b x := by
  have ap := h.ap
  have bp := h.bp
  have xp := h.xp
  have x1 : x < 1 := by linarith only [h.x1]
  obtain ⟨l1, l2⟩ := blog_le ap bp xp h.x1 h.r
  obtain ⟨p1, p2⟩ := pow_bd ap bp xp h.x1 h.r
  obtain ⟨J1, J2⟩ := jr_bd ap bp xp h.x1 h.r
  have J0 : 0 < jr a b x := lt_of_lt_of_le (by norm_num) J1
  have R1 := (ser_rel ap bp xp h.x1 h.r).1
  obtain ⟨fQ, -, eQ⟩ := tree_near f h
  obtain ⟨fT, eT⟩ := by_near h.B hxy bp h.x0 h.x1 h.bx l1 l2
  rw [qr_eq ap bp xp x1]
  rw [pow_eq x1] at p1 p2 ⊢
  set t := -(b * Real.log (1 - x)) with ht
  set T := -B * lgF Y (cyF X Y) with hT
  have sT := abs_sub_abs_le_abs_sub (val T) t
  rw [abs_of_nonneg l1] at sT
  obtain ⟨fE, eE⟩ := exps_near fT (by norm_num at eT; linarith only [sT, eT, l2])
  have E0 : 0 < Real.exp t := Real.exp_pos t
  have eE2 : |val (expsF T) - Real.exp t| ≤ 101 / 100 / 2 ^ 27 * Real.exp t := by
    have a1 : |Real.exp (val T) - Real.exp t| ≤ 7600 / 2 ^ 52 * Real.exp t := by
      have e : Real.exp (val T) - Real.exp t = (Real.exp (val T - t) - 1) * Real.exp t := by rw [sub_mul, ← Real.exp_add, sub_add_cancel, one_mul]
      rw [e, abs_mul, abs_of_pos E0]
      refine mul_le_mul_of_nonneg_right ((Real.abs_exp_sub_one_le (eT.trans (by norm_num))).trans ?_) E0.le
      linarith only [eT]
    have a2 := abs_sub_le (val (expsF T)) (Real.exp (val T)) (Real.exp t)
    have a3 := (abs_le.1 a1).2
    norm_num at eE a1 a3 ⊢; linarith only [eE, a1, a2, a3, E0]
  -- `k`
  obtain ⟨f1, v1⟩ := cN_val (n := 1) (by norm_num)
  rw [Nat.cast_one] at v1
  set Q := treeF f A B X
  have w1 : a * ib a b x 26 ≤ 5 / 2 := by
    have := (abs_le.1 R1).1
    have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.a2 (by norm_num : (0 : ℝ) ≤ 64 / 100 / 2 ^ 29)) J0.le
    norm_num at this m; linarith only [this, m, J2]
  have w2 : 0 ≤ a * ib a b x 26 := by
    have := (abs_le.1 R1).2
    have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.a2 (by norm_num : (0 : ℝ) ≤ 64 / 100 / 2 ^ 29)) J0.le
    norm_num at this m; linarith only [this, m, J0]
  have eK : |1 + val Q - jr a b x| ≤ (1302 / 1000 / 2 ^ 29) * jr a b x := by
    have s := abs_sub_le (1 + val Q) (a * ib a b x 26) (jr a b x)
    rw [show 1 + val Q - a * ib a b x 26 = val Q - (a * ib a b x 26 - 1) by ring, abs_sub_comm (a * ib a b x 26)] at s
    have m := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.a2 (by norm_num : (0 : ℝ) ≤ 64 / 100 / 2 ^ 29)) J0.le
    have a2 := h.a2
    push_cast at eQ
    norm_num at eQ R1 m ⊢; linarith only [s, eQ, R1, m, J1, a2]
  have sK := abs_sub_abs_le_abs_sub (1 + val Q) (jr a b x)
  rw [abs_of_pos J0] at sK
  have K4 : |1 + val Q| ≤ 3 := by norm_num at eK; linarith only [sK, eK, J2]
  have fK := add_fin f1 fQ (big8 (by rw [v1]; linarith only [K4]))
  have rK := rE (1 + val Q)
  rw [← v1, ← add_val fK, v1] at rK
  have t2 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 1070 = z at rK t2
  have eK2 : |val (cN 1 + Q) - jr a b x| ≤ 1303 / 1000 / 2 ^ 29 * jr a b x := by
    have s := abs_sub_le (val (cN 1 + Q)) (1 + val Q) (jr a b x)
    norm_num at rK eK t2 ⊢; linarith only [s, rK, eK, t2, K4, J1]
  have eq : smqF B X Y (cN 1 + Q) = (cN 1 + Q) * expsF T := rfl
  rw [eq]
  set J := jr a b x
  set E := Real.exp t
  have JE : 0 < J * E := mul_pos J0 E0
  have k : |val (cN 1 + Q) * val (expsF T) - J * E| ≤ 9 / 10 / 2 ^ 26 * (J * E) := by
    have e : val (cN 1 + Q) * val (expsF T) - J * E = (val (cN 1 + Q) - J) * (val (expsF T) - E) + (val (cN 1 + Q) - J) * E + J * (val (expsF T) - E) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos J0, abs_of_pos E0]
    have m1 := mul_le_mul eK2 eE2 (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right eK2 E0.le
    have m3 := mul_le_mul_of_nonneg_left eE2 J0.le
    norm_num at m1 m2 m3 ⊢; linarith only [m1, m2, m3, JE]
  have JE2 : J * E ≤ 50 := (mul_le_mul J2 p2 E0.le (by norm_num)).trans (by norm_num)
  have JE1 : 10 / 203 ≤ J * E := J1.trans (le_mul_of_one_le_right J0.le p1)
  have s := abs_sub_abs_le_abs_sub (val (cN 1 + Q) * val (expsF T)) (J * E)
  rw [abs_of_pos JE] at s
  have w : |val (cN 1 + Q) * val (expsF T)| ≤ 2 * (J * E) := by norm_num at k; linarith only [s, k, JE]
  have fR := mul_fin fK fE (by
    refine (w.trans (by linarith only [JE2] : 2 * (J * E) ≤ 2 ^ 7)).trans ?_
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨fR, ?_⟩
  have r := rE (val (cN 1 + Q) * val (expsF T))
  rw [← mul_val fR] at r
  have q := abs_sub_le (val ((cN 1 + Q) * expsF T)) (val (cN 1 + Q) * val (expsF T)) (J * E)
  have t3 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 80 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 1070 = z' at *
  generalize |val (cN 1 + Q) * val (expsF T)| = w' at *
  norm_num at k r t3 ⊢; linarith only [k, r, q, t3, w, JE1]

end Mathri.Special.BetaincInv.F32
