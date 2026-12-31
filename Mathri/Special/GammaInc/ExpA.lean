/-
The exponent as a pair, `a·(s + o)` (`eMul`), in both forms: within `2^-62 + 2^-67` of `a·T` where `s + o` is within `2^-62` of `T`.
-/
module

public import Mathri.Special.GammaInc.Quot
import Mathri.F64.ModeDD
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc

open Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `a·(s + o)`. -/
def eMul (b : Bool) (a s o : Binary64) : Binary64 × Binary64 :=
  let h := a * s
  let r := mulE b a s h + a * o
  let e := h + r
  (e, (h - e) + r)

/-- The error of a product, for products up to `2^1000`. -/
theorem mulE_big (b : Bool) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val x|)
    (hx1 : |val x| ≤ 2 ^ (500 : ℤ)) (hy0 : (2 : ℝ) ^ (-484 : ℤ) ≤ |val y|) (hy1 : |val y| ≤ 2 ^ (500 : ℤ)) :
    Fin64 (x * y) ∧ Fin64 (mulE b x y (x * y)) ∧ |val (x * y) - val x * val y| ≤ 1 / 2 ^ 53 * |val x * val y| + 1 / 2 ^ 1000 ∧
      |val (mulE b x y (x * y)) - (val x * val y - val (x * y))| ≤ 1 / 2 ^ 53 * |val x * val y - val (x * y)| + 1 / 2 ^ 1000 := by
  have p : |val x * val y| ≤ 2 ^ 1000 := by
    rw [abs_mul]; exact (mul_le_mul hx1 hy1 (abs_nonneg _) (by positivity)).trans (le_of_eq (by rw [← zpow_add₀ (by norm_num)]; norm_cast))
  obtain ⟨f, -, e⟩ := op_mul fx fy p
  refine ⟨f, ?_⟩
  cases b
  · obtain ⟨-, g, v⟩ := dkP_spec fx fy hx0 hx1 hy0 hy1 (p.trans (le_of_eq (by norm_cast)))
    simp only [mulE, Bool.false_eq_true, ite_false]
    exact ⟨g, e, by rw [v, sub_self, abs_zero]; positivity⟩
  · have vn : val (-(x * y)) = -val (x * y) := val_neg f
    have q : |val x * val y - val (x * y)| ≤ 2 ^ 1000 := by
      rw [abs_sub_comm]
      have k : (1 : ℝ) / 2 ^ 53 * 2 ^ 1000 + 1 / 2 ^ 1000 ≤ 2 ^ 1000 := by norm_num
      have m := mul_le_mul_of_nonneg_left p (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
      linarith only [e, k, m]
    obtain ⟨g, v⟩ := fma_wide fx fy (neg_fin f) (by rw [vn, ← sub_eq_add_neg]; exact q)
    rw [vn, ← sub_eq_add_neg] at v
    simp only [mulE, ite_true]
    exact ⟨g, e, v⟩

/-- **`a·(s + o)`**, the error of `s + o` being `δ`. -/
theorem eMul_rel (b : Bool) {a s o : Binary64} {T δ : ℝ} (hδ : δ ≤ 1 / 2 ^ 62) (fa : Fin64 a) (fs : Fin64 s) (fo : Fin64 o) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (t1 : 1 / 2 ^ 112 ≤ T) (t2 : T ≤ 2 ^ 498) (h1 : |val s + val o - T| ≤ δ * T) (h2 : |T - val s| ≤ 1 / 2 ^ 18 * T) :
    Fin64 (eMul b a s o).1 ∧ Fin64 (eMul b a s o).2 ∧
      |val (eMul b a s o).1 + val (eMul b a s o).2 - val a * T| ≤ (δ + 1 / 2 ^ 67) * (val a * T) ∧
      |val (eMul b a s o).1 - val a * T| ≤ 101 / 100 * (1 / 2 ^ 53) * (val a * T) ∧ |val (eMul b a s o).2| ≤ 101 / 100 * (1 / 2 ^ 53) * (val a * T) := by
  have a0 : 0 < val a := by linarith only [a1]
  have T0 : 0 < T := lt_of_lt_of_le (by positivity) t1
  have h1' := h1.trans (mul_le_mul_of_nonneg_right hδ T0.le)
  have s1 := abs_le.1 h2
  have s2 : (1 - 1 / 2 ^ 18) * T ≤ val s := by linarith only [s1.2]
  have s3 : val s ≤ (1 + 1 / 2 ^ 18) * T := by linarith only [s1.1]
  have s0 : 0 < val s := lt_of_lt_of_le (mul_pos (by norm_num) T0) s2
  have o1 : |val o| ≤ 1 / 2 ^ 17 * T := by
    have := abs_add_le (val s + val o - T) (T - val s)
    rw [show val s + val o - T + (T - val s) = val o by ring] at this
    linarith only [this, h1', h2, T0]
  obtain ⟨g1, g2, e1, e2⟩ := mulE_big b fa fs (by rw [abs_of_pos a0]; exact le_trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)) a1)
    (by rw [abs_of_pos a0]; exact a2.trans (by rw [show (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 by norm_cast]; exact pow_le_pow_right₀ one_le_two (by norm_num)))
    (by rw [abs_of_pos s0]
        have k := mul_le_mul_of_nonneg_left t1 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 18)
        have k2 : (2 : ℝ) ^ (-484 : ℤ) ≤ (1 - 1 / 2 ^ 18) * (1 / 2 ^ 112) := by norm_num
        exact k2.trans (k.trans s2))
    (by rw [abs_of_pos s0]
        have k := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 1 + 1 / 2 ^ 18)
        have k2 : (1 + 1 / 2 ^ 18) * (2 : ℝ) ^ 498 ≤ 2 ^ (500 : ℤ) := by norm_num
        exact s3.trans (k.trans k2))
  -- everything against `P = a·T`
  have p1 : 1 / 2 ^ 112 ≤ val a * T := by have := mul_le_mul a1 t1 (by positivity) a0.le; rwa [one_mul] at this
  have p2 : val a * T ≤ 2 ^ 996 := (mul_le_mul a2 t2 T0.le (by positivity)).trans (le_of_eq (by rw [← pow_add]))
  have w1 : |val a * val s - val a * T| ≤ 1 / 2 ^ 18 * (val a * T) := by
    rw [← mul_sub, abs_mul, abs_of_pos a0, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left h2 a0.le; linarith only [this]
  have w2 : |val a * val o| ≤ 1 / 2 ^ 17 * (val a * T) := by
    rw [abs_mul, abs_of_pos a0]; have := mul_le_mul_of_nonneg_left o1 a0.le; linarith only [this]
  have w3 : |val a * val s + val a * val o - val a * T| ≤ δ * (val a * T) := by
    rw [← mul_add, ← mul_sub, abs_mul, abs_of_pos a0]
    have := mul_le_mul_of_nonneg_left h1 a0.le; linarith only [this]
  have B : (2 : ℝ) ^ 996 * 4 ≤ 2 ^ 1000 := by norm_num
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 800 * (val a * T) :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left p1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 800))
  obtain ⟨g3, -, e3⟩ := op_mul fa fo (w2.trans (by linarith only [p1, p2, B, T0, mul_pos a0 T0]))
  simp only [eMul]
  generalize val a * T = P at *
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) p1
  have δP := mul_le_mul_of_nonneg_right hδ P0.le
  generalize a * s = h at *
  generalize hw : a * o = w at *
  generalize mulE b a s h = e at *
  generalize val a * val s = as at *
  generalize val a * val o = ao at *
  have c1 : |as| ≤ (1 + 1 / 2 ^ 18) * P := by have := abs_le_of_sub w1; rw [abs_of_pos P0] at this; linarith only [this]
  have c2 : |as - val h| ≤ 1002 / 1000 * (1 / 2 ^ 53) * P := by rw [abs_sub_comm]; linarith only [e1, c1, t, P0]
  have c3 : |val e| ≤ 1 / 2 ^ 52 * P := by have := abs_le_of_sub e2; linarith only [this, c2, t, P0]
  have c4 : |val w| ≤ 9 / 2 ^ 20 * P := by have := abs_le_of_sub e3; linarith only [this, w2, t, P0]
  obtain ⟨g4, -, e4⟩ := op_add g2 g3 ((abs_add_le _ _).trans (by linarith only [c3, c4, p2, P0, B]))
  generalize e + w = r at *
  have c5 : |val e + val w| ≤ 10 / 2 ^ 20 * P := (abs_add_le _ _).trans (by linarith only [c3, c4, P0])
  have c6 : |val r| ≤ 1 / 2 ^ 14 * P := by have := abs_le_of_sub e4; linarith only [this, c5, t, P0]
  -- the sum
  have S : |val h + val r - P| ≤ (δ + 1 / 2 ^ 68) * P := by
    have k1 := abs_add_le (val r - (val e + val w)) (val e - (as - val h))
    have k2 := abs_add_le (val r - (val e + val w) + (val e - (as - val h))) (val w - ao)
    have k3 := abs_add_le (val r - (val e + val w) + (val e - (as - val h)) + (val w - ao)) (as + ao - P)
    rw [show val r - (val e + val w) + (val e - (as - val h)) + (val w - ao) + (as + ao - P) = val h + val r - P by ring] at k3
    linarith only [k1, k2, k3, e4, c5, e2, c2, e3, w2, w3, t, P0]
  have c7 : |val h + val r| ≤ (1 + 1 / 2 ^ 60) * P := by have := abs_le_of_sub S; rw [abs_of_pos P0] at this; linarith only [this, P0, δP]
  have c8 : P / 2 ≤ |val h| := by
    have k := (abs_le.1 S).1; have k2 := (abs_le.1 c6).2; have k3 := le_abs_self (val h)
    linarith only [k, k2, k3, P0, δP]
  obtain ⟨g5, v5, e5⟩ := op_add g1 g4 (c7.trans (by linarith only [p2, P0, B]))
  have G := f2s_first_onGrid .nearest (onGrid_val g1) (onGrid_val g4) (c6.trans (by linarith only [c8, P0]))
    (le_trans (by norm_num) ((by linarith only [p1] : 1 / 2 * (1 / 2 ^ 112) ≤ P / 2).trans c8))
  rw [← v5] at G
  generalize h + r = E at *
  have d1 : |val E - P| ≤ 101 / 100 * (1 / 2 ^ 53) * P := by
    have := abs_add_le (val E - (val h + val r)) (val h + val r - P)
    rw [sub_add_sub_cancel] at this
    linarith only [this, S, e5, c7, t, P0, δP]
  have g6 := sub_fin g1 g5 (le_trans (b := 2 ^ 1000) (by
    have k : |val h| ≤ 2 * P := by
      have := abs_sub (val h + val r) (val r); rw [add_sub_cancel_right] at this; linarith only [this, c7, c6, P0]
    have k2 : |val E| ≤ 2 * P := by have := abs_le_of_sub d1; rw [abs_of_pos P0] at this; linarith only [this, P0]
    have := abs_sub (val h) (val E); linarith only [this, k, k2, p2, B]) big900)
  have v6 := (sub_val g6).trans (roundAt_of_onGrid G)
  have c9 : |val (h - E) + val r| ≤ 1002 / 1000 * (1 / 2 ^ 53) * P := by
    rw [v6, show val h - val E + val r = -(val E - (val h + val r)) by ring, abs_neg]; linarith only [e5, c7, t, P0]
  obtain ⟨g7, -, e7⟩ := op_add g6 g4 (c9.trans (by linarith only [p2, P0, B]))
  refine ⟨g5, g7, ?_, d1, ?_⟩
  · have := abs_add_le (val (h - E + r) - (val (h - E) + val r)) (val h + val r - P)
    rw [show val (h - E + r) - (val (h - E) + val r) + (val h + val r - P) = val E + val (h - E + r) - P by rw [v6]; ring] at this
    linarith only [this, e7, c9, S, t, P0]
  · have := abs_le_of_sub e7; linarith only [this, c9, t, P0]

@[inherit_doc eMul_rel]
theorem eMul_near (b : Bool) {a s o : Binary64} {T : ℝ} (fa : Fin64 a) (fs : Fin64 s) (fo : Fin64 o) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (t1 : 1 / 2 ^ 112 ≤ T) (t2 : T ≤ 2 ^ 498) (h1 : |val s + val o - T| ≤ 1 / 2 ^ 62 * T) (h2 : |T - val s| ≤ 1 / 2 ^ 18 * T) :
    Fin64 (eMul b a s o).1 ∧ Fin64 (eMul b a s o).2 ∧
      |val (eMul b a s o).1 + val (eMul b a s o).2 - val a * T| ≤ (1 / 2 ^ 62 + 1 / 2 ^ 67) * (val a * T) ∧
      |val (eMul b a s o).1 - val a * T| ≤ 101 / 100 * (1 / 2 ^ 53) * (val a * T) ∧ |val (eMul b a s o).2| ≤ 101 / 100 * (1 / 2 ^ 53) * (val a * T) :=
  eMul_rel b le_rfl fa fs fo a1 a2 t1 t2 h1 h2

end Mathri.Special.GammaInc
