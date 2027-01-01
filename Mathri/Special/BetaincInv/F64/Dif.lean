/-
The difference of the target and the forward value, scaled like the latter (`difT_ok`): within `2^-52` of itself, but for the error of the forward value.
-/
module

public import Mathri.Special.BetaincInv.F64.Fwd
public import Mathri.Special.BetaincInv.F64.Goal
import Mathri.Special.BetaincReg.F64.KerC
import Mathri.F64.Word
import Mathri.F64.Interval
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv

/-- A product with a power of two: exact down to the normal numbers, or where the power is at least 1. -/
private theorem mulE {v s : Binary64} {e : ℤ} (fv : Fin64 v) (fs : Fin64 s) (vs : val s = 2 ^ e) (h : |val v * 2 ^ e| ≤ 2 ^ 1000) :
    Fin64 (v * s) ∧ |val (v * s) - val v * 2 ^ e| ≤ 1 / 2 ^ 1074 ∧ (0 ≤ e ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ e| → val (v * s) = val v * 2 ^ e) := by
  have p : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have o := op_mul fv fs (by rw [vs]; exact h)
  have w := o.2.1
  rw [vs] at w
  have ex : 0 ≤ e ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ e| → val (v * s) = val v * 2 ^ e := fun c => by
    rw [w]
    refine roundAt_of_onGrid ?_
    obtain ⟨m, k, h1, h2, h3⟩ := onGrid_val fv
    refine ⟨m, k + e, by rw [h1, mul_assoc, ← zpow_add₀ (by norm_num)], h2, ?_⟩
    rcases c with c | c
    · omega
    · by_contra n
      have m2 : |(m : ℝ)| < 2 ^ (53 : ℤ) := by exact_mod_cast h2
      rw [h1, mul_assoc, ← zpow_add₀ (by norm_num), abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (k + e))] at c
      have := mul_lt_mul_of_pos_right m2 (by positivity : (0 : ℝ) < 2 ^ (k + e))
      rw [← zpow_add₀ (by norm_num)] at this
      have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (c.trans_lt this)
      omega
  refine ⟨o.1, ?_, ex⟩
  by_cases c : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ e|
  · rw [ex (.inr c), sub_self, abs_zero]; positivity
  · have r := roundAt_err (val v * 2 ^ e)
    rw [← w, show (u : ℝ) = 1 / 2 ^ 53 from u_val, show (η : ℝ) = 1 / 2 ^ 1075 by unfold η; norm_num] at r
    have q : (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 := by norm_num
    rw [q] at c
    linarith only [r, not_le.1 c, (by norm_num : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 1022) + 1 / 2 ^ 1075 ≤ 1 / 2 ^ 1074)]

/-- **A scaling** of a number of moderate size, up or down. -/
theorem scD_gen {k : BitVec 64} {K : ℤ} {v : Binary64} (hk : (k.toNat : ℤ) = K + 2048) (k0 : -1902 ≤ K) (k1 : K ≤ 900) (fv : Fin64 v)
    (hv : |val v| ≤ 2 ^ 900 ∧ K ≤ 0 ∨ |val v| ≤ 2) :
    Fin64 (scD k v) ∧ |val (scD k v)| ≤ 2 ^ 902 ∧ |val (scD k v) - val v * 2 ^ K| ≤ 1 / 2 ^ 1073 ∧
      (0 ≤ K ∨ (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ K| → val (scD k v) = val v * 2 ^ K) := by
  have s1 : (k >>> 1).toNat = k.toNat / 2 := by rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have t1 : (((k >>> 1) + 1024#64).toNat : ℤ) = ((k.toNat / 2 : ℕ) : ℤ) - 1024 + 2048 := by
    rw [BitVec.toNat_add, s1, show (1024#64).toNat = 1024 from rfl]; omega
  have t2 : ((k - (k >>> 1) + 1024#64).toNat : ℤ) = ((k.toNat - k.toNat / 2 : ℕ) : ℤ) - 1024 + 2048 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, s1, show (1024#64).toNat = 1024 from rfl]; omega
  obtain ⟨f1, v1⟩ := smP2_ok t1 (by omega) (by omega)
  obtain ⟨f2, v2⟩ := smP2_ok t2 (by omega) (by omega)
  obtain ⟨e1, h1⟩ : ∃ e1 : ℤ, e1 = ((k.toNat / 2 : ℕ) : ℤ) - 1024 := ⟨_, rfl⟩
  obtain ⟨e2, h2⟩ : ∃ e2 : ℤ, e2 = ((k.toNat - k.toNat / 2 : ℕ) : ℤ) - 1024 := ⟨_, rfl⟩
  rw [← h1] at v1
  rw [← h2] at v2
  have es : e1 + e2 = K := by omega
  have q2 : (0 : ℝ) < 2 ^ e2 := zpow_pos (by norm_num) _
  have spl : val v * 2 ^ e1 * 2 ^ e2 = val v * 2 ^ K := by rw [mul_assoc, ← zpow_add₀ (by norm_num), es]
  have bd : ∀ {e : ℤ}, e ≤ 900 → (K ≤ 0 → e ≤ 0) → |val v * 2 ^ e| ≤ 2 ^ 901 := fun {e} h h' => by
    have p : (0 : ℝ) < 2 ^ e := by positivity
    rw [abs_mul, abs_of_pos p]
    rcases hv with ⟨a, b⟩ | a
    · exact (mul_le_mul a (zpow_le_one_of_nonpos₀ (by norm_num) (h' b)) p.le (by positivity)).trans (by rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) (by norm_num))
    · refine (mul_le_mul a (zpow_le_zpow_right₀ (by norm_num) h) p.le zero_le_two).trans (le_of_eq ?_)
      rw [show (900 : ℤ) = ((900 : ℕ) : ℤ) by norm_num, zpow_natCast, pow_succ (2 : ℝ) 900, mul_comm]
  have b0 := bd k1 id
  have p900 : (2 : ℝ) ^ 901 + 1 ≤ 2 ^ 902 := by rw [pow_succ (2 : ℝ) 901]; linarith only [(one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 2 ^ 901)]
  have p901 : (2 : ℝ) ^ 902 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have p1 : (1 : ℝ) / 2 ^ 1073 ≤ 1 := by norm_num
  obtain ⟨g1, w1, x1⟩ := mulE fv f1 v1 ((bd (by omega) (by omega)).trans (by linarith only [p900, p901]))
  have fin : ∀ {y : ℝ}, |y - val v * 2 ^ K| ≤ 1 / 2 ^ 1073 → |y| ≤ 2 ^ 902 := fun {y} h => by
    have := abs_sub_abs_le_abs_sub y (val v * 2 ^ K)
    exact le_trans (by linarith only [this.trans h, b0, p1]) p900
  by_cases c : 0 ≤ e1
  · have w := x1 (.inl c)
    obtain ⟨g2, w2, x2⟩ := mulE g1 f2 v2 (by rw [w, spl]; linarith only [b0, p900, p901])
    have := x2 (.inl (by omega))
    rw [w, spl] at this
    have : val (scD k v) = val v * 2 ^ K := this
    have z : |val (scD k v) - val v * 2 ^ K| ≤ 1 / 2 ^ 1073 := by rw [this, sub_self, abs_zero]; positivity
    exact ⟨g2, fin z, z, fun _ => this⟩
  · have e20 : (2 : ℝ) ^ e2 ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
    have w3 : |(val (v * smP2 ((k >>> 1) + 1024#64)) - val v * 2 ^ e1) * 2 ^ e2| ≤ 1 / 2 ^ 1074 := by
      rw [abs_mul, abs_of_pos q2]
      exact (mul_le_mul w1 e20 q2.le (by positivity)).trans (by rw [mul_one])
    rw [sub_mul, spl] at w3
    obtain ⟨g2, w2, x2⟩ := mulE g1 f2 v2 (by
      have := abs_sub_abs_le_abs_sub (val (v * smP2 ((k >>> 1) + 1024#64)) * 2 ^ e2) (val v * 2 ^ K)
      linarith only [this.trans w3, b0, p900, p901, (by norm_num : (1 : ℝ) / 2 ^ 1074 ≤ 1)])
    have z : |val (scD k v) - val v * 2 ^ K| ≤ 1 / 2 ^ 1073 :=
      (abs_sub_le _ _ _).trans ((add_le_add w2 w3).trans (by norm_num))
    refine ⟨g2, fin z, z, fun h => ?_⟩
    rcases h with h | h
    · omega
    have k : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val v * 2 ^ e1| := by
      rw [← spl, abs_mul, abs_of_pos q2] at h
      exact h.trans (mul_le_of_le_one_right (abs_nonneg _) e20)
    have w := x1 (.inr k)
    have := x2 (.inr (by rw [w, spl]; exact h))
    rwa [w, spl] at this

/-- The three sums, over the reals: `X1 + X2 - Y1 - Y2` from numbers within `δ` of its parts. -/
private theorem dif_real {X1 X2 Y1 Y2 v1 v2 r1 r2 d1 d2 D δ : ℝ} (hX : |X2| ≤ |X1| / 2 ^ 53) (hY : |Y2| ≤ |Y1| / 2 ^ 50) (a1 : |v1 - X1| ≤ δ) (a2 : |v2 - X2| ≤ δ)
    (b1 : |r1 - Y1| ≤ δ) (b2 : |r2 - Y2| ≤ δ) (e1 : |d1 - (v1 - r1)| ≤ 9 / 8 / 2 ^ 53 * |v1 - r1|) (e2 : |d2 - (v2 - r2)| ≤ 9 / 8 / 2 ^ 53 * |v2 - r2|)
    (e3 : |D - (d1 + d2)| ≤ 9 / 8 / 2 ^ 53 * |d1 + d2|) :
    |D - (X1 + X2 - (Y1 + Y2))| ≤ 5 / 2 / 2 ^ 53 * |X1 + X2 - (Y1 + Y2)| + 1 / 2 ^ 99 * (|X1| + |Y1|) + 5 * δ := by
  obtain ⟨T, hT⟩ : ∃ T, T = X1 + X2 - (Y1 + Y2) := ⟨_, rfl⟩
  have x0 := abs_nonneg X1
  have y0 := abs_nonneg Y1
  have d0 := (abs_nonneg _).trans a1
  have n1 : |v1 - r1| ≤ |T| + |X2| + |Y2| + 2 * δ := by
    have t := abs_add_le (v1 - X1 - (r1 - Y1)) (T - X2 + Y2)
    have t1 := abs_sub (v1 - X1) (r1 - Y1)
    have t2 := abs_add_le (T - X2) Y2
    have t3 := abs_sub T X2
    rw [show v1 - X1 - (r1 - Y1) + (T - X2 + Y2) = v1 - r1 by rw [hT]; ring] at t
    linarith only [t, t1, t2, t3, a1, b1]
  have n2 : |v2 - r2| ≤ |X2| + |Y2| + 2 * δ := by
    have t := abs_add_le (v2 - X2 - (r2 - Y2)) (X2 - Y2)
    have t1 := abs_sub (v2 - X2) (r2 - Y2)
    have t2 := abs_sub X2 Y2
    rw [show v2 - X2 - (r2 - Y2) + (X2 - Y2) = v2 - r2 by ring] at t
    linarith only [t, t1, t2, a2, b2]
  obtain ⟨S, hS⟩ : ∃ S, S = d1 + d2 - T := ⟨_, rfl⟩
  have n3 : |S| ≤ |d1 - (v1 - r1)| + |d2 - (v2 - r2)| + 4 * δ := by
    have t := abs_add_le (d1 - (v1 - r1) + (d2 - (v2 - r2))) (v1 - X1 - (r1 - Y1) + (v2 - X2 - (r2 - Y2)))
    have t1 := abs_add_le (d1 - (v1 - r1)) (d2 - (v2 - r2))
    have t2 := abs_add_le (v1 - X1 - (r1 - Y1)) (v2 - X2 - (r2 - Y2))
    have t3 := abs_sub (v1 - X1) (r1 - Y1)
    have t4 := abs_sub (v2 - X2) (r2 - Y2)
    rw [show d1 - (v1 - r1) + (d2 - (v2 - r2)) + (v1 - X1 - (r1 - Y1) + (v2 - X2 - (r2 - Y2))) = S by rw [hS, hT]; ring] at t
    linarith only [t, t1, t2, t3, t4, a1, a2, b1, b2]
  have n4 : |d1 + d2| ≤ |T| + |S| := by
    have := abs_add_le T S
    rwa [show T + S = d1 + d2 by rw [hS]; ring] at this
  have n5 : |D - T| ≤ |D - (d1 + d2)| + |S| := by
    have := abs_add_le (D - (d1 + d2)) S
    rwa [show D - (d1 + d2) + S = D - T by rw [hS]; ring] at this
  rw [← hT]
  have T0 := abs_nonneg T
  linarith only [n1, n2, n3, n4, n5, e1, e2, e3, hX, hY, x0, y0, d0, T0]

private theorem sub_big {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (h : |val x| ≤ 2 ^ 902) (h' : |val y| ≤ 2 ^ 902) :
    Fin64 (x - y) ∧ |val (x - y) - (val x - val y)| ≤ 9 / 8 / 2 ^ 53 * |val x - val y| ∧ |val (x - y)| ≤ 2 ^ 904 := by
  have b := abs_sub (val x) (val y)
  obtain ⟨f, r⟩ := sub_rel fx fy (by linarith only [b, h, h', (by norm_num : (2 : ℝ) ^ 902 + 2 ^ 902 ≤ 2 ^ 1000)])
  have q := abs_sub_abs_le_abs_sub (val (x - y)) (val x - val y)
  exact ⟨f, r, by linarith only [r, q, b, h, h', abs_nonneg (val x - val y), (by norm_num : (2 : ℝ) ^ 904 = 4 * 2 ^ 902)]⟩

/-- `dif_real` for the program's sums, scaled back by `q`. -/
private theorem dif_fin {x1 x2 y1 y2 : Binary64} {X1 X2 Y1 Y2 S1 S2 H L q δ : ℝ} (f1 : Fin64 x1) (f2 : Fin64 x2) (g1 : Fin64 y1) (g2 : Fin64 y2)
    (b1 : |val x1| ≤ 2 ^ 902) (b2 : |val x2| ≤ 2 ^ 902) (c1 : |val y1| ≤ 2 ^ 902) (c2 : |val y2| ≤ 2 ^ 902) (q0 : 0 < q)
    (u1 : X1 * q = S1) (u2 : X2 * q = S2) (w1 : Y1 * q = H) (w2 : Y2 * q = L) (hS : |S2| ≤ |S1| / 2 ^ 53) (hY : |Y2| ≤ |Y1| / 2 ^ 50) (S0 : 0 ≤ S1 + S2)
    (e1 : |val x1 - X1| ≤ δ) (e2 : |val x2 - X2| ≤ δ) (h1 : |val y1 - Y1| ≤ δ) (h2 : |val y2 - Y2| ≤ δ)
    (hd : 5 * (δ * q) ≤ 1 / 2 ^ 100 * |H| + 1 / 2 ^ 1900) :
    Fin64 (x1 - y1 + (x2 - y2)) ∧ |val (x1 - y1 + (x2 - y2)) * q - (S1 + S2 - (H + L))| ≤
      5 / 2 / 2 ^ 53 * |S1 + S2 - (H + L)| + 1 / 2 ^ 98 * (S1 + S2 + |H + L|) + 1 / 2 ^ 1900 := by
  subst u1 u2 w1 w2
  obtain ⟨k1, r1, m1⟩ := sub_big f1 g1 b1 c1
  obtain ⟨k2, r2, m2⟩ := sub_big f2 g2 b2 c2
  have bd := abs_add_le (val (x1 - y1)) (val (x2 - y2))
  obtain ⟨k3, -, -, r3⟩ := add_rel k1 k2 (by linarith only [bd, m1, m2, (by norm_num : (2 : ℝ) ^ 904 + 2 ^ 904 ≤ 2 ^ 1000)])
  rw [abs_mul, abs_mul, abs_of_pos q0, mul_div_right_comm] at hS
  have hX := le_of_mul_le_mul_right hS q0
  have m := mul_le_mul_of_nonneg_right (dif_real hX hY e1 e2 h1 h2 r1 r2 r3) q0.le
  rw [← abs_of_pos q0, ← abs_mul, abs_of_pos q0, sub_mul, add_mul, add_mul, mul_assoc (5 / 2 / 2 ^ 53 : ℝ), ← abs_of_pos q0, ← abs_mul, abs_of_pos q0, mul_assoc (1 / 2 ^ 99 : ℝ),
    add_mul |X1|, mul_assoc (5 : ℝ), ← abs_of_pos q0, ← abs_mul, ← abs_mul, abs_of_pos q0, show (X1 + X2 - (Y1 + Y2)) * q = X1 * q + X2 * q - (Y1 * q + Y2 * q) by ring] at m
  have hS' : |X2 * q| ≤ |X1 * q| / 2 ^ 53 := by rw [abs_mul, abs_mul, abs_of_pos q0, mul_div_right_comm]; exact hS
  have hY' : |Y2 * q| ≤ |Y1 * q| / 2 ^ 50 := by
    rw [abs_mul, abs_mul, abs_of_pos q0, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right hY q0.le
  have t := abs_sub_abs_le_abs_sub (X1 * q) (-(X2 * q))
  have t' := abs_sub_abs_le_abs_sub (Y1 * q) (-(Y2 * q))
  rw [abs_neg, sub_neg_eq_add] at t t'
  rw [abs_of_nonneg S0] at t
  have n1 := abs_nonneg (X1 * q)
  have n2 := abs_nonneg (Y1 * q)
  refine ⟨k3, m.trans ?_⟩
  generalize |X1 * q + X2 * q - (Y1 * q + Y2 * q)| = Z
  generalize |Y1 * q + Y2 * q| = W at *
  generalize X1 * q + X2 * q = S at *
  generalize |X1 * q| = x at *
  generalize |X2 * q| = x' at *
  generalize |Y1 * q| = y at *
  generalize |Y2 * q| = y' at *
  generalize δ * q = d at *
  generalize (1 : ℝ) / 2 ^ 1900 = e at *
  clear m r1 r2 r3 bd m1 m2 b1 b2 c1 c2 e1 e2 h1 h2 hX hS hY
  linarith only [t, t', hS', hY', hd, n1, n2, S0]

private theorem sh2 {a b : ℝ} {e : ℤ} (h : |b| ≤ |a| / 2 ^ 50) : |b * 2 ^ e| ≤ |a * 2 ^ e| / 2 ^ 50 := by
  have q : (0 : ℝ) < 2 ^ e := by positivity
  rw [abs_mul, abs_mul, abs_of_pos q, mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h q.le

/-- The head alone, near the sum. -/
private theorem head_near {H L R η : ℝ} (hL : |L| ≤ |H| / 2 ^ 50) (h : |R - H| ≤ η) : |R - (H + L)| ≤ 1 / 2 ^ 49 * |H + L| + η := by
  have t := abs_add_le (R - H) (-L)
  have t1 := abs_sub_abs_le_abs_sub H (-L)
  rw [abs_neg, sub_neg_eq_add] at t1
  rw [abs_neg, show R - H + -L = R - (H + L) by ring] at t
  linarith only [t, t1, h, hL, abs_nonneg H]

/-- **The difference** of the target `sdV c P` and the forward value, scaled by `2^K'`. -/
theorem difT_ok (f : Bool) {a b z ph pl qh ql h l : Binary64} {k : BitVec 64} {c : Bool} {P V E : ℝ} (H : PQ P ph pl qh ql)
    (e : fwdT f a b z = (h, l, k, c, ())) (W : Fw h l k V E) :
    ∃ (D rh : Binary64) (k' : BitVec 64) (K K' : ℤ), difT f a b z ph pl qh ql = (D, rh, k', c, ()) ∧ (k'.toNat : ℤ) = K' + 2048 ∧ -900 ≤ K' ∧ K' ≤ 1010 ∧
      Fin64 D ∧ Fin64 rh ∧ |(val h + val l) * 2 ^ K - V| ≤ E ∧ |val rh * 2 ^ K' - (val h + val l) * 2 ^ K| ≤ 1 / 2 ^ 49 * |(val h + val l) * 2 ^ K| + 1 / 2 ^ 1900 ∧
      |val D * 2 ^ K' - (sdV c P - (val h + val l) * 2 ^ K)| ≤
        5 / 2 / 2 ^ 53 * |sdV c P - (val h + val l) * 2 ^ K| + 1 / 2 ^ 98 * (sdV c P + |(val h + val l) * 2 ^ K|) + 1 / 2 ^ 1900 := by
  obtain ⟨K, k1, k2, k3, fh, fl, sh, ⟨bg, sm⟩, er⟩ := W
  have hl : (val h + val l) * 2 ^ K = val h * 2 ^ K + val l * 2 ^ K := add_mul _ _ _
  -- the target
  obtain ⟨vs, vt, hvs, hvt, fs, ft, st, sn, s1⟩ : ∃ vs vt, (if c = true then qh else ph) = vs ∧ (if c = true then ql else pl) = vt ∧ Fin64 vs ∧ Fin64 vt ∧
      val vs + val vt = sdV c P ∧ |val vt| ≤ |val vs| / 2 ^ 53 ∧ |val vs| ≤ 2 := by
    have big : ∀ {x y : Binary64} {S : ℝ}, |val y| ≤ |val x| / 2 ^ 53 → val x + val y = S → 0 ≤ S → S ≤ 1 → |val x| ≤ 2 := fun {x y S} n e S0 S1 => by
      have t := abs_sub_abs_le_abs_sub (val x) (-val y)
      rw [sub_neg_eq_add, abs_neg, e, abs_of_nonneg S0] at t
      linarith only [t, n, S1, abs_nonneg (val x)]
    have p0 : 0 ≤ P := le_trans (by positivity) H.p0
    have q0 : 0 ≤ 1 - P := le_trans (by positivity) H.q0
    cases c with
    | true => exact ⟨_, _, rfl, rfl, H.hd.fw, H.gl, H.eq, H.nq, big H.nq H.eq q0 (by linarith only [p0])⟩
    | false => exact ⟨_, _, rfl, rfl, H.hd.fv, H.fl, H.ep, H.np, big H.np H.ep p0 (by linarith only [q0])⟩
  have t1 : |val vt| ≤ 2 := sn.trans (by linarith only [s1, abs_nonneg (val vs)])
  have S0 : 0 ≤ val vs + val vt := by
    rw [st]; unfold sdV; split_ifs
    · exact le_trans (by positivity) H.q0
    · exact le_trans (by positivity) H.p0
  rw [← st]
  have E0 : ∀ low : Bool, decide (k.toNat < (0x47c#64).toNat) = low → difT f a b z ph pl qh ql =
      ((((scD (0x1000#64 - (if low = true then 0x47c#64 else k)) vs) - (if low = true then scD (k + 0x384#64) h else h)) +
        ((scD (0x1000#64 - (if low = true then 0x47c#64 else k)) vt) - (if low = true then scD (k + 0x384#64) l else l))),
          (if low = true then scD (k + 0x384#64) h else h), (if low = true then 0x47c#64 else k), c, ()) := by
    rintro _ rfl
    subst hvs hvt
    have e1 := congrArg Prod.fst e
    have e2 := congrArg (fun r => r.2.1) e
    have e3 := congrArg (fun r => r.2.2.1) e
    have e4 := congrArg (fun r => r.2.2.2.1) e
    dsimp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    rfl
  have c1 : (0x47c#64).toNat = 1148 := rfl
  have l9 : |val l| ≤ 2 ^ 900 := sh.trans (by linarith only [bg, abs_nonneg (val h)])
  by_cases lo : k.toNat < (0x47c#64).toNat
  · -- a value below `2^-900`, scaled by `2^-900`
    rw [c1] at lo
    have kh : ((k + 0x384#64).toNat : ℤ) = K + 900 + 2048 := by
      rw [BitVec.toNat_add, show (0x384#64).toNat = 900 from rfl]; omega
    have nk : ((0x1000#64 - 0x47c#64).toNat : ℤ) = 900 + 2048 := by decide
    obtain ⟨g1, b1, e1, -⟩ := scD_gen kh (by omega) (by omega) fh (.inl ⟨bg, by omega⟩)
    obtain ⟨g2, b2, e2, -⟩ := scD_gen kh (by omega) (by omega) fl (.inl ⟨l9, by omega⟩)
    obtain ⟨g3, b3, e3, -⟩ := scD_gen nk (by omega) le_rfl fs (.inr s1)
    obtain ⟨g4, b4, e4, -⟩ := scD_gen nk (by omega) le_rfl ft (.inr t1)
    have E1 := E0 true (by rw [decide_eq_true_iff, c1]; exact lo)
    simp only [ite_true] at E1
    have p : (0 : ℝ) < 2 ^ (-900 : ℤ) := by positivity
    have u1 : ∀ v : ℝ, v * 2 ^ (900 : ℤ) * 2 ^ (-900 : ℤ) = v := fun v => by rw [mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
    have u2 : ∀ v : ℝ, v * 2 ^ (K + 900) * 2 ^ (-900 : ℤ) = v * 2 ^ K := fun v => by
      rw [mul_assoc, ← zpow_add₀ (by norm_num), show K + 900 + -900 = K by ring]
    have dl : 1 / 2 ^ 1073 * (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 1903 := by
      rw [show (2 : ℝ) ^ (-900 : ℤ) = 1 / 2 ^ 900 by rw [zpow_neg, one_div]; rfl]; norm_num
    obtain ⟨fD, eD⟩ := dif_fin g3 g4 g1 g2 b3 b4 b1 b2 p (u1 _) (u1 _) (u2 _) (u2 _) sn (sh2 sh) S0 e3 e4 e1 e2
      (by have := mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100) (abs_nonneg (val h * 2 ^ K)); linarith only [this, dl, (by norm_num : (5 : ℝ) * (1 / 2 ^ 1903) ≤ 1 / 2 ^ 1900)])
    rw [← hl] at eD
    refine ⟨_, _, _, K, -900, E1, rfl, by norm_num, by norm_num, fD, g1, er, ?_, eD⟩
    rw [hl]
    have a := mul_le_mul_of_nonneg_right e1 p.le
    rw [← abs_of_pos p, ← abs_mul, abs_of_pos p, sub_mul, u2] at a
    exact head_near (sh2 sh) (a.trans (dl.trans (by norm_num)))
  · rw [c1] at lo
    have nk : ((0x1000#64 - k).toNat : ℤ) = -K + 2048 := by
      rw [BitVec.toNat_sub, show (0x1000#64).toNat = 4096 from rfl]; omega
    obtain ⟨g3, b3, e3, x3⟩ := scD_gen nk (by omega) (by omega) fs (.inr s1)
    obtain ⟨g4, b4, e4, x4⟩ := scD_gen nk (by omega) (by omega) ft (.inr t1)
    have E1 := E0 false (by rw [decide_eq_false_iff_not, c1]; exact lo)
    simp only [Bool.false_eq_true, ite_false] at E1
    have p : (0 : ℝ) < 2 ^ K := by positivity
    have u1 : ∀ v : ℝ, v * 2 ^ (-K) * 2 ^ K = v := fun v => by rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
    have w9 : (2 : ℝ) ^ 900 ≤ 2 ^ 902 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    obtain ⟨δ, d0, d3, d4, dl⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ |val (scD (0x1000#64 - k) vs) - val vs * 2 ^ (-K)| ≤ δ ∧ |val (scD (0x1000#64 - k) vt) - val vt * 2 ^ (-K)| ≤ δ ∧
        5 * (δ * 2 ^ K) ≤ 1 / 2 ^ 100 * |val h * 2 ^ K| + 1 / 2 ^ 1900 := by
      rcases sm with ⟨-, k0⟩ | sm
      · refine ⟨0, le_rfl, ?_, ?_, by rw [zero_mul, mul_zero]; positivity⟩
        · rw [x3 (.inl (by omega)), sub_self, abs_zero]
        · rw [x4 (.inl (by omega)), sub_self, abs_zero]
      · refine ⟨_, by positivity, e3, e4, ?_⟩
        rw [abs_mul, abs_of_pos p]
        have := mul_le_mul_of_nonneg_right sm p.le
        have z := p.le
        have n : (5 : ℝ) * (1 / 2 ^ 1073) ≤ 1 / 2 ^ 100 * (1 / 2 ^ 900) := by norm_num
        have := mul_le_mul_of_nonneg_right n z
        linarith only [this, ‹1 / 2 ^ 900 * (2 : ℝ) ^ K ≤ _›, (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1900)]
    have z : ∀ v : ℝ, |v - v| ≤ δ := fun v => by rw [sub_self, abs_zero]; exact d0
    obtain ⟨fD, eD⟩ := dif_fin g3 g4 fh fl b3 b4 (bg.trans w9) (l9.trans w9) p (u1 _) (u1 _) rfl rfl sn sh S0 d3 d4 (z _) (z _) dl
    rw [← hl] at eD
    exact ⟨_, _, _, K, K, E1, k1, by omega, by omega, fD, fh, er, hl ▸ head_near (sh2 sh) (by rw [sub_self, abs_zero]; positivity), eD⟩

end Mathri.Special.BetaincInv.F64
