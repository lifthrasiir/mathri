/-
The exponent `S` of the density (`Mathri.Special.BetaincReg.Expo`) in binary64: `|expF - S| ≤ (24000·N + 150000)·2^-52` where `S ≥ -N`
(`expF_near`).
-/
module

public import Mathri.Special.BetaincReg.F32.LogArg
public import Mathri.Special.BetaincReg.F32.Loop
public import Mathri.Special.BetaincReg.Expo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc

/-- `A·log(hzz A) + B·log(hzz B) + ez`; `g` where `D/A` is not below `-1/2`. -/
def expF (g cA cB cR : Bool) (A B R X Y D : Binary64) : Binary64 :=
  let IA := cN 1 / A
  let IB := cN 1 / B
  let r := if cR then R else cN 1
  let T1 := A * logF g (D * IA) (X * r * (if cA then IA else cN 1))
  let T2 := B * logF cB (-D * IB) (Y * r)
  (T1 + T2) + (if cR then (if cA then cN 0 else -A) + (if cB then cN 0 else -B) else cN 0)

private theorem big : (2 : ℝ) ^ 400 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)

private theorem rerr {z y e : ℝ} (h : |z - y| ≤ e) : |Model.roundAt fmt z - y| ≤ e + 1 / 2 ^ 53 * (|y| + e) + 1 / 2 ^ 1070 := by
  have E := roundAt_err z
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have η1 : η ≤ 1 / 2 ^ 1070 := by norm_num [η]
  rw [u0] at E
  have a := abs_sub_le (Model.roundAt fmt z) z y
  have b := abs_sub_abs_le_abs_sub z y
  linarith only [E, η1, a, b, h]

/-- `δ/z`. -/
theorem quot_near {I D : Binary64} {z δ : ℝ} (z8 : 8 ≤ z)
    (hI : Fin64 I ∧ |val I - 1 / z| ≤ 1 / 2 ^ 53 * (1 / z) + 1 / 2 ^ 1070) (hD : Fin64 D ∧ |val D - δ| ≤ 3 / 2 ^ 53 * |δ| + 1 / 2 ^ 1000)
    (hd : |δ| ≤ 2 ^ 130) : Fin64 (D * I) ∧ |val (D * I) - δ / z| ≤ 3 / 2 ^ 52 * |δ / z| + 1 / 2 ^ 930 ∧ val (D * I) ≤ 2 ^ 300 := by
  have z0 : 1 / 2 ^ 149 ≤ z := le_trans (by norm_num) z8
  obtain ⟨fI, hI⟩ := hI
  obtain ⟨fD, hD⟩ := hD
  have zp : 0 < z := lt_of_lt_of_le (by positivity) z0
  have d0 := abs_nonneg δ
  have iz : 1 / z ≤ 2 ^ 149 := by rw [div_le_iff₀ zp]; have := mul_le_mul_of_nonneg_left z0 (by positivity : (0 : ℝ) ≤ 2 ^ 149); norm_num at this ⊢; linarith only [this]
  have iz0 : 0 < 1 / z := by positivity
  have t70 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t00 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 900 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have t90 : (1 : ℝ) / 2 ^ 900 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have D1 : |val D| ≤ 2 ^ 131 := by have := abs_sub_abs_le_abs_sub (val D) δ; norm_num at this hD hd t00 t90 ⊢; linarith only [this, hD, hd, t00, t90]
  have I1 : |val I| ≤ 2 ^ 150 := by
    have := abs_sub_abs_le_abs_sub (val I) (1 / z); rw [abs_of_pos iz0] at this
    norm_num at this hI iz t70 t90 ⊢; linarith only [this, hI, iz, t70, t90]
  have DI : |val D * val I| ≤ 2 ^ 281 := by
    rw [abs_mul]; exact (mul_le_mul D1 I1 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have fQ := mul_fin fD fI (DI.trans (le_trans (by norm_num) big))
  have vQ := mul_val fQ
  have i8 : 1 / z ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) z8
  have k : |val D * val I - δ / z| ≤ 41 / 16 / 2 ^ 52 * |δ / z| - 1 / 2 ^ 53 * |δ / z| + 1 / 2 ^ 938 := by
    have e : val D * val I - δ / z = (val D - δ) * (1 / z) + δ * (val I - 1 / z) + (val D - δ) * (val I - 1 / z) := by ring
    have a1 := mul_le_mul_of_nonneg_right hD iz0.le
    have a2 := mul_le_mul_of_nonneg_left hI d0
    have a3 := mul_le_mul hD hI (abs_nonneg _) (by positivity)
    rw [e, show |δ / z| = |δ| * (1 / z) by rw [abs_div, abs_of_pos zp]; ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos iz0]
    have b1 : |δ| * (1 / 2 ^ 1070) ≤ 1 / 2 ^ 940 := by
      have := mul_le_mul_of_nonneg_right hd (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1070); exact this.trans (le_of_eq (by norm_num))
    have b2 : 1 / 2 ^ 1000 * (1 / z) ≤ 1 / 2 ^ 1000 := mul_le_of_le_one_right (by positivity) (i8.trans (by norm_num))
    have b3 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 20 * (1 / 2 ^ 940) := by norm_num
    have b4 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 20 * (1 / 2 ^ 940) := by norm_num
    have b5 : (1 : ℝ) / 2 ^ 938 = 4 * (1 / 2 ^ 940) := by norm_num
    have m0 : 0 ≤ |δ| * (1 / z) := by positivity
    have b6 : (3 / 2 ^ 53 * |δ| + 1 / 2 ^ 1000) * (1 / 2 ^ 53 * (1 / z) + 1 / 2 ^ 1070) =
      3 / 2 ^ 106 * (|δ| * (1 / z)) + 3 / 2 ^ 53 * (|δ| * (1 / 2 ^ 1070)) + 1 / 2 ^ 53 * (1 / 2 ^ 1000 * (1 / z)) + 1 / 2 ^ 1000 * (1 / 2 ^ 1070) := by ring
    have b7 : (1 : ℝ) / 2 ^ 1000 * (1 / 2 ^ 1070) ≤ 1 / 2 ^ 1000 := mul_le_of_le_one_right (by positivity) (t70.trans t90)
    rw [b6] at a3
    have a2' : |δ| * |val I - 1 / z| ≤ 1 / 2 ^ 53 * (|δ| * (1 / z)) + |δ| * (1 / 2 ^ 1070) := a2.trans (le_of_eq (by ring))
    have p2 : 0 ≤ |δ| * (1 / 2 ^ 1070) := by positivity
    have p4 : (0 : ℝ) < 1 / 2 ^ 940 := by positivity
    generalize (1 : ℝ) / 2 ^ 1000 = e1 at *
    generalize |δ| * (1 / 2 ^ 1070) = e2 at *
    generalize (1 : ℝ) / 2 ^ 1070 = e3 at *
    rw [b5]
    generalize (1 : ℝ) / 2 ^ 940 = e4 at *
    have a1' : |val D - δ| * (1 / z) ≤ 3 / 2 ^ 53 * (|δ| * (1 / z)) + e1 * (1 / z) := by linarith only [a1]
    generalize 1 / z = w at *
    generalize |val D - δ| * |val I - w| = w1 at *
    generalize |δ| * |val I - w| = w2 at *
    generalize |val D - δ| * w = w3 at *
    generalize |δ| * w = w4 at *
    generalize e1 * w = w5 at *
    generalize e1 * e3 = w6 at *
    norm_num at a1' a2' a3 b3 b4 ⊢
    linarith only [a1', a2', a3, b1, b2, b3, b4, b7, m0, p2, p4]
  refine ⟨fQ, ?_, ?_⟩
  · rw [vQ]
    refine (rerr k).trans ?_
    have b3 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 938 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have b5 : (1 : ℝ) / 2 ^ 930 = 256 * (1 / 2 ^ 938) := by norm_num
    have b0 : (0 : ℝ) < 1 / 2 ^ 938 := by positivity
    have := abs_nonneg (δ / z)
    rw [b5]
    generalize (1 : ℝ) / 2 ^ 938 = e1 at *
    generalize (1 : ℝ) / 2 ^ 1070 = e3 at *
    norm_num; linarith only [b3, b0, this]
  · have := (abs_le.1 (rerr (z := val D * val I) (y := 0) (e := 2 ^ 281) (by rw [sub_zero]; exact DI))).2
    rw [← vQ, sub_zero, abs_zero] at this
    norm_num at this t70 t90 ⊢; linarith only [this, t70, t90]

/-- One term. -/
private theorem side_near {g : Bool} {Z I D P : Binary64} {z δ h : ℝ} (hZ : Fin64 Z ∧ val Z = z) (z0 : 1 / 2 ^ 149 ≤ z) (z1 : z ≤ 2 ^ 128)
    (hI : Fin64 I ∧ |val I - 1 / z| ≤ 1 / 2 ^ 53 * (1 / z) + 1 / 2 ^ 1070) (hD : Fin64 D ∧ |val D - δ| ≤ 3 / 2 ^ 53 * |δ| + 1 / 2 ^ 1000)
    (hd : |δ| ≤ 2 ^ 130) (hh : Bd 390 390 h) (g1 : g = true → 8 ≤ z ∧ h - 1 = δ / z ∧ -(1 / 2) ≤ val (D * I))
    (g2 : g = false → Nr 5 P h ∧ z ≤ 8 + 3 * |δ|) :
    Fin64 (Z * logF g (D * I) P) ∧ |val (Z * logF g (D * I) P) - z * Real.log h| ≤ (282 * |z * Real.log h| + 1155 * |δ| + 60) / 2 ^ 52 ∧
      |z * Real.log h| ≤ 2 ^ 140 := by
  obtain ⟨fZ, vZ⟩ := hZ
  obtain ⟨fI, hI⟩ := hI
  obtain ⟨fD, hD⟩ := hD
  have zp : 0 < z := lt_of_lt_of_le (by positivity) z0
  have d0 := abs_nonneg δ
  have L := logF_near (g := g) (Q := D * I) (P := P) (h := h) (fun hg => by
      obtain ⟨z8, he, hq⟩ := g1 hg
      obtain ⟨q1, q2, q3⟩ := quot_near z8 ⟨fI, hI⟩ ⟨fD, hD⟩ hd
      rw [he]; exact ⟨q1, q2, hq, q3⟩)
    (fun hg => ⟨(g2 hg).1, hh⟩)
  obtain ⟨fL, hL⟩ := L
  have hp := hh.pos
  have lh : |Real.log h| ≤ 2 ^ 12 := by
    have l2 := Real.log_two_lt_d9
    have k1 := Real.log_le_log hp hh.2
    have k2 := Real.log_le_log (by positivity) hh.1
    rw [Real.log_pow] at k1
    rw [one_div, Real.log_inv, Real.log_pow] at k2
    push_cast at k1 k2
    rw [abs_le]; constructor <;> linarith only [k1, k2, l2]
  have tz : |z * Real.log h| = z * |Real.log h| := by rw [abs_mul, abs_of_pos zp]
  have t1 : |z * Real.log h| ≤ 2 ^ 140 := by
    rw [tz]; exact (mul_le_mul z1 lh (abs_nonneg _) (by positivity)).trans (by norm_num)
  have t0 := abs_nonneg (z * Real.log h)
  have rest : z * (if g then 1150 / 2 ^ 52 * |h - 1| else 6 / 2 ^ 52) ≤ (1150 * |δ| + 48) / 2 ^ 52 := by
    cases g with
    | true =>
      obtain ⟨-, he, -⟩ := g1 rfl
      simp only [ite_true]
      rw [he, abs_div, abs_of_pos zp, show z * (1150 / 2 ^ 52 * (|δ| / z)) = 1150 / 2 ^ 52 * |δ| by field_simp]
      linarith only []
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      linarith only [(g2 rfl).2, d0]
  have tiny : z * (1 / 2 ^ 920) ≤ 1 / 2 ^ 700 :=
    (mul_le_mul_of_nonneg_right z1 (by positivity)).trans (by norm_num)
  have k : |z * val (logF g (D * I) P) - z * Real.log h| ≤ (281 * |z * Real.log h| + 1150 * |δ| + 49) / 2 ^ 52 := by
    rw [← mul_sub, abs_mul, abs_of_pos zp]
    have := mul_le_mul_of_nonneg_left hL zp.le
    rw [mul_add, mul_add, show z * (281 / 2 ^ 52 * |Real.log h|) = 281 / 2 ^ 52 * |z * Real.log h| by rw [tz]; ring] at this
    have q : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 52 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [this, rest, tiny, q]
  have fT := mul_fin fZ fL (by
    rw [vZ]
    have := abs_sub_abs_le_abs_sub (z * val (logF g (D * I) P)) (z * Real.log h)
    refine le_trans ?_ big
    refine le_trans ?_ (by norm_num : (2 : ℝ) ^ 150 ≤ 2 ^ 400)
    norm_num at this k t1 hd ⊢; linarith only [this, k, t1, hd])
  refine ⟨fT, ?_, t1⟩
  rw [mul_val fT, vZ]
  refine (rerr k).trans ?_
  have q : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 1070 = e1 at *
  generalize |z * Real.log h| = t at *
  norm_num at q ⊢; linarith only [q, t0, d0]

/-- **The exponent.** -/
theorem expF_near {g c d e : Bool} {A B R X Y D : Binary64} {a b x N : ℝ} (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (hR : Nr 1 R (a + b))
    (hX : Nr 1 X x) (hY : Nr 1 Y (1 - x)) (hD : Fin64 D ∧ |val D - ((a + b) * x - a)| ≤ 3 / 2 ^ 53 * |(a + b) * x - a| + 1 / 2 ^ 1000)
    (a0 : 1 / 2 ^ 149 ≤ a) (a1 : a ≤ 2 ^ 128) (b0 : 1 / 2 ^ 149 ≤ b) (b1 : b ≤ 2 ^ 128) (x0 : 1 / 2 ^ 149 ≤ x) (x1 : x < 1) (y0 : 1 / 2 ^ 149 ≤ 1 - x)
    (hf : Flg c d e a b) (hr : Reg a b x) (g1 : g = true → c = true ∧ -(1 / 2) ≤ val (D * (cN 1 / A)))
    (g2 : g = false → c = true → val (D * (cN 1 / A)) ≤ -(1 / 2)) (N0 : 0 ≤ N) (hN : -N ≤ sE c d e a b x) :
    Fin64 (expF g c d e A B R X Y D) ∧ |val (expF g c d e A B R X Y D) - sE c d e a b x| ≤ (24000 * N + 150000) / 2 ^ 52 := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b0
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have yp : 0 < 1 - x := by linarith only [x1]
  have rp : 0 < a + b := by positivity
  obtain ⟨s1, s2, s3⟩ := expo_size ap bp xp x1 hf hr N0 hN
  have d3 := reg_d ap bp xp x1 hr
  set δ := (a + b) * x - a with hδ
  have hd : |δ| ≤ 2 ^ 130 := by
    have k1 := mul_le_of_le_one_right rp.le x1.le
    have k2 := mul_pos rp xp
    norm_num at a1 b1 ⊢
    rw [abs_le]; constructor <;> linarith only [k1, k2, a1, b1, hδ, ap, bp]
  have inv : ∀ {Z : Binary64} {z : ℝ}, Fin64 Z ∧ val Z = z → 1 / 2 ^ 149 ≤ z →
      Fin64 (cN 1 / Z) ∧ |val (cN 1 / Z) - 1 / z| ≤ 1 / 2 ^ 53 * (1 / z) + 1 / 2 ^ 1070 := fun {Z z} h z0 => by
    obtain ⟨fO, vO⟩ := cN_spec (n := 1) (by norm_num)
    rw [Nat.cast_one] at vO
    have zp : 0 < z := lt_of_lt_of_le (by positivity) z0
    have hne : val Z ≠ 0 := by rw [h.2]; exact zp.ne'
    have fI := div_fin fO h.1 hne (by
      rw [vO, h.2, abs_of_pos (by positivity)]
      refine le_trans ?_ big
      rw [div_le_iff₀ zp]; have := mul_le_mul_of_nonneg_left z0 (by positivity : (0 : ℝ) ≤ 2 ^ 400); norm_num at this ⊢; linarith only [this])
    refine ⟨fI, ?_⟩
    rw [div_val h.1 fI, vO, h.2]
    have := rerr (z := 1 / z) (y := 1 / z) (e := 0) (by rw [sub_self, abs_zero])
    rw [abs_of_pos (show 0 < 1 / z by positivity), zero_add, add_zero] at this; exact this
  obtain ⟨fO, vO⟩ := cN_spec (n := 1) (by norm_num)
  rw [Nat.cast_one] at vO
  have IA := inv hA a0
  have IB := inv hB b0
  have hD' : Fin64 (-D) ∧ |val (-D) - -δ| ≤ 3 / 2 ^ 53 * |(-δ)| + 1 / 2 ^ 1000 := by
    refine ⟨neg_fin hD.1, ?_⟩
    rw [val_neg hD.1, abs_neg, show -val D - -δ = -(val D - δ) by ring, abs_neg]; exact hD.2
  have t30 : (1 : ℝ) / 2 ^ 930 ≤ 1 / 100 := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num : 7 ≤ 930))).trans (by norm_num)
  -- `a + b` or 1
  have nO : Nr 0 (cN 1) 1 := by have := cN_nr (n := 1) (by norm_num) 0; rwa [Nat.cast_one] at this
  have r2 : Nr 1 (if e then R else cN 1) (oz e (a + b)) ∧ Bd 149 129 (oz e (a + b)) := by
    unfold oz
    cases e with
    | true => simp only [ite_true]; exact ⟨hR, by linarith only [a0, bp], by norm_num at a1 b1 ⊢; linarith only [a1, b1]⟩
    | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨nO.mono (by norm_num) le_rfl, by norm_num, by norm_num⟩
  have bx : Bd 149 0 x := ⟨x0, by rw [pow_zero]; exact x1.le⟩
  have by' : Bd 149 0 (1 - x) := ⟨y0, by rw [pow_zero]; linarith only [xp]⟩
  have m1 := bx.mul r2.2
  have m2 := by'.mul r2.2
  have p1 := hX.mul r2.1 (m1.mid (by norm_num) (by norm_num)) (by norm_num)
  have p2 := hY.mul r2.1 (m2.mid (by norm_num) (by norm_num)) (by norm_num)
  have large : ∀ {k : Bool} {z w : ℝ}, (k = true → e = true) → 0 < z → z ≤ a + b → 1 / 2 ^ 149 ≤ w → (k = true → 8 ≤ z) → Bd 298 129 (w * oz e (a + b)) →
      Bd 390 390 (hzz k e z (a + b) w) := fun {k z w} he zp zr w0 z8 hb => by
    unfold hzz
    cases k with
    | false => rw [show oz false z = 1 by simp [oz], div_one]; exact hb.mono (by norm_num) (by norm_num)
    | true =>
      rw [he rfl] at hb ⊢
      rw [show oz true z = z by simp [oz], show oz true (a + b) = a + b by simp [oz]] at *
      refine ⟨?_, (div_le_self hb.pos.le (by linarith only [z8 rfl])).trans (hb.2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))⟩
      rw [le_div_iff₀ zp]
      have wp : 0 < w := lt_of_lt_of_le (by positivity) w0
      have t : (1 : ℝ) / 2 ^ 390 ≤ w := le_trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) w0
      exact mul_le_mul t zr zp.le wp.le
  have S1 := side_near (g := g) (Z := A) (I := cN 1 / A) (D := D) (P := X * (if e then R else cN 1) * (if c then cN 1 / A else cN 1)) (h := hzz c e a (a + b) x)
    hA a0 a1 IA hD hd (large hf.ce ap (by linarith only [bp]) x0 hf.c1.1 (m1.mono (by norm_num) (by norm_num)))
    (fun hg => by
      obtain ⟨hc, hq⟩ := g1 hg
      refine ⟨hf.c1.1 hc, ?_, hq⟩
      rw [hf.ce hc, hc]; unfold hzz oz; simp only [ite_true]; rw [hδ]; field_simp)
    (fun hg => by
      constructor
      · unfold hzz
        cases c with
        | false =>
          simp only [Bool.false_eq_true, ite_false]
          rw [show oz false a = 1 by simp [oz], div_one]
          have := p1.mul nO (by rw [mul_one]; exact m1.mid (by norm_num) (by norm_num)) (by norm_num)
          rw [mul_one] at this; exact this.mono (by norm_num) le_rfl
        | true =>
          have a8 := hf.c1.1 rfl
          simp only [ite_true]
          rw [show oz true a = a by simp [oz], ← mul_one_div]
          have ia : Bd 128 0 (1 / a) := ⟨one_div_le_one_div_of_le ap a1, by rw [pow_zero, div_le_one ap]; linarith only [a8]⟩
          have nI : Nr 1 (cN 1 / A) (1 / a) := by
            have nA : Nr 0 A a := by have := Nr.exact hA.1 (by rw [hA.2]; exact ap.le) 0; rwa [hA.2] at this
            exact Ab.div nO nA ap (ia.mid (by norm_num) (by norm_num)) (by norm_num)
          exact p1.mul nI ((m1.mul ia).mid (by norm_num) (by norm_num)) (by norm_num)
      · by_cases hc : c = true
        · have a8 := hf.c1.1 hc
          obtain ⟨-, q2, -⟩ := quot_near a8 IA hD hd
          have q := g2 hg hc
          have k := (abs_le.1 q2).1
          have e1 : |δ / a| = |δ| / a := by rw [abs_div, abs_of_pos ap]
          have e2 := neg_abs_le (δ / a)
          rw [e1] at k e2
          have : 1 / 3 ≤ |δ| / a := by norm_num at k t30 q; linarith only [k, e2, q, t30]
          rw [le_div_iff₀ ap] at this; linarith only [this]
        · have : a < 8 := by by_contra hh; exact hc (hf.c1.2 (not_lt.1 hh))
          linarith only [this, abs_nonneg δ])
  have S2 := side_near (g := d) (Z := B) (I := cN 1 / B) (D := -D) (P := Y * (if e then R else cN 1)) (h := hzz d e b (a + b) (1 - x))
    hB b0 b1 IB hD' (by rw [abs_neg]; exact hd) (large hf.de bp (by linarith only [ap]) y0 hf.d1.1 (m2.mono (by norm_num) (by norm_num)))
    (fun hc => by
      have b8 := hf.d1.1 hc
      obtain ⟨-, q2, -⟩ := quot_near b8 IB hD' (by rw [abs_neg]; exact hd)
      refine ⟨b8, ?_, ?_⟩
      · rw [hf.de hc, hc]; unfold hzz oz; simp only [ite_true]; rw [hδ]; field_simp; ring
      · have k := (abs_le.1 q2).1
        have u : δ / b ≤ 2 / 5 := by rw [div_le_iff₀ bp]; linarith only [d3, b8]
        rw [neg_div, abs_neg] at k
        rcases abs_cases (δ / b) with h | h <;> rw [h.1] at k <;> norm_num at k t30 ⊢ <;> linarith only [k, u, t30, h.2])
    (fun hc => by
      have : b < 8 := by by_contra hh; rw [hf.d1.2 (not_lt.1 hh)] at hc; exact absurd hc (by decide)
      constructor
      · unfold hzz; rw [hc, show oz false b = 1 by simp [oz], div_one]; exact p2.mono (by norm_num) le_rfl
      · linarith only [this, abs_nonneg (-δ)])
  -- the rest of the exponent
  have z0 : Fin64 (cN 0) ∧ val (cN 0) = 0 := by have := cN_spec (n := 0) (by norm_num); rwa [Nat.cast_zero] at this
  have ez8 : ∀ {k : Bool} {Z : Binary64} {z : ℝ}, Fin64 Z ∧ val Z = z → 0 < z → (k = false → z < 8) →
      Fin64 (if k then cN 0 else -Z) ∧ val (if k then cN 0 else -Z) = (if k then 0 else -z) ∧ |(if k then 0 else -z)| ≤ 8 := fun {k Z z} h zp z8 => by
    cases k with
    | true => simp only [ite_true]; exact ⟨z0.1, z0.2, by norm_num⟩
    | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨neg_fin h.1, by rw [val_neg h.1, h.2], by rw [abs_neg, abs_of_pos zp]; exact (z8 rfl).le⟩
  have small : ∀ {z : ℝ}, |z| ≤ 2 ^ 200 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (le_trans (by norm_num) big)
  have t70 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have V : ∃ V : Binary64, V = (if e then (if c then cN 0 else -A) + (if d then cN 0 else -B) else cN 0) ∧ Fin64 V ∧
      |val V - ez c d e a b| ≤ 9 / 2 ^ 52 ∧ |ez c d e a b| ≤ 16 := by
    refine ⟨_, rfl, ?_⟩
    unfold ez
    cases e with
    | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨z0.1, by rw [z0.2]; norm_num, by norm_num⟩
    | true =>
      simp only [ite_true]
      obtain ⟨f1, v1, w1⟩ := ez8 (k := c) hA ap (fun hc => by by_contra hh; rw [hf.c1.2 (not_lt.1 hh)] at hc; exact absurd hc (by decide))
      obtain ⟨f2, v2, w2⟩ := ez8 (k := d) hB bp (fun hc => by by_contra hh; rw [hf.d1.2 (not_lt.1 hh)] at hc; exact absurd hc (by decide))
      have w := (abs_add_le _ _).trans (add_le_add w1 w2)
      have f := add_fin f1 f2 (small (by rw [v1, v2]; exact w.trans (by norm_num)))
      refine ⟨f, ?_, w.trans (by norm_num)⟩
      rw [add_val f, v1, v2]
      generalize (if c then 0 else -a) + (if d then 0 else -b) = y at *
      refine (rerr (z := y) (y := y) (e := 0) (by rw [sub_self, abs_zero])).trans ?_
      generalize (1 : ℝ) / 2 ^ 1070 = η' at *
      norm_num at t70 ⊢; linarith only [w, t70]
  obtain ⟨V, hV, fV, vV, wV⟩ := V
  obtain ⟨f1, k1, l1⟩ := S1
  obtain ⟨f2, k2, l2⟩ := S2
  have hE : expF g c d e A B R X Y D = (A * logF g (D * (cN 1 / A)) (X * (if e then R else cN 1) * (if c then cN 1 / A else cN 1)) +
      B * logF d (-D * (cN 1 / B)) (Y * (if e then R else cN 1))) + V := by rw [hV]; rfl
  rw [hE]
  set T1 := A * logF g (D * (cN 1 / A)) (X * (if e then R else cN 1) * (if c then cN 1 / A else cN 1))
  set T2 := B * logF d (-D * (cN 1 / B)) (Y * (if e then R else cN 1))
  have es : sE c d e a b x = tA c e a b x + tB d e a b x + ez c d e a b := rfl
  rw [es]
  rw [abs_neg] at k2
  change |val T1 - tA c e a b x| ≤ (282 * |tA c e a b x| + 1155 * |δ| + 60) / 2 ^ 52 at k1
  change |val T2 - tB d e a b x| ≤ (282 * |tB d e a b x| + 1155 * |δ| + 60) / 2 ^ 52 at k2
  change |tA c e a b x| ≤ 2 ^ 140 at l1
  change |tB d e a b x| ≤ 2 ^ 140 at l2
  clear_value δ T1 T2
  generalize tA c e a b x = u1 at *
  generalize tB d e a b x = u2 at *
  generalize ez c d e a b = u3 at *
  clear hE ez8 large inv m1 m2 p1 p2 r2 es hV
  have n1 := abs_nonneg u1
  have n2 := abs_nonneg u2
  have n3 := abs_nonneg δ
  have kS : |val T1 + val T2 - (u1 + u2)| ≤ (282 * (|u1| + |u2|) + 2310 * |δ| + 120) / 2 ^ 52 := by
    rw [show val T1 + val T2 - (u1 + u2) = (val T1 - u1) + (val T2 - u2) by ring]
    exact (abs_add_le _ _).trans (by linarith only [k1, k2])
  have w := abs_add_le u1 u2
  have fS := add_fin f1 f2 (small (by
    have := abs_sub_abs_le_abs_sub (val T1 + val T2) (u1 + u2)
    norm_num at l1 l2 hd kS ⊢; linarith only [this, w, l1, l2, hd, kS]))
  have kS' := rerr kS
  rw [← add_val fS] at kS'
  have kS2 : |val (T1 + T2) - (u1 + u2)| ≤ (283 * (|u1| + |u2|) + 2311 * |δ| + 121) / 2 ^ 52 := by
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    norm_num at kS' t70 ⊢; linarith only [kS', t70, w, n1, n2, n3]
  have kE : |val (T1 + T2) + val V - (u1 + u2 + u3)| ≤ (283 * (|u1| + |u2|) + 2311 * |δ| + 130) / 2 ^ 52 := by
    rw [show val (T1 + T2) + val V - (u1 + u2 + u3) = (val (T1 + T2) - (u1 + u2)) + (val V - u3) by ring]
    exact (abs_add_le _ _).trans (by linarith only [kS2, vV])
  have w3 := abs_add_le (u1 + u2) u3
  have fE := add_fin fS fV (small (by
    have := abs_sub_abs_le_abs_sub (val (T1 + T2) + val V) (u1 + u2 + u3)
    norm_num at l1 l2 hd kE ⊢; linarith only [this, w, w3, l1, l2, hd, kE, wV]))
  refine ⟨fE, ?_⟩
  rw [add_val fE]
  refine (rerr kE).trans ?_
  generalize (1 : ℝ) / 2 ^ 1070 = η' at *
  norm_num at t70 ⊢; linarith only [t70, w, w3, wV, n1, n2, n3, s1, s2, s3, N0]

end Mathri.Special.BetaincReg.F32
