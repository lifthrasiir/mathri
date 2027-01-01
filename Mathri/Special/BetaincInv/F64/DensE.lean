/-
The exponent of the density away from the mean: `expE` against `S` of `Mathri.Special.BetaincReg.Expo`, within `(27200 N + 400000)·2^-52` for
`S ≥ -N` (`expE_near`).
-/
module

public import Mathri.Special.BetaincReg.F32.LogArg
public import Mathri.Special.BetaincReg.F32.Loop
public import Mathri.Special.BetaincInv.ExpSize
import Mathri.Special.BetaincReg.F32.ExpE
import Mathlib.Tactic

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincInv.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F32 Mathri.Special.BetaincInv

/-- The exponent with its two logarithms. `X1`, `Y1`: the arguments away from 1. -/
def expE (g c d e : Bool) (A B X1 Y1 D : Binary64) : Binary64 :=
  (A * logF g (D * (cN 1 / A)) X1 + B * logF d (-D * (cN 1 / B)) Y1) + (if e then (if c then cN 0 else -A) + (if d then cN 0 else -B) else cN 0)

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

theorem inv_num {Z : Binary64} {z : ℝ} (h : Fin64 Z ∧ val Z = z) (z0 : 1 / 2 ^ 149 ≤ z) :
    Fin64 (cN 1 / Z) ∧ |val (cN 1 / Z) - 1 / z| ≤ 1 / 2 ^ 53 * (1 / z) + 1 / 2 ^ 1070 := by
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

/-- One term: `D` is within `ε` of `δ`. -/
theorem side2 {g : Bool} {Z I D P : Binary64} {z δ h ε : ℝ} (hZ : Fin64 Z ∧ val Z = z) (z0 : 1 / 2 ^ 149 ≤ z) (z1 : z ≤ 2 ^ 128)
    (hI : Fin64 I ∧ |val I - 1 / z| ≤ 1 / 2 ^ 53 * (1 / z) + 1 / 2 ^ 1070) (fD : Fin64 D) (hε : |val D - δ| ≤ ε)
    (hd : |val D| ≤ 2 ^ 130) (hd' : |δ| ≤ 2 ^ 130) (ε1 : ε ≤ 2 ^ 130) (hh : Bd 1005 390 h)
    (g1 : g = true → 8 ≤ z ∧ h = 1 + δ / z ∧ 48 / 100 ≤ h ∧ 48 / 100 ≤ 1 + val D / z ∧ -(51 / 100) ≤ val (D * I))
    (g2 : g = false → Nr 5 P h ∧ z ≤ 8 + 4 * |δ|) :
    Fin64 (Z * logF g (D * I) P) ∧ |val (Z * logF g (D * I) P) - z * Real.log h| ≤ (282 * |z * Real.log h| + 1155 * |δ| + 60) / 2 ^ 52 + 3 * ε ∧
      |z * Real.log h| ≤ 2 ^ 140 := by
  obtain ⟨fZ, vZ⟩ := hZ
  have zp : 0 < z := lt_of_lt_of_le (by positivity) z0
  have d0 := abs_nonneg δ
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hε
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
  have tiny : z * (1 / 2 ^ 920) ≤ 1 / 2 ^ 700 :=
    (mul_le_mul_of_nonneg_right z1 (by positivity)).trans (by norm_num)
  have q7 : (1 : ℝ) / 2 ^ 700 ≤ 1 / 2 ^ 52 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have k : Fin64 (logF g (D * I) P) ∧ |z * val (logF g (D * I) P) - z * Real.log h| ≤ (281 * |z * Real.log h| + 1150 * |δ| + 49) / 2 ^ 52 + 23 / 10 * ε := by
    rw [← mul_sub, abs_mul, abs_of_pos zp]
    cases g with
    | true =>
      obtain ⟨z8, he, h48, v48, hq⟩ := g1 rfl
      obtain ⟨q1, q2, q3⟩ := quot_near z8 hI (δ := val D) ⟨fD, by rw [sub_self, abs_zero]; positivity⟩ hd
      obtain ⟨F, L⟩ := logF_near' (g := true) (Q := D * I) (P := P) (h := 1 + val D / z) (fun _ => ⟨q1, by rw [add_sub_cancel_left]; exact q2, hq, q3⟩)
        (fun hg => absurd hg (by decide))
      refine ⟨F, ?_⟩
      simp only [ite_true] at L
      rw [add_sub_cancel_left] at L
      have l := log_lip (by norm_num) v48 h48
      rw [he, show 1 + val D / z - (1 + δ / z) = (val D - δ) / z by ring, abs_div, abs_of_pos zp, ← he] at l
      have l' : z * |Real.log (1 + val D / z) - Real.log h| ≤ 21 / 10 * ε := by
        have := mul_le_mul_of_nonneg_left l zp.le
        rw [show z * (|val D - δ| / z / (48 / 100)) = 100 / 48 * |val D - δ| by field_simp] at this
        linarith only [this, hε, ε0]
      have a := mul_le_mul_of_nonneg_left (abs_sub_le (val (logF true (D * I) P)) (Real.log (1 + val D / z)) (Real.log h)) zp.le
      have b := mul_le_mul_of_nonneg_left (abs_sub_abs_le_abs_sub (Real.log (1 + val D / z)) (Real.log h)) zp.le
      have L := mul_le_mul_of_nonneg_left L zp.le
      have e : z * |val D / z| = |val D| := by rw [abs_div, abs_of_pos zp]; field_simp
      have c := abs_sub_abs_le_abs_sub (val D) δ
      rw [tz]
      rw [mul_add] at a
      rw [mul_sub] at b
      rw [show z * (281 / 2 ^ 52 * |Real.log (1 + val D / z)| + 1150 / 2 ^ 52 * |val D / z| + 1 / 2 ^ 920) =
        281 / 2 ^ 52 * (z * |Real.log (1 + val D / z)|) + 1150 / 2 ^ 52 * (z * |val D / z|) + z * (1 / 2 ^ 920) by ring, e] at L
      linarith only [a, b, L, l', c, hε, ε0, tiny, q7]
    | false =>
      obtain ⟨n, z8⟩ := g2 rfl
      obtain ⟨F, L⟩ := logF_near' (g := false) (Q := D * I) (P := P) (h := h) (fun hg => absurd hg (by decide)) (fun _ => ⟨n, hh⟩)
      refine ⟨F, ?_⟩
      simp only [Bool.false_eq_true, ite_false] at L
      have L := mul_le_mul_of_nonneg_left L zp.le
      rw [tz]
      rw [show z * (281 / 2 ^ 52 * |Real.log h| + 6 / 2 ^ 52 + 1 / 2 ^ 920) = 281 / 2 ^ 52 * (z * |Real.log h|) + 6 / 2 ^ 52 * z + z * (1 / 2 ^ 920) by ring] at L
      linarith only [L, z8, tiny, q7, ε0, d0]
  obtain ⟨fL, k⟩ := k
  have fT := mul_fin fZ fL (by
    rw [vZ]
    have := abs_sub_abs_le_abs_sub (z * val (logF g (D * I) P)) (z * Real.log h)
    refine le_trans ?_ big
    refine le_trans ?_ (by norm_num : (2 : ℝ) ^ 150 ≤ 2 ^ 400)
    norm_num at this k t1 hd' ε1 ⊢; linarith only [this, k, t1, hd', ε1])
  refine ⟨fT, ?_, t1⟩
  rw [mul_val fT, vZ]
  refine (rerr k).trans ?_
  have q : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  generalize (1 : ℝ) / 2 ^ 1070 = e1 at *
  generalize |z * Real.log h| = t at *
  norm_num at q ⊢; linarith only [q, t0, d0, ε0]

/-- A rounded value with a relative error, for a small value too. -/
theorem rel_op {v t k : ℝ} (t0 : 1 / 2 ^ 1005 ≤ t) (k0 : 0 ≤ k) (k4 : k ≤ 4) (h : |v - t| ≤ k / 2 ^ 53 * t) :
    |Model.roundAt fmt v - t| ≤ (k + 1 + 1 / 1000) / 2 ^ 53 * t := by
  have tp : 0 < t := lt_of_lt_of_le (by positivity) t0
  have r := rerr h
  rw [abs_of_pos tp] at r
  have n : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 64 * (1 / 2 ^ 1005) := by norm_num
  have n' := mul_le_mul_of_nonneg_left t0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 64)
  have m := mul_le_mul_of_nonneg_right k4 tp.le
  have m' := mul_nonneg k0 tp.le
  generalize (1 : ℝ) / 2 ^ 1070 = e1 at *
  generalize (1 : ℝ) / 2 ^ 1005 = e2 at *
  have e : (k + 1 + 1 / 1000) / 2 ^ 53 * t = k / 2 ^ 53 * t + 1 / 2 ^ 53 * t + 1 / 1000 / 2 ^ 53 * t := by ring
  rw [e]; refine r.trans ?_
  have f : k / 2 ^ 53 * t = 1 / 2 ^ 53 * (k * t) := by ring
  rw [f]; norm_num at n n' ⊢; linarith only [n, n', m, m', tp]

/-- The argument `x·r/e` of a logarithm. -/
theorem arg_near {X R E : Binary64} {x r e : ℝ} (fX : Fin64 X) (fR : Fin64 R) (hE : Fin64 E ∧ val E = e) (x0 : 1 / 2 ^ 1005 ≤ x) (x1 : x ≤ 2 ^ 2)
    (hX : |val X - x| ≤ 1 / 2 ^ 53 * (1001 / 1000) * x) (hR : |val R - r| ≤ 1 / 2 ^ 53 * (1001 / 1000) * r) (r0 : 1 ≤ r) (r1 : r ≤ 2 ^ 130) (e0 : 1 ≤ e) (er : e ≤ r) :
    Nr 5 (X * R / E) (x * r / e) ∧ Bd 1005 390 (x * r / e) ∧ Nr 5 (X * R) (x * r) ∧ Bd 1005 390 (x * r) := by
  obtain ⟨fE, vE⟩ := hE
  have xp : 0 < x := lt_of_lt_of_le (by positivity) x0
  have rp : 0 < r := by linarith only [r0]
  have ep : 0 < e := by linarith only [e0]
  have pp := mul_pos xp rp
  have pu : x * r ≤ 2 ^ 132 := (mul_le_mul x1 r1 rp.le (by positivity)).trans (by norm_num)
  have pl : x ≤ x * r := le_mul_of_one_le_right xp.le r0
  have ql : x ≤ x * r / e := by rw [le_div_iff₀ ep]; exact mul_le_mul_of_nonneg_left er xp.le
  have qu : x * r / e ≤ x * r := div_le_self pp.le e0
  have b9 : (2 : ℝ) ^ 132 * 2 ≤ 2 ^ 390 := by norm_num
  have h1 : |val X * val R - x * r| ≤ 2003 / 1000 / 2 ^ 53 * (x * r) := by
    rw [show val X * val R - x * r = (val X - x) * r + x * (val R - r) + (val X - x) * (val R - r) by ring]
    have a := mul_le_mul_of_nonneg_right hX rp.le
    have b := mul_le_mul_of_nonneg_left hR xp.le
    have c := mul_le_mul hX hR (abs_nonneg _) (by positivity)
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos rp, abs_of_pos xp]
    linarith only [a, b, c, pp]
  have sz : ∀ {v t : ℝ}, |v - t| ≤ 1 / 2 * t → 0 < t → t ≤ 2 ^ 132 → |v| ≤ 2 ^ (1023 : ℤ) := fun {v t} h t0 t1 => by
    have := abs_sub_abs_le_abs_sub v t
    rw [abs_of_pos t0] at this
    exact (show |v| ≤ 2 ^ 390 by linarith only [this, h, t1, b9, t0]).trans ((pow_le_pow_right₀ (by norm_num) (by norm_num)).trans big)
  have f1 := mul_fin fX fR (sz (t := x * r) (h1.trans (by linarith only [pp])) pp pu)
  have e1 := rel_op (x0.trans pl) (by norm_num) (by norm_num) h1
  rw [← mul_val f1] at e1
  have h2 : |val (X * R) / val E - x * r / e| ≤ 301 / 100 / 2 ^ 53 * (x * r / e) := by
    rw [vE, ← sub_div, abs_div, abs_of_pos ep, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (e1.trans (by linarith only [pp])) ep.le
  have qp : 0 < x * r / e := by positivity
  have f2 := div_fin f1 fE (by rw [vE]; exact ep.ne') (sz (t := x * r / e) (h2.trans (by linarith only [qp])) qp (qu.trans pu))
  have e2 := rel_op (x0.trans ql) (by norm_num) (by norm_num) h2
  rw [← div_val fE f2] at e2
  have n1 : Nr 5 (X * R / E) (x * r / e) := ⟨f2, (abs_of_pos qp).le, by push_cast; linarith only [qp, e2]⟩
  have n2 : Nr 5 (X * R) (x * r) := ⟨f1, (abs_of_pos pp).le, by push_cast; linarith only [pp, e1]⟩
  have b1 : x * r ≤ 2 ^ 390 := by linarith only [pu, b9, pp]
  have g1 : Bd 1005 390 (x * r / e) := And.intro (le_trans x0 ql) (le_trans qu b1)
  have g2 : Bd 1005 390 (x * r) := And.intro (le_trans x0 pl) b1
  exact ⟨n1, g1, n2, g2⟩

private theorem num0 : Fin64 (cN 0) ∧ val (cN 0) = 0 := by have := cN_spec (n := 0) (by norm_num); rwa [Nat.cast_zero] at this

/-- The rest of the exponent. -/
theorem ez_near {c d e : Bool} {A B : Binary64} {a b : ℝ} (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b) (ap : 0 < a) (bp : 0 < b) (hf : Flg c d e a b) :
    Fin64 (if e then (if c then cN 0 else -A) + (if d then cN 0 else -B) else cN 0) ∧
      |val (if e then (if c then cN 0 else -A) + (if d then cN 0 else -B) else cN 0) - ez c d e a b| ≤ 9 / 2 ^ 52 ∧ |ez c d e a b| ≤ 16 := by
  have z0 := num0
  have t70 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have ez8 : ∀ {k : Bool} {Z : Binary64} {z : ℝ}, Fin64 Z ∧ val Z = z → 0 < z → (k = false → z < 8) →
      Fin64 (if k then cN 0 else -Z) ∧ val (if k then cN 0 else -Z) = (if k then 0 else -z) ∧ |(if k then 0 else -z)| ≤ 8 := fun {k Z z} h zp z8 => by
    cases k with
    | true => simp only [ite_true]; exact ⟨z0.1, z0.2, by norm_num⟩
    | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨neg_fin h.1, by rw [val_neg h.1, h.2], by rw [abs_neg, abs_of_pos zp]; exact (z8 rfl).le⟩
  unfold ez
  cases e with
  | false => simp only [Bool.false_eq_true, ite_false]; exact ⟨z0.1, by rw [z0.2]; norm_num, by norm_num⟩
  | true =>
    simp only [ite_true]
    obtain ⟨f1, v1, w1⟩ := ez8 (k := c) hA ap (fun hc => by by_contra hh; rw [hf.c1.2 (not_lt.1 hh)] at hc; exact absurd hc (by decide))
    obtain ⟨f2, v2, w2⟩ := ez8 (k := d) hB bp (fun hc => by by_contra hh; rw [hf.d1.2 (not_lt.1 hh)] at hc; exact absurd hc (by decide))
    have w := (abs_add_le _ _).trans (add_le_add w1 w2)
    have f := add_fin f1 f2 (by rw [v1, v2]; exact w.trans (le_trans (by norm_num) big))
    refine ⟨f, ?_, w.trans (by norm_num)⟩
    rw [add_val f, v1, v2]
    generalize (if c then 0 else -a) + (if d then 0 else -b) = y at *
    refine (rerr (z := y) (y := y) (e := 0) (by rw [sub_self, abs_zero])).trans ?_
    generalize (1 : ℝ) / 2 ^ 1070 = η' at *
    norm_num at t70 ⊢; linarith only [w, t70]

/-- The quotients of `d`. `S`: `b x + a (1-x)`. -/
theorem quot_a {D A : Binary64} {a b x : ℝ} (hA : Fin64 A ∧ val A = a) (a8 : 8 ≤ a) (bp : 0 < b) (h0 : 0 < x) (fD : Fin64 D) (hd : |val D| ≤ 2 ^ 130)
    (hD : |val D - ((a + b) * x - a)| ≤ 1 / 2 ^ 50 * (b * x + a * (1 - x)) + 1 / 2 ^ 40) (q : -(1 / 2) ≤ val (D * (cN 1 / A))) :
    48 / 100 ≤ 1 + ((a + b) * x - a) / a ∧ 48 / 100 ≤ 1 + val D / a := by
  have ap : 0 < a := by linarith only [a8]
  obtain ⟨-, k, -⟩ := quot_near a8 (inv_num hA (le_trans (by norm_num) a8)) (δ := val D) ⟨fD, by rw [sub_self, abs_zero]; positivity⟩ hd
  have t : (1 : ℝ) / 2 ^ 930 ≤ 1 / 1000 := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num : 10 ≤ 930))).trans (by norm_num)
  have k := abs_le.1 k
  have v : -(51 / 100) ≤ val D / a := by
    by_contra h
    have h := not_le.1 h
    rw [abs_of_neg (by linarith only [h])] at k
    norm_num at k t; linarith only [k.2, q, t, h]
  refine ⟨?_, by linarith only [v]⟩
  rw [le_div_iff₀ ap] at v
  have hD := abs_le.1 hD
  have bx := mul_pos bp h0
  have ax := mul_pos ap h0
  have : -(52 / 100) ≤ ((a + b) * x - a) / a := by rw [le_div_iff₀ ap]; linarith only [v, hD.2, bx, ax, a8]
  linarith only [this]

/-- On the other side there is nothing to ask. -/
theorem quot_b {D B : Binary64} {a b x : ℝ} (hB : Fin64 B ∧ val B = b) (b8 : 8 ≤ b) (ap : 0 < a) (h1 : x ≤ 1 / 2) (fD : Fin64 D) (hd : |val D| ≤ 2 ^ 130)
    (hD : |val D - ((a + b) * x - a)| ≤ 1 / 2 ^ 50 * (b * x + a * (1 - x)) + 1 / 2 ^ 40) :
    48 / 100 ≤ 1 + -((a + b) * x - a) / b ∧ 48 / 100 ≤ 1 + val (-D) / b ∧ -(51 / 100) ≤ val (-D * (cN 1 / B)) := by
  have bp : 0 < b := by linarith only [b8]
  have vn := val_neg fD
  obtain ⟨-, k, -⟩ := quot_near b8 (inv_num hB (le_trans (by norm_num) b8)) (δ := val (-D)) ⟨neg_fin fD, by rw [sub_self, abs_zero]; positivity⟩ (by rw [vn, abs_neg]; exact hd)
  have t : (1 : ℝ) / 2 ^ 930 ≤ 1 / 1000 := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num : 10 ≤ 930))).trans (by norm_num)
  have k := abs_le.1 k
  have hD := abs_le.1 hD
  have bx := mul_le_mul_of_nonneg_left h1 bp.le
  have ax := mul_pos ap (by linarith only [h1] : 0 < 1 - x)
  have v : -(501 / 1000) ≤ val (-D) / b := by rw [le_div_iff₀ bp, vn]; linarith only [hD.2, bx, ax, b8]
  have v' : -(501 / 1000) ≤ -((a + b) * x - a) / b := by rw [le_div_iff₀ bp]; linarith only [bx, ax, b8]
  refine ⟨by linarith only [v'], by linarith only [v], ?_⟩
  rcases abs_cases (val (-D) / b) with h | h <;> rw [h.1] at k <;> norm_num at k t ⊢ <;> linarith only [k.1, v, t, h.2]

/-- **The exponent** away from the mean. -/
theorem expE_near {g c d e : Bool} {A B X1 Y1 D : Binary64} {a b x N ε : ℝ} (hA : Fin64 A ∧ val A = a) (hB : Fin64 B ∧ val B = b)
    (a0 : 1 / 2 ^ 149 ≤ a) (a1 : a ≤ 2 ^ 128) (b0 : 1 / 2 ^ 149 ≤ b) (b1 : b ≤ 2 ^ 128) (x0 : 0 < x) (x1 : x ≤ 1 / 2) (fD : Fin64 D)
    (hD : |val D - ((a + b) * x - a)| ≤ ε) (hε : ε ≤ 1 / 2 ^ 52 * |(a + b) * x - a| + 1 / 2 ^ 90) (hf : Flg c d e a b)
    (hm : 8 ≤ a ∧ 8 ≤ b → b * x + a * (1 - x) ≤ 307 / 100 * |(a + b) * x - a|)
    (hX : Nr 5 X1 (hzz c e a (a + b) x) ∧ Bd 1005 390 (hzz c e a (a + b) x)) (hY : Nr 5 Y1 (hzz d e b (a + b) (1 - x)) ∧ Bd 1005 390 (hzz d e b (a + b) (1 - x)))
    (g1 : g = true → c = true ∧ -(1 / 2) ≤ val (D * (cN 1 / A))) (g2 : g = false → c = true → val (D * (cN 1 / A)) ≤ -(1 / 2))
    (N0 : 0 ≤ N) (hN : -N ≤ sE c d e a b x) :
    Fin64 (expE g c d e A B X1 Y1 D) ∧ |val (expE g c d e A B X1 Y1 D) - sE c d e a b x| ≤ (27200 * N + 400000) / 2 ^ 52 := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have bp : 0 < b := lt_of_lt_of_le (by positivity) b0
  have y0 : 0 < 1 - x := by linarith only [x1]
  have S0 := mul_pos bp x0
  have S1 := mul_pos ap y0
  have bxb := mul_le_mul_of_nonneg_left x1 bp.le
  have sizes : |(a + b) * x - a| ≤ 9 * N + 80 ∧ |tA c e a b x| + |tB d e a b x| ≤ 19 * N + 300 ∧ 282 * (|tA c e a b x| + |tB d e a b x|) + 2320 * |(a + b) * x - a| ≤ 26300 * N + 280000 := by
    by_cases h : 8 ≤ a ∧ 8 ≤ b
    · have hc := hf.c1.2 h.1
      have hd := hf.d1.2 h.2
      have he := hf.ce hc
      subst hc hd he
      have := size_big ap bp x0 x1 (hm h) (N := N) (by unfold sE ez at hN; simpa using hN)
      exact ⟨by linarith only [this.1], by linarith only [this.2], by linarith only [this.1, this.2, N0]⟩
    · have := size_mix ap bp x0 x1 hf h N0 hN
      exact ⟨by linarith only [this.1, N0], by linarith only [this.2, N0], by linarith only [this.1, this.2, N0]⟩
  obtain ⟨s1, s2, s3⟩ := sizes
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (a + b) * x - a := ⟨_, rfl⟩
  have dS : |δ| ≤ b * x + a * (1 - x) := by rw [hδ, abs_le]; constructor <;> linarith only [S0, S1]
  have hd' : |δ| ≤ 2 ^ 129 := by norm_num at a1 b1 ⊢; linarith only [dS, a1, b1, bxb, mul_pos ap x0, bp]
  have d0 := abs_nonneg δ
  rw [← hδ] at hD hε s1 s3
  have hd : |val D| ≤ 2 ^ 130 := by
    have := abs_sub_abs_le_abs_sub (val D) δ; norm_num at hd' hε ⊢; linarith only [this, hD, hε, hd']
  have hDq : |val D - ((a + b) * x - a)| ≤ 1 / 2 ^ 50 * (b * x + a * (1 - x)) + 1 / 2 ^ 40 := by
    rw [← hδ]; refine hD.trans (hε.trans ?_); norm_num; linarith only [dS, d0]
  have hε' : ε ≤ 2 ^ 130 := by norm_num at hd' hε ⊢; linarith only [hε, hd']
  have D1 := side2 (g := g) (Z := A) (I := cN 1 / A) (D := D) (P := X1) (δ := δ) (ε := ε) hA a0 a1 (inv_num hA a0) fD hD hd (hd'.trans (by norm_num)) hε' hX.2
    (fun hg => by
      obtain ⟨hc, q⟩ := g1 hg
      have a8 := hf.c1.1 hc
      obtain ⟨q1, q2⟩ := quot_a hA a8 bp x0 fD hd hDq q
      have e1 : hzz c e a (a + b) x = 1 + δ / a := by rw [hf.ce hc, hc, hδ]; unfold hzz oz; simp only [ite_true]; field_simp; ring
      exact ⟨a8, e1, by rw [e1, hδ]; exact q1, q2, by linarith only [q]⟩)
    (fun hg => by
      refine ⟨hX.1, ?_⟩
      by_cases hc : c = true
      · have a8 := hf.c1.1 hc
        obtain ⟨-, k, -⟩ := quot_near a8 (inv_num hA a0) (δ := val D) ⟨fD, by rw [sub_self, abs_zero]; positivity⟩ hd
        have q := g2 hg hc
        have t : (1 : ℝ) / 2 ^ 930 ≤ 1 / 1000 := (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num : 10 ≤ 930))).trans (by norm_num)
        have k := (abs_le.1 k).1
        have n := neg_abs_le (val D / a)
        have v : 49 / 100 ≤ |val D| / a := by
          rw [show |val D| / a = |val D / a| by rw [abs_div, abs_of_pos ap]]; norm_num at k t; linarith only [k, q, t, n]
        rw [le_div_iff₀ ap] at v
        have := abs_sub_abs_le_abs_sub (val D) δ
        norm_num at hε; linarith only [v, this, hD, hε, d0]
      · have : a < 8 := by by_contra hh; exact hc (hf.c1.2 (not_lt.1 hh))
        linarith only [this, d0])
  have D2 := side2 (g := d) (Z := B) (I := cN 1 / B) (D := -D) (P := Y1) (δ := -δ) (ε := ε) hB b0 b1 (inv_num hB b0) (neg_fin fD)
    (by rw [val_neg fD, show -val D - -δ = -(val D - δ) by ring, abs_neg]; exact hD) (by rw [val_neg fD, abs_neg]; exact hd) (by rw [abs_neg]; exact hd'.trans (by norm_num)) hε' hY.2
    (fun hc => by
      have b8 := hf.d1.1 hc
      obtain ⟨q1, q2, q3⟩ := quot_b hB b8 ap x1 fD hd hDq
      have e1 : hzz d e b (a + b) (1 - x) = 1 + -δ / b := by rw [hf.de hc, hc, hδ]; unfold hzz oz; simp only [ite_true]; field_simp; ring
      exact ⟨b8, e1, by rw [e1, hδ]; exact q1, q2, q3⟩)
    (fun hc => ⟨hY.1, by
      have : b < 8 := by by_contra hh; rw [hf.d1.2 (not_lt.1 hh)] at hc; exact absurd hc (by decide)
      linarith only [this, abs_nonneg (-δ)]⟩)
  rw [abs_neg] at D2
  obtain ⟨F1, k1, m1⟩ := D1
  obtain ⟨F2, k2, m2⟩ := D2
  obtain ⟨F3, k3, m3⟩ := ez_near hA hB ap bp hf
  unfold expE sE
  rw [show tA c e a b x = a * Real.log (hzz c e a (a + b) x) from rfl, show tB d e a b x = b * Real.log (hzz d e b (a + b) (1 - x)) from rfl] at *
  generalize a * Real.log (hzz c e a (a + b) x) = T1 at *
  generalize b * Real.log (hzz d e b (a + b) (1 - x)) = T2 at *
  generalize ez c d e a b = T3 at *
  generalize (if e then (if c then cN 0 else -A) + (if d then cN 0 else -B) else cN 0) = V at *
  generalize A * logF g (D * (cN 1 / A)) X1 = U1 at *
  generalize B * logF d (-D * (cN 1 / B)) Y1 = U2 at *
  have t70 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 60 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have n1 := abs_nonneg T1
  have n2 := abs_nonneg T2
  have h12 : |val U1 + val U2 - (T1 + T2)| ≤ (282 * (|T1| + |T2|) + 2317 * |δ| + 121) / 2 ^ 52 := by
    rw [show val U1 + val U2 - (T1 + T2) = (val U1 - T1) + (val U2 - T2) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at k1 k2 hε ⊢; linarith only [k1, k2, hε, d0]
  have szf : ∀ {v t E : ℝ}, |v - t| ≤ E → |t| ≤ 2 ^ 142 → E ≤ 2 ^ 142 → |v| ≤ 2 ^ (1023 : ℤ) := fun {v t E} h h1 h2 => by
    have := abs_sub_abs_le_abs_sub v t
    exact (show |v| ≤ 2 ^ 400 by norm_num at h1 h2 ⊢; linarith only [this, h, h1, h2]).trans big
  have s12 := abs_add_le T1 T2
  have f12 := add_fin F1 F2 (szf h12 (s12.trans (by norm_num at m1 m2 ⊢; linarith only [m1, m2])) (by norm_num at m1 m2 hd' ⊢; linarith only [m1, m2, hd']))
  have e12 := rerr h12
  rw [← add_val f12] at e12
  have e12' : |val (U1 + U2) - (T1 + T2)| ≤ (283 * (|T1| + |T2|) + 2318 * |δ| + 123) / 2 ^ 52 := by
    refine e12.trans ?_; norm_num at t70 ⊢; linarith only [t70, s12, n1, n2, d0]
  have h3 : |val (U1 + U2) + val V - (T1 + T2 + T3)| ≤ (283 * (|T1| + |T2|) + 2318 * |δ| + 132) / 2 ^ 52 := by
    rw [show val (U1 + U2) + val V - (T1 + T2 + T3) = (val (U1 + U2) - (T1 + T2)) + (val V - T3) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [e12', k3]
  have s123 := abs_add_le (T1 + T2) T3
  have f3 := add_fin f12 F3 (szf h3 (s123.trans (by norm_num at m1 m2 ⊢; linarith only [m1, m2, m3, s12])) (by norm_num at m1 m2 hd' ⊢; linarith only [m1, m2, hd']))
  refine ⟨f3, ?_⟩
  rw [add_val f3]
  refine (rerr h3).trans ?_
  norm_num at t70 ⊢; linarith only [t70, s12, s123, m3, s3, s2, s1, n1, n2, d0, N0]

end Mathri.Special.BetaincInv.F64
