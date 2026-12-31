/-
The slope of the residual (`slopeT`) within `2^-46` of `slp`: what the regions share (`slp_quo`, `fh_near`), and `a ≥ 1` (`slopeT_big`).
-/
module

public import Mathri.Special.GammaIncInv.F64.SlopeD
public import Mathri.Special.GammaIncInv.F64.Fac
import Mathri.Special.GammaInc.TemKer
import all Mathri.Special.GammaInc.Vanish
import all Mathri.Special.GammaIncInv.SlopeR
import Mathri.F64.TwoSum
import Mathri.F64.FastSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

set_option exponentiation.threshold 2000

/-- A rounded value near a positive real that is not tiny. -/
theorem rnd_rel {z y Y δ : ℝ} (Y0 : 1 / 2 ^ 900 ≤ Y) (h : |z - Y| ≤ δ * Y) (δ1 : δ ≤ 1 / 2 ^ 10) (hy : |y - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000) :
    |y - Y| ≤ (δ + 102 / 100 / 2 ^ 53) * Y := by
  have Yp : 0 < Y := lt_of_lt_of_le (by positivity) Y0
  have k := abs_add_le (y - z) (z - Y)
  have k2 := abs_add_le (z - Y) Y
  rw [sub_add_sub_cancel] at k
  rw [sub_add_cancel, abs_of_pos Yp] at k2
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * Y := le_trans (by norm_num) (mul_le_mul_of_nonneg_left Y0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100))
  have d := mul_le_mul_of_nonneg_right δ1 Yp.le
  have k3 := mul_le_mul_of_nonneg_left (k2.trans (add_le_add_left (h.trans d) Y)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 10 + 1) + 1 / 2 ^ 100 ≤ 102 / 100 / 2 ^ 53) Yp.le
  linarith only [k, h, hy, t, k3, n]

/-- A product of values near positive reals. -/
theorem prod_rel {x y X Y α β : ℝ} (X0 : 0 < X) (Y0 : 0 < Y) (hx : |x - X| ≤ α * X) (hy : |y - Y| ≤ β * Y) (α1 : α ≤ 1 / 2 ^ 12) :
    |x * y - X * Y| ≤ (α + 1001 / 1000 * β) * (X * Y) := by
  have k := abs_add_le ((x - X) * Y) (x * (y - Y))
  rw [show (x - X) * Y + x * (y - Y) = x * y - X * Y by ring, abs_mul, abs_mul, abs_of_pos Y0] at k
  have k2 := abs_add_le (x - X) X
  rw [sub_add_cancel, abs_of_pos X0] at k2
  have a := mul_le_mul_of_nonneg_right α1 X0.le
  have β0 : 0 ≤ β * Y := (abs_nonneg _).trans hy
  have x1 : |x| ≤ 1001 / 1000 * X := by norm_num at a; linarith only [k2, hx, a, X0]
  have k3 := mul_le_mul x1 hy (abs_nonneg _) (by positivity)
  have k4 := mul_le_mul_of_nonneg_right hx Y0.le
  linarith only [k, k3, k4]

/-- A quotient. -/
theorem quo_rel {x y X Y α β : ℝ} (X0 : 0 < X) (Y0 : 0 < Y) (hx : |x - X| ≤ α * X) (hy : |y - Y| ≤ β * Y) (β1 : β ≤ 1 / 2 ^ 12) :
    |x / y - X / Y| ≤ 1001 / 1000 * (α + β) * (X / Y) := by
  have b := mul_le_mul_of_nonneg_right β1 Y0.le
  have y1 : 1000 / 1001 * Y ≤ y := by norm_num at b; linarith only [(abs_le.1 hy).1, b, Y0]
  have y0 : 0 < y := by linarith only [y1, Y0]
  rw [show x / y - X / Y = ((x - X) - X / Y * (y - Y)) / y by field_simp; ring, abs_div, abs_of_pos y0, div_le_iff₀ y0]
  have k := abs_sub (x - X) (X / Y * (y - Y))
  rw [abs_mul, abs_of_pos (div_pos X0 Y0)] at k
  have k2 := mul_le_mul_of_nonneg_left hy (div_pos X0 Y0).le
  have e : X / Y * (β * Y) = β * X := by field_simp
  have s : 0 ≤ (α + β) * (X / Y) := mul_nonneg (by
    have h1 := (abs_nonneg _).trans hx; have h2 := (abs_nonneg _).trans hy
    linarith only [nonneg_of_mul_nonneg_left h1 X0, nonneg_of_mul_nonneg_left h2 Y0]) (div_pos X0 Y0).le
  have k3 := mul_le_mul_of_nonneg_left y1 s
  have e2 : (α + β) * (X / Y) * (1000 / 1001 * Y) = 1000 / 1001 * ((α + β) * X) := by field_simp
  rw [e] at k2; rw [e2] at k3
  linarith only [k, k2, k3, hx]

/-- The factor as one number, near `e^W·F` for the true exponent `W`. -/
theorem fh_near {c : Bool} {a x W : ℝ} {E El p q : Binary64} (H : Fac c a x E El p q) (hW : |val E + val El - W| ≤ 1 / 2 ^ 51) :
    Fin64 (p + q) ∧ |val (p + q) - Real.exp W * pqR c a x| ≤ 1 / 2 ^ 48 * (Real.exp W * pqR c a x) ∧ 1 / 2 ^ 480 ≤ Real.exp W * pqR c a x ∧ Real.exp W * pqR c a x ≤ 5 := by
  obtain ⟨-, -, fp, fq, -, -, M, W', δ, ε, e, M0, M1, -, -, d, d1, h, h1, -, -⟩ := H
  have Mp : 0 < M := lt_of_lt_of_le (by positivity) M0
  have eM : Real.exp W * pqR c a x = M * Real.exp (W - W') := by rw [e, sub_eq_add_neg, Real.exp_add]; ring
  have w : |W - W'| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 50 := by
    have := abs_sub (val E + val El - W') (val E + val El - W)
    rw [show val E + val El - W' - (val E + val El - W) = W - W' by ring] at this; linarith only [this, h, h1, hW]
  have x1 := Real.abs_exp_sub_one_le (x := W - W') (w.trans (by norm_num))
  have x2 : |Real.exp (W - W') - 1| ≤ 3 / 2 ^ 50 := x1.trans (by linarith only [w, (by norm_num : (2 : ℝ) * (1 / 2 ^ 51 + 1 / 2 ^ 50) = 3 / 2 ^ 50)])
  have x3 : |Real.exp (W - W') - 1| ≤ 152 / 100 / 2 ^ 50 := by
    have k := Real.abs_exp_sub_one_sub_id_le (x := W - W') (w.trans (by norm_num))
    have k2 := abs_add_le (Real.exp (W - W') - 1 - (W - W')) (W - W')
    rw [sub_add_cancel] at k2
    have k3 := pow_le_pow_left₀ (abs_nonneg _) w 2
    rw [sq_abs] at k3
    norm_num at *; linarith only [k, k2, k3, w]
  clear x1 x2
  have x4 := abs_le.1 x3
  have T0 : 0 < M * Real.exp (W - W') := mul_pos Mp (Real.exp_pos _)
  have lo : (1 - 1 / 2 ^ 40) * M ≤ M * Real.exp (W - W') := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by norm_num at x4 ⊢; linarith only [x4.1]) Mp.le
  have hi : M * Real.exp (W - W') ≤ (1 + 1 / 2 ^ 40) * M := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by norm_num at x4 ⊢; linarith only [x4.2]) Mp.le
  have kM : |M - M * Real.exp (W - W')| ≤ 152 / 100 / 2 ^ 50 * M := by
    rw [show M - M * Real.exp (W - W') = -((Real.exp (W - W') - 1) * M) by ring, abs_neg, abs_mul, abs_of_pos Mp]
    exact mul_le_mul_of_nonneg_right x3 Mp.le
  have dM := mul_le_mul_of_nonneg_right d1 Mp.le
  have k := abs_add_le (val p + val q - M) (M - M * Real.exp (W - W'))
  rw [sub_add_sub_cancel] at k
  have key : |val p + val q - M * Real.exp (W - W')| ≤ 36 / 10 / 2 ^ 50 * (M * Real.exp (W - W')) := by
    norm_num at *; linarith only [k, d, dM, kM, lo, Mp]
  rw [eM]
  have T5 : M * Real.exp (W - W') ≤ 5 := hi.trans (by norm_num; linarith only [M1])
  have Tl : 1 / 2 ^ 480 ≤ M * Real.exp (W - W') := by
    refine le_trans ?_ lo
    have := mul_le_mul_of_nonneg_left M0 (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 40)
    exact le_trans (by norm_num) this
  generalize M * Real.exp (W - W') = Z at *
  have s1 : |val p + val q| ≤ 2 ^ 1000 := by
    have := abs_add_le (val p + val q - Z) Z
    rw [sub_add_cancel, abs_of_pos T0] at this; norm_num at *; linarith only [this, key, T5, T0]
  obtain ⟨f, -, r⟩ := op_add fp fq s1
  exact ⟨f, (rnd_rel (le_trans (by norm_num) Tl) key (by norm_num) r).trans (mul_le_mul_of_nonneg_right (by norm_num) T0.le), Tl, T5⟩

/-- **The slope from its parts**: `D ≈ D₀`, `f ≈ f₀`, `h ≈ M`. -/
theorem slp_quo {D f h : Binary64} {D0 f0 M : ℝ} (fD : Fin64 D) (ff : Fin64 f) (fh : Fin64 h) (hD : |val D - D0| ≤ 1 / 2 ^ 47 * D0) (hf : |val f - f0| ≤ 8 / 2 ^ 53 * f0)
    (hh : |val h - M| ≤ 1 / 2 ^ 48 * M) (d0 : 1 / 4 ≤ D0) (d1 : D0 ≤ 4) (l0 : 1 / 2 ^ 470 ≤ f0) (l1 : f0 ≤ 2 ^ 300) (M0 : 1 / 2 ^ 480 ≤ M) (M1 : M ≤ 5) :
    Fin64 (D * f / h) ∧ |val (D * f / h) - D0 * f0 / M| ≤ 1 / 2 ^ 46 * (D0 * f0 / M) := by
  have Dp : 0 < D0 := by linarith only [d0]
  have fp : 0 < f0 := lt_of_lt_of_le (by positivity) l0
  have Mp : 0 < M := lt_of_lt_of_le (by positivity) M0
  have P0 := mul_pos Dp fp
  have k := prod_rel Dp fp hD hf (by norm_num)
  have Pl : 1 / 2 ^ 472 ≤ D0 * f0 := le_trans (by norm_num) (mul_le_mul d0 l0 (by positivity) Dp.le)
  have Pu : D0 * f0 ≤ 2 ^ 302 := (mul_le_mul d1 l1 fp.le (by norm_num)).trans (by norm_num)
  have bd : ∀ {z Z δ : ℝ}, 0 < Z → |z - Z| ≤ δ * Z → δ ≤ 1 → Z ≤ 2 ^ 999 → |z| ≤ 2 ^ 1000 := fun {z Z δ} h0 h1 h2 h3 => by
    have := abs_add_le (z - Z) Z
    rw [sub_add_cancel, abs_of_pos h0] at this
    have k := mul_le_mul_of_nonneg_right h2 h0.le
    have e : (2 : ℝ) ^ 1000 = 2 * 2 ^ 999 := by rw [← pow_succ']
    linarith only [this, h1, k, h3, e]
  obtain ⟨f1, -, r1⟩ := op_mul fD ff (bd P0 k (by norm_num) (Pu.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have k1 := rnd_rel (le_trans (by norm_num) Pl) k (by norm_num) r1
  have h0 : 0 < val h := by
    have := (abs_le.1 hh).1; have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 48 ≤ 1 / 2) Mp.le; linarith only [this, n, Mp]
  have k2 := quo_rel P0 Mp k1 hh (by norm_num)
  have Q0 := div_pos P0 Mp
  have Ql : 1 / 2 ^ 480 ≤ D0 * f0 / M := by
    rw [le_div_iff₀ Mp]; refine le_trans (mul_le_mul_of_nonneg_left M1 (by positivity)) (le_trans (by norm_num) Pl)
  have Qu : D0 * f0 / M ≤ 2 ^ 800 := by
    rw [div_le_iff₀ Mp]; refine Pu.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left M0 (by positivity)))
  have b := bd Q0 k2 (by norm_num) (Qu.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have f2 := div_fin f1 fh h0.ne' (b.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have v2 := div_val fh f2
  have r2 := rerr (val (D * f) / val h)
  rw [← v2] at r2
  exact ⟨f2, (rnd_rel (le_trans (by norm_num) Ql) k2 (by norm_num) r2).trans (mul_le_mul_of_nonneg_right (by norm_num) Q0.le)⟩

private theorem c2pi : Fin64 (d64 4600858325139338833) ∧ |val (d64 4600858325139338833) - 1 / √(2 * Real.pi)| ≤ 1 / 2 ^ 53 * (1 / √(2 * Real.pi)) := by
  obtain ⟨f, v⟩ := of_decodes (w := 4600858325139338833) (q := 7186705221432913 / 18014398509481984) (by decide +kernel)
  refine ⟨f, ?_⟩
  have e : val (d64 4600858325139338833) = 7186705221432913 / 18014398509481984 := by rw [show d64 4600858325139338833 = ExecFloat.Binary.ofNatBits 4600858325139338833 from rfl, v]; push_cast; rfl
  have k := abs_le.1 rt2pi_near
  rw [show ((rt2pi : Int) : ℝ) = 7359186146747302452 by norm_num [rt2pi]] at k
  rw [e]
  generalize 1 / √(2 * Real.pi) = c at *
  rw [abs_le]
  norm_num at k ⊢
  constructor <;> linarith only [k.1, k.2]

/-- The slope's shape for `a ≥ 1`. -/
theorem slopeT_eq (f : Bool) (K : Ker64) (a ia sa x fh : Binary64) (r : BitVec 32) (gt : Bool) :
    slopeT f K a ia sa x fh r false gt = if gt = true then -(dpT f ((r + 1#32) * 14#32) ia * (sa * d64 4600858325139338833) / fh) else dpT f ((r + 1#32) * 14#32) ia * (sa * d64 4600858325139338833) / fh := by
  unfold slopeT
  simp only [bnd_one, Bool.false_eq_true, ite_false]
  rfl

/-- **The slope for `a ≥ 1`.** -/
theorem slopeT_big (f : Bool) (K : Ker64) {n : ℕ} (hn : n < 5) {a ia x E El p q : Binary64} (c : Bool) (fa : Fin64 a) (fi : Fin64 ia) (hc : cellR n (val a))
    (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x0 : 0 < val x) (H : Fac c (val a) (val x) E El p q) (hW : |val E + val El - val a * phi (val x / val a)| ≤ 1 / 2 ^ 51) :
    Fin64 (slopeT f K a ia (ExecFloat.Binary.sqrt a) x (p + q) (BitVec.ofNat 32 n) false c) ∧
      |val (slopeT f K a ia (ExecFloat.Binary.sqrt a) x (p + q) (BitVec.ofNat 32 n) false c) - slp c (val a) (val x)| ≤ 1 / 2 ^ 46 * |slp c (val a) (val x)| := by
  have a12 : 1 ≤ val a ∧ val a ≤ 2 ^ 498 := by
    unfold cellR at hc
    rcases hc with h | h | h | h | h <;> constructor <;> norm_num at h ⊢ <;> linarith only [h.2.1, h.2.2]
  obtain ⟨a1, a2⟩ := a12
  have a0 : 0 < val a := by linarith only [a1]
  obtain ⟨g1, g2⟩ := dpT_big f hn fi hc hi
  obtain ⟨h1, h2, h3, h4⟩ := fh_near H hW
  have r1 : 1 ≤ √(val a) := Real.one_le_sqrt.2 a1
  have r2 : √(val a) ≤ 2 ^ 249 := Real.sqrt_le_iff.2 ⟨by positivity, a2.trans (by norm_num)⟩
  have fs := sqrt_fin fa a0.le
  have es := rerr (√(val a))
  rw [← sqrt_val fa a0.le] at es
  have r0 : 0 < √(val a) := by linarith only [r1]
  have s1 := rnd_rel (δ := 0) (Y := √(val a)) (le_trans (by norm_num) r1) (by rw [sub_self, abs_zero, zero_mul]) (by norm_num) es
  obtain ⟨p1, p2⟩ := c2pi
  have pi0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have pl : (39 : ℝ) / 100 ≤ 1 / √(2 * Real.pi) := by
    rw [le_div_iff₀ pi0]
    have : √(2 * Real.pi) ≤ 25068 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith only [Real.pi_lt_d4, (by norm_num : (2 : ℝ) * 3.1416 ≤ (25068 / 10000) ^ 2)]⟩
    linarith only [this]
  have pu : 1 / √(2 * Real.pi) ≤ 1 := by
    rw [div_le_one pi0]; exact Real.one_le_sqrt.2 (by linarith only [Real.pi_gt_three])
  have k := prod_rel r0 (by linarith only [pl] : 0 < 1 / √(2 * Real.pi)) s1 p2 (by norm_num)
  have F0 : 0 < √(val a) * (1 / √(2 * Real.pi)) := mul_pos r0 (by linarith only [pl])
  have F1 : 39 / 100 ≤ √(val a) * (1 / √(2 * Real.pi)) := by have := mul_le_mul r1 pl (by norm_num) r0.le; linarith only [this]
  have F2 : √(val a) * (1 / √(2 * Real.pi)) ≤ 2 ^ 249 := by have := mul_le_mul r2 pu (by linarith only [pl]) (by positivity); linarith only [this]
  obtain ⟨m1, -, m2⟩ := op_mul fs p1 (by
    have := abs_add_le (val (ExecFloat.Binary.sqrt a) * val (d64 4600858325139338833) - √(val a) * (1 / √(2 * Real.pi))) (√(val a) * (1 / √(2 * Real.pi)))
    rw [sub_add_cancel, abs_of_pos F0] at this
    norm_num at *; linarith only [this, k, F2, F0])
  have m3 := (rnd_rel (le_trans (by norm_num) F1) k (by norm_num) m2).trans (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (8 : ℝ) / 2 ^ 53) F0.le)
  have d1 := lnG_ge a1
  have d0 : 1 / 4 ≤ Real.exp (-lnG (val a)) := le_trans (by norm_num) (lnG_low a1)
  obtain ⟨q1, q2⟩ := slp_quo g1 m1 h1 g2 m3 h2 d0 (by linarith only [d1]) (le_trans (by norm_num) F1) (F2.trans (by norm_num)) h3 h4
  have eS : Real.exp (-lnG (val a)) * (√(val a) * (1 / √(2 * Real.pi))) / (Real.exp (val a * phi (val x / val a)) * pqR c (val a) (val x)) = |slp c (val a) (val x)| := by
    rw [div_eq_iff (by linarith only [lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / 2 ^ 480) h3] : Real.exp (val a * phi (val x / val a)) * pqR c (val a) (val x) ≠ 0), slp_cof c a0 x0, cof]; ring
  rw [eS] at q2
  rw [slopeT_eq]
  have P := pqR_pos c a0 x0
  have X := mul_pos x0 (dens_pos a0 x0)
  cases c
  · simp only [Bool.false_eq_true, ite_false]
    have e : slp false (val a) (val x) = |slp false (val a) (val x)| := by rw [abs_slp false a0 x0, slp]; simp
    refine ⟨q1, ?_⟩; rw [← e] at q2; rw [← e]; exact q2
  · simp only [ite_true]
    have e : slp true (val a) (val x) = -|slp true (val a) (val x)| := by rw [abs_slp true a0 x0, slp]; simp [neg_div]
    refine ⟨neg_fin q1, ?_⟩
    rw [val_neg q1, e, abs_neg, abs_abs, ← abs_neg, show -(-val (dpT f ((BitVec.ofNat 32 n + 1#32) * 14#32) ia * (ExecFloat.Binary.sqrt a * d64 4600858325139338833) / (p + q)) - -|slp true (val a) (val x)|) =
      val (dpT f ((BitVec.ofNat 32 n + 1#32) * 14#32) ia * (ExecFloat.Binary.sqrt a * d64 4600858325139338833) / (p + q)) - |slp true (val a) (val x)| by ring]
    exact q2

end Mathri.Special.GammaIncInv.F64
