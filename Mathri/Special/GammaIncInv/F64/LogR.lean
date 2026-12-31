/-
**The residual `log(v/F) + E`** for a factor `F = p + q` and an exponent `E + El` given as pairs (`logRT_near`).
-/
module

public import Mathri.Special.GammaIncInv.F64.LogP
public import Mathri.Special.GammaIncInv.F64.IrB
import Mathri.Special.F64.WideProd
import Mathri.Special.F64.Plain
import Mathri.Special.F64.RootScale
import Mathri.Special.GammaInc.RootE
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc
open Mathri.Special.GammaInc.F64 (Tabs t2sP slF)

set_option exponentiation.threshold 2000

/-- `n - h·a` is rounded once where it is small against `n`, over a wide range. -/
theorem resid_wide (b : Bool) {h a n : Binary64} (fh : Fin64 h) (fa : Fin64 a) (fn : Fin64 n) (h0 : 1 / 2 ^ 1000 ≤ val h) (h1 : val h ≤ 2 ^ 1000)
    (a0 : 1 / 2 ^ 1000 ≤ val a) (a1 : val a ≤ 2 ^ 1000) (n0 : 1 / 2 ^ 900 ≤ val n) (n1 : val n ≤ 2 ^ 900) (H : |val n - val h * val a| ≤ 1 / 2 ^ 50 * val n) :
    Fin64 (resid b h a n) ∧ val (resid b h a n) = Model.roundAt fmt (val n - val h * val a) := by
  have hp : 0 < val h := lt_of_lt_of_le (by positivity) h0
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have np : 0 < val n := lt_of_lt_of_le (by positivity) n0
  have c := abs_le.1 H
  have B : val h * val a ≤ 2 ^ 901 := by have k : (2 : ℝ) ^ 901 = 2 * 2 ^ 900 := by ring
                                         linarith only [c.1, n1, np, k]
  have L : 1 / 2 ^ 901 ≤ val h * val a := by have k : (1 : ℝ) / 2 ^ 901 = 1 / 2 * (1 / 2 ^ 900) := by norm_num
                                             linarith only [c.2, n0, np, k]
  have S : |val n - val h * val a| ≤ 2 ^ 900 := H.trans (by linarith only [n1, np])
  cases b
  · have z0 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 1000 := by norm_num
    have z1 : (2 : ℝ) ^ 1000 ≤ 2 ^ (1000 : ℤ) := by norm_num
    obtain ⟨g1, g2, v2⟩ := dkP_wide fh fa (by rw [abs_of_pos hp]; exact z0.trans h0) (by rw [abs_of_pos hp]; exact h1.trans z1)
      (by rw [abs_of_pos ap]; exact z0.trans a0) (by rw [abs_of_pos ap]; exact a1.trans z1)
      (by rw [abs_of_pos (mul_pos hp ap)]; exact le_trans (by norm_num) L) (by rw [abs_of_pos (mul_pos hp ap)]; exact B.trans (by norm_num))
    obtain ⟨-, v1, e1⟩ := op_mul fh fa (by rw [abs_of_pos (mul_pos hp ap)]; exact B.trans (by norm_num))
    rw [abs_of_pos (mul_pos hp ap)] at e1
    have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 80 * (val h * val a) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left L (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 80))
    have d := abs_le.1 e1
    have st := sterbenz (onGrid_val fn) (onGrid_val g1) (by linarith only [c.1, c.2, d.1, d.2, t, np]) (by linarith only [c.1, c.2, d.1, d.2, t, np])
    have g3 := sub_fin fn g1 (le_trans (abs_le.2 ⟨by linarith only [c.1, c.2, d.1, d.2, t, np], by linarith only [c.1, c.2, d.1, d.2, t, np]⟩ : |val n - val (h * a)| ≤ val n)
      (n1.trans (by norm_num)))
    have v3 := (sub_val g3).trans st
    have e : val (n - h * a) - val (dkP h a (h * a)) = val n - val h * val a := by rw [v2, v3]; ring
    have g4 := sub_fin g3 g2 (by rw [e]; exact S.trans (by norm_num))
    simp only [resid, mulE, Bool.false_eq_true, ite_false]
    exact ⟨g4, by rw [sub_val g4, e]⟩
  · have vn : val (-h) = -val h := val_neg fh
    have e : val (-h) * val a + val n = val n - val h * val a := by rw [vn]; ring
    have f := fma_fin (neg_fin fh) fa fn (by rw [e]; exact S.trans (by norm_num))
    simp only [resid, ite_true]
    exact ⟨f, by rw [fma_val f, e]⟩

/-- `(p - (p + q)) + q` is nearly the error of `p + q`. -/
theorem sum_lo {p q : Binary64} (fp : Fin64 p) (fq : Fin64 q) (hpq : |val q| ≤ |val p|) (F0 : 1 / 2 ^ 480 ≤ val p + val q) (F1 : val p + val q ≤ 8) (P1 : |val p| ≤ 2 ^ 100) :
    Fin64 (p + q) ∧ Fin64 ((p - (p + q)) + q) ∧ |val (p + q) - (val p + val q)| ≤ 101 / 100 / 2 ^ 53 * (val p + val q) ∧
      |val ((p - (p + q)) + q) - (val p + val q - val (p + q))| ≤ 102 / 100 / 2 ^ 106 * (val p + val q) := by
  have Fp : 0 < val p + val q := lt_of_lt_of_le (by positivity) F0
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 300 * (val p + val q) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left F0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 300))
  have B : (2 : ℝ) ^ 102 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f1, v1, e1⟩ := op_add fp fq (by rw [abs_of_pos Fp]; linarith only [F1, B])
  rw [abs_of_pos Fp] at e1
  have ex := ddl_first_exact (onGrid_val fp) (onGrid_val fq) hpq
  rw [← v1] at ex
  have b1 : |val p - val (p + q)| ≤ 2 ^ 101 := by
    have := abs_sub (val p) (val (p + q)); have k := abs_sub_abs_le_abs_sub (val (p + q)) (val p + val q)
    rw [abs_of_pos Fp] at k; linarith only [this, k, e1, t, F1, P1, Fp]
  obtain ⟨f2, v2, -⟩ := op_sub fp f1 (by linarith only [b1, B])
  rw [roundAt_of_onGrid ex] at v2
  have e : val (p - (p + q)) + val q = val p + val q - val (p + q) := by rw [v2]; ring
  have b2 : |val p + val q - val (p + q)| ≤ 101 / 100 / 2 ^ 53 * (val p + val q) := by rw [abs_sub_comm]; linarith only [e1, t, Fp]
  obtain ⟨f3, -, e3⟩ := op_add f2 fq (by rw [e]; linarith only [b2, F1, B, Fp])
  rw [e] at e3
  exact ⟨f1, f3, by rw [abs_sub_comm]; exact b2, by linarith only [e3, b2, t, Fp]⟩

/-- The quotient `(sh + w)/F` as `q0·(1 + q1)`. -/
theorem quo_near (f : Bool) {p q s w : Binary64} (fp : Fin64 p) (fq : Fin64 q) (fs : Fin64 s) (fw : Fin64 w) (hpq : |val q| ≤ |val p|)
    (F0 : 1 / 2 ^ 480 ≤ val p + val q) (F1 : val p + val q ≤ 8) (P1 : |val p| ≤ 2 ^ 100) (s0 : 1 / 2 ^ 475 ≤ val s) (s1 : val s ≤ 2 ^ 141) (hw : |val w| ≤ 101 / 100 / 2 ^ 53 * val s) :
    let q0 := s / (p + q)
    let q1 := (resid f q0 (p + q) s + (w - q0 * ((p - (p + q)) + q))) / s
    Fin64 q0 ∧ Fin64 q1 ∧ 1 / 2 ^ 480 ≤ val q0 ∧ val q0 ≤ 2 ^ 622 ∧ |val q1| ≤ 4 / 2 ^ 53 ∧
      |Real.log ((val s + val w) / (val p + val q)) - Real.log (val q0) - val q1| ≤ 1 / 2 ^ 100 := by
  obtain ⟨g1, g2, e1, e2⟩ := sum_lo fp fq hpq F0 F1 P1
  intro q0 q1
  change Fin64 q0 ∧ Fin64 ((resid f q0 (p + q) s + (w - q0 * ((p - (p + q)) + q))) / s) ∧ _ ∧ _ ∧ |val ((resid f q0 (p + q) s + (w - q0 * ((p - (p + q)) + q))) / s)| ≤ _ ∧
    |_ - _ - val ((resid f q0 (p + q) s + (w - q0 * ((p - (p + q)) + q))) / s)| ≤ _
  have Fp : 0 < val p + val q := lt_of_lt_of_le (by positivity) F0
  have sp : 0 < val s := lt_of_lt_of_le (by positivity) s0
  set F := val p + val q with hF
  have eq0 : q0 = s / (p + q) := rfl
  clear_value q0
  generalize (p - (p + q)) + q = fl at *
  generalize p + q = fh at *
  have a1 := abs_le.1 e1
  have hp : 0 < val fh := by linarith only [a1.1, Fp]
  have Qp : 0 < val s / val fh := div_pos sp hp
  have Q1 : val s / val fh ≤ 2 ^ 621 + 2 ^ 620 := by
    rw [div_le_iff₀ hp]
    have : (1 - 1 / 2 ^ 50) * (1 / 2 ^ 480) ≤ val fh := by linarith only [a1.1, F0]
    have k := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 621 + 2 ^ 620)
    exact s1.trans (le_trans (by norm_num) k)
  have Q0 : 1 / 2 ^ 479 ≤ val s / val fh := by
    rw [le_div_iff₀ hp]
    have : val fh ≤ 9 := by linarith only [a1.2, F1, Fp]
    have k := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 479)
    exact (k.trans (by norm_num)).trans s0
  obtain ⟨f0, r0⟩ := divN (ex := 0) (η := 0) (D := val fh) (Q := val s / val fh) fs g1 (by rw [sub_self, abs_zero]) le_rfl hp (by rw [sub_self, abs_zero, zero_mul]) le_rfl (by norm_num)
    (by rw [abs_of_pos Qp]) (by rw [zero_div, add_zero]; exact Q1.trans (by norm_num))
  rw [← eq0] at f0 r0
  rw [zero_div, zero_add, zero_add] at r0
  have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (val s / val fh) := le_trans (by norm_num) (mul_le_mul_of_nonneg_left Q0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 100))
  have r0' : |val q0 - val s / val fh| ≤ 101 / 100 / 2 ^ 53 * (val s / val fh) := by linarith only [r0, t0, Qp]
  have c0 := abs_le.1 r0'
  have qp : 0 < val q0 := by linarith only [c0.1, Qp]
  -- `q0·fh` is near `s`
  have m1 : |val s - val q0 * val fh| ≤ 101 / 100 / 2 ^ 53 * val s := by
    have k := mul_le_mul_of_nonneg_right r0' hp.le
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, sub_mul, div_mul_cancel₀ _ hp.ne', mul_assoc, div_mul_cancel₀ _ hp.ne', abs_sub_comm] at k
    exact k
  have b1 := abs_le.1 m1
  -- `q0·F` is near `s`
  have k1 : val q0 * F ≤ (1 + 3 / 2 ^ 53) * val s := by
    have := mul_le_mul_of_nonneg_left (by linarith only [a1.1, Fp] : F ≤ (1 + 102 / 100 / 2 ^ 53) * val fh) qp.le
    linarith only [this, b1.1, sp]
  have ts : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * val s := le_trans (by norm_num) (mul_le_mul_of_nonneg_left s0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200))
  have B : (2 : ℝ) ^ 150 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f1, v1⟩ := resid_wide f f0 g1 fs (by linarith only [c0.1, Q0, Qp, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 480 - 1 / 2 ^ 500), (by norm_num : (1 : ℝ) / 2 ^ 479 = 2 * (1 / 2 ^ 480))])
    (by linarith only [c0.2, Q1, Qp, (by norm_num : (2 : ℝ) ^ 621 + 2 ^ 620 + (2 ^ 621 + 2 ^ 620) ≤ 2 ^ 1000)])
    (by linarith only [a1.1, F0, (by norm_num : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 * (1 / 2 ^ 480)), Fp]) (by linarith only [a1.2, F1, B, Fp])
    (le_trans (by norm_num) s0) (s1.trans (by norm_num)) (by linarith only [m1, sp])
  have r1 := rerr (val s - val q0 * val fh)
  rw [← v1] at r1
  -- the small product
  have flF : |val fl| ≤ 102 / 100 / 2 ^ 53 * F := by
    have := abs_sub_abs_le_abs_sub (val fl) (F - val fh); rw [abs_sub_comm] at e1; linarith only [this, e1, e2, Fp]
  have q2 : |val q0 * val fl| ≤ 103 / 100 / 2 ^ 53 * val s := by
    rw [abs_mul, abs_of_pos qp]
    have := mul_le_mul_of_nonneg_left flF qp.le
    linarith only [this, k1, sp]
  obtain ⟨f2, -, r2⟩ := op_mul f0 g2 (by linarith only [q2, s1, B, sp])
  have b2 : |val (q0 * fl)| ≤ 104 / 100 / 2 ^ 53 * val s := by
    have := abs_sub_abs_le_abs_sub (val (q0 * fl)) (val q0 * val fl); linarith only [this, r2, q2, ts, sp]
  have b3 : |val w - val (q0 * fl)| ≤ 206 / 100 / 2 ^ 53 * val s := (abs_sub _ _).trans (by linarith only [b2, hw, sp])
  obtain ⟨f3, -, r3⟩ := op_sub fw f2 (by linarith only [b3, s1, B, sp])
  have b4 : |val (w - q0 * fl)| ≤ 207 / 100 / 2 ^ 53 * val s := by
    have := abs_sub_abs_le_abs_sub (val (w - q0 * fl)) (val w - val (q0 * fl)); linarith only [this, r3, b3, ts, sp]
  have b5 : |val (resid f q0 fh s)| ≤ 102 / 100 / 2 ^ 53 * val s := by
    have := abs_sub_abs_le_abs_sub (val (resid f q0 fh s)) (val s - val q0 * val fh); linarith only [this, r1, m1, ts, sp]
  have b6 : |val (resid f q0 fh s) + val (w - q0 * fl)| ≤ 309 / 100 / 2 ^ 53 * val s := (abs_add_le _ _).trans (by linarith only [b4, b5, sp])
  obtain ⟨f4, -, r4⟩ := op_add f1 f3 (by linarith only [b6, s1, B, sp])
  set N := val s + val w - val q0 * F with hN
  have q3 : |val q0 * val fl - val q0 * (F - val fh)| ≤ 104 / 100 / 2 ^ 106 * val s := by
    rw [← mul_sub, abs_mul, abs_of_pos qp]
    have := mul_le_mul_of_nonneg_left e2 qp.le
    linarith only [this, k1, sp]
  generalize resid f q0 fh s = r at *
  generalize w - q0 * fl = g at *
  have n1 : |val (r + g) - N| ≤ 9 / 2 ^ 106 * val s := by
    have k := abs_add_three (val (r + g) - (val r + val g)) (val r - (val s - val q0 * val fh)) (val g - (val w - val (q0 * fl)))
    have k2 := abs_add_le (val (q0 * fl) - val q0 * val fl) (val q0 * val fl - val q0 * (F - val fh))
    have k3 := abs_sub (val (r + g) - (val r + val g) + (val r - (val s - val q0 * val fh)) + (val g - (val w - val (q0 * fl)))) (val (q0 * fl) - val q0 * val fl + (val q0 * val fl - val q0 * (F - val fh)))
    rw [show val (r + g) - (val r + val g) + (val r - (val s - val q0 * val fh)) + (val g - (val w - val (q0 * fl))) - (val (q0 * fl) - val q0 * val fl + (val q0 * val fl - val q0 * (F - val fh))) =
      val (r + g) - N by rw [hN]; ring] at k3
    linarith only [k, k2, k3, r4, r1, r3, r2, q3, b6, m1, b3, q2, ts, sp]
  have n2 : |N| ≤ 32 / 10 / 2 ^ 53 * val s := by
    have := abs_sub_abs_le_abs_sub N (val (r + g)); rw [abs_sub_comm N] at this
    have k := abs_sub_abs_le_abs_sub (val (r + g)) (val r + val g)
    linarith only [this, k, n1, r4, b6, ts, sp]
  have n3 : |val (r + g)| ≤ 33 / 10 / 2 ^ 53 * val s := by
    have := abs_sub_abs_le_abs_sub (val (r + g)) N; linarith only [this, n1, n2, sp]
  have n4 : |val (r + g) / val s| ≤ 33 / 10 / 2 ^ 53 := by rw [abs_div, abs_of_pos sp, div_le_iff₀ sp]; exact n3
  obtain ⟨f5, r5⟩ := divN (ex := 0) (η := 0) (D := val s) (Q := 33 / 10 / 2 ^ 53) f4 fs (by rw [sub_self, abs_zero]) le_rfl sp (by rw [sub_self, abs_zero, zero_mul]) le_rfl (by norm_num)
    n4 (by rw [zero_div, add_zero]; norm_num)
  rw [zero_div, zero_add, zero_add] at r5
  have r5' : |val ((r + g) / s) - val (r + g) / val s| ≤ 34 / 10 / 2 ^ 106 := r5.trans (by norm_num)
  have n5 : |val ((r + g) / s) - N / val s| ≤ 125 / 10 / 2 ^ 106 := by
    have k : |val (r + g) / val s - N / val s| ≤ 9 / 2 ^ 106 := by rw [← sub_div, abs_div, abs_of_pos sp, div_le_iff₀ sp]; exact n1
    have := abs_add_le (val ((r + g) / s) - val (r + g) / val s) (val (r + g) / val s - N / val s)
    rw [sub_add_sub_cancel] at this
    linarith only [this, k, r5']
  have qF : 0 < val q0 * F := mul_pos qp Fp
  have hw' := abs_le.1 hw
  have Vp : 0 < val s + val w := by linarith only [hw'.1, sp]
  have rp : 0 < (val s + val w) / (val q0 * F) := div_pos Vp qF
  have L1 := Real.one_sub_inv_le_log_of_pos rp
  have L2 := Real.log_le_sub_one_of_pos rp
  have eL : Real.log ((val s + val w) / (val q0 * F)) = Real.log ((val s + val w) / F) - Real.log (val q0) := by
    rw [mul_comm, ← div_div, Real.log_div (div_pos Vp Fp).ne' qp.ne']
  rw [eL] at L1 L2
  have i1 : 1 - ((val s + val w) / (val q0 * F))⁻¹ = N / (val s + val w) := by rw [inv_div, hN]; field_simp
  have i2 : (val s + val w) / (val q0 * F) - 1 = N / (val q0 * F) := by rw [hN]; field_simp
  rw [i1] at L1
  rw [i2] at L2
  have n2' := abs_le.1 n2
  have gen : ∀ D : ℝ, |D - val s| ≤ 5 / 2 ^ 53 * val s → |N / D - N / val s| ≤ 17 / 2 ^ 106 := by
    intro D hD
    have d := abs_le.1 hD
    have Dp : 0 < D := by linarith only [d.1, sp]
    rw [show N / D - N / val s = N * (val s - D) / (D * val s) by field_simp, abs_div, abs_of_pos (mul_pos Dp sp), div_le_iff₀ (mul_pos Dp sp), abs_mul, abs_sub_comm (val s)]
    have m := mul_le_mul n2 hD (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right (by linarith only [d.1, sp] : (1 - 5 / 2 ^ 53) * val s ≤ D) sp.le
    have s2 := mul_pos sp sp
    linarith only [m, m2, s2]
  have g1' := abs_le.1 (gen (val s + val w) (by rw [add_sub_cancel_left]; linarith only [hw, sp]))
  have g2' := abs_le.1 (gen (val q0 * F) (by rw [abs_le]; constructor <;> linarith only [n2'.1, n2'.2, hw'.1, hw'.2, hN, sp]))
  have n5' := abs_le.1 n5
  refine ⟨f0, f5, by linarith only [c0.1, Q0, Qp, (by norm_num : (1 : ℝ) / 2 ^ 479 = 2 * (1 / 2 ^ 480))], by linarith only [c0.2, Q1, Qp, (by norm_num : (2 : ℝ) ^ 621 + 2 ^ 620 + 1 / 2 ^ 50 * (2 ^ 621 + 2 ^ 620) ≤ 2 ^ 622)], ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val ((r + g) / s)) (val (r + g) / val s)
    linarith only [this, r5', n4]
  · rw [abs_le]; constructor <;> linarith only [L1, L2, g1'.1, g1'.2, g2'.1, g2'.2, n5'.1, n5'.2]

/-- The last sums: `S + (d + ((l1 + q1) + El))` with `S + d = l0 + E`. -/
theorem sum_near {l0 l1 q1 E El : Binary64} (f0 : Fin64 l0) (f1 : Fin64 l1) (f2 : Fin64 q1) (f3 : Fin64 E) (f4 : Fin64 El) (b0 : |val l0| ≤ 2 ^ 12) (b1 : |val l1| ≤ 1)
    (b2 : |val q1| ≤ 1) (b3 : |val E| ≤ 2 ^ 12) (b4 : |val El| ≤ 1) :
    let R := (t2s l0 E).1 + ((t2s l0 E).2 + ((l1 + q1) + El))
    let V := val l0 + val l1 + val q1 + val E + val El
    Fin64 R ∧ |val R - V| ≤ 101 / 100 / 2 ^ 53 * |V| + 1 / 2 ^ 53 * (4 * |val l1| + 4 * |val q1| + 3 * |val El|) + 1 / 2 ^ 990 := by
  intro R V
  have t : (1 : ℝ) / 2 ^ 1000 * 2 ^ 5 ≤ 1 / 2 ^ 990 := by norm_num
  have t0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have B : (2 : ℝ) ^ 20 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have B' : (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, g2, v1, v2⟩ := t2s_spec f0 f3 (by linarith only [b0, B]) (by linarith only [b3, B])
  have r0 := rerr (val l0 + val E)
  rw [← v1] at r0
  have a0 : |val l0 + val E| ≤ 2 ^ 13 := (abs_add_le _ _).trans (by linarith only [b0, b3])
  have a1 : |val l1 + val q1| ≤ |val l1| + |val q1| := abs_add_le _ _
  obtain ⟨h1, -, r1⟩ := op_add f1 f2 (by linarith only [a1, b1, b2, B'])
  have a2 : |val (l1 + q1)| ≤ |val l1 + val q1| + (1 / 2 ^ 53 * |val l1 + val q1| + 1 / 2 ^ 1000) := by
    have := abs_sub_abs_le_abs_sub (val (l1 + q1)) (val l1 + val q1); linarith only [this, r1]
  have a3 := abs_add_le (val (l1 + q1)) (val El)
  obtain ⟨h2, -, r2⟩ := op_add h1 f4 (by linarith only [a1, a2, a3, b1, b2, b4, B', t1])
  have a4 : |val (l1 + q1 + El)| ≤ |val (l1 + q1) + val El| + (1 / 2 ^ 53 * |val (l1 + q1) + val El| + 1 / 2 ^ 1000) := by
    have := abs_sub_abs_le_abs_sub (val (l1 + q1 + El)) (val (l1 + q1) + val El); linarith only [this, r2]
  have eR : R = (t2s l0 E).1 + ((t2s l0 E).2 + ((l1 + q1) + El)) := rfl
  clear_value R
  generalize (t2s l0 E).1 = S at *
  generalize (t2s l0 E).2 = d at *
  have d0 : |val d| ≤ 1 / 2 ^ 53 * |val l0 + val E| + 1 / 2 ^ 1000 := by
    rw [show val d = -(val S - (val l0 + val E)) by linarith only [v2], abs_neg]; exact r0
  have a5 := abs_add_le (val d) (val (l1 + q1 + El))
  obtain ⟨h3, -, r3⟩ := op_add g2 h2 (by linarith only [a0, d0, a5, a4, a3, a2, a1, b1, b2, b4, B', t1])
  -- the sum before the last rounding
  have e1 : |val S + val (d + (l1 + q1 + El)) - V| ≤ 1 / 2 ^ 53 * |val d + val (l1 + q1 + El)| + 1 / 2 ^ 53 * |val (l1 + q1) + val El| + 1 / 2 ^ 53 * |val l1 + val q1| + 3 * (1 / 2 ^ 1000) := by
    have k := abs_add_three (val (d + (l1 + q1 + El)) - (val d + val (l1 + q1 + El))) (val (l1 + q1 + El) - (val (l1 + q1) + val El)) (val (l1 + q1) - (val l1 + val q1))
    rw [show val (d + (l1 + q1 + El)) - (val d + val (l1 + q1 + El)) + (val (l1 + q1 + El) - (val (l1 + q1) + val El)) + (val (l1 + q1) - (val l1 + val q1)) = val S + val (d + (l1 + q1 + El)) - V by
      change _ = _ - (val l0 + val l1 + val q1 + val E + val El); linarith only [v2]] at k
    linarith only [k, r1, r2, r3]
  have w0 : |val l0 + val E| ≤ |V| + (|val l1| + |val q1|) + |val El| := by
    have k := abs_add_le (val l1 + val q1) (val El)
    have k2 := abs_sub V (val l1 + val q1 + val El)
    rw [show V - (val l1 + val q1 + val El) = val l0 + val E by change val l0 + val l1 + val q1 + val E + val El - _ = _; ring] at k2
    linarith only [k, k2, a1]
  have V0 := abs_nonneg V
  have x1 := abs_nonneg (val l1)
  have x2 := abs_nonneg (val q1)
  have x3 := abs_nonneg (val El)
  have e2 : |val S + val (d + (l1 + q1 + El)) - V| ≤ 1 / 2 ^ 80 * |V| + 1 / 2 ^ 53 * (31 / 10 * |val l1| + 31 / 10 * |val q1| + 21 / 10 * |val El|) + 8 * (1 / 2 ^ 1000) := by
    linarith only [e1, a5, d0, w0, a4, a3, a2, a1, V0, x1, x2, x3, t0]
  have e3 : |val S + val (d + (l1 + q1 + El))| ≤ |V| + |val S + val (d + (l1 + q1 + El)) - V| := by
    have := abs_sub_abs_le_abs_sub (val S + val (d + (l1 + q1 + El))) V; linarith only [this]
  obtain ⟨h4, -, r4⟩ := op_add g1 h3 (by linarith only [e3, e2, w0, V0, b1, b2, b4, t1, B', (abs_add_three (val l0 + val E) (val l1 + val q1) (val El)), a0, a1,
    (congrArg abs (show V = val l0 + val E + (val l1 + val q1) + val El by change val l0 + val l1 + val q1 + val E + val El = _; ring))])
  rw [← eR] at h4 r4
  refine ⟨h4, ?_⟩
  have := abs_add_le (val R - (val S + val (d + (l1 + q1 + El)))) (val S + val (d + (l1 + q1 + El)) - V)
  rw [sub_add_sub_cancel] at this
  linarith only [this, r4, e3, e2, V0, x1, x2, x3, t, t0]

private theorem c460 : Fin64 (d64 2535526590209589248) ∧ val (d64 2535526590209589248) = 1 / 2 ^ 460 := by
  have := of_decodes (w := 2535526590209589248) (q := 1 / 2 ^ 460) (by decide +kernel); push_cast at this; exact this
private theorem c600 : Fin64 (d64 7309342195222315008) ∧ val (d64 7309342195222315008) = 2 ^ 600 := by
  have := of_decodes (w := 7309342195222315008) (q := 2 ^ 600) (by decide +kernel); push_cast at this; exact this
private theorem c1 : Fin64 (d64 4607182418800017408) ∧ val (d64 4607182418800017408) = 1 := by
  have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); push_cast at this; exact this
private theorem c0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); push_cast at this; exact this

/-- The scaling: whether, by how much, and the low part after it. -/
def rTi (vh : Binary64) : Bool := decide (vh < d64 2535526590209589248)
def rSc (ti : Bool) : Binary64 := if ti = true then d64 7309342195222315008 else d64 4607182418800017408
def rOf (ti : Bool) : BitVec 64 := if ti = true then 0x258#64 else 0x0#64
def rLo (ti : Bool) (vl : Binary64) : Binary64 := if ti = true then d64 0 else vl

/-- Scaling a small value, exactly. -/
theorem scale_up {v : Binary64} (fv : Fin64 v) (v0 : 1 / 2 ^ 1074 ≤ val v) (v1 : val v ≤ 4) :
    ∃ n : ℕ, n ≤ 600 ∧ rOf (rTi v) = BitVec.ofNat 64 n ∧ Fin64 (v * rSc (rTi v)) ∧ val (v * rSc (rTi v)) = val v * 2 ^ n ∧ 1 / 2 ^ 474 ≤ val (v * rSc (rTi v)) ∧
      val (v * rSc (rTi v)) ≤ 2 ^ 140 ∧ ((rTi v = true ∧ val v < 1 / 2 ^ 460) ∨ (rTi v = false ∧ n = 0)) := by
  have vp : 0 < val v := lt_of_lt_of_le (by positivity) v0
  have hti : rTi v = decide (val v < 1 / 2 ^ 460) := by
    unfold rTi; rw [← c460.2]; exact decide_eq_decide.2 (lt_iff fv c460.1)
  rw [hti]
  by_cases h : val v < 1 / 2 ^ 460
  · rw [decide_eq_true h, show rSc true = d64 7309342195222315008 from rfl]
    have p : |val v * val (d64 7309342195222315008)| ≤ 2 ^ 1000 := by
      rw [c600.2, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_right h.le (by positivity)).trans (by norm_num)
    obtain ⟨f, e, -⟩ := op_mul fv c600.1 p
    have g : OnGrid (val v * 2 ^ 600) := by
      have := RootFaithful.onGrid_scale_up (m := 600) (onGrid_val fv) (by norm_num); exact_mod_cast this
    rw [c600.2, roundAt_of_onGrid g] at e
    refine ⟨600, le_rfl, rfl, f, e, ?_, ?_, .inl ⟨rfl, h⟩⟩
    · rw [e]; exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right v0 (by positivity))
    · rw [e]; exact (mul_le_mul_of_nonneg_right h.le (by positivity)).trans (by norm_num)
  · rw [decide_eq_false h, show rSc false = d64 4607182418800017408 from rfl]
    obtain ⟨f, e, -⟩ := op_mul fv c1.1 (by rw [c1.2, mul_one, abs_of_pos vp]; exact v1.trans (by norm_num))
    rw [c1.2, mul_one, roundAt_of_onGrid (onGrid_val fv)] at e
    refine ⟨0, by norm_num, rfl, f, by rw [e]; ring, ?_, ?_, .inr ⟨rfl, rfl⟩⟩
    · rw [e]; exact le_trans (by norm_num) (not_lt.1 h)
    · rw [e]; exact v1.trans (by norm_num)

/-- The program after the scaling: `s = vh·2^n`, `w = vl·2^n`. -/
noncomputable def lrE (f : Bool) (T : Tabs) (E El p q s w : Binary64) (ofs : BitVec 64) : Binary64 :=
  let fh := p + q
  let fl := (p - fh) + q
  let q0 := s / fh
  let q1 := (resid f q0 fh s + (w - q0 * fl)) / s
  let l := lnpT f T q0 ofs
  let S := t2s l.1 E
  S.1 + (S.2 + ((l.2.1 + q1) + El))

theorem lrE_near (f : Bool) {T : Tabs} (h : T.LogOk) {E El p q vh vl s w : Binary64} {n : ℕ} (fE : Fin64 E) (fEl : Fin64 El) (fp : Fin64 p) (fq : Fin64 q)
    (hpq : |val q| ≤ |val p|) (F0 : 1 / 2 ^ 480 ≤ val p + val q) (F1 : val p + val q ≤ 8) (P1 : |val p| ≤ 2 ^ 100) (v0 : 1 / 2 ^ 1074 ≤ val vh)
    (vl1 : |val vl| ≤ 101 / 100 / 2 ^ 53 * val vh) (E1 : |val E| ≤ 2 ^ 12) (El1 : |val El| ≤ 1) {L : ℝ}
    (hL : L = Real.log ((val vh + val vl) / (val p + val q))) (n1 : n ≤ 600) (fs : Fin64 s) (fw : Fin64 w) (es : val s = val vh * 2 ^ n) (ew : val w = val vl * 2 ^ n)
    (s0 : 1 / 2 ^ 474 ≤ val s) (s1 : val s ≤ 2 ^ 140) :
    Fin64 (lrE f T E El p q s w (BitVec.ofNat 64 n)) ∧ |L| ≤ 801 ∧
      |val (lrE f T E El p q s w (BitVec.ofNat 64 n)) - (val E + val El + L)| ≤ 11 / 10 / 2 ^ 68 + 102 / 100 / 2 ^ 53 * |val E + val El + L| + 4 / 2 ^ 53 * |val El| ∧
      (|L| ≤ 1 / 8 → |val (lrE f T E El p q s w (BitVec.ofNat 64 n)) - (val E + val El + L)| ≤
        103 / 100 / 2 ^ 62 * L ^ 2 + 1 / 2 ^ 96 * |L| + 1 / 2 ^ 98 + 102 / 100 / 2 ^ 53 * |val E + val El + L| + 4 / 2 ^ 53 * |val El|) := by
  have vp : 0 < val vh := lt_of_lt_of_le (by positivity) v0
  delta lrE
  dsimp only
  have tn : (0 : ℝ) < 2 ^ n := by positivity
  obtain ⟨g0, g1, q0, q1, q2, q3⟩ := quo_near f fp fq fs fw hpq F0 F1 P1 (le_trans (by norm_num) s0) (s1.trans (by norm_num)) (by
    rw [ew, es, abs_mul, abs_of_pos tn, ← mul_assoc]; exact mul_le_mul_of_nonneg_right vl1 tn.le)
  have Fp : 0 < val p + val q := lt_of_lt_of_le (by positivity) F0
  have vl1' := abs_le.1 vl1
  have Vp : 0 < val vh + val vl := by linarith only [vl1'.1, vp]
  generalize resid f (s / (p + q)) (p + q) s = r at *
  generalize s / (p + q) = Q at *
  generalize (r + (w - Q * (p - (p + q) + q))) / s = z at *
  have Qp : 0 < val Q := lt_of_lt_of_le (by positivity) q0
  have e2 : Real.log ((val s + val w) / (val p + val q)) - Real.log (val Q) = L - Real.log (val Q / 2 ^ n) := by
    rw [hL, es, ew, ← add_mul, mul_div_right_comm, Real.log_mul (div_pos Vp Fp).ne' tn.ne', Real.log_div Qp.ne' tn.ne']; ring
  rw [e2] at q3
  have low : 1 / 2 ^ 1090 ≤ val Q / 2 ^ n := by
    have k0 : |L - Real.log (val Q / 2 ^ n)| ≤ 1 := by
      have := abs_sub_abs_le_abs_sub (L - Real.log (val Q / 2 ^ n)) (val z); linarith only [this, q3, q2, (by norm_num : (1 : ℝ) / 2 ^ 100 + 4 / 2 ^ 53 ≤ 1)]
    have k1 : 1 / 2 ^ 1080 ≤ (val vh + val vl) / (val p + val q) := by
      rw [le_div_iff₀ Fp]
      have a := mul_le_mul_of_nonneg_left F1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1080)
      have b : (1 : ℝ) / 2 ^ 1080 * 8 ≤ 1 / 2 * (1 / 2 ^ 1074) := by norm_num
      linarith only [a, b, v0, vl1'.1, vp]
    have k2 := Real.log_le_log (by positivity) k1
    rw [← hL] at k2
    have k3 : Real.log (1 / 2 ^ 1080) - 1 ≤ Real.log (val Q / 2 ^ n) := by linarith only [k2, (abs_le.1 k0).2]
    have k4 := Real.exp_le_exp.2 k3
    rw [Real.exp_log (div_pos Qp tn), Real.exp_sub, Real.exp_log (by positivity)] at k4
    refine le_trans ?_ k4
    rw [le_div_iff₀ (Real.exp_pos _)]
    have a := mul_le_mul_of_nonneg_left (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 3)) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 1090)
    exact a.trans (by norm_num)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := lnpT_near f h (off := n) g0 (le_trans (by norm_num) q0) n1 low rfl
  set y := Real.log (val Q / 2 ^ n) with hy
  generalize lnpT f T Q (BitVec.ofNat 64 n) = l at *
  have z0 := abs_nonneg (val z)
  have yL : |L - y| ≤ 5 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (L - y) (val z); linarith only [this, q3, q2, (by norm_num : (1 : ℝ) / 2 ^ 100 + 4 / 2 ^ 53 ≤ 5 / 2 ^ 53)]
  have b0 : |val l.1| ≤ 2 ^ 12 := by have := abs_sub_abs_le_abs_sub (val l.1) y; linarith only [this, l5, l6, (by norm_num : (800 : ℝ) + 1 / 2 ^ 28 ≤ 2 ^ 12)]
  obtain ⟨fR, eR⟩ := sum_near l1 l2 g1 fE fEl b0 (l4.trans (by norm_num)) (q2.trans (by norm_num)) E1 El1
  have L8 : |L| ≤ 801 := by have := abs_sub_abs_le_abs_sub L y; linarith only [this, l5, yL, (by norm_num : (5 : ℝ) / 2 ^ 53 ≤ 1)]
  set W := val E + val El + L with hW
  have dV : |val l.1 + val l.2.1 + val z + val E + val El - W| ≤ |val l.1 + val l.2.1 - y| + 1 / 2 ^ 100 := by
    have k := abs_sub (val l.1 + val l.2.1 - y) (L - y - val z)
    rw [show val l.1 + val l.2.1 - y - (L - y - val z) = val l.1 + val l.2.1 + val z + val E + val El - W by rw [hW]; ring] at k
    linarith only [k, q3]
  generalize (t2s l.1 E).1 + ((t2s l.1 E).2 + ((l.2.1 + z) + El)) = R at *
  set V := val l.1 + val l.2.1 + val z + val E + val El with hV
  have VW : |V| ≤ |W| + |V - W| := by have := abs_sub_abs_le_abs_sub V W; linarith only [this]
  have RW : |val R - W| ≤ |val R - V| + |V - W| := by have := abs_add_le (val R - V) (V - W); rwa [sub_add_sub_cancel] at this
  have W0 := abs_nonneg W
  have x3 := abs_nonneg (val El)
  have t : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 200 := by norm_num
  refine ⟨fR, L8, ?_, fun h8 => ?_⟩
  · linarith only [RW, VW, eR, dV, l3, l4, q2, W0, x3, t]
  · have y5 : |y| ≤ |L| + 5 / 2 ^ 53 := by have := abs_sub_abs_le_abs_sub y L; rw [abs_sub_comm] at this; linarith only [this, yL]
    obtain ⟨m1, m2⟩ := l7 (by linarith only [y5, h8, (by norm_num : (5 : ℝ) / 2 ^ 53 ≤ 1 / 100)])
    have L0 := abs_nonneg L
    have y2 : y ^ 2 ≤ L ^ 2 + 1 / 2 ^ 49 * |L| + 1 / 2 ^ 100 := by
      rw [← sq_abs, ← sq_abs L]
      have := pow_le_pow_left₀ (abs_nonneg y) y5 2
      linarith only [this, L0]
    have L2 := sq_nonneg L
    linarith only [RW, VW, eR, dV, m1, m2, q2, W0, x3, t, y2, y5, L0, L2]

/-- One binding at a time: unfolding `bnd` everywhere at once takes gigabytes here. -/
theorem bnd_one {α β : Type} (x : α) (F : α → β) : GammaInc.F64.bnd x F = F x := rfl

theorem logRT_eq (f : Bool) (T : Tabs) (E El p q vh vl : Binary64) :
    logRT f T E El p q vh vl = lrE f T E El p q (vh * rSc (rTi vh)) (rLo (rTi vh) vl) (rOf (rTi vh)) := by
  have t1 : ∀ a b, (t2sP a b).1 = (t2s a b).1 := fun _ _ => rfl
  have t2 : ∀ a b, (t2sP a b).2.1 = (t2s a b).2 := fun _ _ => rfl
  delta logRT
  iterate 12 refine (bnd_one _ _).trans ?_
  rewrite [t1, t2]
  unfold lrE rTi rSc rLo rOf
  with_reducible rfl

/-- **The residual** of the value `vh + vl` for the factor `p + q` and the exponent `E + El`. -/
theorem logRT_near (f : Bool) {T : Tabs} (h : T.LogOk) {E El p q vh vl : Binary64} (fE : Fin64 E) (fEl : Fin64 El) (fp : Fin64 p) (fq : Fin64 q) (fh : Fin64 vh) (fl : Fin64 vl)
    (hpq : |val q| ≤ |val p|) (F0 : 1 / 2 ^ 480 ≤ val p + val q) (F1 : val p + val q ≤ 8) (P1 : |val p| ≤ 2 ^ 100) (v0 : 1 / 2 ^ 1074 ≤ val vh) (v1 : val vh ≤ 4)
    (vl1 : |val vl| ≤ 101 / 100 / 2 ^ 53 * val vh) (vl0 : val vh < 1 / 2 ^ 460 → val vl = 0) (E1 : |val E| ≤ 2 ^ 12) (El1 : |val El| ≤ 1) {L : ℝ}
    (hL : L = Real.log ((val vh + val vl) / (val p + val q))) :
    Fin64 (logRT f T E El p q vh vl) ∧ |L| ≤ 801 ∧
      |val (logRT f T E El p q vh vl) - (val E + val El + L)| ≤ 11 / 10 / 2 ^ 68 + 102 / 100 / 2 ^ 53 * |val E + val El + L| + 4 / 2 ^ 53 * |val El| ∧
      (|L| ≤ 1 / 8 → |val (logRT f T E El p q vh vl) - (val E + val El + L)| ≤
        103 / 100 / 2 ^ 62 * L ^ 2 + 1 / 2 ^ 96 * |L| + 1 / 2 ^ 98 + 102 / 100 / 2 ^ 53 * |val E + val El + L| + 4 / 2 ^ 53 * |val El|) := by
  obtain ⟨n, n1, eo, fs, es, s0, s1, hc⟩ := scale_up fh v0 v1
  have hw : Fin64 (rLo (rTi vh) vl) ∧ val (rLo (rTi vh) vl) = val vl * 2 ^ n := by
    rcases hc with ⟨c, d⟩ | ⟨c, d⟩
    · rw [c, vl0 d, zero_mul]; exact c0
    · rw [c, d, pow_zero, mul_one]; exact ⟨fl, rfl⟩
  rw [logRT_eq, eo]
  exact lrE_near f h fE fEl fp fq hpq F0 F1 P1 v0 vl1 E1 El1 hL n1 fs hw.1 es hw.2 s0 s1

end Mathri.Special.GammaIncInv.F64
