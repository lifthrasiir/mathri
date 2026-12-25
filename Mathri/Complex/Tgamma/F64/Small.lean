/-
The arm of the binary64 `ctgamma` right of 1/2 and near 0 (`small_close`), and what the arm left of it
shares with it: the exponent (`expo_small`), the products and the exponential (`small_rl`).
-/
module

public import Mathri.Complex.Tgamma.F64.Large
public import Mathri.Complex.Tgamma.F64.Quo
import Mathri.Complex.Tgamma.F64.Const
import Mathri.Complex.Tgamma.Trans
import Mathri.Complex.Tgamma.Kappa
import Mathri.F64.Bits
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (halfSub CLogSpec64)

set_option exponentiation.threshold 2000

/-! ## The box -/

/-- `w` right of 1/2 near 0. -/
structure Box (w : ℂ) : Prop where
  lo : 1 / 2 ≤ w.re
  hi : w.re ≤ 12
  im : |w.im| ≤ 12

section

variable {w : ℂ} (h : Box w)

include h

theorem Box.norm : ‖w‖ ≤ 17 := by
  refine norm_le_of_sq (by norm_num) ?_
  have a := mul_self_le_mul_self (abs_nonneg _) h.im
  rw [abs_mul_abs_self] at a
  have b := mul_self_le_mul_self (by linarith only [h.lo] : 0 ≤ w.re) h.hi
  linarith only [a, b]

omit h in
theorem Box.shift_re (w : ℂ) : (w + 12).re = w.re + 12 ∧ (w + 12).im = w.im := by
  constructor
  · rw [Complex.add_re]; rfl
  · rw [Complex.add_im]; exact add_zero _

theorem Box.shift : 12 ≤ ‖w + 12‖ ∧ ‖w + 12‖ ≤ 27 := by
  obtain ⟨e1, e2⟩ := Box.shift_re w
  constructor
  · have := (le_abs_self _).trans (Complex.abs_re_le_norm (w + 12))
    rw [e1] at this; linarith only [this, h.lo]
  · refine norm_le_of_sq (by norm_num) ?_
    rw [e1, e2]
    have a := mul_self_le_mul_self (abs_nonneg _) h.im
    rw [abs_mul_abs_self] at a
    have b := mul_self_le_mul_self (by linarith only [h.lo] : 0 ≤ w.re + 12)
      (by linarith only [h.hi] : w.re + 12 ≤ 24)
    linarith only [a, b]

/-- `|log(w + 12)| ≤ 3.4`. -/
theorem Box.log : ‖Complex.log (w + 12)‖ ≤ 34 / 10 := by
  obtain ⟨e1, e2⟩ := Box.shift_re w
  obtain ⟨n1, n2⟩ := h.shift
  have r0 : 0 < (w + 12).re := by rw [e1]; linarith only [h.lo]
  have a1 : Real.log ‖w + 12‖ ≤ 33 / 10 := by
    have := Real.log_le_log (by linarith only [n1]) n2
    have k := Real.log_le_log (by norm_num) (show (27 : ℝ) ^ 25 ≤ 2 ^ 119 by norm_num)
    rw [Real.log_pow, Real.log_pow] at k
    push_cast at k
    linarith only [this, k, Real.log_two_lt_d9]
  have a0 : 0 ≤ Real.log ‖w + 12‖ := Real.log_nonneg (by linarith only [n1])
  have b : |Complex.arg (w + 12)| ≤ 786 / 1000 := by
    have lt := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl r0))
    have e := Real.arctan_tan (by linarith only [lt.1]) lt.2
    rw [Complex.tan_arg] at e
    have k : |(w + 12).im / (w + 12).re| ≤ 1 := by
      rw [abs_div, abs_of_pos r0, div_le_one r0, e1, e2]; linarith only [h.im, h.lo]
    have p := Real.pi_lt_d4
    have m1 := Real.arctan_mono (abs_le.1 k).2
    have m2 := Real.arctan_mono (abs_le.1 k).1
    rw [Real.arctan_one] at m1
    rw [Real.arctan_neg, Real.arctan_one] at m2
    rw [← e, abs_le]
    constructor <;> linarith only [m1, m2, p]
  refine norm_le_of_sq (by norm_num) ?_
  rw [Complex.log_re, Complex.log_im]
  have s1 := mul_self_le_mul_self a0 a1
  have s2 := mul_self_le_mul_self (abs_nonneg _) b
  rw [abs_mul_abs_self] at s2
  norm_num at s1 s2 ⊢
  linarith only [s1, s2]

theorem Box.shiftE_le : ‖shiftE w‖ ≤ 76 + ‖stirP (w + 12)‖ := by
  have a1 := norm_add_le ((w - 1 / 2) * Complex.log (w + 12) - w) (stirP (w + 12))
  have a2 := norm_sub_le ((w - 1 / 2) * Complex.log (w + 12)) w
  rw [norm_mul] at a2
  have a3 := mul_le_mul ((sub_half_le h.lo).trans h.norm) h.log (norm_nonneg _) (by norm_num)
  unfold shiftE
  linarith only [a1, a2, a3, h.norm]

theorem Box.prod_12 : 1 / 2 ^ 12 ≤ ‖prod12 w‖ ∧ ‖prod12 w‖ ≤ 2 ^ 150 := by
  have key : ∀ {l : List ℝ} {p : ℂ}, (∀ n ∈ l, 0 ≤ n ∧ n ≤ 11) →
      (1 / 2) ^ l.length * ‖p‖ ≤ ‖prodC w l p‖ ∧ ‖prodC w l p‖ ≤ 28 ^ l.length * ‖p‖ := by
    intro l
    induction l with
    | nil => intro p _; simp [prodC]
    | cons n l ih =>
      intro p hl
      obtain ⟨n0, n1⟩ := hl n (.head _)
      obtain ⟨i1, i2⟩ := ih (p := p * (w + n)) (fun m hm => hl m (.tail _ hm))
      have u : ‖w + n‖ ≤ 28 := by
        have := norm_add_le w n
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg n0] at this
        linarith only [this, h.norm, n1]
      have l0 : 1 / 2 ≤ ‖w + n‖ := by
        have := (le_abs_self _).trans (Complex.abs_re_le_norm (w + n))
        rw [Complex.add_re, Complex.ofReal_re] at this; linarith only [this, h.lo, n0]
      have p0 := norm_nonneg p
      rw [norm_mul] at i1 i2
      change _ ≤ ‖prodC w l (p * (w + n))‖ ∧ ‖prodC w l (p * (w + n))‖ ≤ _
      rw [List.length_cons, pow_succ, pow_succ]
      constructor
      · refine le_trans ?_ i1
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left l0 p0
      · refine i2.trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_comm (28 : ℝ)]; exact mul_le_mul_of_nonneg_left u p0
  obtain ⟨a, b⟩ := key (l := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]) (p := w)
    (by intro n hn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
        rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)
  have w0 := (le_abs_self _).trans (Complex.abs_re_le_norm w)
  constructor
  · refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (h.lo.trans w0) (by positivity)) a)
    norm_num
  · exact b.trans ((mul_le_mul_of_nonneg_left h.norm (by positivity)).trans (by norm_num))

theorem Box.prod_150 : 1 / 2 ^ 150 ≤ ‖prod12 w‖ ∧ ‖prod12 w‖ ≤ 2 ^ 150 :=
  ⟨le_trans (by norm_num) h.prod_12.1, h.prod_12.2⟩

theorem Box.pow_60 : 1 ≤ ‖(w + 12) ^ 12‖ ∧ ‖(w + 12) ^ 12‖ ≤ 2 ^ 60 := by
  obtain ⟨n1, n2⟩ := h.shift
  rw [norm_pow]
  exact ⟨one_le_pow₀ (by linarith only [n1]), (pow_le_pow_left₀ (norm_nonneg _) n2 12).trans (by norm_num)⟩

theorem Box.pow_150 : 1 / 2 ^ 150 ≤ ‖(w + 12) ^ 12‖ ∧ ‖(w + 12) ^ 12‖ ≤ 2 ^ 150 :=
  ⟨le_trans (by norm_num) h.pow_60.1, h.pow_60.2.trans (by norm_num)⟩

end

/-- The exponential of a moderate number is far from the ends of the range. -/
theorem exp_mod {t : ℂ} (h : ‖t‖ ≤ 100) : 1 / 2 ^ 150 ≤ ‖Complex.exp t‖ ∧ ‖Complex.exp t‖ ≤ 2 ^ 150 := by
  obtain ⟨a, b⟩ := abs_le.1 ((Complex.abs_re_le_norm t).trans h)
  have l := Real.log_two_gt_d9
  rw [Complex.norm_exp, ← Real.le_log_iff_exp_le (by positivity), ← Real.log_le_iff_le_exp (by positivity),
    one_div, Real.log_inv, Real.log_pow]
  push_cast
  constructor <;> linarith only [a, b, l]

theorem Mod.of {a : ℝ} (h : 1 / 2 ^ 150 ≤ a ∧ a ≤ 2 ^ 150) : Mod a :=
  ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans h.1,
    h.2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩

theorem Mod.of_150 {a b : ℝ} (ha : 1 / 2 ^ 150 ≤ a ∧ a ≤ 2 ^ 150) (hb : 1 / 2 ^ 150 ≤ b ∧ b ≤ 2 ^ 150) :
    Mod (a * b) := by
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) ha.1
  have b0 : 0 < b := lt_of_lt_of_le (by positivity) hb.1
  constructor
  · have := mul_le_mul ha.1 hb.1 (by positivity) a0.le
    refine le_trans ?_ this
    rw [one_div_mul_one_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  · have := mul_le_mul ha.2 hb.2 b0.le (by positivity)
    refine this.trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)

/-! ## The exponent -/

/-- The error of the exponent, in units of `2^-53`. -/
noncomputable def shiftErr (w : ℂ) : ℝ := 7524 / 100 * ‖w - 1 / 2‖ + 3001 / 1000 * ‖w‖ + 2 / 10

theorem shift_arg {u v : Binary64} {w : ℂ} (hw : Arg u v w) (hb : Box w) :
    Rl (u + d64 w12, v) (w + 12) (2001 / 1000) := by
  have h12 : Fin64 (d64 w12) ∧ val (d64 w12) = 12 := by
    have b := F64.of_decodes (w := w12) (q := 12) (by decide +kernel)
    exact ⟨b.1, b.2.trans (by norm_num)⟩
  have := hw.add (hb.hi.trans (by norm_num)) h12 (by norm_num) le_rfl
  rwa [show ((12 : ℝ) : ℂ) = 12 by norm_num] at this

theorem expo_small {lg : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    {A u v : Binary64} {w : ℂ} (hw : Arg u v w) (hb : Box w) (h0 : val v ≠ 0)
    (hA : Fin64 A ∧ |val A - (w.re - 1 / 2)| ≤ 1 / 2 ^ 53 * |w.re - 1 / 2|) :
    Fin2 (expoF lg A u v (u + d64 w12) (d64 0)) ∧
      ‖c64 (expoF lg A u v (u + d64 w12) (d64 0)) - shiftE w‖ ≤ 1 / 2 ^ 53 * shiftErr w := by
  obtain ⟨n1, n2⟩ := hb.shift
  have hV := shift_arg hw hb
  have hs : 0 < val (u + d64 w12) := by
    have a := (Complex.abs_re_le_norm (c64 (u + d64 w12, v) - (w + 12))).trans hV.2
    rw [Complex.sub_re, (Box.shift_re w).1] at a
    have b := (abs_le.1 a).1
    change _ ≤ val (u + d64 w12) - _ at b
    norm_num at b; linarith only [b, n2, hb.lo]
  obtain ⟨f, e⟩ := expo_near hl hw (hb.norm.trans (by norm_num)) h0 hA hV n1 (n2.trans (by norm_num))
    (by rw [(Box.shift_re _).1]; linarith only [hb.lo]) hs (hb.log.trans (by norm_num)) (c := d64 0)
    ⟨zero_ok.1, by rw [zero_ok.2, abs_zero]; norm_num⟩
  refine ⟨f, ?_⟩
  rw [zero_ok.2, Complex.ofReal_zero, zero_add, abs_zero] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have := mul_le_mul_of_nonneg_left hb.log (norm_nonneg (w - 1 / 2))
  unfold shiftErr
  linarith only [this, norm_nonneg (w - 1 / 2)]

theorem shiftErr_le {w : ℂ} (hb : Box w) : 0 ≤ shiftErr w ∧ shiftErr w ≤ 1400 := by
  unfold shiftErr
  have a := (sub_half_le hb.lo).trans hb.norm
  have b := hb.norm
  have c := norm_nonneg (w - 1 / 2)
  have d := norm_nonneg w
  constructor
  · linarith only [c, d]
  · linarith only [a, b]

/-- `2^-48 = 32·2^-53`. -/
theorem r32 {r : ℂ} (h : ‖r‖ ≤ 2 ^ (-48 : ℤ)) : ‖r‖ ≤ 32 * (1 / 2 ^ 53) := h.trans (by norm_num)

/-- `e^E` and `e^-E` as computed. -/
theorem exps_rl {lg ex : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    (he : ExpOk ex) {A u v : Binary64} {w : ℂ} (hw : Arg u v w) (hb : Box w) (h0 : val v ≠ 0)
    (hA : Fin64 A ∧ |val A - (w.re - 1 / 2)| ≤ 1 / 2 ^ 53 * |w.re - 1 / 2|) {r : ℂ} (hr : ‖r‖ ≤ 2 ^ (-48 : ℤ)) :
    ‖shiftE w + r‖ ≤ 100 ∧
    (Rl (ex (expoF lg A u v (u + d64 w12) (d64 0)).1 (expoF lg A u v (u + d64 w12) (d64 0)).2)
      (Complex.exp (shiftE w + r)) (shiftErr w + 481 / 10) ∧
    Rl (ex (-(expoF lg A u v (u + d64 w12) (d64 0)).1) (-(expoF lg A u v (u + d64 w12) (d64 0)).2))
      (Complex.exp (-(shiftE w + r))) (shiftErr w + 481 / 10)) := by
  obtain ⟨f, e⟩ := expo_small hl hw hb h0 hA
  generalize expoF lg A u v (u + d64 w12) (d64 0) = T at f e ⊢
  have r3 := r32 hr
  obtain ⟨s0, s1⟩ := shiftErr_le hb
  have st := (stir_near (shift_arg hw hb) hb.shift.1 (hb.shift.2.trans (by norm_num))).2.2
  have nE : ‖shiftE w + r‖ ≤ 100 := by
    have := norm_add_le (shiftE w) r
    norm_num at r3; linarith only [this, r3, hb.shiftE_le, st]
  have d : ‖c64 T - (shiftE w + r)‖ ≤ (shiftErr w + 32) * (1 / 2 ^ 53) := by
    have := norm_sub_le (c64 T - shiftE w) r
    rw [sub_sub] at this; linarith only [this, e, r3]
  have wide : ∀ {N : ℝ}, 1 / 2 ^ 150 ≤ N ∧ N ≤ 2 ^ 150 → Mid N := fun h =>
    pow_mid (a := 150) (b := 150) (by norm_num) (by norm_num) h.1 h.2
  obtain ⟨nf, ne⟩ := c64_neg f
  have big : shiftErr w + 32 ≤ 2 ^ 12 := by linarith only [s1]
  refine ⟨nE, (exp_rl (by linarith only [s0]) big d (wide (exp_mod nE)) (he _ _ f.1 f.2)).mono
    (by linarith only), (exp_rl (T := c64 (-T.1, -T.2)) (by linarith only [s0]) big ?_
      (wide (exp_mod (by rwa [norm_neg]))) (he _ _ nf.1 nf.2)).mono (by linarith only)⟩
  rw [ne, neg_sub_neg, norm_sub_rev]; exact d

theorem prod12_eq (w : ℂ) : prod12 w = ∏ j ∈ Finset.range 12, (w + j) := by
  unfold prod12
  simp only [prodC, Finset.prod_range_succ, Finset.prod_range_zero]
  push_cast
  ring

/-- **Right of 1/2, near 0.** -/
theorem small_close {lg ex : Binary64 → Binary64 → Binary64 × Binary64} (hl : CLogSpec64 false 1 lg 3)
    (he : ExpOk ex) {x y : Binary64} (hx : Fin64 x) (hy : Fin64 y) (h0 : val y ≠ 0) (h1 : 1 / 2 ≤ val x)
    (h2 : |val y| < 12) (h3 : val x < 12) :
    NClose64 (smallF lg ex x y) (Complex.Gamma (c64 (x, y))) (2 ^ (8 : ℤ) * (1 + kap (c64 (x, y)))) := by
  have hb : Box (c64 (x, y)) := ⟨h1, h3.le, h2.le⟩
  have h1' : (0 : ℂ).im ≠ val y := fun h => h0 h.symm
  obtain ⟨aw, aA⟩ := arg_right hx hy h1 (h3.le.trans (by norm_num))
  obtain ⟨r, hr, eq⟩ := gamma_shift (w := c64 (x, y)) h1
  obtain ⟨nE, e1, -⟩ := exps_rl hl he aw hb h0 aA hr
  obtain ⟨s0, s1⟩ := shiftErr_le hb
  have p12 := pow12_rl (shift_arg aw hb) (by linarith only [hb.shift.1]) (hb.shift.2.trans (by norm_num))
  have ex150 := exp_mod nE
  have mn := Mod.of_150 hb.pow_150 ex150
  have n1 := p12.mul e1 (by norm_num) (by linarith only [s0]) (by norm_num) (by linarith only [s1])
    (pow_mid (a := 400) (b := 400) (by norm_num) (by norm_num) mn.1 mn.2)
    (l := shiftErr (c64 (x, y)) + 1023 / 10) (by linarith only)
  rw [← norm_mul] at mn
  obtain ⟨c1, c2, c3, c4⟩ := c_ok
  have g := div_rl n1 (prod_rl aw (hb.norm.trans (by norm_num))) (by linarith only [s0]) (by norm_num)
    (by linarith only [s1]) (by norm_num) mn (.of hb.prod_150) ⟨c1, c2⟩
    (le_trans (by norm_num) c3) (c4.trans (by norm_num))
  have ev : (c64 (x, y) + 12) ^ 12 * Complex.exp (shiftE (c64 (x, y)) + r) / prod12 (c64 (x, y)) * shiftC =
      Complex.Gamma (c64 (x, y)) := by
    have p0 : prod12 (c64 (x, y)) ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hb.prod_150.1)
    rw [← prod12_eq] at eq
    rw [div_mul_eq_mul_div, div_eq_iff p0, eq]; ring
  rw [ev] at g
  refine g.nclose (by linarith only [s0]) ?_
  have k := norm_le_one (z := c64 (x, y)) (by
    intro h; exact h1' (congrArg Complex.im h).symm)
  change _ ≤ 1 + kap _ at k
  have a := sub_half_le hb.lo
  have k0 : 0 ≤ kap (c64 (x, y)) := by unfold kap; positivity
  unfold shiftErr
  norm_num
  linarith only [k, a, k0]

end Mathri.Complex.Tgamma.F64
