/-
The residual for `a < 2^-40`, `x ≤ 1`, from `n_real` and `ds_ok`: its rounding (`nR_ok`), and what it is good for (`n_good`): where `Q > 2^-18` only its sign.
-/
module

public import Mathri.Special.GammaIncInv.F64.SmN
import Mathri.F64.TwoSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

set_option exponentiation.threshold 2000

private theorem am {x y A B : ℝ} (h : |x| ≤ A) (k : |y| ≤ B) : |x * y| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)

/-- `R1` of the program. -/
def nRT (E El qh ql m1 m2 : Binary64) : Binary64 :=
  (t2s E (-(t2s qh m1).1)).1 + ((t2s E (-(t2s qh m1).1)).2 + (El + dsN (t2s qh m1).1 (t2s qh m1).2 m1 m2 ql))

theorem nR_ok {E El qh ql m1 m2 : Binary64} {S a : ℝ} (fE : Fin64 E) (fl : Fin64 El) (f0 : Fin64 qh) (fq : Fin64 ql) (g1 : Fin64 m1) (g2 : Fin64 m2) (S1 : S ≤ 11 / 10) (aS : a ≤ S) (a0 : 1 / 2 ^ 460 ≤ a) (a1 : a ≤ 1 / 2 ^ 40)
    (hE : |val E| ≤ 800 * a) (hl : |val El| ≤ 1 / 2 ^ 42 * a) (h0 : |val qh + val m1| ≤ 999 / 1000 * S) (h1 : |val qh| ≤ 2) (k1 : |val m1| ≤ 2 * a) (k2 : |val m2| ≤ 1 / 2 ^ 48 * a) (hq : |val ql| ≤ 1 / 2 ^ 52 * S) :
    ∃ n0 : ℝ, |n0 - (val qh + val m1)| ≤ 1 / 2 ^ 53 * S + 1 / 2 ^ 90 * a ∧ Fin64 (nRT E El qh ql m1 m2) ∧
      |val (nRT E El qh ql m1 m2) - (val E + val El - (val qh + val ql + (val m1 + val m2)) + nPol n0 (val m1))| ≤ 101 / 100 / 2 ^ 53 * |val (nRT E El qh ql m1 m2)| + 1 / 2 ^ 48 * S ^ 2 + 1 / 2 ^ 80 * S + 1 / 2 ^ 80 * a := by
  have ap : 0 < a := lt_of_lt_of_le (by positivity) a0
  have S0 : 0 ≤ S := by have := (abs_nonneg _).trans h0; linarith only [this]
  have t : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 * a := le_trans (by norm_num) (mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 200))
  have big : ∀ {z : ℝ}, |z| ≤ 100 → |z| ≤ 2 ^ 1000 := fun h => h.trans (by norm_num)
  have b9 : ∀ {z : ℝ}, |z| ≤ 100 → |z| ≤ 2 ^ 900 := fun h => h.trans (by norm_num)
  have a2 : a ≤ 1 / 1000000 := a1.trans (by norm_num)
  obtain ⟨n1, n2, n3, n4⟩ := t2s_spec f0 g1 (b9 (h1.trans (by norm_num))) (b9 (k1.trans (by linarith only [a2])))
  have e1 := rerr (val qh + val m1)
  rw [← n3] at e1
  have e1' : |val (t2s qh m1).1 - (val qh + val m1)| ≤ 1 / 2 ^ 53 * S + 1 / 2 ^ 90 * a := by norm_num at *; linarith only [e1, h0, t, ap, S0]
  have N1 : |val (t2s qh m1).2| ≤ 1 / 2 ^ 53 * (999 / 1000 * S) + 1 / 2 ^ 200 * a := by
    rw [show val (t2s qh m1).2 = -(val (t2s qh m1).1 - (val qh + val m1)) by linarith only [n4], abs_neg]
    norm_num at *; linarith only [e1, h0, t]
  have N2 : |val (t2s qh m1).1| ≤ S := by
    have := abs_add_le (val (t2s qh m1).1 - (val qh + val m1)) (val qh + val m1); rw [sub_add_cancel] at this
    norm_num at *; linarith only [this, e1, h0, t, aS, S0]
  obtain ⟨fd, dd⟩ := ds_ok n1 n2 g1 g2 fq S1 a0 a1 N2 (N1.trans (by norm_num; linarith only [aS, S0])) k1 k2 hq
  refine ⟨val (t2s qh m1).1, e1', ?_⟩
  unfold nRT
  generalize dsN (t2s qh m1).1 (t2s qh m1).2 m1 m2 ql = ds at *
  generalize (t2s qh m1).1 = n0 at *
  generalize (t2s qh m1).2 = nl at *
  have vn := val_neg n1
  have bE : |val E| ≤ 1 / 1000 := hE.trans (by linarith only [a2])
  obtain ⟨t1, t2, t3, t4⟩ := t2s_spec fE (neg_fin n1) (b9 (bE.trans (by norm_num))) (b9 (by rw [vn, abs_neg]; linarith only [N2, S1]))
  have e2 := rerr (val E + val (-n0))
  rw [← t3] at e2
  rw [vn] at t4 e2
  have b0 := (abs_add_le (val E) (-val n0)).trans (add_le_add bE ((abs_neg _).le.trans N2))
  generalize (t2s E (-n0)).1 = T0 at *
  generalize (t2s E (-n0)).2 = T1 at *
  have c1 : |val T1| ≤ 1 / 2 ^ 53 * (801 * a + S) := by
    have k := (abs_add_le (val E) (-val n0)).trans (add_le_add hE ((abs_neg _).le.trans N2))
    rw [show val T1 = -(val T0 - (val E + -val n0)) by linarith only [t4], abs_neg]
    norm_num at *; linarith only [e2, k, t, ap]
  have c0 : |val T0| ≤ 12 / 10 := by
    have := abs_add_le (val T0 - (val E + -val n0)) (val E + -val n0); rw [sub_add_cancel] at this
    norm_num at *; linarith only [this, e2, b0, S1, t, a2]
  -- the size of `ds`
  have S2 : S ^ 2 ≤ 11 / 10 * S := by rw [sq]; exact mul_le_mul_of_nonneg_right S1 S0
  have SS0 := sq_nonneg S
  have cm : |1 - val m1| ≤ 1001 / 1000 := by rw [abs_le] at k1 ⊢; constructor <;> linarith only [k1.1, k1.2, a2]
  have pp := am N2 cm
  have q2 := am pp pp
  have q3 := am q2 pp
  have q1 := am N2 k1
  have aSS : a * S ≤ 1 / 2 ^ 40 * S := mul_le_mul_of_nonneg_right a1 S0
  have S3 : S ^ 3 ≤ 11 / 10 * S ^ 2 := by rw [pow_succ', ]; exact mul_le_mul_of_nonneg_right S1 SS0
  have nP : |nPol (val n0) (val m1)| ≤ 1 * S ^ 2 + 1 / 2 ^ 38 * S := by
    have := abs_add_three (val n0 * val m1) (-(val n0 * (1 - val m1) * (val n0 * (1 - val m1)) / 2)) (-(val n0 * (1 - val m1) * (val n0 * (1 - val m1)) * (val n0 * (1 - val m1)) / 3))
    rw [abs_neg, abs_neg, abs_div, abs_div, show val n0 * val m1 + -(val n0 * (1 - val m1) * (val n0 * (1 - val m1)) / 2) + -(val n0 * (1 - val m1) * (val n0 * (1 - val m1)) * (val n0 * (1 - val m1)) / 3) = nPol (val n0) (val m1) by unfold nPol; ring] at this
    norm_num at this q1 q2 q3 aSS ⊢; linarith only [this, q1, q2, q3, aSS, S3, S0, SS0]
  have r3 := (abs_add_three (val nl) (val ql) (val m2)).trans (add_le_add (add_le_add N1 hq) k2)
  have D : |val ds| ≤ 101 / 100 * S ^ 2 + 1 / 2 ^ 37 * S + 1 / 2 ^ 47 * a := by
    have := abs_add_three (val ds - (nPol (val n0) (val m1) - (val nl + val ql + val m2))) (nPol (val n0) (val m1)) (-(val nl + val ql + val m2))
    rw [abs_neg, show val ds - (nPol (val n0) (val m1) - (val nl + val ql + val m2)) + nPol (val n0) (val m1) + -(val nl + val ql + val m2) = val ds by ring] at this
    norm_num at *; linarith only [this, dd, nP, r3, S0, SS0, ap]
  have d1 := (abs_add_le (val El) (val ds)).trans (add_le_add hl D)
  obtain ⟨f1, -, l1⟩ := op_add fl fd (big (d1.trans (by norm_num; linarith only [S1, S2, a2, S0])))
  generalize El + ds = s1 at *
  have d2 : |val s1| ≤ 102 / 100 * S ^ 2 + 1 / 2 ^ 36 * S + 1 / 2 ^ 41 * a := by
    have := abs_add_le (val s1 - (val El + val ds)) (val El + val ds); rw [sub_add_cancel] at this
    norm_num at *; linarith only [this, l1, d1, S0, SS0, ap, t]
  have d3 := (abs_add_le (val T1) (val s1)).trans (add_le_add c1 d2)
  obtain ⟨f2, -, l2⟩ := op_add t2 f1 (big (d3.trans (by norm_num; linarith only [S1, S2, a2, S0])))
  generalize T1 + s1 = s2 at *
  have d4 : |val s2| ≤ 3 := by
    have := abs_add_le (val s2 - (val T1 + val s1)) (val T1 + val s1); rw [sub_add_cancel] at this
    norm_num at *; linarith only [this, l2, d3, S0, S1, S2, SS0, a2, t]
  obtain ⟨f3, -, l3⟩ := op_add t1 f2 (big ((abs_add_le _ _).trans ((add_le_add c0 d4).trans (by norm_num))))
  refine ⟨f3, ?_⟩
  generalize T0 + s2 = R at *
  have l4 : |val R - (val T0 + val s2)| ≤ 101 / 100 / 2 ^ 53 * |val R| + 1 / 2 ^ 199 * a := by
    have := abs_add_le (-(val R - (val T0 + val s2))) (val R); rw [abs_neg, neg_sub, sub_add_cancel] at this
    norm_num at *; linarith only [this, l3, t, ap, abs_nonneg (val R)]
  have u1 := abs_add_three (val R - (val T0 + val s2)) (val s2 - (val T1 + val s1)) (val s1 - (val El + val ds))
  have u2 := abs_add_le (val R - (val T0 + val s2) + (val s2 - (val T1 + val s1)) + (val s1 - (val El + val ds))) (val ds - (nPol (val n0) (val m1) - (val nl + val ql + val m2)))
  rw [show val R - (val T0 + val s2) + (val s2 - (val T1 + val s1)) + (val s1 - (val El + val ds)) + (val ds - (nPol (val n0) (val m1) - (val nl + val ql + val m2))) =
    val R - (val E + val El - (val qh + val ql + (val m1 + val m2)) + nPol (val n0) (val m1)) by linear_combination (-1 : ℝ) * t4 + (1 : ℝ) * n4] at u2
  norm_num at *
  linarith only [u1, u2, l4, l2, l1, dd, d1, d3, S0, SS0, ap, t]

/-- The polynomial at the program's `n0` and `m1`. -/
private theorem small_err {a Q m mh n0 qh : ℝ} (ap : 0 < a) (a1 : a ≤ 1 / 2 ^ 40) (Q0 : 0 < Q) (c : Q ≤ 1 / 2 ^ 18) (hm : |m| ≤ 1003 / 1000 * a) (hm' : |mh - m| ≤ 1 / 2 ^ 48 * a)
    (hn : |n0 - (qh + mh)| ≤ 1 / 2 ^ 53 * (1002 / 1000 * Q + 2 * a) + 1 / 2 ^ 90 * a) (qh1 : |qh - Q| ≤ 103 / 100 / 2 ^ 53 * Q) :
    |nPol n0 mh - nPol (Q + m) m| ≤ 1 / 2 ^ 66 * Q + 1 / 2 ^ 60 * a := by
  have d : |n0 - (Q + m)| ≤ 1 / 2 ^ 51 * Q + 1 / 2 ^ 47 * a := by
    have := abs_add_three (n0 - (qh + mh)) (qh - Q) (mh - m)
    rw [show n0 - (qh + mh) + (qh - Q) + (mh - m) = n0 - (Q + m) by ring] at this
    norm_num at *; linarith only [this, hn, qh1, hm', Q0, ap]
  have n1 : |Q + m| ≤ 1 / 2 ^ 17 := by
    have := abs_add_le Q m; rw [abs_of_pos Q0] at this; norm_num at *; linarith only [this, hm, c, a1]
  have n2 : |n0| ≤ 1 / 2 ^ 16 := by
    have := abs_add_le (n0 - (Q + m)) (Q + m); rw [sub_add_cancel] at this; norm_num at *; linarith only [this, d, n1, c, a1]
  have m2 : |mh| ≤ 2 * a := by
    have := abs_add_le (mh - m) m; rw [sub_add_cancel] at this; norm_num at *; linarith only [this, hm, hm', ap]
  refine (npol_step (n1.trans (by norm_num)) n2 le_rfl (hm.trans (by linarith only [ap])) m2 a1 d (hm'.trans (by norm_num; linarith only [ap]))).trans ?_
  norm_num; linarith only [Q0, ap]

/-- The polynomial where `Q` is not small. -/
private theorem far_val {a Q mh n0 qh : ℝ} (a1 : a ≤ 1 / 2 ^ 40) (Q1 : Q < 1) (c : 1 / 2 ^ 18 < Q) (m1 : |mh| ≤ 1002 / 1000 * a)
    (hn : |n0 - (qh + mh)| ≤ 1 / 2 ^ 53 * (1002 / 1000 * Q + 2 * a) + 1 / 2 ^ 90 * a) (qh1 : |qh - Q| ≤ 103 / 100 / 2 ^ 53 * Q) :
    -2 ≤ nPol n0 mh ∧ nPol n0 mh ≤ 1 / 2 ^ 38 := by
  have n1 : 0 ≤ n0 ∧ n0 ≤ 101 / 100 := by
    rw [abs_le] at m1 hn qh1; norm_num at m1 hn qh1 c a1
    exact ⟨by linarith only [m1.1, hn.1, qh1.1, c, a1, Q1], by linarith only [m1.2, hn.2, qh1.2, c, a1, Q1]⟩
  have m2 : |mh| ≤ 1 / 2 ^ 39 := m1.trans (by norm_num at a1 ⊢; linarith only [a1])
  have k1 := am (abs_le.2 ⟨by linarith only [n1.1], n1.2⟩ : |n0| ≤ 101 / 100) m2
  rw [abs_le] at k1 m2
  norm_num at k1 m2
  have p0 : 0 ≤ n0 * (1 - mh) := mul_nonneg n1.1 (by linarith only [m2.2])
  have p1 : n0 * (1 - mh) ≤ 102 / 100 := by linarith only [k1.1, n1.2]
  unfold nPol
  generalize n0 * (1 - mh) = p at *
  have q2 := pow_le_pow_left₀ p0 p1 2
  have q3 := pow_le_pow_left₀ p0 p1 3
  have r2 := pow_nonneg p0 2
  have r3 := pow_nonneg p0 3
  norm_num at q2 q3 ⊢
  exact ⟨by linarith only [k1.1, q2, q3], by linarith only [k1.2, r2, r3]⟩

/-- **The residual for `x ≤ 1`, `a ≤ 2^-40`**; `q` is the value of `Q`. -/
theorem n_good (f : Bool) {K : Ker64} (hK : ChKerGood K) {a ia sa x E El qh ql : Binary64} {rr : BitVec 32} {v : ℝ} (fa : Fin64 a) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a ≤ 1 / 2 ^ 40) (fx : Fin64 x)
    (x0 : 1 / 2 ^ 1090 ≤ val x) (x1 : val x ≤ 1) (HE : ENear E El (-(val a * Real.log (val x)))) (HA : |val E + val El - -(val a * Real.log (val x))| ≤ 1 / 2 ^ 57 * val a)
    (f0 : Fin64 qh) (fq : Fin64 ql) (q0 : 0 < val qh) (l1 : |val ql| ≤ 101 / 100 / 2 ^ 53 * val qh) (v0 : 0 < v) (v1 : v < 1) (hv : |Real.log ((val qh + val ql) / (1 - v))| ≤ 1 / 2 ^ 66) :
    let g := slopeT f K a ia sa x ((onePair (mS f a x).1 (mS f a x).2).1 + (onePair (mS f a x).1 (mS f a x).2).2) rr true false
    RGood false (val a) (val x) v (nRT E El qh ql (mS f a x).1 (mS f a x).2) g ∨ RFar false (val a) (val x) v (nRT E El qh ql (mS f a x).1 (mS f a x).2) g := by
  intro g
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have a2 : val a ≤ 1 := a1.trans (by norm_num)
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  obtain ⟨S1, X2, S2, gf, ge⟩ := p_slope f hK (ia := ia) (sa := sa) (rr := rr) fa a0 a2 fx xp x1
  change Fin64 g at gf
  change |val g - _| ≤ _ at ge
  clear_value g
  obtain ⟨g1, g2, m1, m2, -, h, h0, h3, e, -, b2⟩ := mS_ok f fa fx a0 a2 xp x1
  have b2 := b2 (a1.trans (by norm_num))
  obtain ⟨-, M0, M1, -, -, -⟩ := MS_facts ap a2 xp x1
  generalize (mS f a x).1 = mh at *
  generalize (mS f a x).2 = ml at *
  -- the exponent
  have L2 : -Real.log (val x) ≤ 756 := by
    have h := Real.log_le_log (by positivity) x0
    rw [one_div, Real.log_inv, Real.log_pow] at h
    push_cast at h; linarith only [h, Real.log_two_lt_d9]
  have L0 : 0 ≤ -Real.log (val x) := neg_nonneg.2 (Real.log_nonpos xp.le x1)
  have eW : -(val a * Real.log (val x)) = val a * -Real.log (val x) := by ring
  have W0 : 0 ≤ -(val a * Real.log (val x)) := by rw [eW]; exact mul_nonneg ap.le L0
  have W1 : -(val a * Real.log (val x)) ≤ 756 * val a := by have k := mul_le_mul_of_nonneg_left L2 ap.le; rw [eW]; linarith only [k]
  have ev : resL false (val a) (val x) v = -(val a * Real.log (val x)) + Real.log (1 - (1 - v)) - Real.log (1 + (MS (val a) (val x) - 1)) := by
    unfold resL pqR
    simp only [Bool.false_eq_true, ite_false]
    rw [Real.log_div v0.ne' (igamma_pos ap xp).ne', add_sub_cancel, sub_sub_cancel]
    unfold MS
    rw [Real.log_mul (Real.exp_pos _).ne' (igamma_pos ap xp).ne', Real.log_exp]; ring
  have hE2 := HE.hi
  have hl2 := HE.lo
  obtain ⟨fE, fl⟩ := And.intro HE.fE HE.fl
  clear HE eW L0 L2
  generalize -(val a * Real.log (val x)) = W at *
  generalize hL : resL false (val a) (val x) v = L at *
  generalize hG : |slp false (val a) (val x)| = G at *
  generalize hex : Real.exp (-val x) = ex at *
  -- `Q`
  have Q0 : 0 < 1 - v := by linarith only [v1]
  have qp : 0 < val qh + val ql := by have := (abs_le.1 l1).1; norm_num at this; linarith only [this, q0]
  have hq : |val qh + val ql - (1 - v)| ≤ 1 / 2 ^ 65 * (1 - v) := by
    have k := Real.abs_exp_sub_one_le (hv.trans (by norm_num))
    rw [Real.exp_log (div_pos qp Q0), div_sub_one Q0.ne', abs_div, abs_of_pos Q0, div_le_iff₀ Q0] at k
    have := mul_le_mul_of_nonneg_right hv Q0.le
    refine k.trans ?_
    norm_num at this ⊢; linarith only [this]
  have Q1 : 1 - v < 1 := by linarith only [v0]
  generalize 1 - v = Q at *
  -- `m`
  have hm : |MS (val a) (val x) - 1| ≤ 1003 / 1000 * val a ∧ |val mh - (MS (val a) (val x) - 1)| ≤ 1 / 2 ^ 48 * val a := by
    have k : (h + 635 / 10000) / 2 ^ 53 * val a ≤ 4 / 2 ^ 53 * val a := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith only [h3]) (by positivity)) ap.le
    have e' := e.trans k
    rw [abs_le] at e' m1 m2 ⊢
    norm_num at e' m1 m2
    rw [abs_le]
    exact ⟨⟨by linarith only [e'.2, m1.1, m2.1, ap], by linarith only [e'.1, m1.2, m2.2, ap]⟩, ⟨by norm_num; linarith only [e'.1, m2.2, ap], by norm_num; linarith only [e'.2, m2.1, ap]⟩⟩
  obtain ⟨hm, hm'⟩ := hm
  have hM : |val mh + val ml - (MS (val a) (val x) - 1)| ≤ (h + 635 / 10000) / 2 ^ 53 * val a := by rw [show val mh + val ml - (MS (val a) (val x) - 1) = 1 + (val mh + val ml) - MS (val a) (val x) by ring]; exact e
  have lM : -Real.log (1 + (MS (val a) (val x) - 1)) ≤ 1005 / 1000 * val a := by
    have M' : 0 < 1 + (MS (val a) (val x) - 1) := by linarith only [M0]
    have k := Real.one_sub_inv_le_log_of_pos M'
    have : (1 + (MS (val a) (val x) - 1))⁻¹ ≤ 1 + 1005 / 1000 * val a := by
      rw [← one_div, div_le_iff₀ M']
      have h1 := (abs_le.1 hm).1
      norm_num at a1
      have k1 := mul_nonneg ap.le (by linarith only [a1] : 0 ≤ 1 / 1000 - 1004 / 1000 * val a)
      have k2 := mul_le_mul_of_nonneg_left h1 (by linarith only [ap] : 0 ≤ 1 + 1005 / 1000 * val a)
      linarith only [h1, k1, k2, ap, mul_pos ap ap]
    linarith only [k, this]
  clear e M0 M1
  generalize MS (val a) (val x) - 1 = m at *
  have lQ : Real.log (1 - Q) ≤ -Q := by have := Real.log_le_sub_one_of_pos (by linarith only [Q1] : 0 < 1 - Q); linarith only [this]
  -- the rounding
  have aa : val a ≤ 1 / 1000000 := a1.trans (by norm_num)
  have qh1 : |val qh - Q| ≤ 103 / 100 / 2 ^ 53 * Q := by
    rw [abs_le] at l1 hq ⊢; norm_num at l1 hq ⊢; constructor <;> linarith only [l1.1, l1.2, hq.1, hq.2, Q0]
  have qh2 : val qh ≤ 10001 / 10000 * Q := by have := (abs_le.1 qh1).2; norm_num at this; linarith only [this, Q0]
  obtain ⟨n0, hn, fR, hR⟩ := nR_ok (S := 1002 / 1000 * Q + 2 * val a) (a := val a) fE fl f0 fq g1 g2 (by linarith only [Q1, aa]) (by linarith only [Q0, ap]) a0 a1
    (by have := abs_add_le (val E - W) W
        rw [sub_add_cancel, abs_of_nonneg W0] at this
        norm_num at hE2; linarith only [this, hE2, W0, W1, ap])
    (hl2.trans (by norm_num; linarith only [W1, ap]))
    (by have := abs_add_le (val qh) (val mh)
        rw [abs_of_pos q0] at this; linarith only [this, m1, qh2, Q0, ap])
    (by rw [abs_of_pos q0]; linarith only [qh2, Q1]) (by linarith only [m1, ap]) (m2.trans (by norm_num; linarith only [ap])) (l1.trans (by norm_num; linarith only [qh2, Q0, ap]))
  generalize nRT E El qh ql mh ml = R at *
  have G0 : 0 < G := lt_of_lt_of_le (mul_pos ap (by linarith only [X2])) S1
  rcases le_or_gt Q (1 / 2 ^ 18) with c | c
  · left
    have D := small_err ap a1 Q0 c hm hm' hn qh1
    have Lq : Q ≤ |L| + 758 * val a := by have := neg_le_abs L; linarith only [this, ev, lQ, lM, W1, ap]
    have Q4 : 101 / 100 * Q ^ 4 ≤ 1 / 2 ^ 53 * |L| + 1 / 2 ^ 70 * val a := by
      have Q3 : Q ^ 3 ≤ (1 / 2 ^ 18) ^ 3 := pow_le_pow_left₀ Q0.le c 3
      rcases le_total Q (3000 * val a) with k | k
      · have k1 : Q ^ 3 ≤ (3000 / 2 ^ 40) ^ 3 := pow_le_pow_left₀ Q0.le (k.trans (by linarith only [a1])) 3
        have k2 := mul_le_mul k1 k Q0.le (by positivity)
        rw [show Q ^ 4 = Q ^ 3 * Q by ring]
        norm_num at k2 ⊢; linarith only [k2, abs_nonneg L, ap]
      · have k2 := mul_le_mul_of_nonneg_right Q3 Q0.le
        rw [show Q ^ 4 = Q ^ 3 * Q by ring]
        norm_num at k2 ⊢; linarith only [k2, abs_nonneg L, ap, Lq, k]
    have b3 : 1001 / 1000 * (h + 725 / 10000) ≤ 6 / 5 * ex := by
      have k := mul_le_mul_of_nonneg_right b2 (by linarith only [X2] : 0 ≤ ex)
      rw [mul_assoc, ← hex, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, hex] at k; exact k
    have b4 : (h + 725 / 10000) / 2 ^ 53 * val a ≤ 6 / 5 / 2 ^ 53 * G := by
      have k := mul_le_mul_of_nonneg_right (by linarith only [b3, h0] : h + 725 / 10000 ≤ 6 / 5 * ex) (by positivity : 0 ≤ 1 / 2 ^ 53 * val a)
      norm_num at k ⊢; linarith only [k, S1]
    have aG : val a ≤ 100 / 36 * G := by have := mul_le_mul_of_nonneg_left X2 ap.le; linarith only [this, S1]
    have key : |val R - L| ≤ 286 / 100 / 2 ^ 53 * G + 1 / 2 ^ 51 * |L| := by
      have t1 := abs_add_three (val R - (val E + val El - (val qh + val ql + (val mh + val ml)) + nPol n0 (val mh))) (val E + val El - W) (-(val qh + val ql - Q))
      have t2 := abs_add_three (-(val mh + val ml - m)) (nPol n0 (val mh) - nPol (Q + m) m) (-(Q + m) + nPol (Q + m) m - (Real.log (1 - Q) - Real.log (1 + m)))
      have t3 := (abs_add_le _ _).trans (add_le_add t1 t2)
      rw [show val R - (val E + val El - (val qh + val ql + (val mh + val ml)) + nPol n0 (val mh)) + (val E + val El - W) + -(val qh + val ql - Q) +
        (-(val mh + val ml - m) + (nPol n0 (val mh) - nPol (Q + m) m) + (-(Q + m) + nPol (Q + m) m - (Real.log (1 - Q) - Real.log (1 + m)))) = val R - L by rw [ev]; ring, abs_neg, abs_neg] at t3
      have t4 := n_real Q0.le (c.trans (by norm_num)) hm a1
      have t5 : |val R| ≤ |val R - L| + |L| := by have := abs_add_le (val R - L) L; rwa [sub_add_cancel] at this
      have sq : (1002 / 1000 * Q + 2 * val a) ^ 2 ≤ 1 / 2 ^ 17 * (1002 / 1000 * Q + 2 * val a) := by
        rw [_root_.sq]; exact mul_le_mul_of_nonneg_right (by norm_num at c a1 ⊢; linarith only [c, a1]) (by linarith only [Q0, ap])
      have hM' : (h + 635 / 10000) / 2 ^ 53 * val a = (h + 725 / 10000) / 2 ^ 53 * val a - 9 / 1000 / 2 ^ 53 * val a := by ring
      rw [hM'] at hM
      generalize (h + 725 / 10000) / 2 ^ 53 * val a = H at *
      generalize Q ^ 4 = Q4' at *
      generalize (1002 / 1000 * Q + 2 * val a) ^ 2 = S2' at *
      norm_num at *
      linarith only [t3, hR, HA, hq, hM, D, t4, t5, sq, Q4, Lq, b4, aG, ap, Q0, abs_nonneg L]
    have sc := scS_le (a := val a) (G := slp false (val a) (val x)) (n := 2) xp (by rw [hG]; linarith only [S2, aa]) (by rw [abs_of_pos ap]; linarith only [aa]) (by linarith only [x1]) (by norm_num)
    have s1 : 0 ≤ scS (val a) (val x) (slp false (val a) (val x)) := zero_le_one.trans (scS_spec xp).1
    refine ⟨fR, gf, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [hG]
    all_goals try rw [hL]
    · refine key.trans ?_
      norm_num; linarith only [G0, abs_nonneg L]
    · have k := mul_le_mul_of_nonneg_right key s1
      have k1 := mul_le_mul_of_nonneg_left sc G0.le
      have k2 := mul_nonneg (abs_nonneg L) s1
      refine k.trans ?_
      norm_num; linarith only [k1, k2, G0]
    · exact ge
    · have : 1 / 2 ^ 460 * (36 / 100) ≤ val a * ex := mul_le_mul a0 X2 (by norm_num) ap.le
      exact le_trans (by norm_num) (this.trans S1)
    · have k := Real.one_sub_inv_le_log_of_pos (by linarith only [Q1] : 0 < 1 - Q)
      have k1 : (1 - Q)⁻¹ ≤ 2 := by
        rw [← one_div, div_le_iff₀ (by linarith only [Q1])]; norm_num at c; linarith only [c]
      have k2 : Real.log (1 + m) ≤ m := by
        have h1 := (abs_le.1 hm).1
        have := Real.log_le_sub_one_of_pos (by linarith only [h1, aa] : 0 < 1 + m); linarith only [this]
      have h2 := (abs_le.1 hm).2
      refine (abs_le.2 ⟨?_, ?_⟩ : |L| ≤ 10).trans (by norm_num)
      · linarith only [ev, k, k1, k2, h2, W0, aa]
      · linarith only [ev, lQ, lM, W1, Q0, aa]
  · right
    have big := far_val a1 Q1 c m1 hn qh1
    have E1 : |val E + val El| ≤ 1 / 2 ^ 30 := by
      have := abs_add_le (val E + val El - W) W
      rw [sub_add_cancel, abs_of_nonneg W0] at this
      norm_num at *; linarith only [this, HA, W1, ap, a1]
    have S3 : (1002 / 1000 * Q + 2 * val a) ^ 2 ≤ 2 := by
      have k : 1002 / 1000 * Q + 2 * val a ≤ 101 / 100 := by linarith only [Q1, aa]
      have := pow_le_pow_left₀ (by linarith only [Q0, ap] : 0 ≤ 1002 / 1000 * Q + 2 * val a) k 2
      exact this.trans (by norm_num)
    have M2 : |val mh + val ml| ≤ 1 / 2 ^ 39 := by
      have := (abs_add_le (val mh) (val ml)).trans (add_le_add m1 m2)
      norm_num at *; linarith only [this, ap, a1]
    have Rb : val R ≤ -(1 / 2 ^ 19) ∧ -5 ≤ val R := by
      have R1 := abs_abs (val R)
      have t1 : |val R| ≤ 6 := by
        have := abs_add_le (val R - (val E + val El - (val qh + val ql + (val mh + val ml)) + nPol n0 (val mh))) (val E + val El - (val qh + val ql + (val mh + val ml)) + nPol n0 (val mh))
        rw [sub_add_cancel] at this
        have k : |val E + val El - (val qh + val ql + (val mh + val ml)) + nPol n0 (val mh)| ≤ 4 := by
          rw [abs_le] at E1 M2 hq ⊢; norm_num at E1 M2 hq
          exact ⟨by linarith only [E1.1, M2.2, hq.2, big.1, Q1], by linarith only [E1.2, M2.1, hq.1, big.2, Q0]⟩
        norm_num at hR; linarith only [this, k, hR, S3, Q1, aa]
      have t2 := hR.trans (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left t1 (by positivity)) (mul_le_mul_of_nonneg_left S3 (by positivity))) le_rfl) le_rfl)
      rw [abs_le] at E1 M2 hq t2
      norm_num at E1 M2 hq t2 c a1 big ⊢
      exact ⟨by linarith only [t2.2, E1.2, M2.1, hq.1, big.2, c, a1, Q1], by linarith only [t2.1, E1.1, M2.2, hq.2, big.1, Q1, a1]⟩
    have gb := abs_abs_sub_abs_le (val g) (slp false (val a) (val x))
    rw [hG] at gb
    have gb := abs_le.1 (gb.trans ge)
    have g3 : 99 / 100 * G ≤ |val g| := by norm_num at gb; linarith only [gb.1, G0]
    have g4 : |val g| ≤ 101 / 100 * G := by norm_num at gb; linarith only [gb.2, G0]
    have Rn : |val R| = -val R := abs_of_neg (by norm_num at Rb; linarith only [Rb.1])
    refine ⟨fR, gf, abs_pos.1 (by linarith only [g3, G0]), ?_, ?_, ?_, .inr ⟨?_, ?_⟩⟩
    · linarith only [g4, S2, aa]
    · rw [Rn]; norm_num at a1 Rb; linarith only [g4, S2, a1, Rb.1]
    · rw [Rn]
      have : 1 / 2 ^ 460 * (36 / 100) ≤ val a * ex := mul_le_mul a0 X2 (by norm_num) ap.le
      have k := mul_le_mul_of_nonneg_left (this.trans S1) (by positivity : (0 : ℝ) ≤ 2 ^ 480 * (99 / 100))
      have k2 := mul_le_mul_of_nonneg_left g3 (by positivity : (0 : ℝ) ≤ 2 ^ 480)
      have k3 : (5 : ℝ) ≤ 2 ^ 480 * (99 / 100) * (1 / 2 ^ 460 * (36 / 100)) := by norm_num
      linarith only [k, k2, k3, Rb.2]
    · norm_num at Rb; linarith only [Rb.1]
    · rw [hL]; norm_num at c a1; linarith only [ev, lQ, lM, W1, c, a1]

end Mathri.Special.GammaIncInv.F64
