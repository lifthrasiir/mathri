/-
The joined program for `a ≥ 1` (`ker_big`): each range of `x` by its cell, and the values 0 and 1 where the exponent is above 745.
-/
module

public import Mathri.Special.GammaInc.F64.Fn
public import Mathri.Special.GammaInc.Spec
import Mathri.Special.GammaInc.Vanish
import Mathri.Special.GammaInc.ExpAll
import Mathri.Special.GammaInc.Quot
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The interval of `a` of row `r`. -/
def cellR (r : ℕ) (a : ℝ) : Prop :=
  r = 0 ∧ 1 ≤ a ∧ a ≤ 2 ∨ r = 1 ∧ 2 ≤ a ∧ a ≤ 4 ∨ r = 2 ∧ 4 ≤ a ∧ a ≤ 8 ∨ r = 3 ∧ 8 ≤ a ∧ a ≤ 16 ∨ r = 4 ∧ 16 ≤ a ∧ a ≤ 2 ^ 498

/-- The least `x/a` of Temme's form is `1/loR`. -/
noncomputable def loR (r : ℕ) : ℝ := if r = 4 then 4 else 2

/-- What the certificates say of the rows for `a ≥ 1`. -/
structure Rows.Big (R : Rows) (b : Bool) (K : Ker64) : Prop where
  F : ∀ r, r < 5 → SerOK b K (R.F r) fun a x => cellR r a ∧ x ≤ a / loR r
  C : ∀ r, r < 5 → FracOK b K (R.C r) fun a x => cellR r a ∧ 4 * a ≤ x
  S : ∀ r, r < 5 → TemPOK b K (R.S r) fun a x => cellR r a ∧ a / loR r ≤ x ∧ x ≤ 4 * a

theorem one_val : Fin64 one ∧ val one = 1 := by
  have := of_decodes (w := 4607182418800017408) (q := 1) (by decide +kernel); exact_mod_cast this

theorem zero_val : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have := of_decodes (w := 0) (q := 0) (by decide +kernel); exact_mod_cast this

theorem four_val : Fin64 (d64 4616189618054758400) ∧ val (d64 4616189618054758400) = 4 := by
  have := of_decodes (w := 4616189618054758400) (q := 4) (by decide +kernel); exact_mod_cast this

theorem two_val : Fin64 (d64 4611686018427387904) ∧ val (d64 4611686018427387904) = 2 := by
  have := of_decodes (w := 4611686018427387904) (q := 2) (by decide +kernel); exact_mod_cast this

theorem sixteen_val : Fin64 (d64 4625196817309499392) ∧ val (d64 4625196817309499392) = 16 := by
  have := of_decodes (w := 4625196817309499392) (q := 16) (by decide +kernel); exact_mod_cast this

theorem v745 : Fin64 (d64 4649764305120526336) ∧ val (d64 4649764305120526336) = 745 := by
  have := of_decodes (w := 4649764305120526336) (q := 745) (by decide +kernel); exact_mod_cast this

theorem mone_val : Fin64 (d64 13830554455654793216) ∧ val (d64 13830554455654793216) = -1 := by
  have := of_decodes (w := 13830554455654793216) (q := -1) (by decide +kernel); exact_mod_cast this

theorem p1000 : Fin64 (d64 9110782046170513408) ∧ val (d64 9110782046170513408) = 2 ^ 1000 := by
  have := of_decodes (w := 9110782046170513408) (q := 2 ^ 1000) (by decide +kernel); exact_mod_cast this

theorem pick {c gt : Bool} {v : Binary64} {a x : ℝ} (h1 : Close64 v (pqR gt a x) 3) (h2 : Close64 (comp v) (pqR (!gt) a x) 3) :
    Close64 (if gt = c then v else comp v) (pqR c a x) 3 := by
  cases c <;> cases gt <;> simpa using ‹_›

/-- **The row of `a ≥ 1`.** -/
theorem rowR_big {a : Binary64} (x : Binary64) (fa : Fin64 a) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498) :
    (rowR a x).toNat < 5 ∧ cellR (rowR a x).toNat (val a) := by
  have na : ¬ a < one := by rw [lt_iff fa one_val.1, one_val.2]; exact not_lt.2 a1
  obtain ⟨h1, h2, h3⟩ := pos_word fa (le_trans (by norm_num) a1)
  have B := wordAbs_bounds (ExecFloat.Binary.toNatBits a)
  rw [← h3] at B
  unfold rowR
  simp only [na, ite_false]
  generalize ExecFloat.Binary.toNatBits a = n at *
  have hE : 1023 ≤ n / 2 ^ 52 := by
    by_contra h
    have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show ((n / 2 ^ 52 : ℕ) : ℤ) - 1022 ≤ 0 by omega)
    rw [zpow_zero] at this
    linarith only [this, B.2, a1]
  have e : ((BitVec.ofNat 64 n >>> 52).setWidth 32 - 1023#32).toNat = n / 2 ^ 52 - 1023 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  generalize hk : n / 2 ^ 52 = k at *
  have up : ∀ j : ℕ, k = 1023 + j → (2 : ℝ) ^ j ≤ val a ∧ val a ≤ 2 ^ (j + 1) := by
    rintro j rfl
    rw [show (((1023 + j : ℕ) : ℤ) - 1023) = (j : ℤ) by push_cast; ring, show (((1023 + j : ℕ) : ℤ) - 1022) = ((j + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast] at B
    exact ⟨B.1, B.2.le⟩
  generalize (BitVec.ofNat 64 n >>> 52).setWidth 32 - 1023#32 = w at *
  rw [show (4#32).toNat = 4 from rfl]
  unfold cellR
  split_ifs with h
  · rw [e] at h ⊢
    refine ⟨by omega, ?_⟩
    obtain ⟨j, hj⟩ : ∃ j, k = 1023 + j := ⟨k - 1023, by omega⟩
    have u := up j hj
    have : j < 4 := by omega
    rw [hj, Nat.add_sub_cancel_left]
    interval_cases j <;> norm_num at u ⊢ <;> exact u
  · refine ⟨by decide, .inr (.inr (.inr (.inr ⟨rfl, ?_, a2⟩)))⟩
    have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show (4 : ℤ) ≤ (k : ℤ) - 1023 by omega)
    norm_num at this
    linarith only [this, B.1]

/-- From 16 on, the last row. -/
theorem rowR_16 {a : Binary64} (x : Binary64) (fa : Fin64 a) (h : 16 ≤ val a) : (rowR a x).toNat = 4 := by
  have na : ¬ a < one := by rw [lt_iff fa one_val.1, one_val.2]; exact not_lt.2 (by linarith only [h])
  obtain ⟨h1, h2, h3⟩ := pos_word fa (le_trans (by norm_num) h)
  have B := (wordAbs_bounds (ExecFloat.Binary.toNatBits a)).2
  rw [← h3] at B
  unfold rowR
  simp only [na, ite_false]
  generalize ExecFloat.Binary.toNatBits a = n at *
  have hE : 1027 ≤ n / 2 ^ 52 := by
    by_contra h'
    have := zpow_le_zpow_right₀ (one_le_two : (1 : ℝ) ≤ 2) (show ((n / 2 ^ 52 : ℕ) : ℤ) - 1022 ≤ 4 by omega)
    norm_num at this B
    linarith only [this, B, h]
  have e : ((BitVec.ofNat 64 n >>> 52).setWidth 32 - 1023#32).toNat = n / 2 ^ 52 - 1023 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  rw [ite_eq_right (by rw [e, show (4#32).toNat = 4 from rfl]; omega)]; rfl

theorem mul_pow_val {x p : Binary64} {k : ℕ} (fx : Fin64 x) (fp : Fin64 p) (hp : val p = 2 ^ k) (h : |val x * 2 ^ k| ≤ 2 ^ 1000) :
    Fin64 (x * p) ∧ val (x * p) = val x * 2 ^ k := by
  obtain ⟨m, e, h1, h2, h3⟩ := onGrid_val fx
  have g : OnGrid (val x * 2 ^ k) := ⟨m, e + k, by rw [h1, zpow_add₀ (by norm_num), zpow_natCast]; ring, h2, by omega⟩
  obtain ⟨f, v, -⟩ := op_mul fx fp (by rw [hp]; exact h)
  exact ⟨f, by rw [v, hp, roundAt_of_onGrid g]⟩

/-- **Where Temme's form is used**, for `a ≥ 1`. -/
theorem midF_big {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498) (x0 : 0 < val x) (x2 : val x ≤ 2 ^ 498) :
    (midF a a x = true → val a / loR (rowR a x).toNat ≤ val x ∧ val x ≤ 4 * val a) ∧
      (midF a a x = false → val x ≤ val a / loR (rowR a x).toNat ∨ 4 * val a ≤ val x) := by
  have na : ¬ a < one := by rw [lt_iff fa one_val.1, one_val.2]; exact not_lt.2 a1
  obtain ⟨-, hc⟩ := rowR_big x fa a1 a2
  have big : ∀ {v : ℝ}, 0 ≤ v → v ≤ 2 ^ 498 → |4 * v| ≤ 2 ^ 1000 := fun {v} h0 h => by
    rw [abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans (by norm_num)
  -- the three products
  have f4' : Fin64 (d64 4616189618054758400 * a) ∧ val (d64 4616189618054758400 * a) = 4 * val a := by
    have h4 : |4 * val a| ≤ 2 ^ 1000 := big (by linarith only [a1]) a2
    obtain ⟨m, e, h1, h2, h3⟩ := onGrid_val fa
    have g : OnGrid (4 * val a) := ⟨m, e + 2, by rw [h1, zpow_add₀ (by norm_num)]; ring, h2, by omega⟩
    obtain ⟨f, v, -⟩ := op_mul four_val.1 fa (by rw [four_val.2]; exact h4)
    exact ⟨f, by rw [v, four_val.2, roundAt_of_onGrid g]⟩
  have inf_far : d64 4616189618054758400 * a < d64 9110782046170513408 := by
    rw [lt_iff f4'.1 p1000.1, f4'.2, p1000.2]
    exact (mul_le_mul_of_nonneg_left a2 (by norm_num)).trans_lt (by norm_num)
  have main : ∀ (p : Binary64) (l : ℝ), Fin64 (x * p) → val (x * p) = val x * l → 0 < l →
      ((if a < d64 4625196817309499392 then d64 4611686018427387904 else d64 4616189618054758400) = p) → loR (rowR a x).toNat = l →
      (midF a a x = true → val a / loR (rowR a x).toNat ≤ val x ∧ val x ≤ 4 * val a) ∧
      (midF a a x = false → val x ≤ val a / loR (rowR a x).toNat ∨ 4 * val a ≤ val x) := by
    intro p l fp vp l0 hp hl
    rw [hl]
    unfold midF
    simp only [na, ite_false, hp]
    rw [div_le_iff₀ l0, le_div_iff₀ l0]
    by_cases c : x * p < a
    · have c' := (lt_iff fp fa).1 c
      rw [vp] at c'
      simp only [c, ite_true, inf_far, decide_true, Bool.not_true, Bool.false_eq_true, false_implies, true_implies, true_and]
      exact .inl c'.le
    · have c' := (lt_iff fp fa).not.1 c
      rw [vp, not_lt] at c'
      simp only [c, ite_false]
      have i := lt_iff f4'.1 fx
      rw [f4'.2] at i
      by_cases d : d64 4616189618054758400 * a < x
      · simp only [d, decide_true, Bool.not_true, Bool.false_eq_true, false_implies, true_implies, true_and]
        exact .inr (i.1 d).le
      · simp only [d, decide_false, Bool.not_false, Bool.true_eq_false, false_implies, true_implies, and_true]
        exact ⟨c', not_lt.1 fun e => d (i.2 e)⟩
  have l16 := lt_iff fa sixteen_val.1
  rw [sixteen_val.2] at l16
  by_cases h : a < d64 4625196817309499392
  · obtain ⟨f2, v2⟩ := mul_pow_val (k := 1) fx two_val.1 (by rw [two_val.2]; norm_num) (by
      rw [abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_right x2 (by norm_num)).trans (by norm_num))
    refine main _ 2 f2 (by rw [v2, pow_one]) two_pos (ite_eq_left h) ?_
    unfold loR
    refine ite_eq_right fun e => ?_
    rw [e] at hc
    unfold cellR at hc
    have := l16.1 h
    have hc := (by simpa using hc : (16 : ℝ) ≤ val a ∧ _).1
    linarith only [this, hc]
  · obtain ⟨f2, v2⟩ := mul_pow_val (k := 2) fx four_val.1 (by rw [four_val.2]; norm_num) (by
      rw [abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_right x2 (by norm_num)).trans (by norm_num))
    have h16 := not_lt.1 (l16.not.1 h)
    by_cases r4 : (rowR a x).toNat = 4
    · refine main _ 4 f2 (by rw [v2]; norm_num) four_pos (ite_eq_right h) ?_
      unfold loR; exact ite_eq_left r4
    · -- `a = 16` belongs to row 4
      exfalso
      exact r4 (rowR_16 x fa h16)

theorem inv_ok {A : Binary64} (fA : Fin64 A) (h1 : 1 ≤ val A) : Fin64 (one / A) ∧ val (one / A) = Model.roundAt fmt (1 / val A) := by
  have hA : 0 < val A := by linarith only [h1]
  have h : |val one / val A| ≤ 1 := by
    rw [one_val.2, abs_of_pos (by positivity)]; exact (div_le_one hA).2 h1
  obtain ⟨f, v⟩ := div_ok one_val.1 fA hA.ne' (h.trans (by norm_num))
  exact ⟨f, by rw [v, one_val.2]⟩

/-- **The value where the exponent is above 745.** -/
theorem far_pick {gt c : Bool} {a x : ℝ} (h0 : 0 ≤ pqR gt a x) (h : pqR gt a x ≤ 1 / 2 ^ 1071) : Close64 (if gt = c then d64 0 else one) (pqR c a x) 3 := by
  have k := near0 zero_val one_val h0 h
  have PQ : 1 - igammac a x = igamma a x := by unfold igammac; ring
  have QP : 1 - igamma a x = igammac a x := rfl
  cases gt <;> cases c <;> simp [pqR, PQ, QP] at k ⊢
  exacts [k.1, k.2, k.2, k.1]

/-- `W ≥ 744` where the exponent is above 745. -/
theorem W_744 {E El : Binary64} {W : ℝ} (H : ENear E El W) (W0 : 0 ≤ W) (h : d64 4649764305120526336 < E) : 744 ≤ W := by
  have k := (lt_iff v745.1 H.fE).1 h
  rw [v745.2] at k
  have h1 := (abs_le.1 H.hi).2
  have h2 := mul_le_mul_of_nonneg_right (by norm_num : (101 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1 / 10000) W0
  by_contra hh
  linarith only [h1, h2, k, not_le.1 hh]

/-- **The joined program for `a ≥ 1`.** -/
theorem ker_big (b : Bool) {K : Ker64} {R : Rows} (HR : R.Big b K) (c : Bool) {a x xN : Binary64} {off : ℕ} (fa : Fin64 a) (fx : Fin64 x) (fN : Fin64 xN)
    (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498) (x0 : 0 < val x) (x2 : val x ≤ 2 ^ 498) (hN : val xN = val x * 2 ^ off) (n1 : 1 / 2 ^ 500 ≤ val xN)
    (n2 : val xN ≤ 2 ^ 498) (ho : off ≤ 600) (hl : 1 / 2 ^ 1090 ≤ val x / val a) (hx : 1 / 2 ^ 600 ≤ val x ∨ val a < 16) :
    Close64 (kerF b K R c a x xN (BitVec.ofNat 64 off)) (pqR c (val a) (val x)) 3 := by
  have na : ¬ a < one := by rw [lt_iff fa one_val.1, one_val.2]; exact not_lt.2 a1
  obtain ⟨fi, hi⟩ := inv_ok fa a1
  have red := red_near fa fi fx fN a1 a2 hi x0 x2 hN n1 n2 ho (le_trans (by norm_num) hl)
  have hi' := inv_near fa a1 (a2.trans (by norm_num)) hi
  obtain ⟨W1, HE⟩ := eAll_near b red (le_trans (by norm_num) hl)
  have eE : eF b a a (one / a) x xN (BitVec.ofNat 64 off) = eAll b a (one / a) x (redX (xN * (one / a)) xN) (cvt64F (redK (xN * (one / a)) - BitVec.ofNat 64 off)) (redI (xN * (one / a))).toNat := by
    unfold eF eAll; simp only [na, ite_false]
  change ENear _ _ (val a * phi (val x / val a)) at HE
  change val a * phi (val x / val a) = 0 ∨ 1 / 2 ^ 112 ≤ val a * phi (val x / val a) at W1
  unfold kerF
  simp only [na, ite_false]
  rw [eE]
  clear red eE
  generalize one / a = ia at *
  generalize (eAll b a ia x (redX (xN * ia) xN) (cvt64F (redK (xN * ia) - BitVec.ofNat 64 off)) (redI (xN * ia)).toNat).1 = E at *
  generalize (eAll b a ia x (redX (xN * ia) xN) (cvt64F (redK (xN * ia) - BitVec.ofNat 64 off)) (redI (xN * ia)).toNat).2 = El at *
  have hgt := lt_iff fa fx
  have a0 : 0 < val a := by linarith only [a1]
  by_cases h7 : d64 4649764305120526336 < E
  · -- 0 or 1
    simp only [h7, ite_true]
    have W0 := mul_nonneg a0.le (phi_nonneg (div_pos x0 a0))
    have W7 := W_744 HE W0 h7
    have X := exp_744 W7
    have X0 := Real.exp_pos (-(val a * phi (val x / val a)))
    by_cases g : a < x
    · rw [decide_eq_true g]
      exact far_pick (igammac_pos a0 x0.le).le ((Q_le_exp a1 (hgt.1 g) (by linarith only [W7])).trans (by linarith only [X, X0]))
    · rw [decide_eq_false g]
      have hne : val x ≠ val a := fun e => by
        rw [e, div_self a0.ne'] at W7
        unfold phi at W7; rw [Real.log_one] at W7; norm_num at W7
      exact far_pick (igamma_pos a0 x0).le ((P_le_exp a1 x0 (lt_of_le_of_ne (not_lt.1 (hgt.not.1 g)) hne) (by linarith only [W7])).trans (by linarith only [X, X0]))
  have E7 : val E ≤ 745 := by
    have := (lt_iff v745.1 HE.fE).not.1 h7
    rw [v745.2] at this; exact not_lt.1 this
  simp only [h7, ite_false]
  obtain ⟨r5, hr⟩ := rowR_big x fa a1 a2
  obtain ⟨m1, m2⟩ := midF_big fa fx a1 a2 x0 x2
  generalize (rowR a x).toNat = r at *
  cases hm : midF a a x
  · simp only [Bool.false_eq_true, ite_false]
    have l1 : (1 : ℝ) ≤ loR r := by unfold loR; split_ifs <;> norm_num
    by_cases g : a < x
    · -- the fraction
      simp only [g, decide_true, ite_true]
      have g' := hgt.1 g
      have h4 : 4 * val a ≤ val x := (m2 hm).resolve_left fun h => by
        have := div_le_self a0.le l1; linarith only [h, this, g']
      obtain ⟨fix, vix⟩ := inv_ok fx (by linarith only [a1, g'])
      have := HR.C r r5 fa fi fx hi' fix vix (x2.trans (by norm_num)) ⟨hr, h4⟩ HE E7
      have e : tailE b K E El (fracF b R r a a ia (ExecFloat.Binary.sqrt a) x).1 (fracF b R r a a ia (ExecFloat.Binary.sqrt a) x).2 = fracAll b K (R.C r) a ia x (one / x) E El := by
        unfold fracF fracAll fcPQ rxPair quot2; simp only [na, ite_false]
      rw [e]
      exact pick this.1 this.2
    · -- the series
      simp only [g, decide_false, Bool.false_eq_true, ite_false]
      have g' := not_lt.1 (hgt.not.1 g)
      have h4 : val x ≤ val a / loR r := (m2 hm).resolve_right fun h => by linarith only [h, g', a0]
      have := HR.F r r5 fa fi fx hi' x0 hx ⟨hr, h4⟩ HE E7
      have e : tailE b K E El (serF b R r a a ia (ExecFloat.Binary.sqrt a) x).1 (serF b R r a a ia (ExecFloat.Binary.sqrt a) x).2 = serAll b K (R.F r) a ia x E El := by
        unfold serF serAll fcPQ; simp only [na, ite_false]
      rw [e]
      exact pick this.1 this.2
  · -- Temme's form
    simp only [ite_true]
    obtain ⟨h1, h2⟩ := m1 hm
    have fs : Fin64 (if decide (a < x) = true then one else d64 13830554455654793216) := by split_ifs; exacts [one_val.1, mone_val.1]
    have := HR.S r r5 (sg := if decide (a < x) = true then one else d64 13830554455654793216) fa fi fx fs hi' ⟨hr, h1, h2⟩ HE W1 E7
    have e : tailE b K E El (temF b R r (decide (a < x)) a ia (ExecFloat.Binary.sqrt a) x E El).1 (temF b R r (decide (a < x)) a ia (ExecFloat.Binary.sqrt a) x E El).2 =
        temAll b K (R.S r) (if decide (a < x) = true then one else d64 13830554455654793216) a ia x E El := by
      unfold temF temAll temPQ; rfl
    rw [e]
    by_cases g : a < x
    · simp only [g, decide_true, ite_true] at this ⊢
      have := this.1 (hgt.1 g).le one_val.2
      exact pick this.1 this.2
    · simp only [g, decide_false, Bool.false_eq_true, ite_false] at this ⊢
      have := this.2 (not_lt.1 (hgt.not.1 g)) mone_val.2
      exact pick this.1 this.2

end Mathri.Special.GammaInc.F64
