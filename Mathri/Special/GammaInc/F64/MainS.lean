/-
The joined program for `a < 1` (`ker_small`): the series `1 + a·H` for `x ≤ 1`, `a·C/x` above, and 0 and 1 where the exponent is above 745.
For `a ≤ 2^-150` the result is also right for any `V` close to `Q(a, x)`: the program takes `Q` of a still smaller `a` from there.
-/
module

public import Mathri.Special.GammaInc.F64.Fn
public import Mathri.Special.GammaInc.Spec
import Mathri.Special.GammaInc.F64.Main
import Mathri.Special.GammaInc.Vanish
import Mathri.Special.GammaInc.TinyA
import Mathri.F64.Scale
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaInc.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- What the certificates say of the rows for `a < 1`. -/
structure Rows.Small (R : Rows) (b : Bool) (D : SC) : Prop where
  ok : D.Ok
  ok3 : D.ok3 = true
  h : HProg (R.F 5)
  H : HCerts D (R.F 5) b
  C : KCerts D (R.C 5) (R.C 6) b

private theorem one_div_one : one / one = one := by decide +kernel

theorem mid_small {a x : Binary64} (h : a < one) : midF a one x = false := by
  unfold midF
  have h1 : d64 13830554455654793216 < one := by rw [lt_iff mone_val.1 one_val.1, mone_val.2, one_val.2]; norm_num
  have h2 : d64 4616189618054758400 * one < d64 9110782046170513408 := by decide +kernel
  simp only [h, ite_true, h1, h2, decide_true, Bool.not_true]

/-- `Q` for `a ≤ 1` where the exponent `W ≥ 744`. -/
private theorem far_small {a x V : ℝ} (a0 : 0 < a) (a1 : a ≤ 1) (x1 : 1 ≤ x) (W : 744 ≤ x - a * Real.log x) (h : V ≤ 101 / 100 * igammac a x) : V ≤ 1 / 2 ^ 1071 := by
  have q := Q_small a0 a1 x1
  have X := Real.exp_pos (-(x - a * Real.log x))
  have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 (by norm_num : (0 : ℝ) ≤ 272 / 100)) X.le
  have := exp_744 W
  linarith only [q, k, this, h, X]

private theorem log_low {x : ℝ} (hx : 1 / 2 ^ 1074 ≤ x) : -(7445 / 10) ≤ Real.log x := by
  have h := Real.log_le_log (by positivity) hx
  rw [one_div, Real.log_inv, Real.log_pow] at h
  push_cast at h; linarith only [h, Real.log_two_lt_d9]

/-- **The joined program for `a < 1`.** -/
theorem ker_small (b : Bool) {K : Ker64} (hK : ChKerGood K) {D : SC} {R : Rows} (HR : R.Small b D) (c : Bool) {a x xN : Binary64} {off : ℕ} (fa : Fin64 a) (fx : Fin64 x)
    (fN : Fin64 xN) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a < 1) (x0 : 1 / 2 ^ 1074 ≤ val x) (x2 : val x ≤ 2 ^ 498) (hN : val xN = val x * 2 ^ off) (n1 : 1 / 2 ^ 500 ≤ val xN)
    (n2 : val xN ≤ 2 ^ 498) (ho : off ≤ 600) :
    Close64 (kerF b K R c a x xN (BitVec.ofNat 64 off)) (pqR c (val a) (val x)) 3 ∧ (c = true → val a ≤ 1 / 2 ^ 150 → ∀ V, 0 < V → V ≤ 1 →
      |V - igammac (val a) (val x)| ≤ 1 / 2 ^ 129 * igammac (val a) (val x) → Close64 (kerF b K R c a x xN (BitVec.ofNat 64 off)) V 3 ∧
        (1 / 2 ^ 900 ≤ V → |val (kerF b K R c a x xN (BitVec.ofNat 64 off)) - V| ≤ 81 / 10 / 2 ^ 53 * V)) := by
  have ha : a < one := by rw [lt_iff fa one_val.1, one_val.2]; exact a1
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have Q0 := igammac_pos ap xp.le
  have P0 := igamma_pos ap xp
  have PQ : 1 - igammac (val a) (val x) = igamma (val a) (val x) := by unfold igammac; ring
  have red := red_near (a := one) (ia := one) one_val.1 one_val.1 fx fN one_val.2.ge (by rw [one_val.2]; norm_num) (by rw [one_val.2, div_one, roundAt_of_onGrid onGrid_one]) xp x2 hN n1 n2 ho
    (by rw [one_val.2, div_one]; exact le_trans (by norm_num) x0)
  have hgt := lt_iff one_val.1 fx
  rw [one_val.2] at hgt
  have fX : Fin64 (if one < x then x else d64 0) ∧ val (if one < x then x else d64 0) = if 1 < val x then val x else 0 := by
    by_cases g : one < x
    · rw [ite_eq_left g, ite_eq_left (hgt.1 g)]; exact ⟨fx, rfl⟩
    · rw [ite_eq_right g, ite_eq_right (hgt.not.1 g)]; exact zero_val
  have HE := eSAll_near b red one_val.2 fa a0 a1.le (le_trans (by norm_num) x0) fX.1 fX.2
  rw [fX.2] at HE
  have eE : eF b a one one x xN (BitVec.ofNat 64 off) = eSAll b a one x (if one < x then x else d64 0) (redX (xN * one) xN) (cvt64F (redK (xN * one) - BitVec.ofNat 64 off)) (redI (xN * one)).toNat := by
    unfold eF eSAll; simp only [ha, ite_true]
  unfold kerF
  simp only [ha, ite_true, one_div_one]
  rw [eE]
  clear red eE fX
  generalize (eSAll b a one x (if one < x then x else d64 0) (redX (xN * one) xN) (cvt64F (redK (xN * one) - BitVec.ofNat 64 off)) (redI (xN * one)).toNat).1 = E at *
  generalize (eSAll b a one x (if one < x then x else d64 0) (redX (xN * one) xN) (cvt64F (redK (xN * one) - BitVec.ofNat 64 off)) (redI (xN * one)).toNat).2 = El at *
  have ll := log_low x0
  have Vb : ∀ V, |V - igammac (val a) (val x)| ≤ 1 / 2 ^ 129 * igammac (val a) (val x) → V ≤ 101 / 100 * igammac (val a) (val x) ∧ 99 / 100 * igammac (val a) (val x) ≤ V := fun V h => by
    have h := abs_le.1 h
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 129 ≤ 1 / 100) Q0.le
    constructor <;> linarith only [h.1, h.2, this]
  by_cases g : one < x
  · -- above 1
    have g' := hgt.1 g
    simp only [g', ite_true] at HE
    have W0 : 0 ≤ val x - val a * Real.log (val x) := by
      have := Real.log_le_sub_one_of_pos xp
      have := mul_le_mul_of_nonneg_right a1.le (Real.log_nonneg g'.le)
      linarith only [this, ‹Real.log (val x) ≤ _›]
    by_cases h7 : d64 4649764305120526336 < E
    · -- `Q` vanishes
      have W7 := W_744 HE W0 h7
      have near : ∀ V, 0 < V → V ≤ 101 / 100 * igammac (val a) (val x) → V ≤ 1 / 2 ^ 1071 := fun V _ h => far_small ap a1.le g'.le W7 h
      simp only [h7, ite_true, g, decide_true]
      refine ⟨?_, ?_⟩
      · have k := near0 zero_val one_val Q0.le (near _ Q0 (by linarith only [Q0]))
        rw [PQ] at k
        cases c
        · simpa [pqR] using k.2
        · simpa [pqR] using k.1
      · rintro rfl - V V0 - hV
        have v := near V V0 (Vb V hV).1
        simp only [ite_true]
        refine ⟨(near0 zero_val one_val V0.le v).1, fun h => absurd (h.trans v) (by norm_num)⟩
    have E7 : val E ≤ 745 := by
      have := (lt_iff v745.1 HE.fE).not.1 h7
      rw [v745.2] at this; exact not_lt.1 this
    simp only [h7, ite_false, mid_small ha, Bool.false_eq_true, g, decide_true, ite_true]
    obtain ⟨fix, vix⟩ := inv_ok fx g'.le
    have k := kAll_near hK HR.ok HR.C one_val.1 one_val.2 fa fx fix a0 a1.le g'.le x2 vix HE rfl E7
    have rw_ : R.C (rowR a x).toNat = if val x ≤ 4 then R.C 5 else R.C 6 := by
      have h4 := lt_iff four_val.1 fx
      rw [four_val.2] at h4
      unfold rowR
      simp only [ha, ite_true]
      by_cases h : d64 4616189618054758400 < x
      · rw [ite_eq_left h, ite_eq_right (not_le.2 (h4.1 h))]; rfl
      · rw [ite_eq_right h, ite_eq_left (not_lt.1 (h4.not.1 h))]; rfl
    have e : tailE b K E El (fracF b R (rowR a x).toNat a one one (ExecFloat.Binary.sqrt one) x).1 (fracF b R (rowR a x).toNat a one one (ExecFloat.Binary.sqrt one) x).2 =
        kQ b K (if val x ≤ 4 then R.C 5 else R.C 6) one a x (one / x) E El := by
      rw [← rw_]
      unfold fracF kQ smS qK quot; simp only [ha, ite_true]
    rw [e]
    generalize kQ b K (if val x ≤ 4 then R.C 5 else R.C 6) one a x (one / x) E El = v at *
    refine ⟨pick k.1 k.2.1, ?_⟩
    rintro rfl - V V0 - hV
    simp only [ite_true]
    refine k.2.2 V V0 (hV.trans ?_)
    have := (Vb V hV).2
    have n := mul_le_mul_of_nonneg_left (show igammac (val a) (val x) ≤ 2 * V by linarith only [this, V0]) (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 129)
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 129 * 2 ≤ 1 / 2 ^ 60) V0.le
    linarith only [n, this]
  · -- up to 1
    have g' := hgt.not.1 g
    have x1 := not_lt.1 g'
    simp only [g', ite_false, zero_sub] at HE
    have W1 : -(val a * Real.log (val x)) ≤ val a * (7445 / 10) := by
      have := mul_le_mul_of_nonneg_left ll ap.le; linarith only [this]
    have hh := (abs_le.1 HE.hi).2
    have Wn : (0 : ℝ) ≤ -(val a * Real.log (val x)) := by
      have := mul_nonneg ap.le (neg_nonneg.2 (Real.log_nonpos xp.le x1)); linarith only [this]
    have n53 := mul_le_mul_of_nonneg_right (by norm_num : (101 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1 / 10000) Wn
    have Eb : val E ≤ val a * 745 := by linarith only [hh, W1, n53, ap]
    have E7 : val E ≤ 745 := by linarith only [Eb, a1]
    have h7 : ¬ d64 4649764305120526336 < E := by
      rw [lt_iff v745.1 HE.fE, v745.2]; exact not_lt.2 E7
    have r5 : (rowR a x).toNat = 5 := by
      have h4 : ¬ d64 4616189618054758400 < x := by rw [lt_iff four_val.1 fx, four_val.2]; linarith only [x1]
      unfold rowR
      simp only [ha, ite_true, h4, ite_false]; rfl
    simp only [h7, ite_false, mid_small ha, Bool.false_eq_true, g, decide_false, r5]
    have k := hAll_near HR.H (z := d64 0) ⟨hK, HR.ok, HR.ok3, HR.h, one_val.1, one_val.2, zero_val.1, zero_val.2, fa, fx, a0, a1.le, xp, x1, HE, rfl, E7⟩
    have em : serF b R 5 a one one (ExecFloat.Binary.sqrt one) x = hM b (R.F 5) one (d64 0) a x := by
      unfold serF hM smS; simp only [ha, ite_true]
    rw [em]
    have ep : tailE b K E El (onePair (hM b (R.F 5) one (d64 0) a x).1 (hM b (R.F 5) one (d64 0) a x).2).1 (onePair (hM b (R.F 5) one (d64 0) a x).1 (hM b (R.F 5) one (d64 0) a x).2).2 =
        hP b K (R.F 5) one (d64 0) a x E El := rfl
    have eq : (if E < one then qH b K E El (hM b (R.F 5) one (d64 0) a x).1 (hM b (R.F 5) one (d64 0) a x).2 else comp (hP b K (R.F 5) one (d64 0) a x E El)) =
        hQ b K (R.F 5) one (d64 0) a x E El := rfl
    rw [ep, eq]
    refine ⟨?_, ?_⟩
    · cases c
      · simpa [pqR] using k.1
      · simpa [pqR] using k.2.1
    · rintro rfl a5 V V0 V1 hV
      simp only [ite_true]
      have qt := Q_tiny ap a1.le (le_trans (by norm_num) x0)
      have q := k.2.2 V V0 V1 (hV.trans ((mul_le_mul_of_nonneg_left qt (by positivity)).trans (by
        have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 129 * 746 ≤ 1 / 2 ^ 60) ap.le
        linarith only [this]))) (by
          have : (1 : ℝ) / 2 ^ 150 * 745 < 1 := by norm_num
          linarith only [this, Eb, a5])
      exact ⟨q.1, fun _ => q.2.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (by positivity)) V0.le)⟩

end Mathri.Special.GammaInc.F64
