/-
The contract of the residual (`ConAt`) for `a < 1` (`con_small`).
-/
module

public import Mathri.Special.GammaIncInv.F64.ConBig
public import Mathri.Special.GammaIncInv.F64.SmNR
public import Mathri.Special.GammaIncInv.F64.SmFrac
import Mathri.Special.GammaIncInv.F64.Good
import Mathri.Special.GammaIncInv.ExpSm
import Mathri.Special.GammaIncInv.SlopeL
import Mathri.Special.GammaInc.ExpSAll
import Mathri.Special.GammaInc.ExpRed
import Mathri.Special.GammaInc.F64.Cert.Rows
import Mathri.Special.GammaInc.Vanish
import Mathri.Special.GammaInc.SmallK
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Erf Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F64

set_option exponentiation.threshold 2000

private theorem c4 : Fin64 (d64 4616189618054758400) ∧ val (d64 4616189618054758400) = 4 := by
  have := of_decodes (w := 4616189618054758400) (q := 4) (by decide +kernel); push_cast at this; exact this
private theorem c760 : Fin64 (d64 4649896246515859456) ∧ val (d64 4649896246515859456) = 760 := by
  have := of_decodes (w := 4649896246515859456) (q := 760) (by decide +kernel); push_cast at this; exact this
private theorem c40 : Fin64 (d64 4427038433705197568) ∧ val (d64 4427038433705197568) = 1 / 2 ^ 40 := by
  have := of_decodes (w := 4427038433705197568) (q := 1 / 2 ^ 40) (by decide +kernel); push_cast at this; exact this

private theorem one_div_one' : (one / one : Binary64) = one := by decide +kernel
private theorem far1 : decide (d64 4616189618054758400 * one < (if decide (d64 13830554455654793216 < one) = true then d64 9110782046170513408 else one)) = true := by decide +kernel
private theorem mm1 : decide (d64 13830554455654793216 < one) = true := by decide +kernel

/-- The residual where `a < 1`. -/
theorem restT_sm (f : Bool) (K : Ker64) (T : Tabs) {a x E El ph pl qh ql : Binary64} (gt : Bool) :
    restT f K T a x one one E El true gt ph pl qh ql =
      (let r := if decide (d64 4616189618054758400 < x) = true then 6#32 else 5#32
       let m := if gt = true then fr4T f T a one one (ExecFloat.Binary.sqrt one) x r true else se4T f T a one one (ExecFloat.Binary.sqrt one) x r true
       (if decide (a < d64 4427038433705197568) = true then (if gt = true then logRT f T E El m.1 m.2.1 qh ql else nRT E El qh ql m.2.2.1 m.2.2.2.1)
          else logRT f T E El m.1 m.2.1 (if gt = true then qh else ph) (if gt = true then ql else pl),
        slopeT f K a one (ExecFloat.Binary.sqrt one) x (m.1 + m.2.1) r true gt, ())) := by
  unfold restT GammaInc.F64.bnd
  simp only [ite_true, mm1]
  have F : decide (d64 4616189618054758400 * one < d64 9110782046170513408) = true := by have := far1; simp only [mm1, ite_true] at this; exact this
  rw [F]
  unfold nRT dsN dN
  cases gt <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  rfl

theorem resT_sm (f : Bool) (K : Ker64) {T : Tabs} (hL : T.LogOk) {a x ph pl qh ql : Binary64} (ha : a < one) :
    resT f K T a x ph pl qh ql =
      (let e := eF f a one one x (x * (if decide (x < d64 2535526590209589248) = true then d64 7309342195222315008 else d64 4607182418800017408))
         (if decide (x < d64 2535526590209589248) = true then 0x258#64 else 0x0#64)
       if d64 4649896246515859456 < e.1 then (e.1, one, ()) else restT f K T a x one one e.1 e.2 true (decide (one < x)) ph pl qh ql) := by
  have hs : decide (a < one) = true := decide_eq_true ha
  have h := expoT_eq f hL a one one x (x * (if decide (x < d64 2535526590209589248) = true then d64 7309342195222315008 else d64 4607182418800017408))
         (if decide (x < d64 2535526590209589248) = true then 0x258#64 else 0x0#64)
  rw [hs] at h
  unfold resT GammaInc.F64.bnd
  rw [show (d64 4607182418800017408 : Binary64) = one from rfl] at *
  beta_reduce
  rw [hs]
  have t : ∀ u v : Binary64, (if true = true then u else v) = u := fun _ _ => rfl
  rw [t, one_div_one', h]
  exact if_congr decide_eq_true_iff rfl rfl

/-- **The contract for `a < 1`.** `HP`, `HQ`: the given values that `resT` uses at `x`. -/
theorem con_small (f : Bool) {K : Ker64} (hK : ChKerGood K) {a ph pl qh ql x : Binary64} {X : ℝ} (fa : Fin64 a) (a0 : 1 / 2 ^ 460 ≤ val a) (a1 : val a < 1) (fx : Fin64 x) (x0 : 1 / 2 ^ 1074 ≤ val x)
    (x2 : val x ≤ 2 ^ 122) (X0 : 0 < X) (HQ : 1 < val x ∨ val a < 1 / 2 ^ 40 → VOk qh ql (igammac (val a) X))
    (HP : val x ≤ 1 → 1 / 2 ^ 40 ≤ val a → VOk ph pl (igamma (val a) X) ∧ val ph + val pl = igamma (val a) X) : ConAt f K GammaInc.F64.Data.T a ph pl qh ql X x := by
  have ha : a < one := by rw [lt_iff fa one_val.1, one_val.2]; exact a1
  have ap : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have xp : 0 < val x := lt_of_lt_of_le (by positivity) x0
  have x2' : val x ≤ 2 ^ 498 := x2.trans (by norm_num)
  have hS : sideT a x = decide (one < x) := by
    unfold sideT; rw [show (d64 4607182418800017408 : Binary64) = one from rfl]; simp only [ha, decide_true, ite_true]
  unfold ConAt
  rw [hS, resT_sm f K Cert.Rows.log_ok ha]
  obtain ⟨off, ho, eo, fN, hN, n1, n2⟩ := sx_ok fx x0 x2
  rw [eo]
  generalize x * (if decide (x < d64 2535526590209589248) = true then d64 7309342195222315008 else d64 4607182418800017408) = xN at *
  rw [← hN] at n1 n2
  have red := red_near (a := one) (ia := one) one_val.1 one_val.1 fx fN one_val.2.ge (by rw [one_val.2]; norm_num) (by rw [one_val.2, div_one, roundAt_of_onGrid (by simpa using onGrid_int 1 (by norm_num))]) xp x2' hN n1 n2 ho
    (by rw [one_val.2, div_one]; exact le_trans (by norm_num) x0)
  have hgt := lt_iff one_val.1 fx
  rw [one_val.2] at hgt
  have fX : Fin64 (if one < x then x else d64 0) ∧ val (if one < x then x else d64 0) = if 1 < val x then val x else 0 := by
    by_cases g : one < x
    · rw [ite_eq_left g, ite_eq_left (hgt.1 g)]; exact ⟨fx, rfl⟩
    · rw [ite_eq_right g, ite_eq_right (hgt.not.1 g)]; exact zero_val
  have x0' : 1 / 2 ^ 1090 ≤ val x := le_trans (by norm_num) x0
  have HE := eSAll_near f red one_val.2 fa a0 a1.le x0' fX.1 fX.2
  have HA := fun (h : val x ≤ 1) => eSAll_abs f red one_val.2 fa a0 a1.le x0' h fX.1 (by rw [fX.2, ite_eq_right (not_lt.2 h)])
  rw [fX.2] at HE
  have eE : eF f a one one x xN (BitVec.ofNat 64 off) = eSAll f a one x (if one < x then x else d64 0) (redX (xN * one) xN) (cvt64F (redK (xN * one) - BitVec.ofNat 64 off)) (redI (xN * one)).toNat := by
    unfold eF eSAll; simp only [ha, ite_true]
  rw [eE]
  clear red eE fX
  generalize eSAll f a one x (if one < x then x else d64 0) (redX (xN * one) xN) (cvt64F (redK (xN * one) - BitVec.ofNat 64 off)) (redI (xN * one)).toNat = e at *
  obtain ⟨E, El⟩ := e
  dsimp only at *
  have L7 := lt_iff c760.1 HE.fE
  rw [c760.2] at L7
  have L4 := lt_iff c4.1 fx
  rw [c4.2] at L4
  have L40 := lt_iff fa c40.1
  rw [c40.2] at L40
  by_cases g : one < x
  · -- above 1
    have g' := hgt.1 g
    simp only [g', ite_true] at HE
    have HV := HQ (.inl g')
    simp only [g, decide_true]
    have lg := Real.log_nonneg g'.le
    have aL := mul_nonneg ap.le lg
    have W0 : 0 ≤ val x - val a * Real.log (val x) := by have := half_le_W a1.le g'.le; linarith only [this, g']
    by_cases h7 : d64 4649896246515859456 < E
    · right
      simp only [h7, ite_true]
      have e7 := L7.1 h7
      have hh := abs_le.1 HE.hi
      have W7 : 759 ≤ val x - val a * Real.log (val x) := by
        by_contra h
        have h2 := mul_le_mul_of_nonneg_right (by norm_num : (101 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1 / 10000) W0
        linarith only [hh.2, h2, e7, not_le.1 h]
      refine far_ok HV ap xp ?_ W7 HE.fE (by linarith only [e7]) ?_
      · have q := Q_small ap a1.le g'.le
        have k := mul_le_mul_of_nonneg_right (by linarith only [a1] : 272 / 100 * val a ≤ 3) (Real.exp_pos (-(val x - val a * Real.log (val x)))).le
        exact q.trans k
      · have h2 := mul_le_mul_of_nonneg_right (by norm_num : (101 : ℝ) / 100 * (1 / 2 ^ 53) ≤ 1) W0
        norm_num at *; linarith only [hh.2, h2, x2, aL]
    · left
      have E7 : val E ≤ 760 := not_lt.1 (L7.not.1 h7)
      simp only [h7, ite_false]
      rw [restT_sm]
      obtain ⟨F5, F6⟩ := frac_sm f HE E7 fa fx a0 a1.le g'.le x2' rfl
      obtain ⟨r, p, q, hm, FF⟩ : ∃ (r : BitVec 32) (p q : Binary64), (r = (if decide (d64 4616189618054758400 < x) = true then 6#32 else 5#32) ∧
          fr4T f GammaInc.F64.Data.T a one one (ExecFloat.Binary.sqrt one) x r true = (p, q, d64 0, d64 0, ())) ∧ Fac true (val a) (val x) E El p q := by
        by_cases k : d64 4616189618054758400 < x
        · exact ⟨6#32, _, _, ⟨by simp only [k, decide_true, ite_true], fr4S_eq6 f _ a _ x⟩, F6 (L4.1 k).le⟩
        · exact ⟨5#32, _, _, ⟨by simp only [k, decide_false, Bool.false_eq_true, ite_false], fr4S_eq5 f _ a _ x⟩, F5 (not_lt.1 (L4.not.1 k))⟩
      obtain ⟨hr, hm⟩ := hm
      dsimp only
      rw [← hr]
      simp only [ite_true, hm, ite_self]
      have Wle := W_le' HE E7
      have eW : |val E + val El - (val x - val a * Real.log (val x))| ≤ 1 / 2 ^ 51 := HE.sum.trans ((mul_le_mul_of_nonneg_left Wle (by positivity)).trans (by norm_num))
      obtain ⟨h1, h2, h3, h4⟩ := fh_near FF eW
      obtain ⟨g1, g2⟩ := slopeT_small f hK (ia := one) (sa := ExecFloat.Binary.sqrt one) (r := r) true fa a0 a1.le fx xp (fun h => by simp at h) h1 h2 h3 h4
      have G1 := slpQ_ge1 ap a1.le xp
      have S := scS_le (a := val a) (G := slp true (val a) (val x)) (n := 2 * |slp true (val a) (val x)|) xp (by linarith only [G1, xp]) (by rw [abs_of_pos ap]; linarith only [a1, G1, g'])
        (by linarith only [G1, g']) (by linarith only [G1, g'])
      have S1 : 1 / 2 ^ 800 ≤ |slp true (val a) (val x)| := le_trans (by norm_num) (g'.le.trans G1)
      obtain ⟨fE, fEl, fp, fq, hpq, P1, M, W, δ, ε, hF, M0, M1, w0, w1, hM, δ1, hE, ε1, hEl, tot⟩ := FF
      obtain ⟨vf, vfl, v0, v1, vl1, vl0, vp, hv⟩ := HV
      exact logRT_good f Cert.Rows.log_ok fE fEl fp fq vf vfl hpq P1 v0 v1 vl1 vl0 hF M0 M1 w0 w1 hM δ1 hE ε1 hEl vp hv (by norm_num) S1 tot
        (.inr (S.trans (by norm_num; linarith only [G1, xp]))) g1 g2
  · -- up to 1
    have g' := not_lt.1 (hgt.not.1 g)
    have HA := HA g'
    simp only [not_lt.2 g', ite_false, zero_sub] at HE
    rw [mul_neg] at HA
    simp only [g, decide_false]
    have L2 : -Real.log (val x) ≤ 745 := by
      have h := Real.log_le_log (by positivity) x0
      rw [one_div, Real.log_inv, Real.log_pow] at h
      push_cast at h; linarith only [h, Real.log_two_lt_d9]
    have L0 : 0 ≤ -Real.log (val x) := neg_nonneg.2 (Real.log_nonpos xp.le g')
    have h7 : ¬ d64 4649896246515859456 < E := by
      rw [L7]
      have hh := (abs_le.1 HE.hi).2
      have W1 : -(val a * Real.log (val x)) ≤ 745 := by have := mul_le_mul a1.le L2 L0 zero_le_one; linarith only [this]
      norm_num at hh ⊢; linarith only [hh, W1]
    have k5 : decide (d64 4616189618054758400 < x) = false := decide_eq_false (by rw [L4]; linarith only [g'])
    simp only [h7, ite_false]
    rw [restT_sm]
    simp only [k5, Bool.false_eq_true, ite_false, se4S_eq]
    by_cases k : a < d64 4427038433705197568
    · simp only [k, decide_true, ite_true]
      obtain ⟨vf, vfl, v0, v1, vl1, vl0, vp, hv⟩ := HQ (.inr (L40.1 k))
      have e : igammac (val a) X = 1 - igamma (val a) X := rfl
      exact n_good f hK fa a0 (L40.1 k).le fx x0' g' HE HA vf vfl (lt_of_lt_of_le (by positivity) v0) vl1 (igamma_pos ap X0) (by change igamma (val a) X < 1; linarith only [vp, e]) hv
    · simp only [k, decide_false, Bool.false_eq_true, ite_false]
      obtain ⟨⟨vf, vfl, v0, v1, vl1, vl0, vp, hv⟩, e⟩ := HP g' (not_lt.1 (L40.not.1 k))
      left
      change RGood false _ _ (igamma (val a) X) _ _
      rw [← e]
      exact p_good f hK fa (not_lt.1 (L40.not.1 k)) a1.le fx x0' g' HE HA vf vfl v0 v1 vl1 vl0

end Mathri.Special.GammaIncInv.F64
