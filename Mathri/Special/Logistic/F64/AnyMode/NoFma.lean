/-
`mathri_logistic_p2` outside round-to-nearest (`Mathri.AltMode64`):
`Mathri.Special.Logistic.F64.AnyMode.lgFn`, in the caller's mode on every input, within 4 ulp,
without FMA and without an axiom.
-/
module

public import Mathri.Special.Logistic.F64.AnyMode.NoFmaFn
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import Mathri.Special.Logistic.F64.AnyMode.NoFma.Arms
import Mathri.Special.Logistic.F64.AnyMode.NoFma.Sum
public import Mathri.Special.Logistic.F64.P2.Inst
public import Mathri.Special.Logistic.Promise
public import Mathri.Promise.Alt64
import Mathri.Special.F64.QuotMaskM.Spec
import Mathri.Special.F64.QuotMaskM.Num
import Mathri.F64.Exact
import Mathri.Special.F64.TrigQuotM
import Mathri.Special.F64.NearU
import Mathri.Special.F64.UlpRel
import Mathri.Exp.F64.AnyMode.NoFma.KerSpec
import Mathri.Real.Exp2
import Mathri.F64.Scale
import Mathri.F64.Class
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Ops
import Mathri.F64.FastSum
import Mathri.F64.ModeOut

@[expose] public section

namespace Mathri.Special.Logistic.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Special.F64 Mathri.Exp FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **`-40 ≤ x < 40`**: `1/(1 + e^-x)`. -/
private theorem mid_arm {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {z : Binary64}
    (hz : Fin64 z) (hlo : |val z| ≤ 40) :
    let t := acKerNf m z
    Fin64 (lgQ m t.1 t.2.1 t.2.2) ∧
      |val (lgQ m t.1 t.2.1 t.2.2) - 1 / (1 + Real.exp (val z))| ≤
        ulp (1 / (1 + Real.exp (val z))) := by
  have ha : |val z| < 708 := hlo.trans_lt (by norm_num)
  obtain ⟨ie, T, i1, i2, eW, fth, ffl, a1, a2, a3, a4, T1, T2, eT⟩ := ker (m := m) hz ha
  intro t
  set th := t.1 with hth
  set fl := t.2.1 with hfl
  have pk := two_zpow_pos ie
  have z' := abs_le.1 hlo
  have E1 : Real.exp (val z) ≤ 2 ^ (58 : ℤ) := by
    refine exp_le_two _ _ ?_
    rw [div_le_iff₀ Mathri.Real.log2_pos]
    push_cast
    linarith only [z'.2, l2.1]
  have E0 : (2 : ℝ) ^ (-58 : ℤ) ≤ Real.exp (val z) := by
    refine two_le_exp _ _ ?_
    rw [le_div_iff₀ Mathri.Real.log2_pos]
    push_cast
    linarith only [z'.1, l2.1]
  have i59 : ie ≤ 59 := by
    have h1 : (2 : ℝ) ^ ie ≤ 2 ^ (59 : ℤ) := by
      have h2 : (99 : ℝ) / 100 * 2 ^ ie ≤ T * 2 ^ ie := mul_le_mul_of_nonneg_right T1 pk.le
      have h3 : (2 : ℝ) ^ (59 : ℤ) = 2 * 2 ^ (58 : ℤ) := by
        rw [← zpow_one_add₀ (by norm_num)]; norm_num
      linarith only [h2, h3, E1, eT, pk]
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  have i60 : -60 ≤ ie := by
    have h1 : (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ ie := by
      have h2 : T * 2 ^ ie ≤ 3 * 2 ^ ie := mul_le_mul_of_nonneg_right T2 pk.le
      have h3 : (2 : ℝ) ^ (-58 : ℤ) = 4 * 2 ^ (-60 : ℤ) := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
      have h4 := two_zpow_pos (-60)
      linarith only [h2, h3, h4, E0, eT]
    exact (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  -- the scale
  obtain ⟨fo, vo⟩ := of1
  have tn : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wOne : Binary64) = wOne :=
    toNatBits_ofNatBits64 _ (by decide)
  have sw := scale_word fo ie (by rw [vo]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    (by rw [vo, one_mul]; exact two_pow i1) (by
      rw [vo, one_mul]; exact zpow_lt_zpow_right₀ (by norm_num) (by omega))
  rw [vo, one_mul, tn] at sw
  have eS : (0x3ff0000000000000#64 + expW t.2.2) = BitVec.ofNat 64 wOne + BitVec.ofInt 64 (ie * 2 ^ 52) := by
    rw [show expW t.2.2 = _ from eW]; rfl
  unfold lgQ
  rw [eS]
  generalize hS : (ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 wOne + BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64) = S at sw
  dsimp only
  obtain ⟨fS, vS⟩ := sw
  have thp : 0 < val th := lt_of_lt_of_le zero_lt_one a1
  have Alo : (2 : ℝ) ^ ie ≤ val th * 2 ^ ie := le_mul_of_one_le_left pk.le a1
  have Ahi : val th * 2 ^ ie ≤ 2 ^ (70 : ℤ) := by
    refine (mul_le_mul a2 (two_pow i59) pk.le (by norm_num)).trans ?_
    rw [← zpow_one_add₀ (by norm_num)]
    exact two_pow (by norm_num)
  have Ap : 0 < val th * 2 ^ ie := mul_pos thp pk
  have A70 : (2 : ℝ) ^ (-70 : ℤ) ≤ val th * 2 ^ ie := (two_pow (by omega)).trans Alo
  have gA : OnGrid (val th * 2 ^ ie) := tq_grid (onGrid_val fth) (by
    rw [abs_of_pos Ap]; exact (two_pow (by norm_num)).trans A70)
  obtain ⟨fA, vA⟩ := tq_scale m fth fS vS gA (by
    rw [abs_of_pos Ap]; exact Ahi.trans_lt (zpow_lt_zpow_right₀ (by norm_num) (by norm_num)))
  have bfl : |val fl * 2 ^ ie| ≤ val th * 2 ^ ie / 2 ^ 12 := by
    rw [abs_mul, abs_of_pos pk, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right a3 pk.le
  have A70' : val th * 2 ^ ie ≤ 2 ^ (1023 : ℤ) := Ahi.trans (two_pow (by norm_num))
  obtain ⟨fB, vB⟩ := mulM_spec m ffl fS (by
    rw [vS]; exact bfl.trans ((div_le_self Ap.le (by norm_num)).trans A70'))
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ val th * 2 ^ ie / 2 ^ 100 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right A70 (by positivity))
    rw [show (2 : ℝ) ^ (-70 : ℤ) = 1 / 2 ^ 70 by rw [zpow_neg, one_div]; norm_cast, div_div, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have eB : |val (ExecFloat.Binary.mul fl S m) - val fl * 2 ^ ie| ≤ val th * 2 ^ ie / 2 ^ 63 := by
    rw [vB, vS]
    refine (qm_err m _).trans ?_
    have h2 := mul_le_mul_of_nonneg_left bfl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
    have h3 : 1 / 2 ^ 52 * (val th * 2 ^ ie / 2 ^ 12) + val th * 2 ^ ie / 2 ^ 100 ≤
        val th * 2 ^ ie / 2 ^ 63 := by
      have : (1 : ℝ) / 2 ^ 52 * (1 / 2 ^ 12) + 1 / 2 ^ 100 ≤ 1 / 2 ^ 63 := by norm_num
      have := mul_le_mul_of_nonneg_right this Ap.le
      linarith only [this]
    linarith only [h2, h3, tiny]
  have bB : |val (ExecFloat.Binary.mul fl S m)| ≤ val (ExecFloat.Binary.mul th S m) / 2 ^ 11 := by
    rw [vA]
    have h1 := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul fl S m)) (val fl * 2 ^ ie)
    have h2 : val th * 2 ^ ie / 2 ^ 63 + val th * 2 ^ ie / 2 ^ 12 ≤ val th * 2 ^ ie / 2 ^ 11 := by
      have : (1 : ℝ) / 2 ^ 63 + 1 / 2 ^ 12 ≤ 1 / 2 ^ 11 := by norm_num
      have := mul_le_mul_of_nonneg_right this Ap.le
      linarith only [this]
    linarith only [h1, h2, eB, bfl]
  have H := one_plus m fA fB (by rw [vA]; exact A70) (by rw [vA]; exact Ahi) bB
  obtain ⟨fs, f2, es, e2, slo, shi⟩ := H
  obtain ⟨fz, vz⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at vz
  have E := Real.exp_pos (val z)
  set v := 1 / (1 + Real.exp (val z)) with hv
  have vp : 0 < v := by positivity
  have v59 : (2 : ℝ) ^ (-600 : ℤ) ≤ |v| := by
    rw [abs_of_pos vp, hv, le_div_iff₀ (by positivity)]
    have h1 : (2 : ℝ) ^ (58 : ℤ) = 2 ^ 58 := zpow_natCast _ 58
    have h2 : (2 : ℝ) ^ (-600 : ℤ) ≤ 1 / 2 ^ 60 := by
      refine (two_pow (by norm_num : (-600 : ℤ) ≤ -60)).trans (le_of_eq ?_)
      rw [zpow_neg, one_div]; norm_cast
    have h3 : (1 : ℝ) / 2 ^ 60 * (1 + 2 ^ 58) ≤ 1 := by norm_num
    refine le_trans (mul_le_mul h2 (by linarith only [E1, h1] : 1 + Real.exp (val z) ≤ 1 + 2 ^ 58)
      (by positivity) (by positivity)) h3
  have p80 : (2 : ℝ) ^ (80 : ℤ) ≤ 2 ^ (390 : ℤ) := two_pow (by norm_num)
  generalize lgS2 m (ExecFloat.Binary.mul th S m) (ExecFloat.Binary.mul fl S m) = e2v at f2 es e2 ⊢
  generalize lgS m (ExecFloat.Binary.mul th S m) (ExecFloat.Binary.mul fl S m) = s at fs es e2 slo shi ⊢
  have sp : 0 < val s := lt_of_lt_of_le (by norm_num) slo
  refine qm_faithful hm (N := ExecFloat.Binary.ofNatBits wOne) (e1 := ExecFloat.Binary.ofNatBits 0)
    (D := s) (e2 := e2v) ⟨fo, fz, fs, f2, ?_, ?_, ?_, ?_, ?_, ?_⟩ v59 ?_
  · rw [vo, abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
  · rw [vo, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num)
  · rw [abs_of_pos sp]
    refine le_trans (two_pow (by norm_num : (-390 : ℤ) ≤ -1)) (le_trans (le_of_eq ?_) slo)
    rw [zpow_neg_one, one_div]
  · rw [abs_of_pos sp]; exact shi.trans p80
  · rw [vz, abs_zero]; positivity
  · rwa [abs_of_pos sp]
  · rw [vo, vz, add_zero, hv]
    have bE : (0 : ℝ) < 1 + Real.exp (val z) := by positivity
    have near : |val s + val e2v - (1 + Real.exp (val z))| ≤ |1 + Real.exp (val z)| / 2 ^ 59 := by
      rw [abs_of_pos bE]
      have h1 := abs_sub_le (val s + val e2v)
        (1 + val (ExecFloat.Binary.mul th S m) + val (ExecFloat.Binary.mul fl S m))
        (1 + Real.exp (val z))
      have eE : Real.exp (val z) = T * 2 ^ ie := eT
      have h2 : |1 + val (ExecFloat.Binary.mul th S m) + val (ExecFloat.Binary.mul fl S m) -
          (1 + Real.exp (val z))| ≤ Real.exp (val z) / 2 ^ 60 + val th * 2 ^ ie / 2 ^ 63 := by
        rw [vA]
        have e4 : 1 + val th * 2 ^ ie + val (ExecFloat.Binary.mul fl S m) - (1 + Real.exp (val z)) =
            (val th + val fl - T) * 2 ^ ie + (val (ExecFloat.Binary.mul fl S m) - val fl * 2 ^ ie) := by
          rw [eE]; ring
        rw [e4]
        refine (abs_add_le _ _).trans (add_le_add ?_ eB)
        rw [abs_mul, abs_of_pos pk, eE, ← div_mul_eq_mul_div]
        exact mul_le_mul_of_nonneg_right a4 pk.le
      have h3 : val th * 2 ^ ie ≤ 4 * Real.exp (val z) := by
        have h4 : val th ≤ 4 * T := by linarith only [a2, T1]
        have := mul_le_mul_of_nonneg_right h4 pk.le
        rw [mul_assoc, ← eE] at this
        exact this
      have h5 : val th * 2 ^ ie / 2 ^ 63 ≤ Real.exp (val z) / 2 ^ 61 := by
        refine (div_le_div_of_nonneg_right h3 (by positivity)).trans (le_of_eq (by ring))
      rw [vA] at es
      have h6 : (1 + val th * 2 ^ ie) / 2 ^ 90 ≤ (1 + Real.exp (val z)) / 2 ^ 88 := by
        have h7 : 1 + val th * 2 ^ ie ≤ 4 * (1 + Real.exp (val z)) := by linarith only [h3]
        exact (div_le_div_of_nonneg_right h7 (by positivity)).trans (le_of_eq (by ring))
      have h8 : (1 + Real.exp (val z)) / 2 ^ 88 + (Real.exp (val z) / 2 ^ 60 + Real.exp (val z) / 2 ^ 61) ≤
          (1 + Real.exp (val z)) / 2 ^ 59 := by
        have : (1 : ℝ) / 2 ^ 88 + (1 / 2 ^ 60 + 1 / 2 ^ 61) ≤ 1 / 2 ^ 59 := by norm_num
        have h9 := mul_le_mul_of_nonneg_right this bE.le
        have h10 : Real.exp (val z) / 2 ^ 60 ≤ (1 + Real.exp (val z)) / 2 ^ 60 :=
          div_le_div_of_nonneg_right (by linarith only []) (by positivity)
        have h11 : Real.exp (val z) / 2 ^ 61 ≤ (1 + Real.exp (val z)) / 2 ^ 61 :=
          div_le_div_of_nonneg_right (by linarith only []) (by positivity)
        linarith only [h9, h10, h11]
      rw [vA] at h1 h2
      linarith only [h1, h2, h5, h6, h8, es]
    refine (qm_quo (A := 1) bE.ne' ?_ near).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num))
    rw [sub_self, abs_zero]; positivity

/-- **`logistic` in the directed modes**, within 4 ulp. -/
theorem lgF_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64}
    (hx : Fin64 x) : Fin64 (lgF expFar m x) ∧
      |val (lgF expFar m x) - logistic (val x)| ≤ 4 * ulp (logistic (val x)) := by
  have u0 : 0 ≤ ulp (logistic (val x)) :=
    le_trans (mul_nonneg (by positivity) (logistic_pos _).le) (ulp_low (logistic_pos _))
  have c40 := of_decodes (w := w40) (q := 40) (by decide +kernel)
  have cM40 := of_decodes (w := wM40) (q := -40) (by decide +kernel)
  have cFar := of_decodes (w := wFar) (q := -707) (by decide +kernel)
  push_cast at c40 cM40 cFar
  have ltw : ∀ {w : Nat} {q : ℝ}, Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary64) = q →
      (decide (x < ExecFloat.Binary.ofNatBits w) = true ↔ val x < q) := by
    intro w q h
    rw [decide_eq_true_eq, lt_iff hx h.1, h.2]
  unfold lgF
  split_ifs with h1 h2 h3 h4
  · have hf : val x < -707 := (ltw cFar).1 h2
    have W := (Mathri.Exp.F64.AnyMode.NoFma.Inst.wide_spec "exp_any_nf_wide" m hm).1 x hx (by
      have := Mathri.Real.log2_pos
      linarith only [hf, this])
    rw [zpow_zero, one_mul] at W
    exact ⟨W.1, far_arm hf.le W.2⟩
  · have hhi : val x < -40 := (ltw cM40).1 h3
    have hlo : -707 ≤ val x := not_lt.1 (mt (ltw cFar).2 h2)
    have H := near_arm hm hx hlo hhi
    exact ⟨H.1, H.2.trans (by linarith only [u0])⟩
  · have hlo : -40 ≤ val x := not_lt.1 (mt (ltw cM40).2 h3)
    have hhi : val x < 40 := (ltw c40).1 h1
    have nz : val (-x) = -val x := val_neg hx
    have H := mid_arm hm (neg_fin hx) (by rw [nz, abs_neg, abs_le]; exact ⟨hlo, hhi.le⟩)
    dsimp only at H
    rw [nz] at H
    exact ⟨H.1, H.2.trans (by unfold logistic at u0 ⊢; linarith only [u0])⟩
  · have h40 : 40 ≤ val x := not_lt.1 (mt (ltw c40).2 h1)
    obtain ⟨fo, vo⟩ := of1
    refine ⟨fo, ?_⟩
    rw [vo]
    exact (one_arm h40).trans (by linarith only [u0])
  · have h40 : 40 ≤ val x := not_lt.1 (mt (ltw c40).2 h1)
    refine absurd (decide_eq_true ?_) h4
    rw [lt_iff cM40.1 hx, cM40.2]
    linarith only [h40]

/-- Off the finite inputs: `1` at `+∞`, `+0` at `-∞`, a NaN at a NaN. -/
theorem lgF_ends {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (lgF expFar m x) = true) ∧
      lgF expFar m inf64 = ExecFloat.Binary.ofNatBits 0x3ff0000000000000 ∧
      lgF expFar m ninf64 = zero64 := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have a : ∀ y : Binary64, ¬ x < y := fun y => ExecFloat.Binary.not_lt_of_isNaN (Or.inl hx)
    have b : ∀ y : Binary64, ¬ y < x := fun y => ExecFloat.Binary.not_lt_of_isNaN (Or.inr hx)
    unfold lgF
    rw [ite_eq_right (by simpa using a _), ite_eq_right (by simpa using b _)]
    unfold ExecFloat.Binary.isNaN at *
    rw [ExecFloat.Binary.toModel_add]
    exact Model.isNaN_add_of_isNaN (Or.inl hx) _
  · have a : ¬ (inf64 < (ExecFloat.Binary.ofNatBits w40 : Binary64)) := by decide +kernel
    have b : (ExecFloat.Binary.ofNatBits wM40 : Binary64) < inf64 := by decide +kernel
    unfold lgF
    rw [ite_eq_right (by simpa using a), ite_eq_left (decide_eq_true b)]
    rfl
  · have a : ninf64 < (ExecFloat.Binary.ofNatBits w40 : Binary64) := by decide +kernel
    have b : ninf64 < (ExecFloat.Binary.ofNatBits wFar : Binary64) := by decide +kernel
    unfold lgF
    rw [ite_eq_left (decide_eq_true a), ite_eq_left (decide_eq_true b)]
    exact (Mathri.Exp.F64.AnyMode.NoFma.Inst.wide_spec "exp_any_nf_wide" m hm).2.2.2.2.2

private theorem every (x : Binary64) : alt64Cond wEvery64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show wEvery64.toNat = 2 ^ 64 - 1 by rfl]
  omega

set_option compiler.extract_closed false in
/-- The program of `mathri_logistic_p2` outside round-to-nearest. -/
def anyFn : Fn1D := lgFn expFar "mathri_logistic_p2_any"

theorem anyFn_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Spec64 DomAll logistic LogisticEnds64 (anyFn.runM m) 2 := by
  rw [show anyFn.runM m = lgF expFar m from funext fun x => by unfold anyFn; rw [lgFn_runM]]
  refine ⟨fun x hx _ => ?_, lgF_ends hm⟩
  rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
  exact lgF_spec hm hx

/-- The entry for `Mathri.Registry.altModes64NoFma`. -/
def p2 : AltMode64 where
  F := logistic64
  onRun g := fun | .cr => False | .p n => Spec64 DomAll logistic LogisticEnds64 g n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofLogistic P2.Inst.logistic_p2
  alt := anyFn
  bound := wEvery64
  anyMode m hm := by
    have hf := P2.Inst.logistic_p2.sound
    by_cases hn : m = .nearest
    · have e : ∀ g : Fn1D, g.runAlt64 anyFn wEvery64 m = g.run := fun g => funext fun x => by
        unfold Fn1D.runAlt64; exact ite_eq_right (fun h => h.1 hn)
      change Spec64 DomAll logistic LogisticEnds64 (P2.Inst.logistic_p2.fn.runAlt64 anyFn wEvery64 m) 2
      rw [e]; exact hf
    have e : ∀ g : Fn1D, g.runAlt64 anyFn wEvery64 m = anyFn.runM m := fun g => funext fun x => by
      unfold Fn1D.runAlt64; exact ite_eq_left ⟨hn, every x⟩
    change Spec64 DomAll logistic LogisticEnds64 (P2.Inst.logistic_p2.fn.runAlt64 anyFn wEvery64 m) 2
    rw [e]
    exact anyFn_spec (hm.resolve_left hn)
  theorem_ := "Mathri.Special.Logistic.F64.AnyMode.p2"

end Mathri.Special.Logistic.F64.AnyMode
