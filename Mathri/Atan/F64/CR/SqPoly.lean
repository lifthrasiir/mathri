/-
Floating-point error bounds for the double-double polynomial `sqCrPoly`, the degree-5 derivative
polynomial `sqCrQEval`, and the FMA / NoFma primitives `sqCrMA`, `sqCrTP`, `sqCrRes` of
`Mathri.Atan.F64.CR.SqFn`.

Every bound holds uniformly for both `fm = true` (FMA) and `fm = false` (NoFma):
* `sqCrPoly_spec`: on `0 ≤ w ≤ 1/4`, `ph + pl` is within `11 / 2^67` of `hb sqCrP w` (so
  `w · |ph + pl - hb sqCrP w| ≤ 11 / 2^69`), with `1/7 ≤ ph ≤ 1/5` and `|pl| ≤ 1 / 2^50`.
* `sqCrQEval_spec`: on `0 ≤ w ≤ 1/4`, `qd` is within `1 / 2^50` of `hb sqCrQ w`, with `|qd| ≤ 1/4`.
-/
module

public import Mathri.Atan.F64.CR.SqFn
public import Mathri.Atan.F64.P0.SqPoly
public import Mathri.F64.FastSum
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan.F64.CR.SqData Mathri.Sinh

set_option exponentiation.threshold 2000

private theorem add_ok_ {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 100) :
    Fin64 (a + b) ∧ val (a + b) = Model.roundAt fmt (val a + val b) := by
  have f : Fin64 (a + b) := add_fin fa fb (h.trans (by norm_num))
  exact ⟨f, add_val f⟩

private theorem sub_ex_ {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hg : OnGrid (val a - val b))
    (h : |val a - val b| ≤ 2 ^ 100) :
    Fin64 (a - b) ∧ val (a - b) = val a - val b := by
  have f : Fin64 (a - b) := sub_fin fa fb (h.trans (by norm_num))
  exact ⟨f, sub_exact f hg⟩

private theorem add_ex_ {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hg : OnGrid (val a + val b))
    (h : |val a + val b| ≤ 2 ^ 100) :
    Fin64 (a + b) ∧ val (a + b) = val a + val b := by
  have f : Fin64 (a + b) := add_fin fa fb (h.trans (by norm_num))
  exact ⟨f, add_exact f hg⟩

private theorem mul_ok_ {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 100) :
    Fin64 (a * b) ∧ val (a * b) = Model.roundAt fmt (val a * val b) := by
  have f : Fin64 (a * b) := mul_fin fa fb (h.trans (by norm_num))
  exact ⟨f, mul_val f⟩

/-! ## Unified FMA / NoFma primitive bounds -/

/-- Exact `Fast2Sum` `(a - (a + b)) + b = a + b - RN(a + b)` whenever `a = 0`, or
`0 ≤ a` and `0 ≤ b ≤ a`, or `1/2^100 ≤ |a|` and `|b| ≤ |a| / 4`. -/
theorem sqCr_f2s {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 8) (hb : |val b| ≤ 8)
    (hord : val a = 0 ∨ (0 ≤ val a ∧ 0 ≤ val b ∧ val b ≤ val a) ∨
      (1 / 2 ^ 100 ≤ |val a| ∧ |val b| ≤ |val a| / 4)) :
    Fin64 (a + b) ∧ Fin64 ((a - (a + b)) + b) ∧
      val (a + b) + val ((a - (a + b)) + b) = val a + val b ∧
      |val ((a - (a + b)) + b)| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 200 := by
  have hab : |val a + val b| ≤ 16 := (abs_add_le _ _).trans (by linarith only [ha, hb])
  obtain ⟨fs, es⟩ := add_ok_ fa fb (hab.trans (by norm_num))
  have hre : |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 200 := by
    rw [es]
    have hr := weaken_η (roundAt_err (val a + val b))
    linarith only [hr]
  have hs_abs : |val (a + b)| ≤ 17 := by
    have := abs_le_of_sub hre; linarith only [this, hab]
  have hsub_ex : Fin64 (a - (a + b)) ∧ val (a - (a + b)) = val a - val (a + b) := by
    have hdiff_b : |val a - val (a + b)| ≤ 25 := by
      have := abs_sub (val a) (val (a + b)); linarith only [this, ha, hs_abs]
    refine sub_ex_ fa fs ?_ (hdiff_b.trans (by norm_num))
    rcases hord with ha0 | ⟨ha0, hb0, hba⟩ | ⟨ha_lo, hq⟩
    · have hs : val (a + b) = val b := by
        rw [es, ha0, zero_add]; exact roundAt_of_onGrid (onGrid_val fb)
      rw [ha0, hs, zero_sub]; exact onGrid_neg (onGrid_val fb)
    · have h1 : val a ≤ val (a + b) := by
        rw [es]
        exact (roundAt_of_onGrid (onGrid_val fa)).symm.le.trans
          (Model.roundAt_mono fmt (by linarith only [hb0]))
      have h2 : val (a + b) ≤ 2 * val a := by
        rw [es]
        exact (Model.roundAt_mono fmt (by linarith only [hba])).trans
          (roundAt_of_onGrid (onGrid_two_mul (onGrid_val fa))).le
      have hst := sterbenz (onGrid_val fa) (onGrid_val fs) (by linarith only [h1, ha0]) h2
      rw [← hst]; exact onGrid_roundAt _
    · have h1 : 3 / 4 * |val a| ≤ |val a + val b| := by
        have := abs_sub_abs_le_abs_sub (val a) (-val b)
        rw [sub_neg_eq_add, abs_neg] at this; linarith only [this, hq]
      have h2 : |val a + val b| ≤ 5 / 4 * |val a| := by
        have := abs_add_le (val a) (val b); linarith only [this, hq]
      have hs_lo : |val a| / 2 ≤ |val (a + b)| := by
        have := abs_sub_abs_le_abs_sub (val a + val b) (val (a + b))
        rw [abs_sub_comm] at this
        linarith only [this, hre, h1, h2, ha_lo]
      have hs_hi : |val (a + b)| ≤ 2 * |val a| := by
        have := abs_le_of_sub hre
        linarith only [this, hre, h2, ha_lo]
      rcases le_total 0 (val a) with ha0 | ha0
      · have hs0 : 0 ≤ val (a + b) := by
          rw [es, ← roundAt_of_onGrid onGrid_zero]
          have := (abs_le.1 hq).1; rw [abs_of_nonneg ha0] at this
          exact Model.roundAt_mono fmt (by linarith only [this, ha0])
        rw [abs_of_nonneg ha0, abs_of_nonneg hs0] at hs_lo hs_hi
        have hst := sterbenz (onGrid_val fa) (onGrid_val fs) (by linarith only [hs_lo]) hs_hi
        rw [← hst]; exact onGrid_roundAt _
      · have hs0 : val (a + b) ≤ 0 := by
          rw [es, ← roundAt_of_onGrid onGrid_zero]
          have := (abs_le.1 hq).2; rw [abs_of_nonpos ha0] at this
          exact Model.roundAt_mono fmt (by linarith only [this, ha0])
        rw [abs_of_nonpos ha0, abs_of_nonpos hs0] at hs_lo hs_hi
        have hst := sterbenz (onGrid_neg (onGrid_val fa)) (onGrid_neg (onGrid_val fs))
          (by linarith only [hs_lo]) (by linarith only [hs_hi])
        have : val a - val (a + b) = -(-val a - -val (a + b)) := by ring
        rw [this, ← hst]; exact onGrid_neg (onGrid_roundAt _)
  obtain ⟨fd, ed⟩ := hsub_ex
  have hg : OnGrid (val (a - (a + b)) + val b) := by
    rw [ed, es, show val a - Model.roundAt fmt (val a + val b) + val b =
      val a + val b - Model.roundAt fmt (val a + val b) by ring]
    exact add_err_onGrid (onGrid_val fa) (onGrid_val fb)
  have hE : |val (a - (a + b)) + val b| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 200 := by
    rw [ed, show val a - val (a + b) + val b = -(val (a + b) - (val a + val b)) by ring, abs_neg]
    exact hre
  obtain ⟨fe, ee⟩ := add_ex_ fd fb hg (hE.trans (by linarith only [hab]))
  exact ⟨fs, fe, by rw [ee, ed]; ring, by rw [ee]; exact hE⟩

/-- Unified `sqCrMA fm a b c` error bound, covering both `fm = true` (FMA) and `fm = false` (NoFma). -/
theorem sqCrMA_spec {fm : Bool} {a b c : Binary64} {A B C EA EB EC MA MB MC M E : ℝ}
    (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (ea : |val a - A| ≤ EA) (eb : |val b - B| ≤ EB) (ec : |val c - C| ≤ EC)
    (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hC : |C| ≤ MC) (hM : MA * MB + MC ≤ M)
    (hE : (MA + EA) * EB + MB * EA + EC +
      (2001 / 1000 * ((MA + EA) * (MB + EB)) + (MC + EC)) / 2 ^ 53 + 1 / 2 ^ 198 ≤ E)
    (hbig : (MA + EA) * (MB + EB) + (MC + EC) ≤ 2 ^ 60) :
    Fin64 (sqCrMA fm a b c) ∧ |val (sqCrMA fm a b c) - (A * B + C)| ≤ E ∧ |A * B + C| ≤ M := by
  have hEA : 0 ≤ EA := (abs_nonneg _).trans ea
  have hEB : 0 ≤ EB := (abs_nonneg _).trans eb
  have ha : |val a| ≤ MA + EA := by have := abs_le_of_sub ea; linarith only [this, hA]
  have hb : |val b| ≤ MB + EB := by have := abs_le_of_sub eb; linarith only [this, hB]
  have hc : |val c| ≤ MC + EC := by have := abs_le_of_sub ec; linarith only [this, hC]
  have hm : |val a * val b - A * B| ≤ (MA + EA) * EB + MB * EA := by
    have := err_mul (x := val b) (x' := B) (y := val a) (y' := A) eb ea hB ha
    rw [mul_comm (val a), mul_comm A]; linarith only [this]
  have hab : |val a * val b| ≤ (MA + EA) * (MB + EB) := pm ha hb
  have h2 : |val a * val b + val c - (A * B + C)| ≤ (MA + EA) * EB + MB * EA + EC := by
    rw [show val a * val b + val c - (A * B + C) = (val a * val b - A * B) + (val c - C) by ring]
    exact (abs_add_le _ _).trans (add_le_add hm ec)
  have hM' : |A * B + C| ≤ M := ((abs_add_le _ _).trans (add_le_add (pm hA hB) hC)).trans hM
  have h0ab : 0 ≤ (MA + EA) * (MB + EB) := (abs_nonneg _).trans hab
  have h0c : 0 ≤ MC + EC := (abs_nonneg _).trans hc
  cases fm
  · simp only [sqCrMA, Bool.false_eq_true, ↓reduceIte]
    have hmul_b : (MA + EA) * (MB + EB) ≤ 2 ^ 60 := by linarith only [hbig, h0c]
    obtain ⟨fmul, emul, -⟩ := rn_mul fa fb ha hb (hmul_b.trans (by norm_num))
    have emul' := weaken_η emul
    have hm_abs : |val (a * b)| ≤ (1 + 1 / 2 ^ 53) * ((MA + EA) * (MB + EB)) + 1 / 2 ^ 200 := by
      have := abs_le_of_sub emul'
      linarith only [this, hab]
    have hsum_b : (1 + 1 / 2 ^ 53) * ((MA + EA) * (MB + EB)) + 1 / 2 ^ 200 + (MC + EC) ≤ 2 ^ 64 := by
      have h60 : (2 : ℝ) ^ 60 ≤ 2 ^ 64 / 4 := by norm_num
      linarith only [hbig, h0ab, h0c, h60]
    obtain ⟨fadd, eadd, -⟩ := rn_add fmul fc hm_abs hc hsum_b
    have eadd' := weaken_η eadd
    have htri := abs_sub_le (val (a * b + c)) (val (a * b) + val c) (A * B + C)
    have htri2 : |val (a * b) + val c - (A * B + C)| ≤ |val (a * b) - val a * val b| +
        |val a * val b + val c - (A * B + C)| := by
      rw [show val (a * b) + val c - (A * B + C) =
        (val (a * b) - val a * val b) + (val a * val b + val c - (A * B + C)) by ring]
      exact abs_add_le _ _
    have hmc : |val (a * b) + val c| ≤ (1 + 1 / 2 ^ 53) * ((MA + EA) * (MB + EB)) + 1 / 2 ^ 200 + (MC + EC) :=
      (abs_add_le _ _).trans (add_le_add hm_abs hc)
    refine ⟨fadd, ?_, hM'⟩
    linarith only [htri, htri2, eadd', emul', h2, hab, hmc, hE, h0ab]
  · simp only [sqCrMA, ↓reduceIte]
    obtain ⟨ff, ef, -⟩ := rn_fma fa fb fc ha hb hc (hbig.trans (by norm_num))
    have ef' := weaken_η ef
    have htri := abs_sub_le (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) (A * B + C)
    have hmc : |val a * val b + val c| ≤ (MA + EA) * (MB + EB) + (MC + EC) :=
      (abs_add_le _ _).trans (add_le_add hab hc)
    refine ⟨ff, ?_, hM'⟩
    linarith only [htri, ef', h2, hmc, hE, h0ab]

/-- Unified `sqCrTP fm a b (a * b)` bound: exact `a·b - RN(a·b)` to `2^-106·|a·b| + 2^-199`. -/
theorem sqCrTP_spec {fm : Bool} {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha : |val a| ≤ 8) (hb : |val b| ≤ 8) :
    Fin64 (a * b) ∧ Fin64 (sqCrTP fm a b (a * b)) ∧
      |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 200 ∧
      |val (sqCrTP fm a b (a * b)) - (val a * val b - val (a * b))| ≤
        1 / 2 ^ 106 * |val a * val b| + 1 / 2 ^ 199 := by
  have hab : |val a * val b| ≤ 64 := by
    have := pm ha hb; linarith only [this]
  obtain ⟨fp, ep, -⟩ := rn_mul fa fb ha hb (by norm_num)
  have ep' : |val (a * b) - val a * val b| ≤ 1 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 200 := by
    have := weaken_η ep; linarith only [this]
  cases fm
  · simp only [sqCrTP, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨-, fdk, edk⟩ := dkP_near fa fb (ha.trans (by norm_num)) (hb.trans (by norm_num))
      (hab.trans (by norm_num))
    refine ⟨fp, fdk, ep', edk.trans ?_⟩
    have : 0 ≤ |val a * val b| := abs_nonneg _
    linarith only [this]
  · simp only [sqCrTP, ↓reduceIte]
    have hp_abs : |val (a * b)| ≤ 65 := by have := abs_le_of_sub ep'; linarith only [this, hab]
    have fn : Fin64 (-(a * b)) := neg_fin fp
    have hn_abs : |val (-(a * b))| ≤ 65 := by rw [val_neg fp, abs_neg]; exact hp_abs
    obtain ⟨ff, ef, -⟩ := rn_fma fa fb fn ha hb hn_abs (by norm_num)
    have ef' := weaken_η ef
    rw [val_neg fp, ← sub_eq_add_neg] at ef'
    refine ⟨fp, ff, ep', ?_⟩
    have h1 : |val a * val b - val (a * b)| ≤ 1 / 2 ^ 53 * |val a * val b| + 1 / 2 ^ 200 := by
      rw [abs_sub_comm]; exact ep'
    linarith only [ef', h1]

/-- Unified residual `sqCrRes fm w zh` bound for `1/2^54 ≤ w ≤ 1/4` and `zh = RN(√w)`. -/
theorem sqCrRes_spec {fm : Bool} {w zh : Binary64} (fw : Fin64 w) (fzh : Fin64 zh)
    (hw0 : 1 / 2 ^ 54 ≤ val w) (hw1 : val w ≤ 1 / 4)
    (hzh0 : 0 ≤ val zh) (hzh1 : val zh ≤ 1 / 2)
    (ezh : |val zh - √(val w)| ≤ 1 / 9007199254740992 * √(val w) + 1 / 2 ^ 200) :
    Fin64 (sqCrRes fm w zh) ∧
      |val (sqCrRes fm w zh) - (val w - val zh * val zh)| ≤ 1 / 2 ^ 101 * val w := by
  set z := √(val w) with hz_def
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z * z = val w := Real.mul_self_sqrt (by linarith only [hw0])
  have hz27 : 1 / 2 ^ 27 ≤ z := by
    by_contra h; push Not at h
    have := mul_lt_mul'' h h hz0 hz0; nlinarith only [this, hz2, hw0]
  have hr : |val zh - z| ≤ 1 / 2 ^ 52 * z := by linarith only [ezh, hz27]
  have hzh2 : val zh ≤ 2 * z := by have := abs_le.1 hr; linarith only [this.2, hz27, hz0]
  have hD : |val w - val zh * val zh| ≤ 3 / 2 ^ 52 * val w := by
    have e : val w - val zh * val zh = (z - val zh) * (z + val zh) := by nlinarith only [hz2]
    rw [e, abs_mul, abs_sub_comm, abs_of_nonneg (a := z + val zh) (by linarith only [hz0, hzh0])]
    have hmul := mul_le_mul hr (by linarith only [hzh2] : z + val zh ≤ 3 * z)
      (by linarith only [hz0, hzh0]) (by positivity)
    have h3 : 1 / 2 ^ 52 * z * (3 * z) = 3 / 2 ^ 52 * val w := by rw [← hz2]; ring
    linarith only [hmul, h3]
  have hzh_b : |val zh| ≤ 1 / 2 := by rw [abs_of_nonneg hzh0]; exact hzh1
  have hw_b : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg (by linarith only [hw0])]; exact hw1
  have hzh_sq : val zh * val zh ≤ 4 * val w := by nlinarith only [hzh2, hz2, hzh0]
  cases fm
  · simp only [sqCrRes, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨fz2, fdk, ez2, edk⟩ := sqCrTP_spec (fm := false) fzh fzh (hzh_b.trans (by norm_num))
      (hzh_b.trans (by norm_num))
    simp only [sqCrTP, Bool.false_eq_true, ↓reduceIte] at fdk edk
    have habs_sq : |val zh * val zh| = val zh * val zh := abs_of_nonneg (mul_self_nonneg _)
    rw [habs_sq] at ez2 edk
    have hwz2_d : |val w - val (zh * zh)| ≤ 6 / 2 ^ 52 * val w := by
      have h1 := abs_sub_le (val w) (val zh * val zh) (val (zh * zh))
      rw [abs_sub_comm (val zh * val zh)] at h1
      linarith only [h1, hD, ez2, hzh_sq, hw0]
    have hz2_val_lo : val w / 2 ≤ val (zh * zh) := by
      have := (abs_le.1 hwz2_d).2; linarith only [this, hw0]
    have hz2_val_hi : val (zh * zh) ≤ 2 * val w := by
      have := (abs_le.1 hwz2_d).1; linarith only [this, hw0]
    have hsub_ex : Fin64 (w - zh * zh) ∧ val (w - zh * zh) = val w - val (zh * zh) := by
      refine sub_ex_ fw fz2 ?_ (by linarith only [hwz2_d, hw1])
      have hst := sterbenz (onGrid_val fw) (onGrid_val fz2) (by linarith only [hz2_val_lo]) hz2_val_hi
      rw [← hst]; exact onGrid_roundAt _
    obtain ⟨fd1, ed1⟩ := hsub_ex
    have hdk_b : |val (dkP zh zh (zh * zh))| ≤ 5 / 2 ^ 53 * val w := by
      have h1 := abs_le_of_sub edk
      rw [abs_sub_comm] at ez2
      linarith only [h1, ez2, hzh_sq, hw0]
    have hd1_b : |val (w - zh * zh)| ≤ 6 / 2 ^ 52 * val w := by rw [ed1]; exact hwz2_d
    obtain ⟨fres, eres, -⟩ := rn_sub fd1 fdk hd1_b hdk_b (by linarith only [hw1])
    have eres' := weaken_η eres
    refine ⟨fres, ?_⟩
    have htri := abs_sub_le (val ((w - zh * zh) - dkP zh zh (zh * zh)))
      (val (w - zh * zh) - val (dkP zh zh (zh * zh))) (val w - val zh * val zh)
    have heq : val (w - zh * zh) - val (dkP zh zh (zh * zh)) - (val w - val zh * val zh) =
        -(val (dkP zh zh (zh * zh)) - (val zh * val zh - val (zh * zh))) := by rw [ed1]; ring
    rw [heq, abs_neg] at htri
    have harg : |val (w - zh * zh) - val (dkP zh zh (zh * zh))| ≤ 9 / 2 ^ 52 * val w :=
      (abs_sub _ _).trans (by linarith only [hd1_b, hdk_b, hw0])
    linarith only [htri, eres', edk, harg, hzh_sq, hw0]
  · simp only [sqCrRes, ↓reduceIte]
    have fneg : Fin64 (-zh) := neg_fin fzh
    have hneg : |val (-zh)| ≤ 1 / 2 := by rw [val_neg fzh, abs_neg]; exact hzh_b
    obtain ⟨ff, ef, -⟩ := rn_fma fneg fzh fw hneg hzh_b hw_b (by norm_num)
    have ef' := weaken_η ef
    rw [val_neg fzh, show -val zh * val zh + val w = val w - val zh * val zh by ring] at ef'
    refine ⟨ff, ?_⟩
    linarith only [ef', hD, hw0]

/-! ## Estrin tail `sqCrTail4` and derivative polynomial `sqCrQEval` -/

/-- `sqCrTail4` within `95 / 100 / 2^57` of `c₄ + … + c₁₇·w¹³` on `[0, 1/4]`. -/
theorem sqCrTail4_spec {fm : Bool} {w w2h w4 w8 : Binary64} (fw : Fin64 w) (fw2 : Fin64 w2h)
    (fw4 : Fin64 w4) (fw8 : Fin64 w8) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4)
    (ew2 : |val w2h - val w ^ 2| ≤ 101 / 100 / 2 ^ 57)
    (ew4 : |val w4 - val w ^ 4| ≤ 76 / 100 / 2 ^ 59)
    (ew8 : |val w8 - val w ^ 8| ≤ 1 / 2 ^ 65) :
    Fin64 (sqCrTail4 fm w w2h w4 w8) ∧
      |val (sqCrTail4 fm w w2h w4 w8) - hb F64.CR.SqData.sqCrTail.tail (val w)| ≤ 95 / 100 / 2 ^ 57 ∧
      |hb F64.CR.SqData.sqCrTail.tail (val w)| ≤ 28 / 1000 := by
  have ew := sq_self (val w)
  have bw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
  have bw2 : |val w ^ 2| ≤ 1 / 16 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [h0, h1]
  have bw4 : |val w ^ 4| ≤ 1 / 256 := by
    rw [abs_of_nonneg (by positivity), show val w ^ 4 = (val w ^ 2) ^ 2 by ring]
    have h2 : val w ^ 2 ≤ 1 / 16 := by nlinarith only [h0, h1]
    have h20 : 0 ≤ val w ^ 2 := sq_nonneg _
    nlinarith only [h2, h20]
  have bw8 : |val w ^ 8| ≤ 1 / 65536 := by
    rw [abs_of_nonneg (by positivity), show val w ^ 8 = (val w ^ 4) ^ 2 by ring]
    have h4 : val w ^ 4 ≤ 1 / 256 := by rw [abs_of_nonneg (by positivity)] at bw4; exact bw4
    have h40 : 0 ≤ val w ^ 4 := by positivity
    nlinarith only [h4, h40]
  have bc4 : |val (d64 wC4)| ≤ 2238 / 100000 := by rw [c4_spec.2]; norm_num
  have bc5 : |val (d64 wC5)| ≤ 1736 / 100000 := by rw [c5_spec.2]; norm_num
  have bc6 : |val (d64 wC6)| ≤ 1397 / 100000 := by rw [c6_spec.2]; norm_num
  have bc7 : |val (d64 wC7)| ≤ 1156 / 100000 := by rw [c7_spec.2]; norm_num
  have bc8 : |val (d64 wC8)| ≤ 977 / 100000 := by rw [c8_spec.2]; norm_num
  have bc9 : |val (d64 wC9)| ≤ 841 / 100000 := by rw [c9_spec.2]; norm_num
  have bc10 : |val (d64 wC10)| ≤ 722 / 100000 := by rw [c10_spec.2]; norm_num
  have bc11 : |val (d64 wC11)| ≤ 710 / 100000 := by rw [c11_spec.2]; norm_num
  have bc12 : |val (d64 wC12)| ≤ 261 / 100000 := by rw [c12_spec.2]; norm_num
  have bc13 : |val (d64 wC13)| ≤ 1656 / 100000 := by rw [c13_spec.2]; norm_num
  have bc14 : |val (d64 wC14)| ≤ 2581 / 100000 := by rw [c14_spec.2]; norm_num
  have bc15 : |val (d64 wC15)| ≤ 6131 / 100000 := by rw [c15_spec.2]; norm_num
  have bc16 : |val (d64 wC16)| ≤ 6453 / 100000 := by rw [c16_spec.2]; norm_num
  have bc17 : |val (d64 wC17)| ≤ 4568 / 100000 := by rw [c17_spec.2]; norm_num
  obtain ⟨fp0, ep0, bp0⟩ := sqCrMA_spec (fm := fm) fw c6_spec.1 c5_spec.1 ew (sq_self _) (sq_self _)
    bw bc6 bc5 (M := 21 / 1000) (E := 28 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fp1, ep1, bp1⟩ := sqCrMA_spec (fm := fm) fw c8_spec.1 c7_spec.1 ew (sq_self _) (sq_self _)
    bw bc8 bc7 (M := 141 / 10000) (E := 20 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fp2, ep2, bp2⟩ := sqCrMA_spec (fm := fm) fw c10_spec.1 c9_spec.1 ew (sq_self _) (sq_self _)
    bw bc10 bc9 (M := 11 / 1000) (E := 14 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fp3, ep3, bp3⟩ := sqCrMA_spec (fm := fm) fw c12_spec.1 c11_spec.1 ew (sq_self _) (sq_self _)
    bw bc12 bc11 (M := 8 / 1000) (E := 11 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fp4, ep4, bp4⟩ := sqCrMA_spec (fm := fm) fw c14_spec.1 c13_spec.1 ew (sq_self _) (sq_self _)
    bw bc14 bc13 (M := 24 / 1000) (E := 35 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fp5, ep5, bp5⟩ := sqCrMA_spec (fm := fm) fw c16_spec.1 c15_spec.1 ew (sq_self _) (sq_self _)
    bw bc16 bc15 (M := 78 / 1000) (E := 106 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fq0, eq0, bq0⟩ := sqCrMA_spec (fm := fm) fw2 fp1 fp0 ew2 ep1 ep0
    bw2 bp1 bp0 (M := 22 / 1000) (E := 57 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := sqCrMA_spec (fm := fm) fw2 fp3 fp2 ew2 ep3 ep2
    bw2 bp3 bp2 (M := 12 / 1000) (E := 30 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fq2, eq2, bq2⟩ := sqCrMA_spec (fm := fm) fw2 fp5 fp4 ew2 ep5 ep4
    bw2 bp5 bp4 (M := 29 / 1000) (E := 85 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fr0, er0, br0⟩ := sqCrMA_spec (fm := fm) fw4 fq1 fq0 ew4 eq1 eq0
    bw4 bq1 bq0 (M := 221 / 10000) (E := 85 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fr1, er1, br1⟩ := sqCrMA_spec (fm := fm) fw4 c17_spec.1 fq2 ew4 (sq_self _) eq2
    bw4 bc17 bq2 (M := 30 / 1000) (E := 120 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ft5, et5, bt5⟩ := sqCrMA_spec (fm := fm) fw8 fr1 fr0 ew8 er1 er0
    bw8 br1 br0 (M := 222 / 10000) (E := 112 / 10 ^ 19) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ft4, et4, bt4⟩ := sqCrMA_spec (fm := fm) fw ft5 c4_spec.1 ew et5 (sq_self _)
    bw bt5 bc4 (M := 28 / 1000) (E := 95 / 100 / 2 ^ 57) (by norm_num) (by norm_num) (by norm_num)
  have heq : val w * (val w ^ 8 * (val w ^ 4 * val (d64 wC17) +
      (val w ^ 2 * (val w * val (d64 wC16) + val (d64 wC15)) + (val w * val (d64 wC14) + val (d64 wC13)))) +
      (val w ^ 4 * (val w ^ 2 * (val w * val (d64 wC12) + val (d64 wC11)) + (val w * val (d64 wC10) + val (d64 wC9))) +
      (val w ^ 2 * (val w * val (d64 wC8) + val (d64 wC7)) + (val w * val (d64 wC6) + val (d64 wC5))))) +
      val (d64 wC4) = hb F64.CR.SqData.sqCrTail.tail (val w) := by
    simp only [F64.CR.SqData.sqCrTail, List.tail, hb, c4_spec.2, c5_spec.2, c6_spec.2, c7_spec.2, c8_spec.2,
      c9_spec.2, c10_spec.2, c11_spec.2, c12_spec.2, c13_spec.2, c14_spec.2, c15_spec.2,
      c16_spec.2, c17_spec.2]
    push_cast; ring
  rw [heq] at et4 bt4
  exact ⟨ft4, et4, bt4⟩

/-- `sqCrQEval` within `1 / 2^50` of `hb sqCrQ w` on `[0, 1/4]`, with `|val qd| ≤ 1/4`. -/
theorem sqCrQEval_spec {fm : Bool} {w w2h w4 : Binary64} (fw : Fin64 w) (fw2 : Fin64 w2h)
    (fw4 : Fin64 w4) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4)
    (ew2 : |val w2h - val w ^ 2| ≤ 101 / 100 / 2 ^ 57)
    (ew4 : |val w4 - val w ^ 4| ≤ 76 / 100 / 2 ^ 59) :
    Fin64 (sqCrQEval fm w w2h w4) ∧
      |val (sqCrQEval fm w w2h w4) - hb sqCrQ (val w)| ≤ 1 / 2 ^ 50 ∧
      |val (sqCrQEval fm w w2h w4)| ≤ 1 / 4 := by
  have ew := sq_self (val w)
  have bw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
  have bw2 : |val w ^ 2| ≤ 1 / 16 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [h0, h1]
  have bw4 : |val w ^ 4| ≤ 1 / 256 := by
    rw [abs_of_nonneg (by positivity), show val w ^ 4 = (val w ^ 2) ^ 2 by ring]
    have h2 : val w ^ 2 ≤ 1 / 16 := by nlinarith only [h0, h1]
    have h20 : 0 ≤ val w ^ 2 := sq_nonneg _
    nlinarith only [h2, h20]
  have bq0 : |val (d64 wQ0)| ≤ 167 / 1000 := by rw [q0_spec.2]; norm_num
  have bq1 : |val (d64 wQ1)| ≤ 151 / 1000 := by rw [q1_spec.2]; norm_num
  have bq2 : |val (d64 wQ2)| ≤ 134 / 1000 := by rw [q2_spec.2]; norm_num
  have bq3 : |val (d64 wQ3)| ≤ 122 / 1000 := by rw [q3_spec.2]; norm_num
  have bq4 : |val (d64 wQ4)| ≤ 112 / 1000 := by rw [q4_spec.2]; norm_num
  have bq5 : |val (d64 wQ5)| ≤ 105 / 1000 := by rw [q5_spec.2]; norm_num
  obtain ⟨fs0, es0, bs0⟩ := sqCrMA_spec (fm := fm) fw q1_spec.1 q0_spec.1 ew (sq_self _) (sq_self _)
    bw bq1 bq0 (M := 21 / 100) (E := 1 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fs1, es1, bs1⟩ := sqCrMA_spec (fm := fm) fw q3_spec.1 q2_spec.1 ew (sq_self _) (sq_self _)
    bw bq3 bq2 (M := 17 / 100) (E := 1 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fs2, es2, bs2⟩ := sqCrMA_spec (fm := fm) fw q5_spec.1 q4_spec.1 ew (sq_self _) (sq_self _)
    bw bq5 bq4 (M := 14 / 100) (E := 1 / 2 ^ 53) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fs01, es01, bs01⟩ := sqCrMA_spec (fm := fm) fw2 fs1 fs0 ew2 es1 es0
    bw2 bs1 bs0 (M := 222 / 1000) (E := 1 / 2 ^ 51) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fqd, eqd, bqd⟩ := sqCrMA_spec (fm := fm) fw4 fs2 fs01 ew4 es2 es01
    bw4 bs2 bs01 (M := 225 / 1000) (E := 1 / 2 ^ 50) (by norm_num) (by norm_num) (by norm_num)
  have heq : val w ^ 4 * (val w * val (d64 wQ5) + val (d64 wQ4)) +
      (val w ^ 2 * (val w * val (d64 wQ3) + val (d64 wQ2)) + (val w * val (d64 wQ1) + val (d64 wQ0))) =
      hb sqCrQ (val w) := by
    simp only [sqCrQ, hb, q0_spec.2, q1_spec.2, q2_spec.2, q3_spec.2, q4_spec.2, q5_spec.2]
    push_cast; ring
  rw [heq] at eqd bqd
  unfold sqCrQEval
  exact ⟨fqd, eqd, by have := abs_le_of_sub eqd; linarith only [this, bqd]⟩

/-! ## Double-double polynomial `sqCrPoly` -/

/-- Exact value of `w2h`, `w4`, `w8` bounds on `0 ≤ w ≤ 1/4`. -/
theorem sqCr_pows {fm : Bool} {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4) :
    let w2h := w * w
    let w2l := sqCrTP fm w w w2h
    let w4 := w2h * w2h
    let w8 := w4 * w4
    Fin64 w2h ∧ Fin64 w2l ∧ Fin64 w4 ∧ Fin64 w8 ∧
      0 ≤ val w2h ∧ val w2h ≤ 1 / 16 ∧
      |val w2h - val w ^ 2| ≤ 101 / 100 / 2 ^ 57 ∧
      |val w2l| ≤ 102 / 100 / 2 ^ 57 ∧
      |val w2h + val w2l - val w ^ 2| ≤ 1 / 2 ^ 109 ∧
      |val w4 - val w ^ 4| ≤ 76 / 100 / 2 ^ 59 ∧
      |val w8 - val w ^ 8| ≤ 1 / 2 ^ 65 := by
  have bw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
  have bw2 : |val w ^ 2| ≤ 1 / 16 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith only [h0, h1]
  obtain ⟨fw2h, fw2l, ew2h, ew2l⟩ := sqCrTP_spec (fm := fm) fw fw (bw.trans (by norm_num)) (bw.trans (by norm_num))
  rw [← sq] at ew2h ew2l
  have hw2h_e : |val (w * w) - val w ^ 2| ≤ 101 / 100 / 2 ^ 57 := by
    linarith only [ew2h, bw2]
  have hw2h_0 : 0 ≤ val (w * w) := by
    have hmul := mul_ok_ fw fw (by rw [← sq]; exact bw2.trans (by norm_num))
    rw [hmul.2, ← roundAt_of_onGrid onGrid_zero]
    exact Model.roundAt_mono fmt (mul_self_nonneg _)
  have hw2h_1 : val (w * w) ≤ 1 / 16 := by
    have hmul := mul_ok_ fw fw (by rw [← sq]; exact bw2.trans (by norm_num))
    have g16 : OnGrid ((1 : ℝ) / 16) := by
      convert onGrid_of_int 1 (-4) (by norm_num) (by norm_num) using 1; norm_num
    rw [hmul.2, ← roundAt_of_onGrid g16]
    exact Model.roundAt_mono fmt (by nlinarith only [h0, h1])
  have hw2l_sum : |val (w * w) + val (sqCrTP fm w w (w * w)) - val w ^ 2| ≤ 1 / 2 ^ 109 := by
    rw [show val (w * w) + val (sqCrTP fm w w (w * w)) - val w ^ 2 =
      val (sqCrTP fm w w (w * w)) - (val w ^ 2 - val (w * w)) by ring]
    linarith only [ew2l, bw2]
  have hw2l_b : |val (sqCrTP fm w w (w * w))| ≤ 102 / 100 / 2 ^ 57 := by
    have h1 := abs_le_of_sub ew2l
    rw [abs_sub_comm] at hw2h_e
    linarith only [h1, hw2h_e, bw2]
  obtain ⟨fw4, ew4, bw4⟩ := sq_mulB fw2h fw2h hw2h_e hw2h_e bw2 bw2
    (M := 1 / 256) (E := 76 / 100 / 2 ^ 59) (by norm_num) (by norm_num) (by norm_num)
  have hsq4 : val w ^ 2 * val w ^ 2 = val w ^ 4 := by ring
  rw [hsq4] at ew4 bw4
  obtain ⟨fw8, ew8, -⟩ := sq_mulB fw4 fw4 ew4 ew4 bw4 bw4
    (M := 1 / 65536) (E := 1 / 2 ^ 65) (by norm_num) (by norm_num) (by norm_num)
  have hsq8 : val w ^ 4 * val w ^ 4 = val w ^ 8 := by ring
  rw [hsq8] at ew8
  exact ⟨fw2h, fw2l, fw4, fw8, hw2h_0, hw2h_1, hw2h_e, hw2l_b, hw2l_sum, ew4, ew8⟩

/-- Leading DD term `t1` (`c1·w`). -/
private theorem sqCrT1_spec {fm : Bool} {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4) :
    let t1h := w * d64 wC1h
    let t1l := sqCrTP fm w (d64 wC1h) t1h + w * d64 wC1l
    Fin64 t1h ∧ Fin64 t1l ∧ 0 ≤ val t1h ∧ val t1h ≤ 1 / 50 ∧ |val t1l| ≤ 1 / 2 ^ 55 ∧
      |val t1h + val t1l - val w * (val (d64 wC1h) + val (d64 wC1l))| ≤ 1 / 2 ^ 100 := by
  have bw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
  have bc1h0 : 0 ≤ val (d64 wC1h) := by rw [c1h_spec.2]; norm_num
  have bc1h : |val (d64 wC1h)| ≤ 76 / 1000 := by rw [c1h_spec.2]; norm_num
  have bc1l : |val (d64 wC1l)| ≤ 1 / 2 ^ 56 := by rw [c1l_spec.2]; norm_num
  obtain ⟨ft1h, ft1e, et1h, et1e⟩ := sqCrTP_spec (fm := fm) fw c1h_spec.1 (bw.trans (by norm_num)) (bc1h.trans (by norm_num))
  have hwc1h_b : |val w * val (d64 wC1h)| ≤ 19 / 1000 := by have := pm bw bc1h; linarith only [this]
  have ht1h0 : 0 ≤ val (w * d64 wC1h) := by
    have hm := mul_ok_ fw c1h_spec.1 (hwc1h_b.trans (by norm_num))
    rw [hm.2, ← roundAt_of_onGrid onGrid_zero]; exact Model.roundAt_mono fmt (mul_nonneg h0 bc1h0)
  have ht1h1 : val (w * d64 wC1h) ≤ 1 / 50 := by
    have := abs_le_of_sub et1h; rw [abs_of_nonneg ht1h0] at this; linarith only [this, hwc1h_b]
  have ht1e_b : |val (sqCrTP fm w (d64 wC1h) (w * d64 wC1h))| ≤ 1 / 2 ^ 58 := by
    have := abs_le_of_sub et1e; rw [abs_sub_comm] at et1h; linarith only [this, et1h, hwc1h_b]
  obtain ⟨fwc1l, ewc1l, -⟩ := rn_mul fw c1l_spec.1 bw bc1l (by norm_num)
  have ewc1l' := weaken_η ewc1l
  have hwc1l_b : |val (w * d64 wC1l)| ≤ 1 / 2 ^ 57 := by
    have := abs_le_of_sub ewc1l'; have h2 := pm bw bc1l; linarith only [this, h2]
  obtain ⟨ft1l, et1l, -⟩ := rn_add ft1e fwc1l ht1e_b hwc1l_b (by norm_num)
  have et1l' := weaken_η et1l
  have ht1l_b : |val (sqCrTP fm w (d64 wC1h) (w * d64 wC1h) + w * d64 wC1l)| ≤ 1 / 2 ^ 55 := by
    have := abs_le_of_sub et1l'
    have h2 := abs_add_le (val (sqCrTP fm w (d64 wC1h) (w * d64 wC1h))) (val (w * d64 wC1l))
    linarith only [this, h2, ht1e_b, hwc1l_b]
  refine ⟨ft1h, ft1l, ht1h0, ht1h1, ht1l_b, ?_⟩
  generalize val (w * d64 wC1h) = th, val (sqCrTP fm w (d64 wC1h) (w * d64 wC1h)) = te,
    val (w * d64 wC1l) = ml, val (sqCrTP fm w (d64 wC1h) (w * d64 wC1h) + w * d64 wC1l) = tl at *
  have htri : |th + tl - val w * (val (d64 wC1h) + val (d64 wC1l))| ≤
      |tl - (te + ml)| + |te - (val w * val (d64 wC1h) - th)| + |ml - val w * val (d64 wC1l)| := by
    have e : th + tl - val w * (val (d64 wC1h) + val (d64 wC1l)) =
        (tl - (te + ml)) + (te - (val w * val (d64 wC1h) - th)) + (ml - val w * val (d64 wC1l)) := by ring
    rw [e]
    have h1 := abs_add_le ((tl - (te + ml)) + (te - (val w * val (d64 wC1h) - th))) (ml - val w * val (d64 wC1l))
    have h2 := abs_add_le (tl - (te + ml)) (te - (val w * val (d64 wC1h) - th))
    linarith only [h1, h2]
  have h3 := abs_add_le te ml
  have h4 := pm bw bc1l
  linarith only [htri, h3, h4, et1l', et1e, ewc1l', ht1e_b, hwc1l_b, hwc1h_b]

/-- Leading DD term `u2` (`c2 + w·c3`). -/
private theorem sqCrU2_spec {fm : Bool} {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4) :
    let wc3 := w * d64 wC3
    let wc3l := sqCrTP fm w (d64 wC3) wc3
    let u2h := d64 wC2h + wc3
    let u2l := ((d64 wC2h - u2h) + wc3) + (d64 wC2l + wc3l)
    Fin64 u2h ∧ Fin64 u2l ∧ 0 ≤ val u2h ∧ |val u2h| ≤ 55 / 1000 ∧ |val u2l| ≤ 1 / 2 ^ 56 ∧
      |val u2h + val u2l - (val (d64 wC2h) + val (d64 wC2l) + val w * val (d64 wC3))| ≤ 1 / 2 ^ 102 := by
  have bw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
  have bc2h0 : 44 / 1000 ≤ val (d64 wC2h) := by rw [c2h_spec.2]; norm_num
  have bc2h : |val (d64 wC2h)| ≤ 45 / 1000 := by rw [c2h_spec.2]; norm_num
  have bc2l : |val (d64 wC2l)| ≤ 1 / 2 ^ 60 := by rw [c2l_spec.2]; norm_num
  have bc30 : 0 ≤ val (d64 wC3) := by rw [c3_spec.2]; norm_num
  have bc3 : |val (d64 wC3)| ≤ 31 / 1000 := by rw [c3_spec.2]; norm_num
  obtain ⟨fwc3, fwc3l, ewc3, ewc3l⟩ := sqCrTP_spec (fm := fm) fw c3_spec.1 (bw.trans (by norm_num)) (bc3.trans (by norm_num))
  have hwc3_p : |val w * val (d64 wC3)| ≤ 8 / 1000 := by have := pm bw bc3; linarith only [this]
  have hwc30 : 0 ≤ val (w * d64 wC3) := by
    have hm := mul_ok_ fw c3_spec.1 (hwc3_p.trans (by norm_num))
    rw [hm.2, ← roundAt_of_onGrid onGrid_zero]; exact Model.roundAt_mono fmt (mul_nonneg h0 bc30)
  have hwc31 : val (w * d64 wC3) ≤ 9 / 1000 := by
    have := abs_le_of_sub ewc3; rw [abs_of_nonneg hwc30] at this; linarith only [this, hwc3_p]
  have hwc3_b : |val (w * d64 wC3)| ≤ 9 / 1000 := by rw [abs_of_nonneg hwc30]; exact hwc31
  obtain ⟨fu2h, fu2e, hu2_sum, hu2e_b⟩ := sqCr_f2s c2h_spec.1 fwc3 (bc2h.trans (by norm_num))
    (hwc3_b.trans (by norm_num)) (Or.inr (Or.inl ⟨by linarith only [bc2h0], hwc30, by linarith only [bc2h0, hwc31]⟩))
  have hu2e_b' : |val ((d64 wC2h - (d64 wC2h + w * d64 wC3)) + w * d64 wC3)| ≤ 1 / 2 ^ 57 := by
    have h1 := abs_add_le (val (d64 wC2h)) (val (w * d64 wC3)); linarith only [hu2e_b, h1, bc2h, hwc3_b]
  have hu2h0 : 0 ≤ val (d64 wC2h + w * d64 wC3) := by
    have := (abs_le.1 hu2e_b').2; linarith only [hu2_sum, bc2h0, hwc30, this]
  have hu2h_b : |val (d64 wC2h + w * d64 wC3)| ≤ 55 / 1000 := by
    have := (abs_le.1 hu2e_b').1
    rw [abs_of_nonneg hu2h0]
    have h1 := (abs_le.1 bc2h).2
    linarith only [hu2_sum, h1, hwc31, this]
  have hwc3l_b : |val (sqCrTP fm w (d64 wC3) (w * d64 wC3))| ≤ 1 / 2 ^ 59 := by
    have := abs_le_of_sub ewc3l; rw [abs_sub_comm] at ewc3; linarith only [this, ewc3, hwc3_p]
  obtain ⟨fc2w, ec2w, -⟩ := rn_add c2l_spec.1 fwc3l bc2l hwc3l_b (by norm_num)
  have ec2w' := weaken_η ec2w
  have hc2w_b : |val (d64 wC2l + sqCrTP fm w (d64 wC3) (w * d64 wC3))| ≤ 1 / 2 ^ 58 := by
    have := abs_le_of_sub ec2w'
    have h1 := abs_add_le (val (d64 wC2l)) (val (sqCrTP fm w (d64 wC3) (w * d64 wC3)))
    linarith only [this, h1, bc2l, hwc3l_b]
  obtain ⟨fu2l, eu2l, -⟩ := rn_add fu2e fc2w hu2e_b' hc2w_b (by norm_num)
  have eu2l' := weaken_η eu2l
  have hu2l_b : |val ((d64 wC2h - (d64 wC2h + w * d64 wC3)) + w * d64 wC3 +
      (d64 wC2l + sqCrTP fm w (d64 wC3) (w * d64 wC3)))| ≤ 1 / 2 ^ 56 := by
    have := abs_le_of_sub eu2l'
    have h1 := abs_add_le (val ((d64 wC2h - (d64 wC2h + w * d64 wC3)) + w * d64 wC3))
      (val (d64 wC2l + sqCrTP fm w (d64 wC3) (w * d64 wC3)))
    linarith only [this, h1, hu2e_b', hc2w_b]
  refine ⟨fu2h, fu2l, hu2h0, hu2h_b, hu2l_b, ?_⟩
  generalize val (d64 wC2h + w * d64 wC3) = uh,
    val ((d64 wC2h - (d64 wC2h + w * d64 wC3)) + w * d64 wC3) = ue,
    val (d64 wC2l + sqCrTP fm w (d64 wC3) (w * d64 wC3)) = cw,
    val (sqCrTP fm w (d64 wC3) (w * d64 wC3)) = wl3,
    val (w * d64 wC3) = w3,
    val ((d64 wC2h - (d64 wC2h + w * d64 wC3)) + w * d64 wC3 +
      (d64 wC2l + sqCrTP fm w (d64 wC3) (w * d64 wC3))) = ul at *
  have htri : |uh + ul - (val (d64 wC2h) + val (d64 wC2l) + val w * val (d64 wC3))| ≤
      |ul - (ue + cw)| + |cw - (val (d64 wC2l) + wl3)| + |wl3 - (val w * val (d64 wC3) - w3)| := by
    have e : uh + ul - (val (d64 wC2h) + val (d64 wC2l) + val w * val (d64 wC3)) =
        (ul - (ue + cw)) + (cw - (val (d64 wC2l) + wl3)) + (wl3 - (val w * val (d64 wC3) - w3)) := by
      linarith only [hu2_sum]
    rw [e]
    have h1 := abs_add_le ((ul - (ue + cw)) + (cw - (val (d64 wC2l) + wl3))) (wl3 - (val w * val (d64 wC3) - w3))
    have h2 := abs_add_le (ul - (ue + cw)) (cw - (val (d64 wC2l) + wl3))
    linarith only [h1, h2]
  have h3 := abs_add_le ue cw
  have h4 := abs_add_le (val (d64 wC2l)) wl3
  linarith only [htri, h3, h4, eu2l', ec2w', ewc3l, hu2e_b', hc2w_b, bc2l, hwc3l_b, hwc3_p]

/-- Leading DD term `t2` (`(c2 + w·c3)·w²`). -/
private theorem sqCrT2_spec {fm : Bool} {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4) :
    let w2h := w * w
    let w2l := sqCrTP fm w w w2h
    let wc3 := w * d64 wC3
    let wc3l := sqCrTP fm w (d64 wC3) wc3
    let u2h := d64 wC2h + wc3
    let u2l := ((d64 wC2h - u2h) + wc3) + (d64 wC2l + wc3l)
    let t2h := w2h * u2h
    let t2l := (sqCrTP fm w2h u2h t2h + w2h * u2l) + w2l * u2h
    Fin64 t2h ∧ Fin64 t2l ∧ 0 ≤ val t2h ∧ val t2h ≤ 1 / 250 ∧ |val t2l| ≤ 1 / 2 ^ 55 ∧
      |val t2h + val t2l - val w ^ 2 * (val (d64 wC2h) + val (d64 wC2l) + val w * val (d64 wC3))| ≤ 1 / 2 ^ 96 := by
  obtain ⟨fw2h, fw2l, -, -, hw2h0, hw2h1, -, hw2lb, hw2ls, -, -⟩ := sqCr_pows (fm := fm) fw h0 h1
  obtain ⟨fu2h, fu2l, hu2h0, hu2h_b, hu2l_b, hu2_err⟩ := sqCrU2_spec (fm := fm) fw h0 h1
  set w2h := w * w
  set w2l := sqCrTP fm w w w2h
  set u2h := d64 wC2h + w * d64 wC3
  set u2l := (d64 wC2h - u2h) + w * d64 wC3 + (d64 wC2l + sqCrTP fm w (d64 wC3) (w * d64 wC3))
  have hw2h_b : |val w2h| ≤ 1 / 16 := by rw [abs_of_nonneg hw2h0]; exact hw2h1
  obtain ⟨ft2h, ft2e, et2h, et2e⟩ := sqCrTP_spec (fm := fm) fw2h fu2h (hw2h_b.trans (by norm_num)) (hu2h_b.trans (by norm_num))
  have hw2u_p : |val w2h * val u2h| ≤ 55 / 16000 := by have := pm hw2h_b hu2h_b; linarith only [this]
  have ht2h0 : 0 ≤ val (w2h * u2h) := by
    have hm := mul_ok_ fw2h fu2h (hw2u_p.trans (by norm_num))
    rw [hm.2, ← roundAt_of_onGrid onGrid_zero]; exact Model.roundAt_mono fmt (mul_nonneg hw2h0 hu2h0)
  have ht2h1 : val (w2h * u2h) ≤ 1 / 250 := by
    have := abs_le_of_sub et2h; rw [abs_of_nonneg ht2h0] at this; linarith only [this, hw2u_p]
  have ht2e_b : |val (sqCrTP fm w2h u2h (w2h * u2h))| ≤ 1 / 2 ^ 60 := by
    have := abs_le_of_sub et2e; rw [abs_sub_comm] at et2h; linarith only [this, et2h, hw2u_p]
  obtain ⟨fm1, em1, -⟩ := rn_mul fw2h fu2l hw2h_b hu2l_b (by norm_num)
  have em1' := weaken_η em1
  have hm1_b : |val (w2h * u2l)| ≤ 1 / 2 ^ 59 := by
    have := abs_le_of_sub em1'; have h2 := pm hw2h_b hu2l_b; linarith only [this, h2]
  obtain ⟨fm2, em2, -⟩ := rn_mul fw2l fu2h hw2lb hu2h_b (by norm_num)
  have em2' := weaken_η em2
  have hm2_b : |val (w2l * u2h)| ≤ 1 / 2 ^ 60 := by
    have := abs_le_of_sub em2'; have h2 := pm hw2lb hu2h_b; linarith only [this, h2]
  obtain ⟨fs1, es1, -⟩ := rn_add ft2e fm1 ht2e_b hm1_b (by norm_num)
  have es1' := weaken_η es1
  have hs1_b : |val (sqCrTP fm w2h u2h (w2h * u2h) + w2h * u2l)| ≤ 1 / 2 ^ 58 := by
    have := abs_le_of_sub es1'
    have h2 := abs_add_le (val (sqCrTP fm w2h u2h (w2h * u2h))) (val (w2h * u2l))
    linarith only [this, h2, ht2e_b, hm1_b]
  obtain ⟨ft2l, et2l, -⟩ := rn_add fs1 fm2 hs1_b hm2_b (by norm_num)
  have et2l' := weaken_η et2l
  have ht2l_b : |val (sqCrTP fm w2h u2h (w2h * u2h) + w2h * u2l + w2l * u2h)| ≤ 1 / 2 ^ 55 := by
    have := abs_le_of_sub et2l'
    have h2 := abs_add_le (val (sqCrTP fm w2h u2h (w2h * u2h) + w2h * u2l)) (val (w2l * u2h))
    linarith only [this, h2, hs1_b, hm2_b]
  refine ⟨ft2h, ft2l, ht2h0, ht2h1, ht2l_b, ?_⟩
  have hU : |val (d64 wC2h) + val (d64 wC2l) + val w * val (d64 wC3)| ≤ 56 / 1000 := by
    have h1 := abs_le_of_sub (by rwa [abs_sub_comm] at hu2_err :
      |(val (d64 wC2h) + val (d64 wC2l) + val w * val (d64 wC3)) - (val u2h + val u2l)| ≤ 1 / 2 ^ 102)
    have h2 := abs_add_le (val u2h) (val u2l)
    linarith only [h1, h2, hu2h_b, hu2l_b]
  generalize val (d64 wC2h) + val (d64 wC2l) + val w * val (d64 wC3) = U,
    val (w2h * u2h) = th, val (sqCrTP fm w2h u2h (w2h * u2h)) = te,
    val (w2h * u2l) = m1, val (w2l * u2h) = m2,
    val (sqCrTP fm w2h u2h (w2h * u2h) + w2h * u2l) = s1,
    val (sqCrTP fm w2h u2h (w2h * u2h) + w2h * u2l + w2l * u2h) = tl,
    val w2h = vh, val w2l = vl, val u2h = uh, val u2l = ul at *
  have e : th + tl - val w ^ 2 * U =
      ((tl - (s1 + m2)) + (s1 - (te + m1)) + (te - (vh * uh - th)) + (m1 - vh * ul) + (m2 - vl * uh)) +
      ((vh + vl - val w ^ 2) * U + (vh + vl) * (uh + ul - U) - vl * ul) := by ring
  rw [e]
  have hA1 := abs_add_le ((tl - (s1 + m2)) + (s1 - (te + m1)) + (te - (vh * uh - th)) + (m1 - vh * ul) + (m2 - vl * uh))
    ((vh + vl - val w ^ 2) * U + (vh + vl) * (uh + ul - U) - vl * ul)
  have hA2 := abs_add_le ((tl - (s1 + m2)) + (s1 - (te + m1)) + (te - (vh * uh - th)) + (m1 - vh * ul)) (m2 - vl * uh)
  have hA3 := abs_add_le ((tl - (s1 + m2)) + (s1 - (te + m1)) + (te - (vh * uh - th))) (m1 - vh * ul)
  have hA4 := abs_add_le (tl - (s1 + m2)) (s1 - (te + m1))
  have hA5 := abs_add_le ((tl - (s1 + m2)) + (s1 - (te + m1))) (te - (vh * uh - th))
  have hB1 := abs_sub ((vh + vl - val w ^ 2) * U + (vh + vl) * (uh + ul - U)) (vl * ul)
  have hB2 := abs_add_le ((vh + vl - val w ^ 2) * U) ((vh + vl) * (uh + ul - U))
  have hP1 := pm hw2ls hU
  have hWsum : |vh + vl| ≤ 1 / 15 := by have := abs_add_le vh vl; linarith only [this, hw2h_b, hw2lb]
  have hP2 := pm hWsum hu2_err
  have hP3 := pm hw2lb hu2l_b
  have hM1 := pm hw2h_b hu2l_b
  have hM2 := pm hw2lb hu2h_b
  have hS1 := abs_add_le s1 m2
  have hS2 := abs_add_le te m1
  linarith only [hA1, hA2, hA3, hA4, hA5, hB1, hB2, hP1, hP2, hP3, hM1, hM2, hS1, hS2,
    et2l', es1', et2e, em1', em2', hs1_b, hm2_b, ht2e_b, hm1_b, hw2u_p]

/-- Final DD summation of `c0 + t1 + t2 + w4t4` abstracted from the term definitions. -/
private theorem sqCrPoly_combine {t1h t1l t2h t2l w4t4 : Binary64} {T1 T2 T4 : ℝ}
    (ft1h : Fin64 t1h) (ft1l : Fin64 t1l) (ft2h : Fin64 t2h) (ft2l : Fin64 t2l) (fw4t4 : Fin64 w4t4)
    (ht1h0 : 0 ≤ val t1h) (ht1h1 : val t1h ≤ 1 / 50) (ht1lb : |val t1l| ≤ 1 / 2 ^ 55)
    (ht1e : |val t1h + val t1l - T1| ≤ 1 / 2 ^ 100)
    (ht2h0 : 0 ≤ val t2h) (ht2h1 : val t2h ≤ 1 / 250) (ht2lb : |val t2l| ≤ 1 / 2 ^ 55)
    (ht2e : |val t2h + val t2l - T2| ≤ 1 / 2 ^ 96)
    (ew4t4 : |val w4t4 - T4| ≤ 115 / 10 / 2 ^ 67) (bw4t4 : |T4| ≤ 11 / 100000) :
    let p01h := d64 wC0h + t1h
    let p01e := (d64 wC0h - p01h) + t1h
    let p012h := p01h + t2h
    let p012e := (p01h - p012h) + t2h
    let ph := p012h + w4t4
    let pe := (p012h - ph) + w4t4
    let pl := pe + (((d64 wC0l + t1l) + p01e) + (t2l + p012e))
    Fin64 ph ∧ Fin64 pl ∧
      1 / 7 ≤ val ph ∧ val ph ≤ 1 / 5 ∧ |val pl| ≤ 1 / 2 ^ 50 ∧
      |val ph + val pl - ((val (d64 wC0h) + val (d64 wC0l)) + T1 + T2 + T4)| ≤ 12 / 2 ^ 67 := by
  have hw4t4_b : |val w4t4| ≤ 12 / 100000 := by have := abs_le_of_sub ew4t4; linarith only [this, bw4t4]
  have bc0h0 : 166 / 1000 ≤ val (d64 wC0h) := by rw [c0h_spec.2]; norm_num
  have bc0h1 : val (d64 wC0h) ≤ 167 / 1000 := by rw [c0h_spec.2]; norm_num
  have bc0h : |val (d64 wC0h)| ≤ 167 / 1000 := by rw [abs_of_nonneg (by linarith only [bc0h0])]; exact bc0h1
  have bc0l : |val (d64 wC0l)| ≤ 1 / 2 ^ 56 := by rw [c0l_spec.2]; norm_num
  have ht1h_b : |val t1h| ≤ 1 / 50 := by rw [abs_of_nonneg ht1h0]; exact ht1h1
  have ht2h_b : |val t2h| ≤ 1 / 250 := by rw [abs_of_nonneg ht2h0]; exact ht2h1
  obtain ⟨fp01h, fp01e, hp01_sum, hp01e_b⟩ := sqCr_f2s c0h_spec.1 ft1h (bc0h.trans (by norm_num))
    (ht1h_b.trans (by norm_num)) (Or.inr (Or.inl ⟨by linarith only [bc0h0], ht1h0, by linarith only [bc0h0, ht1h1]⟩))
  have hp01e_b' : |val ((d64 wC0h - (d64 wC0h + t1h)) + t1h)| ≤ 1 / 2 ^ 55 := by
    have h1 := abs_add_le (val (d64 wC0h)) (val t1h); linarith only [hp01e_b, h1, bc0h, ht1h_b]
  have hp01h0 : 16 / 100 ≤ val (d64 wC0h + t1h) := by
    have := (abs_le.1 hp01e_b').2; linarith only [hp01_sum, bc0h0, ht1h0, this]
  have hp01h1 : val (d64 wC0h + t1h) ≤ 19 / 100 := by
    have := (abs_le.1 hp01e_b').1; linarith only [hp01_sum, bc0h1, ht1h1, this]
  have hp01h_b : |val (d64 wC0h + t1h)| ≤ 19 / 100 := by rw [abs_of_nonneg (by linarith only [hp01h0])]; exact hp01h1
  set p01h := d64 wC0h + t1h
  set p01e := (d64 wC0h - p01h) + t1h
  obtain ⟨fp012h, fp012e, hp012_sum, hp012e_b⟩ := sqCr_f2s fp01h ft2h (hp01h_b.trans (by norm_num))
    (ht2h_b.trans (by norm_num)) (Or.inr (Or.inl ⟨by linarith only [hp01h0], ht2h0, by linarith only [hp01h0, ht2h1]⟩))
  have hp012e_b' : |val ((p01h - (p01h + t2h)) + t2h)| ≤ 1 / 2 ^ 55 := by
    have h1 := abs_add_le (val p01h) (val t2h); linarith only [hp012e_b, h1, hp01h_b, ht2h_b]
  have hp012h0 : 15 / 100 ≤ val (p01h + t2h) := by
    have := (abs_le.1 hp012e_b').2; linarith only [hp012_sum, hp01h0, ht2h0, this]
  have hp012h1 : val (p01h + t2h) ≤ 195 / 1000 := by
    have := (abs_le.1 hp012e_b').1; linarith only [hp012_sum, hp01h1, ht2h1, this]
  have hp012h_b : |val (p01h + t2h)| ≤ 195 / 1000 := by rw [abs_of_nonneg (by linarith only [hp012h0])]; exact hp012h1
  set p012h := p01h + t2h
  set p012e := (p01h - p012h) + t2h
  have hp012h_abs_lo : 15 / 100 ≤ |val p012h| := by rw [abs_of_nonneg (by linarith only [hp012h0])]; exact hp012h0
  obtain ⟨fph, fpe, hph_sum, hpe_b⟩ := sqCr_f2s fp012h fw4t4 (hp012h_b.trans (by norm_num))
    (hw4t4_b.trans (by norm_num)) (Or.inr (Or.inr ⟨by linarith only [hp012h_abs_lo], by linarith only [hw4t4_b, hp012h_abs_lo]⟩))
  have hpe_b' : |val ((p012h - (p012h + w4t4)) + w4t4)| ≤ 1 / 2 ^ 55 := by
    have h1 := abs_add_le (val p012h) (val w4t4); linarith only [hpe_b, h1, hp012h_b, hw4t4_b]
  have hph0 : 1 / 7 ≤ val (p012h + w4t4) := by
    have h1 := (abs_le.1 hpe_b').2; have h2 := (abs_le.1 hw4t4_b).1
    linarith only [hph_sum, hp012h0, h1, h2]
  have hph1 : val (p012h + w4t4) ≤ 1 / 5 := by
    have h1 := (abs_le.1 hpe_b').1; have h2 := (abs_le.1 hw4t4_b).2
    linarith only [hph_sum, hp012h1, h1, h2]
  set pe := (p012h - (p012h + w4t4)) + w4t4
  obtain ⟨fa1, ea1, -⟩ := rn_add c0l_spec.1 ft1l bc0l ht1lb (by norm_num)
  have ea1' := weaken_η ea1
  have ha1_b : |val (d64 wC0l + t1l)| ≤ 1 / 2 ^ 54 := by
    have := abs_le_of_sub ea1'; have h2 := abs_add_le (val (d64 wC0l)) (val t1l); linarith only [this, h2, bc0l, ht1lb]
  obtain ⟨fa2, ea2, -⟩ := rn_add fa1 fp01e ha1_b hp01e_b' (by norm_num)
  have ea2' := weaken_η ea2
  have ha2_b : |val (d64 wC0l + t1l + p01e)| ≤ 1 / 2 ^ 53 := by
    have := abs_le_of_sub ea2'; have h2 := abs_add_le (val (d64 wC0l + t1l)) (val p01e); linarith only [this, h2, ha1_b, hp01e_b']
  obtain ⟨fb1, eb1, -⟩ := rn_add ft2l fp012e ht2lb hp012e_b' (by norm_num)
  have eb1' := weaken_η eb1
  have hb1_b : |val (t2l + p012e)| ≤ 1 / 2 ^ 53 := by
    have := abs_le_of_sub eb1'; have h2 := abs_add_le (val t2l) (val p012e); linarith only [this, h2, ht2lb, hp012e_b']
  obtain ⟨fc1, ec1, -⟩ := rn_add fa2 fb1 ha2_b hb1_b (by norm_num)
  have ec1' := weaken_η ec1
  have hc1_b : |val (d64 wC0l + t1l + p01e + (t2l + p012e))| ≤ 1 / 2 ^ 51 := by
    have := abs_le_of_sub ec1'; have h2 := abs_add_le (val (d64 wC0l + t1l + p01e)) (val (t2l + p012e)); linarith only [this, h2, ha2_b, hb1_b]
  obtain ⟨fpl, epl, -⟩ := rn_add fpe fc1 hpe_b' hc1_b (by norm_num)
  have epl' := weaken_η epl
  have hpl_b : |val (pe + (d64 wC0l + t1l + p01e + (t2l + p012e)))| ≤ 1 / 2 ^ 50 := by
    have := abs_le_of_sub epl'
    have h2 := abs_add_le (val pe) (val (d64 wC0l + t1l + p01e + (t2l + p012e)))
    linarith only [this, h2, hpe_b', hc1_b]
  refine ⟨fph, fpl, hph0, hph1, hpl_b, ?_⟩
  set pl := pe + (d64 wC0l + t1l + p01e + (t2l + p012e))
  have hdiff : val (p012h + w4t4) + val pl -
      ((val (d64 wC0h) + val (d64 wC0l)) + T1 + T2 + T4) =
      (val pl - (val pe + val (d64 wC0l + t1l + p01e + (t2l + p012e)))) +
      (val (d64 wC0l + t1l + p01e + (t2l + p012e)) - (val (d64 wC0l + t1l + p01e) + val (t2l + p012e))) +
      (val (d64 wC0l + t1l + p01e) - (val (d64 wC0l + t1l) + val p01e)) +
      (val (d64 wC0l + t1l) - (val (d64 wC0l) + val t1l)) +
      (val (t2l + p012e) - (val t2l + val p012e)) +
      (val t1h + val t1l - T1) + (val t2h + val t2l - T2) + (val w4t4 - T4) := by
    linarith only [hp01_sum, hp012_sum, hph_sum]
  rw [hdiff]
  generalize val pl - (val pe + val (d64 wC0l + t1l + p01e + (t2l + p012e))) = d1,
    val (d64 wC0l + t1l + p01e + (t2l + p012e)) - (val (d64 wC0l + t1l + p01e) + val (t2l + p012e)) = d2,
    val (d64 wC0l + t1l + p01e) - (val (d64 wC0l + t1l) + val p01e) = d3,
    val (d64 wC0l + t1l) - (val (d64 wC0l) + val t1l) = d4,
    val (t2l + p012e) - (val t2l + val p012e) = d5,
    val t1h + val t1l - T1 = d6, val t2h + val t2l - T2 = d7, val w4t4 - T4 = d8 at *
  have s1 := abs_add_le (d1 + d2 + d3 + d4 + d5 + d6 + d7) d8
  have s2 := abs_add_le (d1 + d2 + d3 + d4 + d5 + d6) d7
  have s3 := abs_add_le (d1 + d2 + d3 + d4 + d5) d6
  have s4 := abs_add_le (d1 + d2 + d3 + d4) d5
  have s5 := abs_add_le (d1 + d2 + d3) d4
  have s6 := abs_add_le (d1 + d2) d3
  have s7 := abs_add_le d1 d2
  have b1 := abs_add_le (val pe) (val (d64 wC0l + t1l + p01e + (t2l + p012e)))
  have b2 := abs_add_le (val (d64 wC0l + t1l + p01e)) (val (t2l + p012e))
  have b3 := abs_add_le (val (d64 wC0l + t1l)) (val p01e)
  have b4 := abs_add_le (val (d64 wC0l)) (val t1l)
  have b5 := abs_add_le (val t2l) (val p012e)
  linarith only [s1, s2, s3, s4, s5, s6, s7, b1, b2, b3, b4, b5, epl', ec1', ea2', ea1', eb1',
    ht1e, ht2e, ew4t4, hpe_b', hc1_b, ha2_b, hb1_b, ha1_b, hp01e_b', bc0l, ht1lb, ht2lb, hp012e_b']

/-- **`sqCrPoly` specification**: for `0 ≤ w ≤ 1/4`, `ph + pl` is within `12 / 2^67` of `P(w)`
(so `w · |ph + pl - P(w)| ≤ 12 / 2^69`), with `1/7 ≤ ph ≤ 1/5` and `|pl| ≤ 1 / 2^50`. -/
theorem sqCrPoly_spec {fm : Bool} {w : Binary64} (fw : Fin64 w) (h0 : 0 ≤ val w) (h1 : val w ≤ 1 / 4) :
    let p := sqCrPoly fm w
    Fin64 p.1 ∧ Fin64 p.2 ∧
      1 / 7 ≤ val p.1 ∧ val p.1 ≤ 1 / 5 ∧ |val p.2| ≤ 1 / 2 ^ 50 ∧
      |val p.1 + val p.2 - hb sqCrP (val w)| ≤ 12 / 2 ^ 67 := by
  obtain ⟨fw2h, fw2l, fw4, fw8, -, -, hw2he, -, -, hw4e, hw8e⟩ := sqCr_pows (fm := fm) fw h0 h1
  obtain ⟨ft4, et4, bt4⟩ := sqCrTail4_spec (fm := fm) fw fw2h fw4 fw8 h0 h1 hw2he hw4e hw8e
  obtain ⟨ft1h, ft1l, ht1h0, ht1h1, ht1lb, ht1e⟩ := sqCrT1_spec (fm := fm) fw h0 h1
  obtain ⟨ft2h, ft2l, ht2h0, ht2h1, ht2lb, ht2e⟩ := sqCrT2_spec (fm := fm) fw h0 h1
  have bw4 : |val w ^ 4| ≤ 1 / 256 := by
    rw [abs_of_nonneg (by positivity), show val w ^ 4 = (val w ^ 2) ^ 2 by ring]
    have h2 : val w ^ 2 ≤ 1 / 16 := by nlinarith only [h0, h1]
    have h20 : 0 ≤ val w ^ 2 := sq_nonneg _
    nlinarith only [h2, h20]
  obtain ⟨fw4t4, ew4t4, bw4t4⟩ := sq_mulB fw4 ft4 hw4e et4 bw4 bt4
    (M := 11 / 100000) (E := 115 / 10 / 2 ^ 67) (by norm_num) (by norm_num) (by norm_num)
  have hP_eq : hb sqCrP (val w) =
      (val (d64 wC0h) + val (d64 wC0l)) + val w * (val (d64 wC1h) + val (d64 wC1l)) +
      val w ^ 2 * (val (d64 wC2h) + val (d64 wC2l) + val w * val (d64 wC3)) +
      val w ^ 4 * hb F64.CR.SqData.sqCrTail.tail (val w) := by
    simp only [sqCrP, sqCrT, F64.CR.SqData.sqCrTail, List.tail, hb, c0h_spec.2, c0l_spec.2, c1h_spec.2, c1l_spec.2,
      c2h_spec.2, c2l_spec.2, c3_spec.2]
    push_cast; ring
  rw [hP_eq]
  exact sqCrPoly_combine ft1h ft1l ft2h ft2l fw4t4 ht1h0 ht1h1 ht1lb ht1e ht2h0 ht2h1 ht2lb ht2e ew4t4 bw4t4

end Mathri.Atan
