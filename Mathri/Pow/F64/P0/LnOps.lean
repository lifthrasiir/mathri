/-
The steps of the natural-logarithm body of `pow_p0` (`Mathri.Pow.F64.Ln.pfBody`) on real numbers.

* `pf_tp`, `pf_f2s`: TwoProduct by an FMA and Fast2Sum, exact, for operands up to `2^20`.
* the constants: `LN2H + LN2L` within `2^-110` of `log 2`, the coefficients of the tail
  `1/3 - w/4 + … + w^6/9` within `2^-55` of theirs;
* `pf_al`: `Ah`, its exact error by an FMA and `Al`: `Ah + Al` within `2^-104·|s0| + 2^-51·|Ll|`
  of `(s0 + Ll)·log 2`, up to the constants.
-/
module

public import Mathri.Pow.F64.P0.LnFn
public import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Pow.F64.Ln

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Exact steps -/

/-- **TwoProduct**: `fma(a, b, -RN(a·b))` is the error of the product, for a product up to `2^20`,
zero or with both factors from `2^-60` up. -/
theorem pf_tp {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (hab : |val a * val b| ≤ 2 ^ 20)
    (h0 : val a * val b = 0 ∨ (1 / 2 ^ 60 ≤ |val a| ∧ 1 / 2 ^ 60 ≤ |val b|)) :
    Fin64 (a * b) ∧ Fin64 (ExecFloat.Binary.fma a b (-(a * b))) ∧
      val (ExecFloat.Binary.fma a b (-(a * b))) = val a * val b - val (a * b) := by
  have hbig : (2 : ℝ) ^ 22 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hf : Fin64 (a * b) := mul_fin fa fb (hab.trans (by linarith only [hbig]))
  have hv := mul_val hf
  have hn := val_neg hf
  have herr := weaken_η (roundAt_err (val a * val b))
  have hR : |val (a * b)| ≤ 2 ^ 21 := by
    rw [hv]
    have := abs_le_of_sub herr
    linarith only [hab, this]
  have hg : OnGrid (val a * val b + val (-(a * b))) := by
    rw [hn, hv, ← sub_eq_add_neg]
    rcases h0 with h0 | ⟨ha, hb⟩
    · rw [h0, roundAt_of_onGrid onGrid_zero, sub_zero]; exact onGrid_zero
    · have := mul_err_onGrid (onGrid_val fa) (onGrid_val fb) (Ea := -60) (Eb := -60)
        (by rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact ha)
        (by rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact hb) (by norm_num)
      have := onGrid_neg this
      rwa [neg_sub] at this
  have hff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) := fma_fin fa fb (neg_fin hf) (by
    rw [hn, ← sub_eq_add_neg]
    have := abs_sub (val a * val b) (val (a * b))
    linarith only [hab, hR, this, hbig])
  refine ⟨hf, hff, ?_⟩
  rw [fma_exact hff hg, hn]; ring

/-- **Fast2Sum**: `(s - RN(s + t)) + t` is the error of the sum, for `s = 0` or `|t| ≤ |s|`. -/
theorem pf_f2s {s t : Binary64} (fs : Fin64 s) (ft : Fin64 t) (hsb : |val s| ≤ 2 ^ 20)
    (htb : |val t| ≤ 2 ^ 20) (hts : val s = 0 ∨ (|val t| ≤ |val s| ∧ 1 / 2 ^ 1000 ≤ |val s|)) :
    Fin64 (s + t) ∧ val (s + t) = Model.roundAt fmt (val s + val t) ∧
      Fin64 ((s - (s + t)) + t) ∧ val ((s - (s + t)) + t) = val s + val t - val (s + t) := by
  have hbig : (2 : ℝ) ^ 24 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hst : |val s + val t| ≤ 2 ^ 21 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  have fh : Fin64 (s + t) := add_fin fs ft (hst.trans (by linarith only [hbig]))
  have vh := add_val fh
  have herr := weaken_η (roundAt_err (val s + val t))
  have hhb : |val (s + t)| ≤ 2 ^ 22 := by
    rw [vh]; have := abs_le_of_sub herr; linarith only [hst, this]
  have hg : OnGrid (val s - val (s + t)) := by
    rcases hts with h0 | hts
    · rw [h0, zero_sub]; exact onGrid_neg (onGrid_val fh)
    · rw [vh]
      exact f2s_first_onGrid .nearest (onGrid_val fs) (onGrid_val ft) hts.1
        (le_trans (by norm_num) hts.2)
  have fd : Fin64 (s - (s + t)) := sub_fin fs fh (by
    have := abs_sub (val s) (val (s + t)); linarith only [this, hsb, hhb, hbig])
  have vd := sub_exact fd hg
  have fe : Fin64 ((s - (s + t)) + t) := add_fin fd ft (by
    rw [vd]; have := abs_add_le (val s - val (s + t)) (val t); have := abs_sub (val s) (val (s + t))
    linarith only [this, ‹|val s - val (s + t) + val t| ≤ |val s - val (s + t)| + |val t|›, hsb,
      hhb, htb, hbig])
  refine ⟨fh, vh, fe, ?_⟩
  rw [add_exact fe (by
    rw [vd, vh, show val s - Model.roundAt fmt (val s + val t) + val t =
      val s + val t - Model.roundAt fmt (val s + val t) by ring]
    exact add_err_onGrid (onGrid_val fs) (onGrid_val ft)), vd]
  ring

/-- `-w/2` is exact on `w = 0` or `|w| ≥ 2^-60`. -/
theorem pf_half {w : Binary64} (fw : Fin64 w) (hwb : |val w| ≤ 1)
    (h0 : val w = 0 ∨ 1 / 2 ^ 60 ≤ |val w|) :
    Fin64 (d64 wMHalf * w) ∧ val (d64 wMHalf * w) = -(val w / 2) := by
  have hc : Fin64 (d64 wMHalf) ∧ val (d64 wMHalf) = (-1 / 2 : ℚ) := of_decodes (by decide +kernel)
  have hcv : val (d64 wMHalf) = -1 / 2 := by rw [hc.2]; push_cast; ring
  have hp : val (d64 wMHalf) * val w = -(val w / 2) := by rw [hcv]; ring
  have hf : Fin64 (d64 wMHalf * w) := mul_fin hc.1 fw (by
    rw [hp, abs_neg, abs_div, abs_two]
    exact (div_le_one_of_le₀ (hwb.trans (by norm_num)) (by norm_num)).trans (by norm_num))
  refine ⟨hf, ?_⟩
  rw [mul_exact hf, hp]
  rw [hp]
  rcases h0 with h0 | h0
  · rw [h0, zero_div, neg_zero]; exact onGrid_zero
  · exact onGrid_neg (onGrid_half (onGrid_val fw) (le_trans (by norm_num) h0))

/-! ## The constants -/

def qLN2H : ℚ := 6243314768165359 / 9007199254740992
def qLN2L : ℚ := 7525737178955839 / 324518553658426726783156020576256

theorem cLN2H : Fin64 (d64 wLN2H) ∧ val (d64 wLN2H) = qLN2H := of_decodes (by decide +kernel)
theorem cLN2L : Fin64 (d64 wLN2L) ∧ val (d64 wLN2L) = qLN2L := of_decodes (by decide +kernel)

theorem ln2_hl : |(qLN2H : ℝ) + qLN2L - Real.log 2| ≤ 1 / 2 ^ 110 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1; unfold Mathri.Real.ln2Hi at h2
  unfold qLN2H qLN2L; push_cast at h1 h2 ⊢
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-! ## `Ah` and `Al` -/

/-- `Ah = RN(s0·LN2H)`, `Al = (fma(s0, LN2H, -Ah) + (s0·LN2L + ll·LN2H))`: `Ah + Al` within
`2^-104·|s0| + 2^-51·|ll|` of `s0·(LN2H + LN2L) + ll·LN2H`. -/
private theorem pf_al_raw {s0 ll : Binary64} (fs : Fin64 s0) (fl : Fin64 ll) (hsb : |val s0| ≤ 1100)
    (hs0 : val s0 = 0 ∨ 1 / 2 ^ 42 ≤ |val s0|) (hlb : |val ll| ≤ 1 / 2 ^ 43) :
    Fin64 (s0 * d64 wLN2H) ∧
      Fin64 (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H)) +
        (s0 * d64 wLN2L + ll * d64 wLN2H)) ∧
      val (s0 * d64 wLN2H) = Model.roundAt fmt (val s0 * qLN2H) ∧
      |val (s0 * d64 wLN2H) +
          val (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H)) +
            (s0 * d64 wLN2L + ll * d64 wLN2H)) -
          (val s0 * (qLN2H + qLN2L) + val ll * qLN2H)| ≤
        |val s0| / 2 ^ 104 + |val ll| / 2 ^ 51 + 1 / 2 ^ 196 ∧
      |val (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H)) +
          (s0 * d64 wLN2L + ll * d64 wLN2H))| ≤ |val s0| / 2 ^ 52 + |val ll| + 1 / 2 ^ 190 ∧
      (val s0 = 0 → val ll = 0 → val (s0 * d64 wLN2H) = 0 ∧
        val (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H)) +
          (s0 * d64 wLN2L + ll * d64 wLN2H)) = 0) := by
  obtain ⟨fH, vH⟩ := cLN2H
  obtain ⟨fL, vL⟩ := cLN2L
  have qH : (0 : ℝ) < qLN2H ∧ (qLN2H : ℝ) ≤ 6932 / 10000 := by unfold qLN2H; norm_num
  have qL : (0 : ℝ) < qLN2L ∧ (qLN2L : ℝ) ≤ 1 / 2 ^ 55 := by unfold qLN2L; norm_num
  have hS := abs_nonneg (val s0)
  have hΛ := abs_nonneg (val ll)
  -- `Ah` and its error `a1`
  have hp1 : |val s0 * val (d64 wLN2H)| = |val s0| * qLN2H := by
    rw [abs_mul, vH, abs_of_pos qH.1]
  obtain ⟨fAh, fa1, va1⟩ := pf_tp fs fH (by
      rw [hp1]; nlinarith [qH.2])
    (by
      rcases hs0 with h | h
      · left; rw [h, zero_mul]
      · right; refine ⟨le_trans (by norm_num) h, ?_⟩
        rw [vH, abs_of_pos qH.1]; unfold qLN2H; norm_num)
  have vAh := mul_val fAh
  have eAh := weaken_η (roundAt_err (val s0 * val (d64 wLN2H)))
  rw [← vAh] at eAh
  have ha1 : |val (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H)))| ≤
      |val s0| * (6932 / 10000) / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [va1, abs_sub_comm]
    have : |val s0| * qLN2H ≤ |val s0| * (6932 / 10000) := mul_le_mul_of_nonneg_left qH.2 hS
    rw [hp1] at eAh; linarith only [eAh, this]
  -- `b1 = RN(s0·LN2L)`, `b2 = RN(ll·LN2H)`
  have hb1p : |val s0 * val (d64 wLN2L)| ≤ |val s0| / 2 ^ 55 := by
    rw [abs_mul, vL, abs_of_pos qL.1]
    have := mul_le_mul_of_nonneg_left qL.2 hS; linarith only [this]
  have hb2p : |val ll * val (d64 wLN2H)| ≤ |val ll| * (6932 / 10000) := by
    rw [abs_mul, vH, abs_of_pos qH.1]; exact mul_le_mul_of_nonneg_left qH.2 hΛ
  obtain ⟨fb1, eb1, -⟩ := rn_mul fs fL (A := 1100) (B := 1) hsb (by rw [vL, abs_of_pos qL.1]; linarith only [qL.2]) (by norm_num)
  obtain ⟨fb2, eb2, -⟩ := rn_mul fl fH (A := 1) (B := 1) (hlb.trans (by norm_num)) (by rw [vH, abs_of_pos qH.1]; linarith only [qH.2]) (by norm_num)
  have eb1' := weaken_η eb1
  have eb2' := weaken_η eb2
  have bb1 : |val (s0 * d64 wLN2L)| ≤ |val s0| / 2 ^ 55 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eb1'; linarith only [this, hb1p]
  have bb2 : |val (ll * d64 wLN2H)| ≤ |val ll| * (6932 / 10000) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eb2'; linarith only [this, hb2p]
  -- `b3 = RN(b1 + b2)`
  obtain ⟨fb3, eb3, -⟩ := rn_add fb1 fb2 (A := 1) (B := 1) (by linarith only [bb1, hsb]) (by linarith only [bb2, hlb]) (by norm_num)
  have eb3' := weaken_η eb3
  have sb3 := abs_add_le (val (s0 * d64 wLN2L)) (val (ll * d64 wLN2H))
  have bb3 : |val (s0 * d64 wLN2L + ll * d64 wLN2H)| ≤
      (|val s0| / 2 ^ 55 + |val ll| * (6932 / 10000)) * (1 + 1 / 2 ^ 53) ^ 2 + 4 / 2 ^ 200 := by
    have := abs_le_of_sub eb3'; linarith only [this, sb3, bb1, bb2, hS, hΛ]
  -- `Al = RN(a1 + b3)`
  obtain ⟨fAl, eAl, -⟩ := rn_add fa1 fb3 (A := 1) (B := 1) (by linarith only [ha1, hsb]) (by linarith only [bb3, hsb, hlb]) (by norm_num)
  have eAl' := weaken_η eAl
  have sAl := abs_add_le (val (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H))))
    (val (s0 * d64 wLN2L + ll * d64 wLN2H))
  refine ⟨fAh, fAl, by rw [vAh, vH], ?_, ?_, fun h0 hl0 => ?_⟩
  · have e : val (s0 * d64 wLN2H) +
        val (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H)) +
          (s0 * d64 wLN2L + ll * d64 wLN2H)) - (val s0 * (qLN2H + qLN2L) + val ll * qLN2H) =
        (val (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H)) +
            (s0 * d64 wLN2L + ll * d64 wLN2H)) -
          (val (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H))) +
            val (s0 * d64 wLN2L + ll * d64 wLN2H))) +
        (val (s0 * d64 wLN2L + ll * d64 wLN2H) -
          (val (s0 * d64 wLN2L) + val (ll * d64 wLN2H))) +
        (val (s0 * d64 wLN2L) - val s0 * val (d64 wLN2L)) +
        (val (ll * d64 wLN2H) - val ll * val (d64 wLN2H)) := by
      rw [va1, vH, vL]; ring
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    have t1 : |val (s0 * d64 wLN2L + ll * d64 wLN2H)| ≤ |val s0| / 2 ^ 54 + |val ll| + 1 / 2 ^ 197 := by
      linarith only [bb3, hS, hΛ]
    have t2 : |val (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H)))| ≤
        |val s0| / 2 ^ 53 + 1 / 2 ^ 200 := by linarith only [ha1, hS]
    linarith only [eAl', eb3', eb1', eb2', hb1p, hb2p, sAl, sb3, t1, t2, bb1, bb2, hS, hΛ]
  · have := abs_le_of_sub eAl'
    linarith only [this, sAl, ha1, bb3, hS, hΛ]
  · have r0 := roundAt_of_onGrid onGrid_zero
    have z1 : val (s0 * d64 wLN2H) = 0 := by rw [vAh, h0, zero_mul, r0]
    have za1 : val (ExecFloat.Binary.fma s0 (d64 wLN2H) (-(s0 * d64 wLN2H))) = 0 := by
      rw [va1, z1, h0]; ring
    have zb1 : val (s0 * d64 wLN2L) = 0 := by rw [mul_val fb1, h0, zero_mul, r0]
    have zb2 : val (ll * d64 wLN2H) = 0 := by rw [mul_val fb2, hl0, zero_mul, r0]
    have zb3 : val (s0 * d64 wLN2L + ll * d64 wLN2H) = 0 := by
      rw [add_val fb3, zb1, zb2, add_zero, r0]
    exact ⟨z1, by rw [add_val fAl, za1, zb3, add_zero, r0]⟩

/-- `pf_al_raw` on named results. -/
theorem pf_al {s0 ll Ah Al : Binary64} (fs : Fin64 s0) (fl : Fin64 ll) (hsb : |val s0| ≤ 1100)
    (hs0 : val s0 = 0 ∨ 1 / 2 ^ 42 ≤ |val s0|) (hlb : |val ll| ≤ 1 / 2 ^ 43)
    (dAh : s0 * d64 wLN2H = Ah)
    (dAl : ExecFloat.Binary.fma s0 (d64 wLN2H) (-Ah) + (s0 * d64 wLN2L + ll * d64 wLN2H) = Al) :
    Fin64 Ah ∧ Fin64 Al ∧ val Ah = Model.roundAt fmt (val s0 * qLN2H) ∧
      |val Ah + val Al - (val s0 * (qLN2H + qLN2L) + val ll * qLN2H)| ≤
        |val s0| / 2 ^ 104 + |val ll| / 2 ^ 51 + 1 / 2 ^ 196 ∧
      |val Al| ≤ |val s0| / 2 ^ 52 + |val ll| + 1 / 2 ^ 190 ∧
      (val s0 = 0 → val ll = 0 → val Ah = 0 ∧ val Al = 0) := by
  subst dAh dAl; exact pf_al_raw fs fl hsb hs0 hlb

/-! ## `t2`, `e1`, `hi` and `e2` -/

/-- Sterbenz's lemma on `|a - b| ≤ |a|/2`. -/
theorem sterbenz_abs {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (h : |a - b| ≤ |a| / 2) :
    Model.roundAt fmt (a - b) = a - b := by
  rcases le_total 0 a with h0 | h0
  · rw [abs_of_nonneg h0] at h
    have := abs_le.1 h
    exact sterbenz ha hb (by linarith only [this.1, this.2]) (by linarith only [this.1, this.2])
  · rw [abs_of_nonpos h0] at h
    have := abs_le.1 h
    have e := sterbenz (onGrid_neg ha) (onGrid_neg hb) (u := -a) (v := -b)
      (by linarith only [this.1, this.2]) (by linarith only [this.1, this.2])
    have g : OnGrid (-a - -b) := by rw [← e]; exact onGrid_roundAt _
    have g' := onGrid_neg g
    rw [show -(-a - -b) = a - b by ring] at g'
    exact roundAt_of_onGrid g'

/-- `t2 = Ah + wh` by Fast2Sum, `e1` its error, `hw = -wh/2`, `hi = fma(hw, wh, t2)` and
`e2 = fma(hw, wh, t2 - hi)`: `hi + e2` within `2^-105·|t2 - wh²/2|` of `t2 - wh²/2`. -/
theorem pf_hi {Ah wh t2 e1 hw hi e2 : Binary64} (fA : Fin64 Ah) (fw : Fin64 wh)
    (hAb : |val Ah| ≤ 800) (hwb : |val wh| ≤ 1 / 255) (hw0 : val wh = 0 ∨ 1 / 2 ^ 53 ≤ |val wh|)
    (hord : val Ah = 0 ∨ 13 / 10 * |val wh| + 1 / 2 ^ 42 ≤ |val Ah|)
    (dt2 : Ah + wh = t2) (de1 : (Ah - t2) + wh = e1) (dhw : d64 wMHalf * wh = hw)
    (dhi : ExecFloat.Binary.fma hw wh t2 = hi) (de2 : ExecFloat.Binary.fma hw wh (t2 - hi) = e2) :
    Fin64 t2 ∧ Fin64 e1 ∧ Fin64 hw ∧ Fin64 hi ∧ Fin64 e2 ∧
      val e1 = val Ah + val wh - val t2 ∧
      |val t2 - (val Ah + val wh)| ≤ |val Ah + val wh| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      val hw = -(val wh / 2) ∧
      |val hi - (val t2 - val wh ^ 2 / 2)| ≤ |val t2 - val wh ^ 2 / 2| / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val hi + val e2 - (val t2 - val wh ^ 2 / 2)| ≤
        |val t2 - val wh ^ 2 / 2| / 2 ^ 105 + 1 / 2 ^ 199 ∧
      |val e2| ≤ |val t2 - val wh ^ 2 / 2| * (1 / 2 ^ 53 + 1 / 2 ^ 104) + 1 / 2 ^ 198 ∧
      (val Ah = 0 → val t2 = val wh ∧ val e1 = 0) ∧
      (val Ah = 0 → val wh = 0 → val hi = 0 ∧ val e2 = 0) := by
  subst dt2 de1 dhw dhi de2
  have hbig : (2 : ℝ) ^ 12 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hW := abs_nonneg (val wh)
  -- Fast2Sum
  obtain ⟨ft2, vt2, fe1, ve1⟩ := pf_f2s fA fw (hAb.trans (by norm_num))
    (hwb.trans (by norm_num)) (by
      rcases hord with h | h
      · left; exact h
      · right
        have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 42 := by norm_num
        exact ⟨by linarith only [h, hW], by linarith only [h, hW, this]⟩)
  have et2 := weaken_η (roundAt_err (val Ah + val wh))
  rw [← vt2] at et2
  have hsum := abs_add_le (val Ah) (val wh)
  have ht2b : |val (Ah + wh)| ≤ 802 := by
    have := abs_le_of_sub et2; linarith only [this, hsum, hAb, hwb]
  set t2 := Ah + wh with ht2d
  -- `hw`
  obtain ⟨fhw, vhw⟩ := pf_half fw (hwb.trans (by norm_num)) (by
    rcases hw0 with h | h
    · left; exact h
    · right; exact le_trans (by norm_num) h)
  -- `hi`
  have hsq : val wh ^ 2 ≤ |val wh| / 255 := by
    rw [← sq_abs, sq]; have := mul_le_mul_of_nonneg_left hwb hW; linarith only [this]
  have hsq0 : 0 ≤ val wh ^ 2 := sq_nonneg _
  set Q := val t2 - val wh ^ 2 / 2 with hQ
  have hQe : val (d64 wMHalf * wh) * val wh + val t2 = Q := by rw [vhw, hQ]; ring
  have hQb : |Q| ≤ 803 := by
    rw [hQ]; have := abs_sub (val t2) (val wh ^ 2 / 2)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ val wh ^ 2 / 2)] at this; linarith only [this, ht2b, hsq, hW, hwb]
  have fhi : Fin64 (ExecFloat.Binary.fma (d64 wMHalf * wh) wh t2) :=
    fma_fin fhw fw ft2 (by rw [hQe]; linarith only [hQb, hbig])
  have vhi := fma_val fhi
  rw [hQe] at vhi
  have ehi := weaken_η (roundAt_err Q)
  rw [← vhi] at ehi
  set hi := ExecFloat.Binary.fma (d64 wMHalf * wh) wh t2 with hhid
  -- `t2 - hi` is exact
  have hst : |val t2 - val hi| ≤ |val t2| / 2 := by
    have e : val t2 - val hi = -(val hi - Q) + val wh ^ 2 / 2 := by rw [hQ]; ring
    rw [e]
    have := abs_add_le (-(val hi - Q)) (val wh ^ 2 / 2)
    rw [abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ val wh ^ 2 / 2)] at this
    have hQ' : |Q| ≤ |val t2| + |val wh| / 510 := by
      rw [hQ]; have := abs_sub (val t2) (val wh ^ 2 / 2)
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ val wh ^ 2 / 2)] at this; linarith only [this, hsq]
    rcases hord with h0 | h0
    · rw [h0, zero_add, roundAt_of_onGrid (onGrid_val fw)] at vt2
      rw [vt2]
      rcases hw0 with h1 | h1
      · have : val hi = 0 := by
          rw [vhi, hQ, vt2, h1]; norm_num
        rw [this, hQ, vt2, h1]; norm_num
      · rw [vt2] at hQ'
        linarith only [this, ehi, hQ', hsq, h1, hW]
    · have h3 : 3 / 10 * |val wh| + 1 / 2 ^ 42 ≤ |val Ah + val wh| := by
        have := abs_sub_abs_le_abs_sub (val Ah) (-val wh)
        rw [sub_neg_eq_add, abs_neg] at this; linarith only [this, h0]
      have h4 : |val Ah + val wh| ≤ |val t2| + |val Ah + val wh| / 2 ^ 53 + 1 / 2 ^ 200 := by
        have := abs_sub_abs_le_abs_sub (val Ah + val wh) (val t2)
        rw [abs_sub_comm] at this; linarith only [this, et2]
      linarith only [this, ehi, hQ', hsq, h3, h4, hsum, hAb, hwb, hW]
  have fd : Fin64 (t2 - hi) := sub_fin ft2 fhi (by
    have := abs_le_of_sub ehi
    have := abs_sub (val t2) (val hi); linarith only [this, ‹|val hi| ≤ _›, hQb, ht2b, hbig])
  have vd : val (t2 - hi) = val t2 - val hi := by
    rw [sub_val fd]; exact sterbenz_abs (onGrid_val ft2) (onGrid_val fhi) hst
  -- `e2`
  have hEe : val (d64 wMHalf * wh) * val wh + val (t2 - hi) = Q - val hi := by
    rw [vd, vhw, hQ]; ring
  have fe2 : Fin64 (ExecFloat.Binary.fma (d64 wMHalf * wh) wh (t2 - hi)) :=
    fma_fin fhw fw fd (by
      rw [hEe]; have := abs_sub_comm Q (val hi)
      linarith only [this, ehi, hQb, hbig])
  have ve2 := fma_val fe2
  rw [hEe] at ve2
  have ee2 := weaken_η (roundAt_err (Q - val hi))
  rw [← ve2] at ee2
  have hQ0 := abs_nonneg Q
  have hQh : |Q - val hi| ≤ |Q| / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [abs_sub_comm]; linarith only [ehi, hQ0]
  refine ⟨ft2, fe1, fhw, fhi, fe2, ve1, by linarith only [et2, abs_nonneg (val Ah + val wh)], vhw,
    by linarith only [ehi, hQ0], ?_, ?_, ?_, ?_⟩
  · have e : val hi + val (ExecFloat.Binary.fma (d64 wMHalf * wh) wh (t2 - hi)) - Q =
        val (ExecFloat.Binary.fma (d64 wMHalf * wh) wh (t2 - hi)) - (Q - val hi) := by ring
    rw [e]; linarith only [ee2, hQh, hQ0]
  · have := abs_le_of_sub ee2; linarith only [this, hQh, hQ0]
  · intro h0
    rw [h0, zero_add, roundAt_of_onGrid (onGrid_val fw)] at vt2
    exact ⟨vt2, by rw [ve1, h0, vt2]; ring⟩
  · intro h0 hw0'
    have r0 := roundAt_of_onGrid onGrid_zero
    rw [h0, zero_add, roundAt_of_onGrid (onGrid_val fw), hw0'] at vt2
    have hQ0' : Q = 0 := by rw [hQ, vt2, hw0']; ring
    have zhi : val hi = 0 := by rw [vhi, hQ0', r0]
    exact ⟨zhi, by rw [ve2, hQ0', zhi, sub_zero, r0]⟩

end Mathri.Pow.F64.Ln
