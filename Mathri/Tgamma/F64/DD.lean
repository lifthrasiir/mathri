/-
Double-double steps of the binary64 `tgamma` kernel, for FMA (`nf = false`) and without (`nf = true`):

* `tg_tp`: TwoProduct (`Mathri.Pow.pdTP`), exact, for factors from `2^-400` to `2^64`;
* `tg_f2s`: Fast2Sum, exact, up to `2^60`;
* `tg_step`: a double-double `h + l` times a double `f` (`ddMD`), with `p = RN(h·f)`,
  `q = RN'(l·f + (h·f - p))`: `p + q` within `2^-95·|h·f|` of `(h + l)·f`, `|q| ≤ (c + 2^-51)·|p|`
  for `|l| ≤ c·|h|`.
-/
module

public import Mathri.Pow.F64.Ops
public import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem η_le' : η ≤ 1 / 2 ^ 1000 := by
  rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A rounding error with `u = 2^-53` and `η ≤ 2^-1000`. -/
theorem rerr (z : ℝ) : |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := by
  have h := roundAt_err z
  have := η_le'
  rw [u_eq] at h; norm_num at h ⊢; linarith only [h, this]

/-- **TwoProduct**, exact, for factors from `2^-400` to `2^64`. -/
theorem tg_tp (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (ha0 : 1 / 2 ^ 400 ≤ |val a|) (ha : |val a| ≤ 2 ^ 64) (hb0 : 1 / 2 ^ 400 ≤ |val b|)
    (hb : |val b| ≤ 2 ^ 64) :
    Fin64 (a * b) ∧ Fin64 (pdTP nf a b (a * b)) ∧
      val (pdTP nf a b (a * b)) = val a * val b - val (a * b) := by
  have hab : |val a * val b| ≤ 2 ^ 128 := by
    rw [abs_mul]
    have := mul_le_mul ha hb (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)
  cases nf
  · have hbig : (2 : ℝ) ^ 132 ≤ 2 ^ (1023 : ℤ) := by norm_num
    have hf : Fin64 (a * b) := mul_fin fa fb (hab.trans (by linarith only [hbig]))
    have hv := mul_val hf
    have hn := val_neg hf
    have herr := rerr (val a * val b)
    have hR : |val (a * b)| ≤ 2 ^ 129 := by
      rw [hv]
      have := abs_le_of_sub herr
      linarith only [hab, this]
    have hg : OnGrid (val a * val b + val (-(a * b))) := by
      rw [hn, hv, ← sub_eq_add_neg]
      have := mul_err_onGrid (onGrid_val fa) (onGrid_val fb) (Ea := -400) (Eb := -400)
        (by rw [show (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 by norm_num]; exact ha0)
        (by rw [show (2 : ℝ) ^ (-400 : ℤ) = 1 / 2 ^ 400 by norm_num]; exact hb0) (by norm_num)
      have := onGrid_neg this
      rwa [neg_sub] at this
    have hff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) := fma_fin fa fb (neg_fin hf) (by
      rw [hn, ← sub_eq_add_neg]
      have := abs_sub (val a * val b) (val (a * b))
      linarith only [hab, hR, this, hbig])
    refine ⟨hf, hff, ?_⟩
    show val (ExecFloat.Binary.fma a b (-(a * b))) = _
    rw [fma_exact hff hg, hn]; ring
  · have e1 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 400 := by norm_num
    have e2 : (2 : ℝ) ^ 64 ≤ 2 ^ (500 : ℤ) := by norm_num
    exact dkP_spec fa fb (e1.trans ha0) (ha.trans e2) (e1.trans hb0) (hb.trans e2)
      (hab.trans (by norm_num))

/-- **Fast2Sum**: `(s - RN(s + t)) + t` is the error of the sum, for `|t| ≤ |s|`, `|s| ≥ 2^-1000`,
up to `2^60`. -/
theorem tg_f2s {s t : Binary64} (fs : Fin64 s) (ft : Fin64 t) (hsb : |val s| ≤ 2 ^ 60)
    (hts : |val t| ≤ |val s|) (hs0 : 1 / 2 ^ 1000 ≤ |val s|) :
    Fin64 (s + t) ∧ val (s + t) = Model.roundAt fmt (val s + val t) ∧
      Fin64 ((s - (s + t)) + t) ∧ val ((s - (s + t)) + t) = val s + val t - val (s + t) := by
  have hbig : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hst : |val s + val t| ≤ 2 ^ 61 := (abs_add_le _ _).trans (by linarith only [hsb, hts])
  have fh : Fin64 (s + t) := add_fin fs ft (hst.trans (by linarith only [hbig]))
  have vh := add_val fh
  have herr := rerr (val s + val t)
  have hhb : |val (s + t)| ≤ 2 ^ 62 := by
    rw [vh]; have := abs_le_of_sub herr; linarith only [hst, this]
  have hg : OnGrid (val s - val (s + t)) := by
    rw [vh]
    exact f2s_first_onGrid .nearest (onGrid_val fs) (onGrid_val ft) hts
      (le_trans (by norm_num) hs0)
  have fd : Fin64 (s - (s + t)) := sub_fin fs fh (by
    have := abs_sub (val s) (val (s + t)); linarith only [this, hsb, hhb, hbig])
  have vd := sub_exact fd hg
  have fe : Fin64 ((s - (s + t)) + t) := add_fin fd ft (by
    rw [vd]
    have h1 := abs_add_le (val s - val (s + t)) (val t)
    have h2 := abs_sub (val s) (val (s + t))
    linarith only [h1, h2, hsb, hhb, hts, hbig])
  refine ⟨fh, vh, fe, ?_⟩
  rw [add_exact fe (by
    rw [vd, vh, show val s - Model.roundAt fmt (val s + val t) + val t =
      val s + val t - Model.roundAt fmt (val s + val t) by ring]
    exact add_err_onGrid (onGrid_val fs) (onGrid_val ft)), vd]
  ring

/-- A double-double times a double. -/
def ddMD (nf : Bool) (h l f : Binary64) : Binary64 × Binary64 :=
  (h * f, pdMA nf l f (pdTP nf h f (h * f)))

/-- `l·f + e`, by FMA or rounded twice: within `2^-52·(|l·f| + |e|) + 2^-999`. -/
private theorem ma_err (nf : Bool) {l f e : Binary64} (fl : Fin64 l) (ff : Fin64 f) (fe : Fin64 e)
    (hlf : |val l * val f| ≤ 2 ^ 20) (he : |val e| ≤ 2 ^ 20) :
    Fin64 (pdMA nf l f e) ∧
      |val (pdMA nf l f e) - (val l * val f + val e)| ≤
        1 / 2 ^ 51 * (|val l * val f| + |val e|) + 1 / 2 ^ 998 := by
  have hbig : (2 : ℝ) ^ 24 ≤ 2 ^ (1023 : ℤ) := by norm_num
  cases nf
  · have hs : |val l * val f + val e| ≤ 2 ^ 21 :=
      (abs_add_le _ _).trans (by linarith only [hlf, he])
    have fm : Fin64 (ExecFloat.Binary.fma l f e) := fma_fin fl ff fe (hs.trans (by linarith only [hbig]))
    refine ⟨fm, ?_⟩
    show |val (ExecFloat.Binary.fma l f e) - _| ≤ _
    rw [fma_val fm]
    have h1 := rerr (val l * val f + val e)
    have h2 := abs_add_le (val l * val f) (val e)
    have h3 : 1 / 2 ^ 53 * |val l * val f + val e| ≤ 1 / 2 ^ 53 * (|val l * val f| + |val e|) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    linarith only [h1, h3, abs_nonneg (val l * val f), abs_nonneg (val e)]
  · have fp : Fin64 (l * f) := mul_fin fl ff (hlf.trans (by linarith only [hbig]))
    have vp := mul_val fp
    have h1 := rerr (val l * val f)
    rw [← vp] at h1
    have hp : |val (l * f)| ≤ 2 ^ 21 := by
      have := abs_le_of_sub h1; linarith only [this, hlf]
    have hs : |val (l * f) + val e| ≤ 2 ^ 22 := (abs_add_le _ _).trans (by linarith only [hp, he])
    have fs : Fin64 (l * f + e) := add_fin fp fe (hs.trans (by linarith only [hbig]))
    refine ⟨fs, ?_⟩
    show |val (l * f + e) - _| ≤ _
    rw [add_val fs]
    have h2 := rerr (val (l * f) + val e)
    have h3 := abs_add_le (val (l * f)) (val e)
    have h4 : |val (l * f)| ≤ |val l * val f| + (1 / 2 ^ 53 * |val l * val f| + 1 / 2 ^ 1000) :=
      abs_le_of_sub h1
    have h5 : 1 / 2 ^ 53 * |val (l * f) + val e| ≤
        1 / 2 ^ 53 * (|val l * val f| + (1 / 2 ^ 53 * |val l * val f| + 1 / 2 ^ 1000) + |val e|) :=
      mul_le_mul_of_nonneg_left (by linarith only [h3, h4]) (by norm_num)
    have ee : Model.roundAt fmt (val (l * f) + val e) - (val l * val f + val e) =
        (Model.roundAt fmt (val (l * f) + val e) - (val (l * f) + val e)) +
          (val (l * f) - val l * val f) := by ring
    rw [ee]
    have h6 := abs_add_le (Model.roundAt fmt (val (l * f) + val e) - (val (l * f) + val e))
      (val (l * f) - val l * val f)
    have h7 : (0 : ℝ) ≤ |val l * val f| := abs_nonneg _
    have h8 : (0 : ℝ) ≤ |val e| := abs_nonneg _
    linarith only [h1, h2, h5, h6, h7, h8, hlf]

/-- **A double-double times a double**: for `|h|, |f|` from `2^-400` and `|h·f|` from `2^-100`,
and `|l| ≤ c·|h|` with `c ≤ 2^-45`: `p + q` within `2^-95·|h·f|` of `(h + l)·f`, `p = RN(h·f)`,
`|q| ≤ (c + 2^-51)·|p|`. -/
theorem tg_step (nf : Bool) {h l f : Binary64} {c : ℝ} (fh : Fin64 h) (fl : Fin64 l) (ff : Fin64 f)
    (hh0 : 1 / 2 ^ 400 ≤ |val h|) (hh : |val h| ≤ 2 ^ 60) (hf0 : 1 / 2 ^ 400 ≤ |val f|)
    (hf : |val f| ≤ 2 ^ 5) (hhf0 : 1 / 2 ^ 100 ≤ |val h * val f|) (hhf : |val h * val f| ≤ 2 ^ 60)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2 ^ 45) (hl : |val l| ≤ c * |val h|) :
    Fin64 (ddMD nf h l f).1 ∧ Fin64 (ddMD nf h l f).2 ∧
      val (ddMD nf h l f).1 = Model.roundAt fmt (val h * val f) ∧
      |val (ddMD nf h l f).1 + val (ddMD nf h l f).2 - (val h + val l) * val f| ≤
        1 / 2 ^ 95 * |val h * val f| ∧
      |val (ddMD nf h l f).2| ≤ (c + 1 / 2 ^ 51) * |val (ddMD nf h l f).1| := by
  obtain ⟨fp, fe, ve⟩ := tg_tp nf fh ff hh0 (hh.trans (by norm_num)) hf0 (hf.trans (by norm_num))
  set p := h * f
  set e := pdTP nf h f p
  set V := val h * val f with hV
  have vp := mul_val fp
  have hpe := rerr V
  rw [← vp] at hpe
  have hV0 : 0 ≤ |V| := abs_nonneg V
  have hev : |val e| ≤ 1 / 2 ^ 53 * |V| + 1 / 2 ^ 1000 := by
    rw [ve, abs_sub_comm]; exact hpe
  have hlf : |val l * val f| ≤ c * |V| := by
    rw [abs_mul, hV, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)
  have hcV : c * |V| ≤ 1 / 2 ^ 45 * |V| := mul_le_mul_of_nonneg_right hc hV0
  obtain ⟨fq, hq⟩ := ma_err nf fl ff fe (by linarith only [hlf, hcV, hhf])
    (by linarith only [hev, hhf])
  refine ⟨fp, fq, vp, ?_, ?_⟩
  · show |val p + val (pdMA nf l f e) - _| ≤ _
    have e1 : val p + val (pdMA nf l f e) - (val h + val l) * val f =
        val (pdMA nf l f e) - (val l * val f + val e) := by rw [ve]; ring
    rw [e1]
    have h1 : 1 / 2 ^ 51 * (|val l * val f| + |val e|) ≤
        1 / 2 ^ 51 * (1 / 2 ^ 45 * |V| + (1 / 2 ^ 53 * |V| + 1 / 2 ^ 1000)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlf, hcV, hev]) (by norm_num)
    linarith only [hq, h1, hhf0, hV0]
  · show |val (pdMA nf l f e)| ≤ (c + 1 / 2 ^ 51) * |val p|
    have hq' := abs_le_of_sub hq
    have h1 := abs_add_le (val l * val f) (val e)
    have hp1 : |V| * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 1000 ≤ |val p| := by
      have := abs_sub_abs_le_abs_sub V (val p)
      rw [abs_sub_comm] at this; linarith only [this, hpe]
    -- `|q| ≤ (c + 2^-53)·|V|·(1 + 2^-52) + small`
    have h2 : 1 / 2 ^ 51 * (|val l * val f| + |val e|) ≤
        1 / 2 ^ 51 * (c * |V| + (1 / 2 ^ 53 * |V| + 1 / 2 ^ 1000)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hlf, hev]) (by norm_num)
    have h3 : (c + 1 / 2 ^ 51) * (|V| * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 1000) ≤
        (c + 1 / 2 ^ 51) * |val p| := mul_le_mul_of_nonneg_left hp1 (by linarith only [hc0])
    have h4 : c * |V| * (1 / 2 ^ 53) ≤ 1 / 2 ^ 45 * |V| * (1 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_right hcV (by norm_num)
    have h5 : c * (1 / 2 ^ 1000) ≤ 1 / 2 ^ 45 * (1 / 2 ^ 1000) :=
      mul_le_mul_of_nonneg_right hc (by norm_num)
    have h6 : c * |V| * (1 / 2 ^ 51) ≤ 1 / 2 ^ 45 * |V| * (1 / 2 ^ 51) :=
      mul_le_mul_of_nonneg_right hcV (by norm_num)
    nlinarith [hq', h1, h2, h3, h4, h5, h6, hhf0, hlf, hev]

end Mathri.Tgamma
