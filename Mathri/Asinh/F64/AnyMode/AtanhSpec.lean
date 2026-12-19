/-
The binary64 `atanh` program of every mode (`Mathri.Asinh.atmF`) is faithful in round-down,
round-up and round-toward-zero on `|x| < 1` (`atm_spec`):

* `atmT_spec`: the reduction in the mode `m`, `nh - 1` and `1 - dh` exact
  (`Mathri.F64.f2s_first_onGrid`), the other steps rounded: `q + ql` within `t/2^96` of
  `t = (1 + a)/(1 - a)` (`Mathri.Asinh.atm_div_real`);
* `atmK_spec`: `log(q + ql)` faithful against `log t` (`Mathri.Asinh.lnDDM_spec`), and the
  halving exact (`log t ≥ 2^-25`, normal), faithful against `log t/2 = atanh a`.
-/
module

public import Mathri.Asinh.F64.AnyMode.AtanhFn
import Mathri.Asinh.F64.AnyMode.AtanhErr
import Mathri.Asinh.F64.AnyMode.LnDD
import Mathri.Asinh.F64.AtanhCore
import Mathri.Asinh.F64.AtanhSpec
import Mathri.Asinh.F64.RedSpec
import Mathri.Atan.F64.SpecWord
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.ModeZiv
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem b1023' {x : ℝ} (h : |x| ≤ 2 ^ 200) : |x| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

private theorem w52 : (1 : ℝ) / 4503599627370496 = 1 / 2 ^ 52 := by norm_num

set_option maxHeartbeats 1000000 in
/-- **The reduction** in the mode `m`: `q + ql` within `t/2^96` of `t = (1 + a)/(1 - a)`. -/
theorem atmT_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a ≤ 1 - 1 / 2 ^ 53) :
    Fin64 (atmT m a).1 ∧ Fin64 (atmT m a).2 ∧ 0 < val (atmT m a).1 ∧
      |val (atmT m a).2| ≤ val (atmT m a).1 / 2 ^ 47 ∧
      |val (atmT m a).1 + val (atmT m a).2 - (1 + val a) / (1 - val a)| ≤
        (1 + val a) / (1 - val a) / 2 ^ 96 := by
  obtain ⟨f1, v1⟩ := w1_spec
  set A := val a with hAd
  have hA : 0 ≤ A := le_trans (by norm_num) ha0
  have hA1' : |A| ≤ |(1 : ℝ)| := by rw [abs_of_nonneg hA, abs_one]; linarith only [ha1]
  have g1 : OnGrid (1 : ℝ) := by rw [← v1]; exact onGrid_val f1
  have ga := onGrid_val fa
  have h1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |(1 : ℝ)| := by norm_num
  unfold atmT
  dsimp only
  -- `nh`, `nh - 1`, `nl`
  obtain ⟨fnh, vnh⟩ := addM_spec m f1 fa (b1023' (by
    rw [v1, abs_le]; constructor <;> linarith only [hA, ha1]))
  rw [v1] at vnh
  set nh := ExecFloat.Binary.add (d64 wOne64) a m
  have eNH := weakM (show |val nh - (1 + A)| ≤ 2 * u * |1 + A| + 2 * η by
    rw [vnh]; exact roundAtM_err m _)
  rw [w52] at eNH
  have gn : OnGrid (val nh - 1) := by
    have := onGrid_neg (f2s_first_onGrid m g1 ga hA1' h1000)
    rwa [← vnh, neg_sub] at this
  have bnh : |val nh| ≤ 3 := by
    have := abs_le.1 eNH
    rw [abs_of_nonneg (by linarith only [hA] : (0 : ℝ) ≤ 1 + A)] at this
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hA, ha1]
  obtain ⟨fd1, vd1⟩ := subM_exact m fnh f1 (b1023' (by
    rw [v1]; have := abs_sub (val nh) 1; rw [abs_one] at this; linarith only [this, bnh]))
    (by rw [v1]; exact gn)
  rw [v1] at vd1
  obtain ⟨fnl, enl⟩ := subM_err m fa fd1 (b1023' (by
    rw [vd1]; have k1 := abs_sub (val a) (val nh - 1)
    have k2 := abs_sub (val nh) 1; rw [abs_one] at k2 hA1'
    linarith only [k1, k2, bnh, hA1']))
  rw [vd1] at enl
  have eNL := weakM enl
  rw [w52] at eNL
  -- `dh`, `1 - dh`, `dl`
  obtain ⟨fdh, vdh⟩ := subM_spec m f1 fa (b1023' (by
    rw [v1, abs_le]; constructor <;> linarith only [hA, ha1]))
  rw [v1] at vdh
  set dh := ExecFloat.Binary.sub (d64 wOne64) a m
  have eDH := weakM (show |val dh - (1 - A)| ≤ 2 * u * |1 - A| + 2 * η by
    rw [vdh]; exact roundAtM_err m _)
  rw [w52] at eDH
  have gd : OnGrid (1 - val dh) := by
    have := f2s_first_onGrid m g1 (onGrid_neg ga) (by rwa [abs_neg]) h1000
    rwa [← sub_eq_add_neg, ← vdh] at this
  have bdh : |val dh| ≤ 3 := by
    have := abs_le.1 eDH
    rw [abs_of_nonneg (by linarith only [ha1] : (0 : ℝ) ≤ 1 - A)] at this
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hA, ha1]
  obtain ⟨fd2, vd2⟩ := subM_exact m f1 fdh (b1023' (by
    rw [v1]; have := abs_sub 1 (val dh); rw [abs_one] at this; linarith only [this, bdh]))
    (by rw [v1]; exact gd)
  rw [v1] at vd2
  obtain ⟨fdl, edl⟩ := subM_err m fd2 fa (b1023' (by
    rw [vd2]; have k1 := abs_sub (1 - val dh) (val a)
    have k2 := abs_sub 1 (val dh); rw [abs_one] at k2 hA1'
    linarith only [k1, k2, bdh, hA1']))
  rw [vd2] at edl
  have eDL := weakM edl
  rw [w52] at eDL
  set nl := ExecFloat.Binary.sub a (ExecFloat.Binary.sub nh (d64 wOne64) m) m
  set dl := ExecFloat.Binary.sub (ExecFloat.Binary.sub (d64 wOne64) dh m) a m
  have hE : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 199 := le_rfl
  obtain ⟨n1, n2, bNL, -, -, d0, d1, bDL, -⟩ := atm_nd hA ha1 eNH eNL eDH eDL hE
  have hD : 0 < val dh := lt_of_lt_of_le (by norm_num) d0
  -- `q`
  have bq : |val nh / val dh| ≤ 2 ^ 57 := by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have := mul_le_mul_of_nonneg_left d0 (by norm_num : (0 : ℝ) ≤ 2 ^ 57)
    rw [abs_le] at bnh; rw [abs_of_nonneg (by linarith only [n1])]
    linarith only [this, n2]
  obtain ⟨fq, eq⟩ := divM_err m fnh fdh hD.ne' (bq.trans (by norm_num))
  have eQ := weakM eq
  rw [w52] at eQ
  set q := ExecFloat.Binary.div nh dh m
  obtain ⟨bX1, q1, q2, hQ0, hQ57⟩ := atm_q n1 n2 d0 d1 eQ (by norm_num) hE
  -- `r`
  have br : |-val q * val dh + val nh| ≤ 1 := by
    rw [show -val q * val dh + val nh = val nh - val q * val dh by ring]
    exact bX1.trans (by norm_num)
  obtain ⟨fr, vr⟩ := fmaM_val m (neg_fin fq) fdh fnh (by
    rw [val_neg fq]; exact br.trans (by norm_num))
  rw [val_neg fq] at vr
  have eR := weakM (show |val (ExecFloat.Binary.fma (-q) dh nh m) - (-val q * val dh + val nh)| ≤
    2 * u * |-val q * val dh + val nh| + 2 * η by rw [vr]; exact roundAtM_err m _)
  rw [w52] at eR
  set r := ExecFloat.Binary.fma (-q) dh nh m
  -- `S`
  have bR : |val r| ≤ 2 := by
    have := abs_le_of_sub eR; linarith only [this, br]
  obtain ⟨fS, eS⟩ := addM_err m fr fnl (b1023' (by
    have := abs_add_le (val r) (val nl); linarith only [this, bR, bNL]))
  have eS' := weakM eS
  rw [w52] at eS'
  set S := ExecFloat.Binary.add r nl m
  -- `P`
  have bS : |val S| ≤ 3 := by
    have := abs_le_of_sub eS'; have := abs_add_le (val r) (val nl)
    linarith only [‹|val S| ≤ _›, this, bR, bNL]
  have bQDL : |val q * val dl| ≤ 2 ^ 6 := by
    rw [abs_mul, abs_of_pos hQ0]
    have := mul_le_mul hQ57 bDL (abs_nonneg _) (by positivity)
    have h2 : (2 : ℝ) ^ 57 * (102 / 100 * (1 - A) / 2 ^ 52) ≤ 2 ^ 6 := by
      nlinarith only [hA]
    linarith only [this, h2]
  have bP0 : |-val q * val dl + val S| ≤ 2 ^ 7 := by
    rw [show -val q * val dl + val S = -(val q * val dl) + val S by ring]
    have k := abs_add_le (-(val q * val dl)) (val S)
    rw [abs_neg] at k
    linarith only [k, bQDL, bS]
  obtain ⟨fP, vP⟩ := fmaM_val m (neg_fin fq) fdl fS (by
    rw [val_neg fq]; exact bP0.trans (by norm_num))
  rw [val_neg fq] at vP
  have eP := weakM (show |val (ExecFloat.Binary.fma (-q) dl S m) - (-val q * val dl + val S)| ≤
    2 * u * |-val q * val dl + val S| + 2 * η by rw [vP]; exact roundAtM_err m _)
  rw [w52] at eP
  set P := ExecFloat.Binary.fma (-q) dl S m
  -- `ql`
  have bP : |val P| ≤ 2 ^ 8 := by
    have := abs_le_of_sub eP; linarith only [this, bP0]
  have bPD : |val P / val dh| ≤ 2 ^ 62 := by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]
    have := mul_le_mul_of_nonneg_left d0 (by norm_num : (0 : ℝ) ≤ 2 ^ 62)
    linarith only [this, bP]
  obtain ⟨fql, eql⟩ := divM_err m fP fdh hD.ne' (bPD.trans (by norm_num))
  have eQL := weakM eql
  rw [w52] at eQL
  obtain ⟨k1, k2, k3⟩ := atm_div_real hA ha1 eNH eNL eDH eDL eQ eR eS' eP eQL (by norm_num) hE
  exact ⟨fq, fql, k3, k2, k1⟩

end Mathri.Asinh
