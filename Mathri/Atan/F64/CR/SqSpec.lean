/-
**Correctness of the square-root `asin_cr`, `acos_cr`, `asin_in`, `acos_in` fast paths**:
both with FMA (`fm = true`) and without (`fm = false`).

* `sqCrTail_spec`: the unified double-double tail `(H, L)` is within
  `12.2 / 2^67 · |ku·w| + 2^-94 · (|ch| + |ku|) + 2^-192` of
  `ch + cl + ku + kl + (ku + kl)·w·P(w) + ku·wl·Q(w)`, with `|L| ≤ 2^-46 · (|ch| + |ku|) + 2^-194`.
* `sqAsinCRF_ziv` / `sqAcosCRF_ziv`: `ZivIn` (within `37 / 2^69 · |Y|`) holds on the main
  domains `2^-26 ≤ a < 1` (`asin`) and `2^-55 ≤ a < 1` (`acos`), uniformly for FMA and NoFma.
* `asin64SqCRF_spec`, `acos64SqCRF_spec`, `asin64SqInF_spec`, `acos64SqInF_spec`: full CR and
  enclosure specifications matching `Mathri.Atan.AsinSpec64CR`, `AcosSpec64CR`, `AsinSpec64In`,
  `AcosSpec64In`.
-/
module

public import Mathri.Atan.F64.CR.SqPoly
public import Mathri.Atan.F64.CR.SqApprox
public import Mathri.Atan.F64.CR.FastSpecAcos
public import Mathri.Atan.F64.IN.Spec
public import Mathri.Atan.F64.IN.SpecAsin
import Mathri.Atan.F64.CR.AccSpec
import Mathri.Atan.F64.P0.SqAsin
import Mathri.Atan.F64.P0.SqAcos
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.IN.Strict
import Mathri.Real.ArcTiny
import Mathri.F64.EFT
import Mathri.F64.EndsX
import Mathri.F64.EndsZ

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan.F64.CR.SqData Mathri.Sinh

set_option exponentiation.threshold 2000

/-! ## Unified `sqCrTail` error bound -/

/-- Exact Fast2Sum `s0 = ch + ku, e0 = (ch - s0) + ku` given that `ch - s0` is exact,
with tight relative error bound on `e0`. -/
private theorem sqCr_f2s_sub {ch ku : Binary64} (fch : Fin64 ch) (fku : Fin64 ku)
    (hch : |val ch| ≤ 4) (hku : |val ku| ≤ 1)
    (hsub : Fin64 (ch - (ch + ku)) ∧ val (ch - (ch + ku)) = val ch - val (ch + ku)) :
    Fin64 (ch + ku) ∧ Fin64 ((ch - (ch + ku)) + ku) ∧
      val (ch + ku) + val ((ch - (ch + ku)) + ku) = val ch + val ku ∧
      |val ((ch - (ch + ku)) + ku)| ≤ 1 / 2 ^ 53 * (|val ch| + |val ku|) + 1 / 2 ^ 200 := by
  have hab : |val ch + val ku| ≤ 5 := (abs_add_le _ _).trans (by linarith only [hch, hku])
  have fs : Fin64 (ch + ku) := add_fin fch fku (hab.trans (by norm_num))
  have es : val (ch + ku) = Model.roundAt fmt (val ch + val ku) := add_val fs
  obtain ⟨fd, ed⟩ := hsub
  have hg : OnGrid (val (ch - (ch + ku)) + val ku) := by
    rw [ed, es, show val ch - Model.roundAt fmt (val ch + val ku) + val ku =
      val ch + val ku - Model.roundAt fmt (val ch + val ku) by ring]
    exact add_err_onGrid (onGrid_val fch) (onGrid_val fku)
  have hr := weaken_η (roundAt_err (val ch + val ku))
  have h1 := abs_add_le (val ch) (val ku)
  have hE : |val (ch - (ch + ku)) + val ku| ≤ 1 / 2 ^ 53 * (|val ch| + |val ku|) + 1 / 2 ^ 200 := by
    rw [ed, es, show val ch - Model.roundAt fmt (val ch + val ku) + val ku =
      -(Model.roundAt fmt (val ch + val ku) - (val ch + val ku)) by ring, abs_neg]
    linarith only [hr, h1]
  have fe : Fin64 ((ch - (ch + ku)) + ku) := add_fin fd fku (hE.trans (by linarith only [hch, hku]))
  have ee : val ((ch - (ch + ku)) + ku) = val (ch - (ch + ku)) + val ku := add_exact fe hg
  exact ⟨fs, fe, by rw [ee, ed]; ring, by rw [ee]; exact hE⟩

/-- Product stage `(mw, mwl)` and `(prodh, prodl)` of `sqCrTail`, abstracted from `sqCrPoly`. -/
private theorem sqCrTail_prod {fm : Bool} {w ku kl ph pl : Binary64} {P : ℝ}
    (fw : Fin64 w) (fku : Fin64 ku) (fkl : Fin64 kl) (fph : Fin64 ph) (fpl : Fin64 pl)
    (hw0 : 0 ≤ val w) (hw1 : val w ≤ 1 / 4) (hku : |val ku| ≤ 1)
    (hkl : |val kl| ≤ 2 / 2 ^ 50 * |val ku|)
    (hph0 : 1 / 7 ≤ val ph) (hph1 : val ph ≤ 1 / 5) (hpl : |val pl| ≤ 1 / 2 ^ 50)
    (hPe : |val ph + val pl - P| ≤ 12 / 2 ^ 67) :
    let mw := ku * w
    let mwl := sqCrTP fm ku w mw + kl * w
    let prodh := mw * ph
    let prodl := sqCrTP fm mw ph prodh + sqCrMA fm mw pl (mwl * ph)
    Fin64 prodh ∧ Fin64 prodl ∧
      |val prodh| ≤ 1 / 16 * |val ku| + 1 / 2 ^ 198 ∧
      |val prodl| ≤ 3 / 2 ^ 50 * |val ku * val w| + 1 / 2 ^ 192 ∧
      |val prodh + val prodl - (val ku + val kl) * val w * P| ≤
        122 / 10 / 2 ^ 67 * |val ku * val w| + 1 / 2 ^ 190 := by
  have bw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg hw0]; exact hw1
  have bph : |val ph| ≤ 1 / 5 := by rw [abs_of_nonneg (by linarith only [hph0])]; exact hph1
  have hku0 : 0 ≤ |val ku| := abs_nonneg _
  have hkl1 : |val kl| ≤ 2 / 2 ^ 50 := by linarith only [hkl, hku]
  have hkuw_b : |val ku * val w| ≤ 1 / 4 * |val ku| := by
    rw [abs_mul, abs_of_nonneg hw0]
    have := mul_le_mul_of_nonneg_left hw1 hku0; linarith only [this]
  have hkuw0 : 0 ≤ |val ku * val w| := abs_nonneg _
  have hklw_b : |val kl * val w| ≤ 2 / 2 ^ 50 * |val ku * val w| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hw0]
    have := mul_le_mul_of_nonneg_right hkl hw0; linarith only [this]
  -- `mw`, `mwl`
  obtain ⟨fmw, fmw_e, emw, emw_e⟩ := sqCrTP_spec (fm := fm) fku fw (hku.trans (by norm_num)) (bw.trans (by norm_num))
  have hmw_b : |val (ku * w)| ≤ (1 + 1 / 2 ^ 53) * |val ku * val w| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub emw; linarith only [this]
  have hmw_1 : |val (ku * w)| ≤ 1 / 3 := by linarith only [hmw_b, hkuw_b, hku]
  have hmw_eb : |val (sqCrTP fm ku w (ku * w))| ≤ 2 / 2 ^ 53 * |val ku * val w| + 1 / 2 ^ 198 := by
    have := abs_le_of_sub emw_e; rw [abs_sub_comm] at emw; linarith only [this, emw, hkuw0]
  obtain ⟨fklw, eklw, -⟩ := rn_mul fkl fw hkl1 bw (by norm_num)
  have eklw' := weaken_η eklw
  have hklw_v : |val (kl * w)| ≤ (2 + 1 / 2 ^ 50) / 2 ^ 50 * |val ku * val w| + 1 / 2 ^ 199 := by
    have := abs_le_of_sub eklw'; linarith only [this, hklw_b, hkuw0]
  have hmw_eb1 : |val (sqCrTP fm ku w (ku * w))| ≤ 1 := by linarith only [hmw_eb, hkuw_b, hku]
  have hklw_v1 : |val (kl * w)| ≤ 1 := by linarith only [hklw_v, hkuw_b, hku]
  obtain ⟨fmwl, emwl, -⟩ := rn_add fmw_e fklw hmw_eb1 hklw_v1 (by norm_num)
  have emwl' := weaken_η emwl
  set mw := ku * w
  set mwe := sqCrTP fm ku w mw
  set mwl := mwe + kl * w
  have hmwl_b : |val mwl| ≤ 3 / 2 ^ 50 * |val ku * val w| + 1 / 2 ^ 196 := by
    have := abs_le_of_sub emwl'
    have h1 := abs_add_le (val mwe) (val (kl * w))
    linarith only [this, h1, hmw_eb, hklw_v, hkuw0]
  have hmwl_1 : |val mwl| ≤ 1 := by linarith only [hmwl_b, hkuw_b, hku]
  have hmw_sum : |val mw + val mwl - (val ku + val kl) * val w| ≤ 1 / 2 ^ 100 * |val ku * val w| + 1 / 2 ^ 196 := by
    have e : val mw + val mwl - (val ku + val kl) * val w =
        (val mwl - (val mwe + val (kl * w))) + (val mwe - (val ku * val w - val mw)) +
        (val (kl * w) - val kl * val w) := by ring
    rw [e]
    have h1 := abs_add_le ((val mwl - (val mwe + val (kl * w))) + (val mwe - (val ku * val w - val mw)))
      (val (kl * w) - val kl * val w)
    have h2 := abs_add_le (val mwl - (val mwe + val (kl * w))) (val mwe - (val ku * val w - val mw))
    have h3 := abs_add_le (val mwe) (val (kl * w))
    linarith only [h1, h2, h3, emwl', emw_e, eklw', hmw_eb, hklw_v, hklw_b, hkuw0]
  -- `prodh`, `prodl`
  obtain ⟨fprodh, fpe, eprodh, epe⟩ := sqCrTP_spec (fm := fm) fmw fph (hmw_1.trans (by norm_num)) (bph.trans (by norm_num))
  have hmwph_b : |val mw * val ph| ≤ 1 / 5 * |val mw| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left bph (abs_nonneg (val mw)); linarith only [this]
  have hprodh_b : |val (mw * ph)| ≤ 1 / 16 * |val ku| + 1 / 2 ^ 198 := by
    have := abs_le_of_sub eprodh; linarith only [this, hmwph_b, hmw_b, hkuw_b, hku0]
  have hpe_b : |val (sqCrTP fm mw ph (mw * ph))| ≤ 1 / 2 ^ 54 * |val ku * val w| + 1 / 2 ^ 197 := by
    have := abs_le_of_sub epe; rw [abs_sub_comm] at eprodh
    linarith only [this, eprodh, hmwph_b, hmw_b, hkuw0]
  obtain ⟨fmwlph, emwlph, -⟩ := rn_mul fmwl fph hmwl_1 bph (by norm_num)
  have emwlph' := weaken_η emwlph
  have hmwlph_p : |val mwl * val ph| ≤ 1 / 5 * |val mwl| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left bph (abs_nonneg (val mwl)); linarith only [this]
  have hmwlph_b : |val (mwl * ph)| ≤ 1 / 2 ^ 50 * |val ku * val w| + 1 / 2 ^ 195 := by
    have := abs_le_of_sub emwlph'; linarith only [this, hmwlph_p, hmwl_b, hkuw0]
  have hmwpl_p : |val mw * val pl| ≤ 1 / 2 ^ 50 * |val mw| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hpl (abs_nonneg (val mw)); linarith only [this]
  have hma_b : |val mw * val pl + val (mwl * ph)| ≤ 21 / 10 / 2 ^ 50 * |val ku * val w| + 1 / 2 ^ 194 := by
    have := abs_add_le (val mw * val pl) (val (mwl * ph))
    linarith only [this, hmwpl_p, hmw_b, hmwlph_b, hkuw0]
  obtain ⟨fma, ema, -⟩ := sqCrMA_spec (fm := fm) fmw fpl fmwlph (sq_self _) (sq_self _) (sq_self _)
    (MA := |val mw|) (MB := |val pl|) (MC := |val (mwl * ph)|)
    (M := |val mw| * |val pl| + |val (mwl * ph)|)
    (E := (2001 / 1000 * (|val mw| * |val pl|) + |val (mwl * ph)|) / 2 ^ 53 + 1 / 2 ^ 198)
    le_rfl le_rfl le_rfl le_rfl (by linarith only)
    (by
      have h1 : |val mw| * |val pl| ≤ (1 / 3) * (1 / 2 ^ 50) := mul_le_mul hmw_1 hpl (abs_nonneg _) (by norm_num)
      have h2 : |val (mwl * ph)| ≤ 1 := by linarith only [hmwlph_b, hkuw_b, hku]
      linarith only [h1, h2])
  have hma_e : |val (sqCrMA fm mw pl (mwl * ph)) - (val mw * val pl + val (mwl * ph))| ≤
      1 / 2 ^ 100 * |val ku * val w| + 1 / 2 ^ 196 := by
    have h1 : |val mw| * |val pl| = |val mw * val pl| := (abs_mul _ _).symm
    rw [h1] at ema
    linarith only [ema, hmwpl_p, hmw_b, hmwlph_b, hkuw0]
  have hma_v : |val (sqCrMA fm mw pl (mwl * ph))| ≤ 22 / 10 / 2 ^ 50 * |val ku * val w| + 1 / 2 ^ 193 := by
    have := abs_le_of_sub hma_e; linarith only [this, hma_b, hkuw0]
  have hpe_1 : |val (sqCrTP fm mw ph (mw * ph))| ≤ 1 := by linarith only [hpe_b, hkuw_b, hku]
  have hma_1 : |val (sqCrMA fm mw pl (mwl * ph))| ≤ 1 := by linarith only [hma_v, hkuw_b, hku]
  obtain ⟨fprodl, eprodl, -⟩ := rn_add fpe fma hpe_1 hma_1 (by norm_num)
  have eprodl' := weaken_η eprodl
  set prodh := mw * ph
  set prode := sqCrTP fm mw ph prodh
  set ma := sqCrMA fm mw pl (mwl * ph)
  set prodl := prode + ma
  have hprodl_b : |val prodl| ≤ 3 / 2 ^ 50 * |val ku * val w| + 1 / 2 ^ 192 := by
    have := abs_le_of_sub eprodl'
    have h1 := abs_add_le (val prode) (val ma)
    linarith only [this, h1, hpe_b, hma_v, hkuw0]
  refine ⟨fprodh, fprodl, hprodh_b, hprodl_b, ?_⟩
  have hP_b : |P| ≤ 1 / 4 := by
    have := abs_le_of_sub (by rwa [abs_sub_comm] at hPe : |P - (val ph + val pl)| ≤ 12 / 2 ^ 67)
    have h1 := abs_add_le (val ph) (val pl)
    linarith only [this, h1, bph, hpl]
  have hku_kl_b : |(val ku + val kl) * val w| ≤ (1 + 2 / 2 ^ 50) * |val ku * val w| := by
    rw [add_mul]
    have := abs_add_le (val ku * val w) (val kl * val w)
    linarith only [this, hklw_b]
  have hT_poly : |(val ku + val kl) * val w * (val ph + val pl - P)| ≤
      (1 + 2 / 2 ^ 50) * (12 / 2 ^ 67) * |val ku * val w| := by
    rw [abs_mul]
    have := mul_le_mul hku_kl_b hPe (abs_nonneg _) (by positivity)
    linarith only [this]
  have hT_mw : |(val mw + val mwl - (val ku + val kl) * val w) * (val ph + val pl)| ≤
      (1 / 2 ^ 100 * |val ku * val w| + 1 / 2 ^ 196) * (1 / 4) := by
    rw [abs_mul]
    have h1 : |val ph + val pl| ≤ 1 / 4 := (abs_add_le _ _).trans (by linarith only [bph, hpl])
    exact mul_le_mul hmw_sum h1 (abs_nonneg _) (by positivity)
  have hT_cross : |val mwl * val pl| ≤ (3 / 2 ^ 50 * |val ku * val w| + 1 / 2 ^ 196) * (1 / 2 ^ 50) := by
    rw [abs_mul]; exact mul_le_mul hmwl_b hpl (abs_nonneg _) (by positivity)
  generalize val prodl = vp_l, val prodh = vp_h, val prode = vp_e, val ma = vma,
    val (mwl * ph) = vmwph, val mw = vmw, val mwl = vmwl, val ph = vph, val pl = vpl at *
  have heq : vp_h + vp_l - (val ku + val kl) * val w * P =
      (vp_l - (vp_e + vma)) + (vp_e - (vmw * vph - vp_h)) +
      (vma - (vmw * vpl + vmwph)) + (vmwph - vmwl * vph) - vmwl * vpl +
      (vmw + vmwl - (val ku + val kl) * val w) * (vph + vpl) +
      (val ku + val kl) * val w * (vph + vpl - P) := by ring
  rw [heq]
  set d1 := vp_l - (vp_e + vma)
  set d2 := vp_e - (vmw * vph - vp_h)
  set d3 := vma - (vmw * vpl + vmwph)
  set d4 := vmwph - vmwl * vph
  set d5 := -(vmwl * vpl)
  set d6 := (vmw + vmwl - (val ku + val kl) * val w) * (vph + vpl)
  set d7 := (val ku + val kl) * val w * (vph + vpl - P)
  have s1 := abs_add_le (d1 + d2 + d3 + d4 + d5 + d6) d7
  have s2 := abs_add_le (d1 + d2 + d3 + d4 + d5) d6
  have s3 := abs_add_le (d1 + d2 + d3 + d4) d5
  have s4 := abs_add_le (d1 + d2 + d3) d4
  have s5 := abs_add_le (d1 + d2) d3
  have s6 := abs_add_le d1 d2
  have hd5 : |d5| = |vmwl * vpl| := abs_neg _
  have hsum_e : |vp_e + vma| ≤ |vp_e| + |vma| := abs_add_le _ _
  have hrw : d1 + d2 + d3 + d4 - vmwl * vpl + d6 + d7 = d1 + d2 + d3 + d4 + d5 + d6 + d7 := by
    simp only [d5]; ring
  rw [hrw]
  linarith only [s1, s2, s3, s4, s5, s6, hd5, hsum_e, eprodl', epe, hma_e, emwlph',
    hT_cross, hT_mw, hT_poly, hpe_b, hma_v, hmwph_b, hmw_b, hmwlph_p, hmwl_b, hkuw0]

/-- Pure-real triangle inequality for the final summation stage of `sqCrTail_sum`. -/
private theorem sqCrTail_sum_real {vH vL vs0 ve0 ve1 vch vcl vku vkl vprodh vprodl vtwl vu1 vu2 vu3 vu4
    S K P Q W WL : ℝ}
    (hS0 : 0 ≤ S) (hchS : |vch| ≤ S) (hkuS : |vku| ≤ S)
    (hs0_sum : vs0 + ve0 = vch + vku) (hH_sum : vH + ve1 = vs0 + vprodh)
    (hcl : |vcl| ≤ 1 / 2 ^ 52 * |vch|) (hkl : |vkl| ≤ 2 / 2 ^ 50 * |vku|)
    (he0_b : |ve0| ≤ 1 / 2 ^ 53 * S + 1 / 2 ^ 200)
    (he1_S : |ve1| ≤ 2 / 2 ^ 53 * S + 1 / 2 ^ 198)
    (htwl_b : |vtwl| ≤ 1 / 2 ^ 53 * S + 1 / 2 ^ 198)
    (hu1_b : |vu1| ≤ 3 / 2 ^ 53 * S + 1 / 2 ^ 196)
    (hu2_b : |vu2| ≤ 3 / 2 ^ 50 * S + 1 / 2 ^ 199)
    (hu3_b : |vu3| ≤ 4 / 2 ^ 50 * S + 1 / 2 ^ 194)
    (hprodl_S : |vprodl| ≤ 1 / 2 ^ 50 * S + 1 / 2 ^ 192)
    (hu4_b : |vu4| ≤ 6 / 2 ^ 50 * S + 1 / 2 ^ 190)
    (eu1' : |vu1 - (ve0 + vtwl)| ≤ 1 / 9007199254740992 * |ve0 + vtwl| + 1 / 2 ^ 200)
    (eu2' : |vu2 - (vcl + vkl)| ≤ 1 / 9007199254740992 * |vcl + vkl| + 1 / 2 ^ 200)
    (eu3' : |vu3 - (vu2 + vu1)| ≤ 1 / 9007199254740992 * |vu2 + vu1| + 1 / 2 ^ 200)
    (eu4' : |vu4 - (vprodl + vu3)| ≤ 1 / 9007199254740992 * |vprodl + vu3| + 1 / 2 ^ 200)
    (eL' : |vL - (ve1 + vu4)| ≤ 1 / 9007199254740992 * |ve1 + vu4| + 1 / 2 ^ 200)
    (hprod_e : |vprodh + vprodl - (vku + vkl) * W * P| ≤ 122 / 10 / 2 ^ 67 * K + 1 / 2 ^ 190)
    (htwl_e : |vtwl - vku * WL * Q| ≤ 1 / 2 ^ 100 * S + 1 / 2 ^ 197) :
    |vH + vL - (vch + vcl + vku + vkl + (vku + vkl) * W * P + vku * WL * Q)| ≤
      122 / 10 / 2 ^ 67 * K + 1 / 2 ^ 94 * S + 1 / 2 ^ 180 := by
  set r1 := vL - (ve1 + vu4)
  set r2 := vu4 - (vprodl + vu3)
  set r3 := vu3 - (vu2 + vu1)
  set r4 := vu2 - (vcl + vkl)
  set r5 := vu1 - (ve0 + vtwl)
  set r6 := vprodh + vprodl - (vku + vkl) * W * P
  set r7 := vtwl - vku * WL * Q
  have heq : vH + vL - (vch + vcl + vku + vkl + (vku + vkl) * W * P + vku * WL * Q) =
      r1 + r2 + r3 + r4 + r5 + r6 + r7 := by
    simp only [r1, r2, r3, r4, r5, r6, r7]; linarith only [hs0_sum, hH_sum]
  rw [heq]
  have s1 := abs_add_le (r1 + r2 + r3 + r4 + r5 + r6) r7
  have s2 := abs_add_le (r1 + r2 + r3 + r4 + r5) r6
  have s3 := abs_add_le (r1 + r2 + r3 + r4) r5
  have s4 := abs_add_le (r1 + r2 + r3) r4
  have s5 := abs_add_le (r1 + r2) r3
  have s6 := abs_add_le r1 r2
  have b1 := abs_add_le ve1 vu4
  have b2 := abs_add_le vprodl vu3
  have b3 := abs_add_le vu2 vu1
  have b4 := abs_add_le vcl vkl
  have b5 := abs_add_le ve0 vtwl
  linarith only [s1, s2, s3, s4, s5, s6, b1, b2, b3, b4, b5,
    eL', eu4', eu3', eu2', eu1', hprod_e, htwl_e,
    he1_S, hu4_b, hprodl_S, hu3_b, hu2_b, hu1_b, hcl, hkl, he0_b, htwl_b, hchS, hkuS, hS0]

/-- Final summation stage `(H, L)` of `sqCrTail`, abstracted from polynomial evaluation. -/
private theorem sqCrTail_sum {w wl ku kl ch cl prodh prodl qd : Binary64} {P Q : ℝ}
    (_fw : Fin64 w) (fwl : Fin64 wl) (fku : Fin64 ku) (fkl : Fin64 kl)
    (fch : Fin64 ch) (fcl : Fin64 cl) (fprodh : Fin64 prodh) (fprodl : Fin64 prodl) (fqd : Fin64 qd)
    (hw0 : 0 ≤ val w) (hw1 : val w ≤ 1 / 4) (hwl : |val wl| ≤ 1 / 2 ^ 52 * val w)
    (hku : |val ku| ≤ 1) (hkl : |val kl| ≤ 2 / 2 ^ 50 * |val ku|)
    (hch : |val ch| ≤ 4) (hcl : |val cl| ≤ 1 / 2 ^ 52 * |val ch|)
    (hsub : Fin64 (ch - (ch + ku)) ∧ val (ch - (ch + ku)) = val ch - val (ch + ku))
    (hs0_lo : 1 / 2 ^ 30 ≤ |val (ch + ku)|) (hku_s0 : |val ku| ≤ 3 * |val (ch + ku)|)
    (hprodh_b : |val prodh| ≤ 1 / 16 * |val ku| + 1 / 2 ^ 198)
    (hprodl_b : |val prodl| ≤ 3 / 2 ^ 50 * |val ku * val w| + 1 / 2 ^ 192)
    (hprod_e : |val prodh + val prodl - (val ku + val kl) * val w * P| ≤
      122 / 10 / 2 ^ 67 * |val ku * val w| + 1 / 2 ^ 190)
    (hqd_e : |val qd - Q| ≤ 1 / 2 ^ 50) (hqd_b : |val qd| ≤ 1 / 4) :
    let s0 := ch + ku
    let e0 := (ch - s0) + ku
    let H := s0 + prodh
    let e1 := (s0 - H) + prodh
    let L := e1 + (prodl + ((cl + kl) + (e0 + (ku * wl) * qd)))
    Fin64 H ∧ Fin64 L ∧
      |val L| ≤ 1 / 2 ^ 46 * (|val ch| + |val ku|) + 1 / 2 ^ 180 ∧
      |val H + val L - (val ch + val cl + val ku + val kl +
        (val ku + val kl) * val w * P + val ku * val wl * Q)| ≤
        122 / 10 / 2 ^ 67 * |val ku * val w| + 1 / 2 ^ 94 * (|val ch| + |val ku|) + 1 / 2 ^ 180 := by
  set S := |val ch| + |val ku|
  have hS0 : 0 ≤ S := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hS5 : S ≤ 5 := by linarith only [hch, hku]
  have hkuS : |val ku| ≤ S := le_add_of_nonneg_left (abs_nonneg _)
  have hchS : |val ch| ≤ S := le_add_of_nonneg_right (abs_nonneg _)
  have hkuw_S : |val ku * val w| ≤ 1 / 4 * S := by
    rw [abs_mul, abs_of_nonneg hw0]
    have := mul_le_mul_of_nonneg_left hw1 (abs_nonneg (val ku))
    linarith only [this, hkuS]
  -- `s0`, `e0`
  obtain ⟨fs0, fe0, hs0_sum, he0_b⟩ := sqCr_f2s_sub fch fku hch hku hsub
  set s0 := ch + ku
  set e0 := (ch - s0) + ku
  have hs0_abs : |val s0| ≤ (1 + 1 / 2 ^ 53) * S + 1 / 2 ^ 200 := by
    have h1 := abs_add_le (val ch) (val ku)
    have h2 : val s0 = (val ch + val ku) - val e0 := by linarith only [hs0_sum]
    rw [h2]
    have h3 := abs_sub (val ch + val ku) (val e0)
    linarith only [h1, h3, he0_b]
  have hs0_6 : |val s0| ≤ 6 := by linarith only [hs0_abs, hS5]
  have hprodh_1 : |val prodh| ≤ 1 := by linarith only [hprodh_b, hku]
  -- `H`, `e1`
  have hord : 1 / 2 ^ 100 ≤ |val s0| ∧ |val prodh| ≤ |val s0| / 4 :=
    ⟨by linarith only [hs0_lo], by linarith only [hprodh_b, hku_s0, hs0_lo]⟩
  obtain ⟨fH, fe1, hH_sum, he1_b⟩ := sqCr_f2s fs0 fprodh (hs0_6.trans (by norm_num))
    (hprodh_1.trans (by norm_num)) (Or.inr (Or.inr hord))
  set H := s0 + prodh
  set e1 := (s0 - H) + prodh
  have he1_S : |val e1| ≤ 2 / 2 ^ 53 * S + 1 / 2 ^ 198 := by
    have h1 := abs_add_le (val s0) (val prodh)
    linarith only [he1_b, h1, hs0_abs, hprodh_b, hkuS, hS0]
  -- `(ku * wl) * qd`
  have hwl_1 : |val wl| ≤ 1 := by linarith only [hwl, hw1]
  have hkuwl_p : |val ku * val wl| ≤ 1 / 2 ^ 52 * |val ku * val w| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hw0]
    have := mul_le_mul_of_nonneg_left hwl (abs_nonneg (val ku)); linarith only [this]
  obtain ⟨fkuwl, ekuwl, -⟩ := rn_mul fku fwl hku hwl_1 (by norm_num)
  have ekuwl' := weaken_η ekuwl
  have hkuwl_b : |val (ku * wl)| ≤ 2 / 2 ^ 52 * |val ku * val w| + 1 / 2 ^ 199 := by
    have := abs_le_of_sub ekuwl'; linarith only [this, hkuwl_p, hkuw_S, hS0, abs_nonneg (val ku * val w)]
  have hkuwl_1 : |val (ku * wl)| ≤ 1 := by linarith only [hkuwl_b, hkuw_S, hS5]
  obtain ⟨ftwl, etwl, -⟩ := rn_mul fkuwl fqd hkuwl_1 hqd_b (by norm_num)
  have etwl' := weaken_η etwl
  have htwl_p : |val (ku * wl) * val qd| ≤ 1 / 4 * |val (ku * wl)| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left hqd_b (abs_nonneg (val (ku * wl))); linarith only [this]
  have htwl_b : |val (ku * wl * qd)| ≤ 1 / 2 ^ 53 * S + 1 / 2 ^ 198 := by
    have := abs_le_of_sub etwl'; linarith only [this, htwl_p, hkuwl_b, hkuw_S, hS0]
  have htwl_e : |val (ku * wl * qd) - val ku * val wl * Q| ≤ 1 / 2 ^ 100 * S + 1 / 2 ^ 197 := by
    have e : val (ku * wl * qd) - val ku * val wl * Q =
        (val (ku * wl * qd) - val (ku * wl) * val qd) +
        (val (ku * wl) - val ku * val wl) * val qd +
        val ku * val wl * (val qd - Q) := by ring
    rw [e]
    have h1 := abs_add_le ((val (ku * wl * qd) - val (ku * wl) * val qd) +
      (val (ku * wl) - val ku * val wl) * val qd) (val ku * val wl * (val qd - Q))
    have h2 := abs_add_le (val (ku * wl * qd) - val (ku * wl) * val qd)
      ((val (ku * wl) - val ku * val wl) * val qd)
    have h3 : |(val (ku * wl) - val ku * val wl) * val qd| ≤
        (1 / 9007199254740992 * |val ku * val wl| + 1 / 2 ^ 200) * (1 / 4) := by
      rw [abs_mul]; exact mul_le_mul ekuwl' hqd_b (abs_nonneg _) (by positivity)
    have h4 : |val ku * val wl * (val qd - Q)| ≤ (1 / 2 ^ 52 * |val ku * val w|) * (1 / 2 ^ 50) := by
      rw [abs_mul]; exact mul_le_mul hkuwl_p hqd_e (abs_nonneg _) (by positivity)
    linarith only [h1, h2, h3, h4, etwl', htwl_p, hkuwl_b, hkuwl_p, hkuw_S, hS0]
  -- `u1 = e0 + twl`, `u2 = cl + kl`, `u3 = u2 + u1`, `u4 = prodl + u3`, `L = e1 + u4`
  have he0_1 : |val e0| ≤ 1 := by linarith only [he0_b, hS5]
  have htwl_1 : |val (ku * wl * qd)| ≤ 1 := by linarith only [htwl_b, hS5]
  obtain ⟨fu1, eu1, -⟩ := rn_add fe0 ftwl he0_1 htwl_1 (by norm_num)
  have eu1' := weaken_η eu1
  have hu1_b : |val (e0 + ku * wl * qd)| ≤ 3 / 2 ^ 53 * S + 1 / 2 ^ 196 := by
    have := abs_le_of_sub eu1'; have h1 := abs_add_le (val e0) (val (ku * wl * qd))
    linarith only [this, h1, he0_b, htwl_b, hS0]
  have hcl_1 : |val cl| ≤ 1 := by linarith only [hcl, hch]
  have hkl_1 : |val kl| ≤ 1 := by linarith only [hkl, hku]
  obtain ⟨fu2, eu2, -⟩ := rn_add fcl fkl hcl_1 hkl_1 (by norm_num)
  have eu2' := weaken_η eu2
  have hu2_b : |val (cl + kl)| ≤ 3 / 2 ^ 50 * S + 1 / 2 ^ 199 := by
    have := abs_le_of_sub eu2'; have h1 := abs_add_le (val cl) (val kl)
    linarith only [this, h1, hcl, hkl, hchS, hkuS, hS0]
  have hu1_1 : |val (e0 + ku * wl * qd)| ≤ 1 := by linarith only [hu1_b, hS5]
  have hu2_1 : |val (cl + kl)| ≤ 1 := by linarith only [hu2_b, hS5]
  obtain ⟨fu3, eu3, -⟩ := rn_add fu2 fu1 hu2_1 hu1_1 (by norm_num)
  have eu3' := weaken_η eu3
  have hu3_b : |val (cl + kl + (e0 + ku * wl * qd))| ≤ 4 / 2 ^ 50 * S + 1 / 2 ^ 194 := by
    have := abs_le_of_sub eu3'; have h1 := abs_add_le (val (cl + kl)) (val (e0 + ku * wl * qd))
    linarith only [this, h1, hu2_b, hu1_b, hS0]
  have hprodl_S : |val prodl| ≤ 1 / 2 ^ 50 * S + 1 / 2 ^ 192 := by linarith only [hprodl_b, hkuw_S, hS0]
  have hprodl_1 : |val prodl| ≤ 1 := by linarith only [hprodl_S, hS5]
  have hu3_1 : |val (cl + kl + (e0 + ku * wl * qd))| ≤ 1 := by linarith only [hu3_b, hS5]
  obtain ⟨fu4, eu4, -⟩ := rn_add fprodl fu3 hprodl_1 hu3_1 (by norm_num)
  have eu4' := weaken_η eu4
  have hu4_b : |val (prodl + (cl + kl + (e0 + ku * wl * qd)))| ≤ 6 / 2 ^ 50 * S + 1 / 2 ^ 190 := by
    have := abs_le_of_sub eu4'
    have h1 := abs_add_le (val prodl) (val (cl + kl + (e0 + ku * wl * qd)))
    linarith only [this, h1, hprodl_S, hu3_b, hS0]
  have he1_1 : |val e1| ≤ 1 := by linarith only [he1_S, hS5]
  have hu4_1 : |val (prodl + (cl + kl + (e0 + ku * wl * qd)))| ≤ 1 := by linarith only [hu4_b, hS5]
  obtain ⟨fL, eL, -⟩ := rn_add fe1 fu4 he1_1 hu4_1 (by norm_num)
  have eL' := weaken_η eL
  have hL_b : |val (e1 + (prodl + (cl + kl + (e0 + ku * wl * qd))))| ≤ 1 / 2 ^ 46 * S + 1 / 2 ^ 180 := by
    have := abs_le_of_sub eL'
    have h1 := abs_add_le (val e1) (val (prodl + (cl + kl + (e0 + ku * wl * qd))))
    linarith only [this, h1, he1_S, hu4_b, hS0]
  exact ⟨fH, fL, hL_b, sqCrTail_sum_real hS0 hchS hkuS hs0_sum hH_sum hcl hkl he0_b he1_S
    htwl_b hu1_b hu2_b hu3_b hprodl_S hu4_b eu1' eu2' eu3' eu4' eL' hprod_e htwl_e⟩

/-- **`sqCrTail` specification**, uniform for FMA (`fm = true`) and NoFma (`fm = false`). -/
theorem sqCrTail_spec {fm : Bool} {w wl ku kl ch cl : Binary64}
    (fw : Fin64 w) (fwl : Fin64 wl) (fku : Fin64 ku) (fkl : Fin64 kl)
    (fch : Fin64 ch) (fcl : Fin64 cl)
    (hw0 : 0 ≤ val w) (hw1 : val w ≤ 1 / 4) (hwl : |val wl| ≤ 1 / 2 ^ 52 * val w)
    (hku : |val ku| ≤ 1) (hkl : |val kl| ≤ 2 / 2 ^ 50 * |val ku|)
    (hch : |val ch| ≤ 4) (hcl : |val cl| ≤ 1 / 2 ^ 52 * |val ch|)
    (hsub : Fin64 (ch - (ch + ku)) ∧ val (ch - (ch + ku)) = val ch - val (ch + ku))
    (hs0_lo : 1 / 2 ^ 30 ≤ |val (ch + ku)|) (hku_s0 : |val ku| ≤ 3 * |val (ch + ku)|) :
    let res := sqCrTail fm w wl ku kl ch cl
    Fin64 res.1 ∧ Fin64 res.2 ∧
      |val res.2| ≤ 1 / 2 ^ 46 * (|val ch| + |val ku|) + 1 / 2 ^ 180 ∧
      |val res.1 + val res.2 - (val ch + val cl + val ku + val kl +
        (val ku + val kl) * val w * hb sqCrP (val w) + val ku * val wl * hb sqCrQ (val w))| ≤
        122 / 10 / 2 ^ 67 * |val ku * val w| + 1 / 2 ^ 94 * (|val ch| + |val ku|) + 1 / 2 ^ 180 := by
  obtain ⟨fw2h, -, fw4, -, -, -, hw2he, -, -, hw4e, -⟩ := sqCr_pows (fm := fm) fw hw0 hw1
  obtain ⟨fph, fpl, hph0, hph1, hplb, hpe⟩ := sqCrPoly_spec (fm := fm) fw hw0 hw1
  obtain ⟨fqd, hqde, hqdb⟩ := sqCrQEval_spec (fm := fm) fw fw2h fw4 hw0 hw1 hw2he hw4e
  obtain ⟨fprodh, fprodl, hprodhb, hprodlb, hprode⟩ :=
    sqCrTail_prod (fm := fm) fw fku fkl fph fpl hw0 hw1 hku hkl hph0 hph1 hplb hpe
  exact sqCrTail_sum fw fwl fku fkl fch fcl fprodh fprodl fqd hw0 hw1 hwl hku hkl hch hcl hsub
    hs0_lo (by linarith only [hku_s0, hs0_lo]) hprodhb hprodlb hprode hqde hqdb

/-! ## Case A (`a < 1/2`) and Case B (`a ≥ 1/2`) real-level accuracy -/

/-- **Case A (`2^-55 ≤ a < 1/2`)**: `a + a·w·P(w) + a·wl·Q(w)` within `3.1 / 2^69 · a` of `arcsin a`. -/
private theorem sqCrA_core {fm : Bool} {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 55 ≤ val a) (ha1 : val a < 1 / 2) :
    let w := a * a
    let wl := sqCrTP fm a a w
    Fin64 w ∧ Fin64 wl ∧ 0 ≤ val w ∧ val w ≤ 1 / 4 ∧ |val wl| ≤ 1 / 2 ^ 52 * val w ∧
      |val a + val a * val w * hb sqCrP (val w) + val a * val wl * hb sqCrQ (val w) -
        Real.arcsin (val a)| ≤ 31 / 10 / 2 ^ 69 * val a := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  have ha_b : |val a| ≤ 1 / 2 := by rw [abs_of_pos hA]; exact ha1.le
  obtain ⟨fw, hw0, hw1, -, -, -⟩ := sq_wA fa hA.le ha1
  obtain ⟨-, fwl, ew, ewl⟩ := sqCrTP_spec (fm := fm) fa fa (ha_b.trans (by norm_num)) (ha_b.trans (by norm_num))
  have ha2_0 : 0 ≤ val a * val a := mul_self_nonneg _
  have ha2_1 : val a * val a ≤ 1 / 4 := by nlinarith only [hA, ha1]
  have ha2_lo : 1 / 2 ^ 110 ≤ val a * val a := by
    have := mul_le_mul ha0 ha0 (by norm_num) hA.le; norm_num at this ⊢; exact this
  rw [abs_of_nonneg ha2_0] at ew ewl
  have hw_lo : 9 / 10 * (val a * val a) ≤ val (a * a) := by
    have := (abs_le.1 ew).1; linarith only [this, ha2_lo]
  have hwl_b : |val (sqCrTP fm a a (a * a))| ≤ 1 / 2 ^ 52 * val (a * a) := by
    have h1 := abs_le_of_sub ewl
    rw [abs_sub_comm] at ew
    linarith only [h1, ew, hw_lo, ha2_lo]
  refine ⟨fw, fwl, hw0, hw1, hwl_b, ?_⟩
  have hap := sqCr_approx (z := val a) ha_b
  rw [abs_of_pos hA, sq] at hap
  have hder := sqCr_wl_deriv hw0 hw1 ha2_0 ha2_1
  have hdw : |val a * val a - val (a * a)| ≤ 101 / 100 / 2 ^ 55 := by
    rw [abs_sub_comm]; linarith only [ew, ha2_1]
  have hdw2 : |val a * val a - val (a * a)| ^ 2 ≤ (101 / 100 / 2 ^ 55) ^ 2 := by
    rw [sq, sq]; exact mul_le_mul hdw hdw (abs_nonneg _) (by norm_num)
  have hQ_b : |hb sqCrQ (val (a * a))| ≤ 1 / 4 := by
    have h1 := hb_abs_le sqCrQ (b := 1 / 4) hw0 (by norm_num; exact hw1)
    have h2 : hbAbs sqCrQ (1 / 4) ≤ 1 / 4 := by decide +kernel
    exact h1.trans (((Rat.cast_le (K := ℝ)).2 h2).trans (by norm_num))
  have hQerr : |(val (sqCrTP fm a a (a * a)) - (val a * val a - val (a * a))) * hb sqCrQ (val (a * a))| ≤
      (1 / 2 ^ 106 * (val a * val a) + 1 / 2 ^ 199) * (1 / 4) := by
    rw [abs_mul]; exact mul_le_mul ewl hQ_b (abs_nonneg _) (by positivity)
  have hinner : |val (a * a) * hb sqCrP (val (a * a)) + val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)) -
      val a * val a * hb sqCrP (val a * val a)| ≤ 102 / 100 / 2 ^ 69 := by
    have e : val (a * a) * hb sqCrP (val (a * a)) + val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)) -
        val a * val a * hb sqCrP (val a * val a) =
        -(val a * val a * hb sqCrP (val a * val a) - val (a * a) * hb sqCrP (val (a * a)) -
          (val a * val a - val (a * a)) * hb sqCrQ (val (a * a))) +
        (val (sqCrTP fm a a (a * a)) - (val a * val a - val (a * a))) * hb sqCrQ (val (a * a)) := by ring
    rw [e]
    have s := abs_add_le
      (-(val a * val a * hb sqCrP (val a * val a) - val (a * a) * hb sqCrP (val (a * a)) -
        (val a * val a - val (a * a)) * hb sqCrQ (val (a * a))))
      ((val (sqCrTP fm a a (a * a)) - (val a * val a - val (a * a))) * hb sqCrQ (val (a * a)))
    rw [abs_neg] at s
    linarith only [s, hder, hdw, hdw2, hQerr, ha2_1]
  have e : val a + val a * val (a * a) * hb sqCrP (val (a * a)) +
      val a * val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)) - Real.arcsin (val a) =
      -(Real.arcsin (val a) - (val a + val a ^ 3 * hb sqCrP (val a * val a))) +
      val a * (val (a * a) * hb sqCrP (val (a * a)) + val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)) -
        val a * val a * hb sqCrP (val a * val a)) := by ring
  rw [e]
  have s := abs_add_le (-(Real.arcsin (val a) - (val a + val a ^ 3 * hb sqCrP (val a * val a))))
    (val a * (val (a * a) * hb sqCrP (val (a * a)) + val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)) -
      val a * val a * hb sqCrP (val a * val a)))
  rw [abs_neg, abs_mul, abs_of_pos hA] at s
  have hm := mul_le_mul_of_nonneg_left hinner hA.le
  linarith only [s, hap, hm, hA]

/-- The sqrt correction on real numbers: `2zh + (w - zh²)·(zh·q)` within `2^-100 · √w` of `2√w`. -/
private theorem sqCr_corr {W zh q : ℝ} (hW0 : 1 / 2 ^ 54 ≤ W) (hW1 : W ≤ 1 / 4)
    (ezh : |zh - √W| ≤ 1 / 9007199254740992 * √W + 1 / 2 ^ 200)
    (eq : |q - 1 / W| ≤ 1 / 9007199254740992 * |1 / W| + 1 / 2 ^ 200) :
    |2 * zh + (W - zh * zh) * (zh * q) - 2 * √W| ≤ 1 / 2 ^ 100 * √W := by
  have hz0 : 0 ≤ √W := Real.sqrt_nonneg _
  have hz2 : √W * √W = W := Real.mul_self_sqrt (by linarith only [hW0])
  have hz27 : 1 / 2 ^ 27 ≤ √W := by
    by_contra h; push Not at h
    have := mul_lt_mul'' h h hz0 hz0; nlinarith only [this, hz2, hW0]
  set z := √W
  have hWp : 0 < W := by linarith only [hW0]
  have hqW1 : |q * W - 1| ≤ 1 / 2 ^ 52 := by
    have e : q * W - 1 = (q - 1 / W) * W := by field_simp
    have h1 : |q * W - 1| ≤ (1 / 9007199254740992 * |1 / W| + 1 / 2 ^ 200) * W := by
      rw [e, abs_mul, abs_of_pos hWp]; exact mul_le_mul_of_nonneg_right eq hWp.le
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / W), add_mul, mul_assoc,
      show 1 / W * W = 1 by field_simp] at h1
    linarith only [h1, hW1]
  have hqW : |q| * W ≤ 2 := by
    have := abs_le_of_sub hqW1; rw [abs_mul, abs_of_pos hWp] at this; linarith only [this]
  set r := zh - z with hrd
  have hr : |r| ≤ 1 / 2 ^ 52 * z := by linarith only [ezh, hz27]
  have e1 : (z + zh) * zh * q - 2 = 2 * (q * W - 1) + 3 * (z * r * q) + r * r * q := by
    rw [← hz2, hrd]; ring
  have t1 : |z * r * q| ≤ 2 / 2 ^ 52 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hz0]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr (abs_nonneg q)) hz0
    have e : z * (1 / 2 ^ 52 * z * |q|) = 1 / 2 ^ 52 * (|q| * (z * z)) := by ring
    rw [e, hz2] at this; linarith only [this, hqW]
  have t2 : |r * r * q| ≤ 2 / 2 ^ 104 := by
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul hr hr (abs_nonneg r) (by positivity)
    have := mul_le_mul_of_nonneg_right h1 (abs_nonneg q)
    have e : 1 / 2 ^ 52 * z * (1 / 2 ^ 52 * z) * |q| = 1 / 2 ^ 104 * (|q| * (z * z)) := by ring
    rw [e, hz2] at this; linarith only [this, hqW]
  have hB : |(z + zh) * zh * q - 2| ≤ 1 / 2 ^ 48 := by
    rw [e1]
    have s1 := abs_add_le (2 * (q * W - 1) + 3 * (z * r * q)) (r * r * q)
    have s2 := abs_add_le (2 * (q * W - 1)) (3 * (z * r * q))
    rw [abs_mul (2 : ℝ), abs_mul (3 : ℝ), abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at s2
    linarith only [s1, s2, hqW1, t1, t2]
  have e2 : 2 * zh + (W - zh * zh) * (zh * q) - 2 * z = -(r * ((z + zh) * zh * q - 2)) := by
    rw [← hz2, hrd]; ring
  rw [e2, abs_neg, abs_mul]
  have := mul_le_mul hr hB (abs_nonneg _) (by positivity)
  linarith only [this, hz0]

/-- **Case B (`1/2 ≤ a < 1`)**: floating-point `klP = d * (zh * q)` and full real approximation
`2·zh + klP + (2·zh + klP)·w·P(w)` within `2.1 / 2^69 · (2√w)` of `2·arcsin √w`. -/
private theorem sqCrB_core {fm : Bool} {w : Binary64} (fw : Fin64 w)
    (hw0 : 1 / 2 ^ 54 ≤ val w) (hw1 : val w ≤ 1 / 4) :
    let zh := ExecFloat.Binary.sqrt w
    let q := d64 wOne64 / w
    let d := sqCrRes fm w zh
    let klP := d * (zh * q)
    Fin64 zh ∧ Fin64 klP ∧ 0 ≤ val zh ∧ val zh ≤ 1 / 2 ∧
      (1 - 1 / 2 ^ 52) * √(val w) ≤ val zh ∧ val zh ≤ (1 + 1 / 2 ^ 52) * √(val w) ∧
      |val klP| ≤ 2 / 2 ^ 50 * (2 * val zh) ∧
      |2 * val zh + val klP + (2 * val zh + val klP) * val w * hb sqCrP (val w) -
        2 * Real.arcsin √(val w)| ≤ 21 / 10 / 2 ^ 69 * (2 * √(val w)) := by
  obtain ⟨fzh, fq, hz0, hz1, ez, eq, hq1, b1, -⟩ := sq_zhq fw hw0 hw1
  set zh := ExecFloat.Binary.sqrt w
  set q := d64 wOne64 / w
  set z := √(val w)
  have hWp : 0 < val w := by linarith only [hw0]
  have hz_0 : 0 ≤ z := Real.sqrt_nonneg _
  have hz2 : z * z = val w := Real.mul_self_sqrt hWp.le
  have hz_1 : z ≤ 1 / 2 := sq_sqrt_le hWp.le hw1
  have hz27 : 1 / 2 ^ 27 ≤ z := by
    by_contra h; push Not at h
    have := mul_lt_mul'' h h hz_0 hz_0; nlinarith only [this, hz2, hw0]
  have hzr : |val zh - z| ≤ 1 / 2 ^ 52 * z := by linarith only [ez, hz27]
  have hzh_lo : (1 - 1 / 2 ^ 52) * z ≤ val zh := by have := (abs_le.1 hzr).1; linarith only [this]
  have hzh_hi : val zh ≤ (1 + 1 / 2 ^ 52) * z := by have := (abs_le.1 hzr).2; linarith only [this]
  have hqW : |val q| * val w ≤ 2 := by
    have e : val q * val w - 1 = (val q - 1 / val w) * val w := by field_simp
    have h1 : |val q * val w - 1| ≤ (1 / 9007199254740992 * |1 / val w| + 1 / 2 ^ 200) * val w := by
      rw [e, abs_mul, abs_of_pos hWp]; exact mul_le_mul_of_nonneg_right eq hWp.le
    rw [abs_of_pos (by positivity : (0 : ℝ) < 1 / val w), add_mul, mul_assoc,
      show 1 / val w * val w = 1 by field_simp] at h1
    have := abs_le_of_sub h1; rw [abs_mul, abs_of_pos hWp] at this; linarith only [this, hw1]
  -- `d = sqCrRes fm w zh`
  obtain ⟨fd, ed⟩ := sqCrRes_spec (fm := fm) fw fzh hw0 hw1 hz0 hz1 ez
  set d := sqCrRes fm w zh
  have hD : |val w - val zh * val zh| ≤ 3 / 2 ^ 52 * val w := by
    have e : val w - val zh * val zh = (z - val zh) * (z + val zh) := by rw [← hz2]; ring
    rw [e, abs_mul, abs_sub_comm, abs_of_nonneg (a := z + val zh) (by linarith only [hz_0, hz0])]
    have hmul := mul_le_mul hzr (by linarith only [hzh_hi, hz_0] : z + val zh ≤ 3 * z)
      (by linarith only [hz_0, hz0]) (by positivity)
    have h3 : 1 / 2 ^ 52 * z * (3 * z) = 3 / 2 ^ 52 * val w := by rw [← hz2]; ring
    linarith only [hmul, h3]
  have hd_b : |val d| ≤ 4 / 2 ^ 52 * val w := by
    have := abs_le_of_sub ed; linarith only [this, hD, hw0]
  have hd_1 : |val d| ≤ 1 := by linarith only [hd_b, hw1]
  -- `h = zh * q`
  have hzh_1 : |val zh| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith only [hz1]
  obtain ⟨fh, eh, -⟩ := rn_mul fzh fq hzh_1 hq1 (by norm_num)
  have eh' := weaken_η eh
  have hh_b : |val (zh * q)| ≤ 2 ^ 31 := by
    have := abs_le_of_sub eh'; linarith only [this, b1]
  -- `klP = d * (zh * q)`
  obtain ⟨fklP, eklP, -⟩ := rn_mul fd fh hd_1 hh_b (by norm_num)
  have eklP' := weaken_η eklP
  have hwzq : val w * |val zh * val q| ≤ 2 * val zh := by
    rw [abs_mul, abs_of_nonneg hz0]
    have e : val w * (val zh * |val q|) = val zh * (|val q| * val w) := by ring
    rw [e]; have := mul_le_mul_of_nonneg_left hqW hz0; linarith only [this]
  have hdh_err : |val d * val (zh * q) - (val w - val zh * val zh) * (val zh * val q)| ≤
      1 / 2 ^ 99 * z := by
    have e : val d * val (zh * q) - (val w - val zh * val zh) * (val zh * val q) =
        (val d - (val w - val zh * val zh)) * (val zh * val q) +
        val d * (val (zh * q) - val zh * val q) := by ring
    rw [e]
    have h1 := abs_add_le ((val d - (val w - val zh * val zh)) * (val zh * val q))
      (val d * (val (zh * q) - val zh * val q))
    have t1 : |(val d - (val w - val zh * val zh)) * (val zh * val q)| ≤ 1 / 2 ^ 101 * (2 * val zh) := by
      rw [abs_mul]
      have := mul_le_mul_of_nonneg_right ed (abs_nonneg (val zh * val q))
      rw [mul_assoc] at this
      have := this.trans (mul_le_mul_of_nonneg_left hwzq (by norm_num))
      exact this
    have t2 : |val d * (val (zh * q) - val zh * val q)| ≤
        (4 / 2 ^ 52 * val w) * (1 / 9007199254740992 * |val zh * val q| + 1 / 2 ^ 200) := by
      rw [abs_mul]; exact mul_le_mul hd_b eh' (abs_nonneg _) (by positivity)
    have t2' : (4 / 2 ^ 52 * val w) * (1 / 9007199254740992 * |val zh * val q| + 1 / 2 ^ 200) ≤
        4 / 2 ^ 52 / 9007199254740992 * (2 * val zh) + 4 / 2 ^ 52 * (1 / 4) * (1 / 2 ^ 200) := by
      have eq1 : (4 / 2 ^ 52 * val w) * (1 / 9007199254740992 * |val zh * val q| + 1 / 2 ^ 200) =
          4 / 2 ^ 52 / 9007199254740992 * (val w * |val zh * val q|) + 4 / 2 ^ 52 * val w * (1 / 2 ^ 200) := by ring
      rw [eq1]
      have ha := mul_le_mul_of_nonneg_left hwzq (by norm_num : (0 : ℝ) ≤ 4 / 2 ^ 52 / 9007199254740992)
      linarith only [ha, hw1]
    linarith only [h1, t1, t2, t2', hzh_hi, hz27]
  have hDH_z : |(val w - val zh * val zh) * (val zh * val q)| ≤ 6 / 2 ^ 52 * val zh := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hD (abs_nonneg (val zh * val q))
    rw [mul_assoc] at this
    exact this.trans (by linarith only [hwzq])
  have hdh_z : |val d * val (zh * q)| ≤ 7 / 2 ^ 52 * val zh := by
    have := abs_le_of_sub hdh_err
    linarith only [this, hDH_z, hzh_lo, hz27]
  have hklP_err : |val (d * (zh * q)) - (val w - val zh * val zh) * (val zh * val q)| ≤ 1 / 2 ^ 98 * z := by
    have h1 := abs_sub_le (val (d * (zh * q))) (val d * val (zh * q))
      ((val w - val zh * val zh) * (val zh * val q))
    linarith only [h1, eklP', hdh_err, hdh_z, hzh_hi, hz27]
  have hklP_b : |val (d * (zh * q))| ≤ 2 / 2 ^ 50 * (2 * val zh) := by
    have := abs_le_of_sub hklP_err
    linarith only [this, hDH_z, hzh_lo, hz27]
  refine ⟨fzh, fklP, hz0, hz1, hzh_lo, hzh_hi, hklP_b, ?_⟩
  have hcorr := sqCr_corr hw0 hw1 ez eq
  have hap := sqCr_approx (z := z) (by rw [abs_of_nonneg hz_0]; exact hz_1)
  rw [abs_of_nonneg hz_0, sq, hz2] at hap
  have hP := sqCrP_le hWp.le hw1
  set K := 2 * val zh + val (d * (zh * q))
  have hK_err : |K - 2 * z| ≤ 2 / 2 ^ 98 * z := by
    have e : K - 2 * z = (2 * val zh + (val w - val zh * val zh) * (val zh * val q) - 2 * z) +
        (val (d * (zh * q)) - (val w - val zh * val zh) * (val zh * val q)) := by ring
    rw [e]
    have := abs_add_le (2 * val zh + (val w - val zh * val zh) * (val zh * val q) - 2 * z)
      (val (d * (zh * q)) - (val w - val zh * val zh) * (val zh * val q))
    linarith only [this, hcorr, hklP_err, hz_0]
  have hWP : |val w * hb sqCrP (val w)| ≤ 1 / 4 * (19 / 100) := by
    rw [abs_mul, abs_of_pos hWp]; exact mul_le_mul hw1 hP (abs_nonneg _) (by norm_num)
  have hKWP : |(K - 2 * z) * (val w * hb sqCrP (val w))| ≤ 2 / 2 ^ 98 * z * (1 / 4 * (19 / 100)) := by
    rw [abs_mul]; exact mul_le_mul hK_err hWP (abs_nonneg _) (by positivity)
  have e : K + K * val w * hb sqCrP (val w) - 2 * Real.arcsin z =
      (K - 2 * z) + (K - 2 * z) * (val w * hb sqCrP (val w)) -
      2 * (Real.arcsin z - (z + z ^ 3 * hb sqCrP (val w))) := by
    have hz3 : z ^ 3 = z * val w := by rw [← hz2]; ring
    rw [hz3]; ring
  rw [e]
  have s1 := abs_sub ((K - 2 * z) + (K - 2 * z) * (val w * hb sqCrP (val w)))
    (2 * (Real.arcsin z - (z + z ^ 3 * hb sqCrP (val w))))
  have s2 := abs_add_le (K - 2 * z) ((K - 2 * z) * (val w * hb sqCrP (val w)))
  rw [abs_mul, abs_two] at s1
  linarith only [s1, s2, hK_err, hKWP, hap, hz_0]

/-! ## `ZivIn` for `sqAsinCRF` and `sqAcosCRF` -/

/-- **`sqAsinCRF` satisfies `ZivIn`** on `2^-26 ≤ a < 1`, for both FMA and NoFma. -/
theorem sqAsinCRF_ziv {fm : Bool} {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a < 1)
    (ht : (bits64 a).toNat < (0x3fe0000000000000#64).toNat → val a < 1 / 2)
    (hf : ¬ (bits64 a).toNat < (0x3fe0000000000000#64).toNat → 1 / 2 ≤ val a) :
    ZivIn (sqAsinCRF fm a) (Real.arcsin (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  have hY0 : 0 ≤ Real.arcsin (val a) := Real.arcsin_nonneg.2 hA.le
  have hY_ge_a : val a ≤ Real.arcsin (val a) := by
    have := Real.sin_le hY0
    rwa [Real.sin_arcsin (by linarith only [hA]) ha1.le] at this
  have hY_le : Real.arcsin (val a) ≤ 2 := by linarith only [Real.arcsin_le_pi_div_two (val a), Real.pi_le_four]
  by_cases h : (bits64 a).toNat < (0x3fe0000000000000#64).toNat
  · have e : sqAsinCRF fm a = sqCrTail fm (a * a) (sqCrTP fm a a (a * a)) a
        (d64 wZero64) (d64 wZero64) (d64 wZero64) := by
      simp only [sqAsinCRF, h, decide_true, ↓reduceIte]
    rw [e]
    have hl := ht h
    obtain ⟨fz, vz⟩ := sp64_zero64
    obtain ⟨fw, fwl, hw0, hw1, hwl, hcore⟩ := sqCrA_core (fm := fm) fa (ha0.trans' (by norm_num)) hl
    have ha_b : |val a| ≤ 1 := by rw [abs_of_pos hA]; linarith only [hl]
    have hs0_v : val (d64 wZero64 + a) = val a := by
      have f := add_fin fz fa (by rw [vz, zero_add]; linarith only [ha_b])
      rw [add_val f, vz, zero_add, roundAt_of_onGrid (onGrid_val fa)]
    obtain ⟨fH, fL, hLb, hE⟩ := sqCrTail_spec (fm := fm) fw fwl fa fz fz fz hw0 hw1 hwl ha_b
      (by rw [vz, abs_zero]; positivity) (by rw [vz]; norm_num) (by rw [vz]; norm_num)
      (sq_sub0 fz fa vz ha_b)
      (by rw [hs0_v, abs_of_pos hA]; linarith only [ha0])
      (by rw [hs0_v]; linarith only [abs_nonneg (val a)])
    simp only [vz, abs_zero, zero_add, add_zero, abs_of_pos hA] at hLb hE
    have hV : |val a * val (a * a)| ≤ 1 / 4 * val a := by
      rw [abs_mul, abs_of_pos hA, abs_of_nonneg hw0]
      have := mul_le_mul_of_nonneg_left hw1 hA.le; linarith only [this]
    refine ⟨fH, fL, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg hY0]
      have htri := abs_sub_le (val (sqCrTail fm (a * a) (sqCrTP fm a a (a * a)) a
        (d64 wZero64) (d64 wZero64) (d64 wZero64)).1 +
        val (sqCrTail fm (a * a) (sqCrTP fm a a (a * a)) a
        (d64 wZero64) (d64 wZero64) (d64 wZero64)).2)
        (val a + val a * val (a * a) * hb sqCrP (val (a * a)) +
          val a * val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)))
        (Real.arcsin (val a))
      linarith only [htri, hE, hcore, hV, hY_ge_a, ha0]
    · rw [abs_of_nonneg hY0]; linarith only [hLb, hY_ge_a, ha0]
    · rw [abs_of_nonneg hY0]; linarith only [hY_ge_a, ha0]
    · rw [abs_of_nonneg hY0]; linarith only [hY_le]
  · let wb := (d64 wOne64 - a) * d64 wHalf64
    let zh := ExecFloat.Binary.sqrt wb
    let q := d64 wOne64 / wb
    let d := sqCrRes fm wb zh
    have e : sqAsinCRF fm a = sqCrTail fm wb (d64 wZero64) (zh * d64 wMTwo64)
        (-(d * (zh * q))) (d64 wPI2h) (d64 wPI2l) := by
      simp only [sqAsinCRF, h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
    rw [e]
    have hl := hf h
    obtain ⟨fw, vw, hw54⟩ := sq_wB fa hl ha1
    have hw0 : 1 / 2 ^ 54 ≤ val wb := by rw [vw]; exact hw54
    have hw1 : val wb ≤ 1 / 4 := by rw [vw]; linarith only [hl]
    obtain ⟨fzh, fklP, hz0, hz1, -, hzh_hi, hklPb, hcore⟩ := sqCrB_core (fm := fm) fw hw0 hw1
    have hzh_1 : |val zh| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith only [hz1]
    obtain ⟨fku, vku⟩ := sq_mul2 fzh sq_mtwo.1 hzh_1 (Or.inr sq_mtwo.2)
    rw [sq_mtwo.2] at vku
    have hku_abs : |val (zh * d64 wMTwo64)| = 2 * val zh := by
      rw [vku, abs_mul, abs_of_nonneg hz0]; norm_num; ring
    have hku_1 : |val (zh * d64 wMTwo64)| ≤ 1 := by rw [hku_abs]; linarith only [hz1]
    have fkl : Fin64 (-(d * (zh * q))) := neg_fin fklP
    have vkl : val (-(d * (zh * q))) = -val (d * (zh * q)) := val_neg fklP
    obtain ⟨fz, vz⟩ := sp64_zero64
    obtain ⟨f2h, v2h⟩ := sp64_PI2h
    obtain ⟨f2l, v2l⟩ := sp64_PI2l
    have hsub := sq_sub1 f2h fku (by rw [v2h]; norm_num) (by rw [v2h]; norm_num) sq_PI2h_grid.1
      sq_PI2h_grid.2 hku_1
    have hs0_lo : 1 / 2 ≤ |val (d64 wPI2h + zh * d64 wMTwo64)| := by
      have f := add_fin f2h fku (by
        have h1 := abs_add_le (val (d64 wPI2h)) (val (zh * d64 wMTwo64))
        have h2 : |val (d64 wPI2h)| ≤ 2 := by rw [v2h]; norm_num
        linarith only [h1, h2, hku_1])
      have hr := weaken_η (roundAt_err (val (d64 wPI2h) + val (zh * d64 wMTwo64)))
      rw [← add_val f] at hr
      have := abs_le.1 hr; have hk := abs_le.1 hku_1
      have hp : 1 / 2 ≤ val (d64 wPI2h + zh * d64 wMTwo64) := by
        have hab := abs_add_le (val (d64 wPI2h)) (val (zh * d64 wMTwo64))
        rw [v2h, abs_of_pos (by norm_num : (0 : ℝ) < 884279719003555 / 2 ^ 49)] at hab
        rw [v2h] at this; linarith only [this.1, hab, hk.1, hku_1]
      rw [abs_of_nonneg (by linarith only [hp])]; exact hp
    obtain ⟨fH, fL, hLb, hE⟩ := sqCrTail_spec (fm := fm) fw fz fku fkl f2h f2l
      (by linarith only [hw0]) hw1 (by rw [vz, abs_zero]; positivity) hku_1
      (by rw [vkl, abs_neg, hku_abs]; exact hklPb) (by rw [v2h]; norm_num)
      (by rw [v2h, v2l]; norm_num) hsub (by linarith only [hs0_lo]) (by linarith only [hku_1, hs0_lo])
    rw [vz, mul_zero, zero_mul, add_zero, vku, vkl] at hE
    have hhf : Real.arcsin (val a) = Real.pi / 2 - 2 * Real.arcsin √(val wb) := by
      rw [vw]; exact sq_halve hl ha1.le
    have hz_le := sq_sqrt_le (by linarith only [hw0]) hw1
    have hθ1 := sq_asin_le (Real.sqrt_nonneg _) hz_le
    have hpi : (157 : ℝ) / 50 < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; exact this
    have hY_lo : 1 / 2 ≤ Real.arcsin (val a) := by rw [hhf]; linarith only [hpi, hθ1]
    have hS_b : |val (d64 wPI2h)| + |val (zh * d64 wMTwo64)| ≤ 3 := by
      rw [v2h, abs_of_pos (by norm_num : (0 : ℝ) < 884279719003555 / 2 ^ 49)]; linarith only [hku_1]
    have hS_b' : |val (d64 wPI2h)| + |val zh * -2| ≤ 3 := by rwa [vku] at hS_b
    have hV : |val zh * -2 * val wb| ≤ 1 / 4 := by
      rw [← vku, abs_mul, abs_of_pos (show (0 : ℝ) < val wb by linarith only [hw0])]
      nlinarith only [hku_1, hw0, hw1]
    have hpi2 := sp64_pi2.1
    refine ⟨fH, fL, ?_, ?_, ?_, ?_⟩
    · rw [abs_of_nonneg hY0]
      let H := (sqCrTail fm wb (d64 wZero64) (zh * d64 wMTwo64) (-(d * (zh * q))) (d64 wPI2h) (d64 wPI2l)).1
      let L := (sqCrTail fm wb (d64 wZero64) (zh * d64 wMTwo64) (-(d * (zh * q))) (d64 wPI2h) (d64 wPI2l)).2
      have heq : val H + val L - Real.arcsin (val a) =
          (val H + val L - (val (d64 wPI2h) + val (d64 wPI2l) + val zh * -2 + -val (d * (zh * q)) +
            (val zh * -2 + -val (d * (zh * q))) * val wb * hb sqCrP (val wb))) +
          (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2) -
          (2 * val zh + val (d * (zh * q)) + (2 * val zh + val (d * (zh * q))) * val wb * hb sqCrP (val wb) -
            2 * Real.arcsin √(val wb)) := by rw [hhf]; ring
      change |val H + val L - Real.arcsin (val a)| ≤ _
      rw [heq]
      have s1 := abs_sub
        ((val H + val L - (val (d64 wPI2h) + val (d64 wPI2l) + val zh * -2 + -val (d * (zh * q)) +
            (val zh * -2 + -val (d * (zh * q))) * val wb * hb sqCrP (val wb))) +
          (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2))
        (2 * val zh + val (d * (zh * q)) + (2 * val zh + val (d * (zh * q))) * val wb * hb sqCrP (val wb) -
          2 * Real.arcsin √(val wb))
      have s2 := abs_add_le
        (val H + val L - (val (d64 wPI2h) + val (d64 wPI2l) + val zh * -2 + -val (d * (zh * q)) +
            (val zh * -2 + -val (d * (zh * q))) * val wb * hb sqCrP (val wb)))
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2)
      linarith only [s1, s2, hE, hV, hS_b', hpi2, hcore, hz_le, hY_lo]
    · rw [abs_of_nonneg hY0]; linarith only [hLb, hS_b, hY_lo]
    · rw [abs_of_nonneg hY0]; linarith only [hY_lo]
    · rw [abs_of_nonneg hY0]; linarith only [hY_le]

/-- Helper for `sqAcosCRF_ziv` when `a < 1/2`: `π/2 - σ·arcsin a` with `ku = -σ·a`. -/
private theorem sqAcosA_ziv {fm : Bool} {a k : Binary64} (fa : Fin64 a) (fk : Fin64 k)
    {σ : ℝ} (hσ : |σ| = 1) (hk : val k = -σ * val a)
    (ha0 : 1 / 2 ^ 55 ≤ val a) (hl : val a < 1 / 2) :
    ZivIn (sqCrTail fm (a * a) (sqCrTP fm a a (a * a)) k (d64 wZero64) (d64 wPI2h) (d64 wPI2l))
      (Real.pi / 2 - σ * Real.arcsin (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  obtain ⟨f2h, v2h⟩ := sp64_PI2h
  obtain ⟨f2l, v2l⟩ := sp64_PI2l
  obtain ⟨fw, fwl, hw0, hw1, hwl, hcore⟩ := sqCrA_core (fm := fm) fa ha0 hl
  have hka : |val k| = val a := by rw [hk, abs_mul, abs_neg, hσ, one_mul, abs_of_pos hA]
  have hku_1 : |val k| ≤ 1 := by rw [hka]; linarith only [hl]
  have hsub := sq_sub1 f2h fk (by rw [v2h]; norm_num) (by rw [v2h]; norm_num) sq_PI2h_grid.1
    sq_PI2h_grid.2 hku_1
  have hs0_lo : 1 ≤ |val (d64 wPI2h + k)| := by
    have f := add_fin f2h fk (by
      have h1 := abs_add_le (val (d64 wPI2h)) (val k)
      have h2 : |val (d64 wPI2h)| ≤ 2 := by rw [v2h]; norm_num
      linarith only [h1, h2, hku_1])
    have hr := weaken_η (roundAt_err (val (d64 wPI2h) + val k))
    rw [← add_val f] at hr
    have := abs_le.1 hr; have hk' := abs_le.1 (show |val k| ≤ 1 / 2 by rw [hka]; exact hl.le)
    have hp : 1 ≤ val (d64 wPI2h + k) := by
      have hab := abs_add_le (val (d64 wPI2h)) (val k)
      rw [v2h, abs_of_pos (by norm_num : (0 : ℝ) < 884279719003555 / 2 ^ 49)] at hab
      rw [v2h] at this; linarith only [this.1, hab, hk'.1, hku_1]
    rw [abs_of_nonneg (by linarith only [hp])]; exact hp
  obtain ⟨fH, fL, hLb, hE⟩ := sqCrTail_spec (fm := fm) fw fwl fk fz f2h f2l hw0 hw1 hwl hku_1
    (by rw [vz, abs_zero]; positivity) (by rw [v2h]; norm_num) (by rw [v2h, v2l]; norm_num)
    hsub (by linarith only [hs0_lo]) (by linarith only [hku_1, hs0_lo])
  simp only [vz, add_zero] at hE
  have hθ0 := Real.arcsin_nonneg.2 hA.le
  have hθ1 := sq_asin_le hA.le hl.le
  have hpi : (157 : ℝ) / 50 < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; exact this
  have hsθ : |σ * Real.arcsin (val a)| ≤ 53 / 100 := by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg hθ0]; exact hθ1
  have hY_lo : 1 ≤ Real.pi / 2 - σ * Real.arcsin (val a) := by linarith only [hpi, (abs_le.1 hsθ).2]
  have hY_hi : Real.pi / 2 - σ * Real.arcsin (val a) ≤ 4 := by
    linarith only [Real.pi_le_four, (abs_le.1 hsθ).1]
  have hS_b : |val (d64 wPI2h)| + |val k| ≤ 3 := by rw [v2h]; norm_num; linarith only [hku_1]
  have hV : |val k * val (a * a)| ≤ 1 / 8 := by
    rw [abs_mul, hka, abs_of_nonneg hw0]; nlinarith only [hA, hl, hw0, hw1]
  have hpi2 := sp64_pi2.1
  have hY_abs : |Real.pi / 2 - σ * Real.arcsin (val a)| = Real.pi / 2 - σ * Real.arcsin (val a) :=
    abs_of_pos (by linarith only [hY_lo])
  refine ⟨fH, fL, ?_, ?_, ?_, ?_⟩
  · rw [hY_abs]
    let H := (sqCrTail fm (a * a) (sqCrTP fm a a (a * a)) k (d64 wZero64) (d64 wPI2h) (d64 wPI2l)).1
    let L := (sqCrTail fm (a * a) (sqCrTP fm a a (a * a)) k (d64 wZero64) (d64 wPI2h) (d64 wPI2l)).2
    have heq : val H + val L - (Real.pi / 2 - σ * Real.arcsin (val a)) =
        (val H + val L - (val (d64 wPI2h) + val (d64 wPI2l) + val k +
          val k * val (a * a) * hb sqCrP (val (a * a)) +
          val k * val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)))) +
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2) -
        σ * (val a + val a * val (a * a) * hb sqCrP (val (a * a)) +
          val a * val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)) - Real.arcsin (val a)) := by
      rw [hk]; ring
    change |val H + val L - (Real.pi / 2 - σ * Real.arcsin (val a))| ≤ _
    rw [heq]
    have hσc : |σ * (val a + val a * val (a * a) * hb sqCrP (val (a * a)) +
        val a * val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)) - Real.arcsin (val a))| ≤
        31 / 10 / 2 ^ 69 * val a := by rw [abs_mul, hσ, one_mul]; exact hcore
    have s1 := abs_sub
      ((val H + val L - (val (d64 wPI2h) + val (d64 wPI2l) + val k +
          val k * val (a * a) * hb sqCrP (val (a * a)) +
          val k * val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)))) +
        (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2))
      (σ * (val a + val a * val (a * a) * hb sqCrP (val (a * a)) +
          val a * val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a)) - Real.arcsin (val a)))
    have s2 := abs_add_le
      (val H + val L - (val (d64 wPI2h) + val (d64 wPI2l) + val k +
          val k * val (a * a) * hb sqCrP (val (a * a)) +
          val k * val (sqCrTP fm a a (a * a)) * hb sqCrQ (val (a * a))))
      (val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2)
    linarith only [s1, s2, hE, hV, hS_b, hpi2, hσc, hl, hY_lo]
  · rw [hY_abs]; linarith only [hLb, hS_b, hY_lo]
  · rw [hY_abs]; linarith only [hY_lo]
  · rw [hY_abs]; linarith only [hY_hi]

/-- **`sqAcosCRF` satisfies `ZivIn`** on `2^-55 ≤ a < 1`, for both FMA and NoFma. -/
theorem sqAcosCRF_ziv {fm : Bool} {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 55 ≤ val a) (ha1 : val a < 1)
    (ht : (bits64 a).toNat < (0x3fe0000000000000#64).toNat → val a < 1 / 2)
    (hf : ¬ (bits64 a).toNat < (0x3fe0000000000000#64).toNat → 1 / 2 ≤ val a) (neg : Bool) :
    ZivIn (sqAcosCRF fm a neg) (Real.arccos (if neg then -val a else val a)) := by
  by_cases h : (bits64 a).toNat < (0x3fe0000000000000#64).toNat
  · cases neg
    · have e : sqAcosCRF fm a false = sqCrTail fm (a * a) (sqCrTP fm a a (a * a)) (-a)
          (d64 wZero64) (d64 wPI2h) (d64 wPI2l) := by
        simp only [sqAcosCRF, h, decide_true, Bool.false_eq_true, ↓reduceIte]
      rw [e, ite_eq_right Bool.false_ne_true, Real.arccos_eq_pi_div_two_sub_arcsin]
      simpa only [one_mul] using sqAcosA_ziv (fm := fm) (σ := 1) fa (neg_fin fa) (by norm_num)
        (by rw [val_neg fa]; ring) ha0 (ht h)
    · have e : sqAcosCRF fm a true = sqCrTail fm (a * a) (sqCrTP fm a a (a * a)) a
          (d64 wZero64) (d64 wPI2h) (d64 wPI2l) := by
        simp only [sqAcosCRF, h, decide_true, ↓reduceIte]
      rw [e, ite_eq_left rfl, Real.arccos_eq_pi_div_two_sub_arcsin, Real.arcsin_neg]
      simpa only [neg_one_mul] using sqAcosA_ziv (fm := fm) (σ := -1) fa fa (by norm_num)
        (by ring) ha0 (ht h)
  · let wb := (d64 wOne64 - a) * d64 wHalf64
    let zh := ExecFloat.Binary.sqrt wb
    let q := d64 wOne64 / wb
    let d := sqCrRes fm wb zh
    have hl := hf h
    obtain ⟨fw, vw, hw54⟩ := sq_wB fa hl ha1
    have hw0 : 1 / 2 ^ 54 ≤ val wb := by rw [vw]; exact hw54
    have hw1 : val wb ≤ 1 / 4 := by rw [vw]; linarith only [hl]
    obtain ⟨fzh, fklP, hz0, hz1, hzh_lo, hzh_hi, hklPb, hcore⟩ := sqCrB_core (fm := fm) fw hw0 hw1
    have hzh_1 : |val zh| ≤ 1 := by rw [abs_of_nonneg hz0]; linarith only [hz1]
    obtain ⟨fk2, vk2⟩ := sq_mul2 fzh sq_two.1 hzh_1 (Or.inl sq_two.2)
    rw [sq_two.2] at vk2
    have hk2_abs : |val (zh * d64 wTwo64)| = 2 * val zh := by
      rw [vk2, abs_mul, abs_of_nonneg hz0]; norm_num; ring
    have hk2_1 : |val (zh * d64 wTwo64)| ≤ 1 := by rw [hk2_abs]; linarith only [hz1]
    obtain ⟨fz, vz⟩ := sp64_zero64
    have hz_le := sq_sqrt_le (by linarith only [hw0]) hw1
    have hz27 : 1 / 2 ^ 27 ≤ √(val wb) := by
      have hz2 := Real.mul_self_sqrt (by linarith only [hw0] : (0 : ℝ) ≤ val wb)
      by_contra hc; push Not at hc
      have := mul_lt_mul'' hc hc (Real.sqrt_nonneg _) (Real.sqrt_nonneg _); nlinarith only [this, hz2, hw0]
    cases neg
    · -- `x ≥ 1/2`: `arccos a = 2·arcsin √w`
      have e : sqAcosCRF fm a false = sqCrTail fm wb (d64 wZero64) (zh * d64 wTwo64)
          (d * (zh * q)) (d64 wZero64) (d64 wZero64) := by
        simp only [sqAcosCRF, h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [e, ite_eq_right Bool.false_ne_true]
      have hs0_v : val (d64 wZero64 + zh * d64 wTwo64) = val (zh * d64 wTwo64) := by
        have f := add_fin fz fk2 (by rw [vz, zero_add]; linarith only [hk2_1])
        rw [add_val f, vz, zero_add, roundAt_of_onGrid (onGrid_val fk2)]
      obtain ⟨fH, fL, hLb, hE⟩ := sqCrTail_spec (fm := fm) fw fz fk2 fklP fz fz
        (by linarith only [hw0]) hw1 (by rw [vz, abs_zero]; positivity) hk2_1
        (by rw [hk2_abs]; exact hklPb) (by rw [vz]; norm_num) (by rw [vz]; norm_num)
        (sq_sub0 fz fk2 vz hk2_1)
        (by rw [hs0_v, hk2_abs]; linarith only [hzh_lo, hz27])
        (by rw [hs0_v]; linarith only [abs_nonneg (val (zh * d64 wTwo64))])
      rw [vz, abs_zero, zero_add, hk2_abs] at hLb
      rw [vz, abs_zero, zero_add, zero_add, mul_zero, zero_mul, add_zero, hk2_abs] at hE
      have hhf : Real.arccos (val a) = 2 * Real.arcsin √(val wb) := by
        rw [Real.arccos_eq_pi_div_two_sub_arcsin, vw, sq_halve hl ha1.le]; ring
      have hY_ge : 2 * √(val wb) ≤ Real.arccos (val a) := by
        have := Real.sin_le (Real.arcsin_nonneg.2 (Real.sqrt_nonneg (val wb)))
        rw [Real.sin_arcsin (by linarith only [hz27]) (by linarith only [hz_le])] at this
        rw [hhf]; linarith only [this]
      have hY0 : 0 ≤ Real.arccos (val a) := Real.arccos_nonneg _
      have hY_hi : Real.arccos (val a) ≤ 4 := (Real.arccos_le_pi _).trans Real.pi_le_four
      have hV : |val (zh * d64 wTwo64) * val wb| ≤ 1 / 4 * (2 * val zh) := by
        rw [abs_mul, hk2_abs, abs_of_pos (show (0 : ℝ) < val wb by linarith only [hw0])]
        have := mul_le_mul_of_nonneg_left hw1 (by linarith only [hz0] : 0 ≤ 2 * val zh)
        linarith only [this]
      rw [vk2, show val zh * 2 = 2 * val zh by ring] at hE
      refine ⟨fH, fL, ?_, ?_, ?_, ?_⟩
      · rw [abs_of_nonneg hY0]
        let H := (sqCrTail fm wb (d64 wZero64) (zh * d64 wTwo64) (d * (zh * q)) (d64 wZero64) (d64 wZero64)).1
        let L := (sqCrTail fm wb (d64 wZero64) (zh * d64 wTwo64) (d * (zh * q)) (d64 wZero64) (d64 wZero64)).2
        have htri := abs_sub_le (val H + val L)
          (2 * val zh + val (d * (zh * q)) + (2 * val zh + val (d * (zh * q))) * val wb * hb sqCrP (val wb))
          (Real.arccos (val a))
        rw [hhf] at htri ⊢
        have hV' : |2 * val zh * val wb| ≤ 1 / 4 * (2 * val zh) := by
          have h1 : val (zh * d64 wTwo64) = 2 * val zh := by rw [vk2]; ring
          rwa [h1] at hV
        linarith only [htri, hE, hcore, hV', hzh_hi, hz27, hY_ge, hhf]
      · rw [abs_of_nonneg hY0]; linarith only [hLb, hzh_hi, hz27, hY_ge]
      · rw [abs_of_nonneg hY0]; linarith only [hY_ge, hz27]
      · rw [abs_of_nonneg hY0]; linarith only [hY_hi]
    · -- `x ≤ -1/2`: `arccos (-a) = π - 2·arcsin √w`
      have e : sqAcosCRF fm a true = sqCrTail fm wb (d64 wZero64) (-(zh * d64 wTwo64))
          (-(d * (zh * q))) (d64 wPIh) (d64 wPIl) := by
        simp only [sqAcosCRF, h, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
      rw [e, ite_eq_left rfl]
      have fku : Fin64 (-(zh * d64 wTwo64)) := neg_fin fk2
      have vku : val (-(zh * d64 wTwo64)) = -(2 * val zh) := by rw [val_neg fk2, vk2]; ring
      have hku_abs : |val (-(zh * d64 wTwo64))| = 2 * val zh := by rw [vku, abs_neg, abs_of_nonneg (by linarith only [hz0])]
      have hku_1 : |val (-(zh * d64 wTwo64))| ≤ 1 := by rw [hku_abs]; linarith only [hz1]
      have fkl : Fin64 (-(d * (zh * q))) := neg_fin fklP
      have vkl : val (-(d * (zh * q))) = -val (d * (zh * q)) := val_neg fklP
      obtain ⟨fph, vph⟩ := sp64_PIh
      obtain ⟨fpl, vpl⟩ := sp64_PIl
      have hsub := sq_sub1 fph fku (by rw [vph]; norm_num) (by rw [vph]; norm_num) sq_PIh_grid.1
        sq_PIh_grid.2 hku_1
      have hs0_lo : 2 ≤ |val (d64 wPIh + -(zh * d64 wTwo64))| := by
        have f := add_fin fph fku (by
          have h1 := abs_add_le (val (d64 wPIh)) (val (-(zh * d64 wTwo64)))
          have h2 : |val (d64 wPIh)| ≤ 4 := by rw [vph]; norm_num
          linarith only [h1, h2, hku_1])
        have hr := weaken_η (roundAt_err (val (d64 wPIh) + val (-(zh * d64 wTwo64))))
        rw [← add_val f] at hr
        have := abs_le.1 hr; have hk := abs_le.1 hku_1
        have hp : 2 ≤ val (d64 wPIh + -(zh * d64 wTwo64)) := by
          have hab := abs_add_le (val (d64 wPIh)) (val (-(zh * d64 wTwo64)))
          rw [vph, abs_of_pos (by norm_num : (0 : ℝ) < 884279719003555 / 2 ^ 48)] at hab
          rw [vph] at this; linarith only [this.1, hab, hk.1, hku_1]
        rw [abs_of_nonneg (by linarith only [hp])]; exact hp
      obtain ⟨fH, fL, hLb, hE⟩ := sqCrTail_spec (fm := fm) fw fz fku fkl fph fpl
        (by linarith only [hw0]) hw1 (by rw [vz, abs_zero]; positivity) hku_1
        (by rw [vkl, abs_neg, hku_abs]; exact hklPb) (by rw [vph]; norm_num)
        (by rw [vph, vpl]; norm_num) hsub (by linarith only [hs0_lo]) (by linarith only [hku_1, hs0_lo])
      rw [vz, mul_zero, zero_mul, add_zero, vku, vkl] at hE
      have hhf : Real.arccos (-val a) = Real.pi - 2 * Real.arcsin √(val wb) := by
        rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin, vw, sq_halve hl ha1.le]; ring
      have hθ1 := sq_asin_le (Real.sqrt_nonneg _) hz_le
      have hpi : (157 : ℝ) / 50 < Real.pi := by have := Real.pi_gt_d2; norm_num at this ⊢; exact this
      have hY_lo : 2 ≤ Real.arccos (-val a) := by rw [hhf]; linarith only [hpi, hθ1]
      have hY_hi : Real.arccos (-val a) ≤ 4 := (Real.arccos_le_pi _).trans Real.pi_le_four
      have hS_b : |val (d64 wPIh)| + |val (-(zh * d64 wTwo64))| ≤ 5 := by
        rw [vph, abs_of_pos (by norm_num : (0 : ℝ) < 884279719003555 / 2 ^ 48)]; linarith only [hku_1]
      have hS_b' : |val (d64 wPIh)| + |-(2 * val zh)| ≤ 5 := by rwa [vku] at hS_b
      have hV : |-(2 * val zh) * val wb| ≤ 1 / 4 := by
        rw [← vku, abs_mul, abs_of_pos (show (0 : ℝ) < val wb by linarith only [hw0])]
        nlinarith only [hku_1, hw0, hw1]
      have hpi_err := sp64_pi.1
      have hY_abs : |Real.arccos (-val a)| = Real.arccos (-val a) := abs_of_pos (by linarith only [hY_lo])
      refine ⟨fH, fL, ?_, ?_, ?_, ?_⟩
      · rw [hY_abs]
        let H := (sqCrTail fm wb (d64 wZero64) (-(zh * d64 wTwo64)) (-(d * (zh * q))) (d64 wPIh) (d64 wPIl)).1
        let L := (sqCrTail fm wb (d64 wZero64) (-(zh * d64 wTwo64)) (-(d * (zh * q))) (d64 wPIh) (d64 wPIl)).2
        have heq : val H + val L - Real.arccos (-val a) =
            (val H + val L - (val (d64 wPIh) + val (d64 wPIl) + -(2 * val zh) + -val (d * (zh * q)) +
              (-(2 * val zh) + -val (d * (zh * q))) * val wb * hb sqCrP (val wb))) +
            (val (d64 wPIh) + val (d64 wPIl) - Real.pi) -
            (2 * val zh + val (d * (zh * q)) + (2 * val zh + val (d * (zh * q))) * val wb * hb sqCrP (val wb) -
              2 * Real.arcsin √(val wb)) := by rw [hhf]; ring
        change |val H + val L - Real.arccos (-val a)| ≤ _
        rw [heq]
        have s1 := abs_sub
          ((val H + val L - (val (d64 wPIh) + val (d64 wPIl) + -(2 * val zh) + -val (d * (zh * q)) +
              (-(2 * val zh) + -val (d * (zh * q))) * val wb * hb sqCrP (val wb))) +
            (val (d64 wPIh) + val (d64 wPIl) - Real.pi))
          (2 * val zh + val (d * (zh * q)) + (2 * val zh + val (d * (zh * q))) * val wb * hb sqCrP (val wb) -
            2 * Real.arcsin √(val wb))
        have s2 := abs_add_le
          (val H + val L - (val (d64 wPIh) + val (d64 wPIl) + -(2 * val zh) + -val (d * (zh * q)) +
              (-(2 * val zh) + -val (d * (zh * q))) * val wb * hb sqCrP (val wb)))
          (val (d64 wPIh) + val (d64 wPIl) - Real.pi)
        linarith only [s1, s2, hE, hV, hS_b', hpi_err, hcore, hz_le, hY_lo]
      · rw [hY_abs]; linarith only [hLb, hS_b, hY_lo]
      · rw [hY_abs]; linarith only [hY_lo]
      · rw [hY_abs]; linarith only [hY_hi]

/-! ## Full CR and IN specifications -/

/-- Off `[-1, 1]` and on NaNs, `asin64SqCRF` returns NaN. -/
private theorem asin64SqCRF_nan (fm : Bool) (acc : BitVec 64 → Binary64) :
    ArcNaN64 (asin64SqCRF fm acc) := by
  intro x hx; unfold asin64SqCRF; rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`asin_cr` on the square-root fast path is correctly rounded**. -/
theorem asin64SqCRF_spec {fm : Bool} {acc : BitVec 64 → Binary64}
    (hacc : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → |val x| < 1 →
      Fin64 (acc (bits64 x)) ∧ val (acc (bits64 x)) = Model.roundAt fmt (Real.arcsin (val x))) :
    AsinSpec64CR (asin64SqCRF fm acc) := by
  refine ⟨fun x hx hx1 => ?_, asin64SqCRF_nan fm acc, fun x hx h0 => ?_⟩
  · unfold asin64SqCRF; rw [sp64_absW]
    split_ifs with h1 h2 h3
    · refine ⟨hx, ?_⟩
      have hs := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
      rw [sp64_wa_as, max_eq_left (by norm_num)] at hs
      by_cases h0 : val x = 0
      · rw [h0, Real.arcsin_zero, roundAt_of_onGrid onGrid_zero]
      · exact (fk_rn_tiny (onGrid_val hx) h0 (fk_asin_small hs)).symm
    · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
          ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
      have hlo : 1 / 2 ^ 26 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
        rw [← sp64_wa_as]; exact sp64_le (by norm_num) (by omega)
      have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 1 := by
        rw [← sp64_wa_one]; exact sp64_lt hn h1
      have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
      have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
      have hz := sqAsinCRF_ziv (fm := fm) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
        (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_lt hn h)
        (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h))
      refine fk_sel (P := fun z => Fin64 z ∧ val z = Model.roundAt fmt (Real.arcsin (val x))) hz
        (hacc x hx (by rw [hxa]; exact hlo) (by rw [hxa]; exact hhi)) (fun z fz vz => ?_)
      rw [va] at vz
      exact fk_odd_cr Real.arcsin_neg hx hn fz vz
    · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      refine fk_odd_cr Real.arcsin_neg hx hn sp64_PI2h.1 ?_
      rw [he, sp64_wa_one, Real.arcsin_one]
      exact (fk_rn_PI2 (by linarith only) (by linarith only)).symm
    · exfalso
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)
  · have h := sp64_zero hx h0
    unfold asin64SqCRF wOne64; rw [sp64_absW, h]; norm_num

private theorem sq_acos_tiny_cr {x : ℝ} (h : |x| ≤ 1 / 2 ^ 55) :
    Model.roundAt fmt (Real.arccos x) = val (d64 wPI2h) := by
  have h26 : |x| ≤ 1 / 2 ^ 26 := h.trans (by norm_num)
  have ht := sp64_asin_tiny h26
  have hs := sp64_asin_small h26
  have h2 := abs_sub_abs_le_abs_sub (Real.arcsin x) x
  rw [abs_sub_comm] at ht
  have hb : |Real.arcsin x| ≤ 1 / 2 ^ 55 * (1 + 1 / 2 ^ 51) := by linarith only [h2, ht, hs, h]
  have hb' := abs_le.1 hb
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  exact fk_rn_PI2 (by linarith only [hb'.2]) (by linarith only [hb'.1])

private theorem acos64SqCRF_nan (fm : Bool) (acc : BitVec 64 → Binary64) :
    ArcNaN64 (acos64SqCRF fm acc) := by
  intro x hx; unfold acos64SqCRF; rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`acos_cr` on the square-root fast path is correctly rounded**. -/
theorem acos64SqCRF_spec {fm : Bool} {acc : BitVec 64 → Binary64}
    (hacc : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 55 ≤ |val x| → |val x| < 1 →
      Fin64 (acc (bits64 x)) ∧ val (acc (bits64 x)) = Model.roundAt fmt (Real.arccos (val x))) :
    AcosSpec64CR (acos64SqCRF fm acc) := by
  refine ⟨fun x hx hx1 => ?_, acos64SqCRF_nan fm acc⟩
  unfold acos64SqCRF; rw [sp64_absW]
  split_ifs with h1 h2 h3 h4
  · have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
    rw [sp64_wa_ac, max_self] at this
    exact ⟨sp64_PI2h.1, (sq_acos_tiny_cr this).symm⟩
  · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hlo : 1 / 2 ^ 55 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_ac]; exact sp64_le (by norm_num) (by omega)
    have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 1 := by
      rw [← sp64_wa_one]; exact sp64_lt hn h1
    have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
    have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
    have hz := sqAcosCRF_ziv (fm := fm) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
      (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_lt hn h)
      (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h))
      (!decide ((bits64 x).toNat < 2 ^ 63))
    refine fk_sel (P := fun z => Fin64 z ∧ val z = Model.roundAt fmt (Real.arccos (val x))) hz
      (hacc x hx (by rw [hxa]; exact hlo) (by rw [hxa]; exact hhi)) (fun z fz vz => ⟨fz, ?_⟩)
    show val z = _
    rw [vz, va, sp64_val_sign hx hn, sp64_bits]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [decide_eq_true hs, ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]; rfl
    · rw [decide_eq_false hs, ite_eq_right_of_eq_false _ _ (eq_false hs), neg_one_mul]; rfl
  · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h4
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul,
      Real.arccos_one, roundAt_of_onGrid onGrid_zero]
    exact sp64_zero64
  · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h4
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4),
      neg_one_mul, Real.arccos_neg_one, fk_rn_PI]
    exact ⟨sp64_PIh.1, rfl⟩
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

private theorem sq_encl_succ {c n : Binary64} (fc : Fin64 c) (c0 : 0 < val c)
    (hn : n = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c + 1)) (fn : Fin64 n) {v : ℝ}
    (h1 : val c ≤ v) (h2 : v ≤ val n) : Encl c n v := by
  obtain ⟨-, hnext⟩ := next_spec fc c0
  refine ⟨.inr ⟨fc, h1⟩, .inr ⟨fn, h2⟩, fun z fz hl hg => ?_⟩
  rcases hl with hl | ⟨-, hl⟩
  · exact ninf_not_fin (hl ▸ fc)
  rcases hg with hg | ⟨-, hg⟩
  · exact pinf_not_fin (hg ▸ fn)
  have := (hnext z fz hl).2
  rw [← hn] at this
  exact absurd hg (not_lt.2 this)

private theorem sq_acos_tiny_encl {x : ℝ} (h : |x| ≤ 1 / 2 ^ 55) :
    Encl (d64 wPI2h) (d64 wPI2hU) (Real.arccos x) := by
  have h26 : |x| ≤ 1 / 2 ^ 26 := h.trans (by norm_num)
  have ht := sp64_asin_tiny h26
  have hs := sp64_asin_small h26
  have h2 := abs_sub_abs_le_abs_sub (Real.arcsin x) x
  rw [abs_sub_comm] at ht
  have hb : |Real.arcsin x| ≤ 1 / 2 ^ 55 * (1 + 1 / 2 ^ 51) := by linarith only [h2, ht, hs, h]
  have hb' := abs_le.1 hb
  obtain ⟨f1, -, -, -, -, h6⟩ := sp64_PI2_ok
  have h6' := abs_le.1 h6
  have vh := sp64_PI2h.2; have vl := sp64_PI2l.2
  have hU := of_decodes (w := wPI2hU) (q := 7074237752028441 / 2 ^ 52) (by decide +kernel)
  have vn : val (d64 wPI2hU) = 7074237752028441 / 2 ^ 52 := by rw [hU.2]; push_cast; ring
  have hn : d64 wPI2hU = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits (d64 wPI2h) + 1) := by
    rw [d64, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; unfold wPI2h; norm_num)]; rfl
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  refine sq_encl_succ f1 (by rw [vh]; norm_num) hn hU.1 ?_ ?_
  · rw [vl] at h6'; rw [vh] at h6' ⊢; linarith only [h6'.2, hb'.2]
  · rw [vl] at h6'; rw [vh] at h6'; rw [vn]; linarith only [h6'.1, hb'.1]

private theorem sq_acos_m1_encl : Encl (d64 wPIh) (d64 wPIhU) Real.pi := by
  obtain ⟨f1, -, -, -, -, h6⟩ := sp64_PI_ok
  have h6' := abs_le.1 h6
  have vh := sp64_PIh.2; have vl := sp64_PIl.2
  have hU := of_decodes (w := wPIhU) (q := 7074237752028441 / 2 ^ 51) (by decide +kernel)
  have vn : val (d64 wPIhU) = 7074237752028441 / 2 ^ 51 := by rw [hU.2]; push_cast; ring
  have hn : d64 wPIhU = ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits (d64 wPIh) + 1) := by
    rw [d64, ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; unfold wPIh; norm_num)]; rfl
  refine sq_encl_succ f1 (by rw [vh]; norm_num) hn hU.1 ?_ ?_
  · rw [vl] at h6'; rw [vh] at h6' ⊢; linarith only [h6'.2]
  · rw [vl] at h6'; rw [vh] at h6'; rw [vn]; linarith only [h6'.1]

private theorem sq_arccos_ge {t : ℝ} (ht : t ≤ 1 - 1 / 2 ^ 53) : 1 / 2 ^ 27 ≤ Real.arccos t := by
  by_contra h; rw [not_le] at h
  have h0 := Real.arccos_nonneg t
  rcases lt_or_ge t (-1) with hn | hn
  · rw [Real.arccos_of_le_neg_one hn.le] at h; linarith only [h, Real.pi_gt_three]
  · have hc := Real.one_sub_sq_div_two_le_cos (x := Real.arccos t)
    rw [Real.cos_arccos hn (by linarith only [ht])] at hc
    have hsq : Real.arccos t ^ 2 ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := by
      rw [sq]; exact mul_le_mul h.le h.le h0 (by norm_num)
    linarith only [hc, hsq, ht]

/-- **`acos_in` on the square-root fast path encloses `acos x`**. -/
theorem acos64SqInF_spec {fm : Bool} {acc : BitVec 64 → Binary64}
    (hacc : Acos64InAccSpec acc) : AcosSpec64In (acos64SqInF fm acc) := by
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · unfold acos64SqInF; rw [sp64_absW]
    split_ifs with h1 h2 h3 h4
    · have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
      rw [sp64_wa_ac, max_self] at this
      refine acos_strict hx (sq_acos_tiny_encl this) ⟨hx1, fun h => ?_⟩
      rw [h, abs_one] at this; exact absurd this (by norm_num)
    · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
          ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
      have hlo : 1 / 2 ^ 55 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
        rw [← sp64_wa_ac]; exact sp64_le (by norm_num) (by omega)
      have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 1 := by
        rw [← sp64_wa_one]; exact sp64_lt hn h1
      have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
      have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
      have hz := sqAcosCRF_ziv (fm := fm) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
        (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_lt hn h)
        (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h))
        (!decide ((bits64 x).toNat < 2 ^ 63))
      have hYx : (if (!decide ((bits64 x).toNat < 2 ^ 63)) then
          -val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))
          else val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) = val x := by
        rw [va, sp64_val_sign hx hn, sp64_bits]
        by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
        · rw [decide_eq_true hs, ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]; rfl
        · rw [decide_eq_false hs, ite_eq_right_of_eq_false _ _ (eq_false hs), neg_one_mul]; rfl
      rw [hYx] at hz
      have hlo' : 1 / 2 ^ 55 ≤ |val x| := by rw [hxa]; exact hlo
      have hhi' : |val x| < 1 := by rw [hxa]; exact hhi
      obtain ⟨-, -, hle⟩ := arc_word_sin hx hlo' hhi'
      have hA0 := sq_arccos_ge (le_trans (le_abs_self _) hle)
      have hA := Real.arccos_nonneg (val x)
      have hAp := Real.arccos_le_pi (val x)
      unfold acos64SqInMainF; rw [sp64_absW]
      refine acos_strict hx ?_ ⟨hx1, fun h => by rw [h, abs_one] at hhi'; exact lt_irrefl _ hhi'⟩
      exact arc64InSel_encl hz (by rw [abs_of_nonneg hA]; linarith only [hA0])
        (by rw [abs_of_nonneg hA]; linarith only [hAp, Real.pi_le_four]) (hacc x hx hlo' hhi').2
    · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
      rw [sp64_bits] at h4
      rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul,
        Real.arccos_one]
      obtain ⟨f0, v0⟩ := sp64_zero64; rw [← v0]; exact enclX_self f0
    · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
      rw [sp64_bits] at h4
      have hv : val x = -1 := by
        rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4), neg_one_mul]
      refine acos_strict hx ?_ ⟨hx1, by rw [hv]; norm_num⟩
      rw [hv, Real.arccos_neg_one]; exact sq_acos_m1_encl
    · exfalso
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)
  · unfold acos64SqInF; rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
    have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩

private theorem sq_asin_tiny_encl {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) (h : |val x| ≤ 1 / 2 ^ 26) :
    EnclX (endsSF x (bits64 x)).1 (endsSF x (bits64 x)).2 (Real.arcsin (val x)) := by
  have hr := fk_rn_tiny (onGrid_val hx) h0 (fk_asin_small h)
  have h' := abs_le.1 h
  have hp : 0 < val x → 0 < Real.arcsin (val x) - val x := fun hp =>
    sub_pos.2 (Mathri.Real.arcsin_tiny hp (by linarith only [h'.2])).1
  have hn : val x < 0 → Real.arcsin (val x) - val x < 0 := fun hn => by
    have := sub_pos.2 (Mathri.Real.arcsin_tiny (neg_pos.2 hn) (by linarith only [h'.1])).1
    rw [Real.arcsin_neg] at this; linarith only [this]
  have hne : Real.arcsin (val x) - val x ≠ 0 := by
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · exact ne_of_lt (hn h1)
    · exact ne_of_gt (hp h1)
  have gap := gap_of_near (nearest_of_rn hr.symm) (h := Real.arcsin (val x))
    (by rw [sub_self, abs_zero]; exact abs_pos.2 hne)
  exact enclX_ends ⟨hx, h0, gap, signW_of_val hx h0 hp hn, arcsin_ne_tiny hx h0 h⟩

/-- **`asin_in` on the square-root fast path encloses `asin x`**. -/
theorem asin64SqInF_spec {fm : Bool} {acc : BitVec 64 → Binary64}
    (hacc : Asin64InAccSpec acc) : AsinSpec64In (asin64SqInF fm acc) := by
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold asin64SqInF; rw [sp64_absW]
    split_ifs with h1 h2 h3 h4
    · have hs := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
      rw [sp64_wa_as, max_eq_left (by norm_num)] at hs
      by_cases h0 : val x = 0
      · rw [endsSF_zero_val x hx h0, h0, Real.arcsin_zero, ← h0]; exact enclX_self hx
      · exact sq_asin_tiny_encl hx h0 hs
    · have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
          ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
      have hlo : 1 / 2 ^ 26 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
        rw [← sp64_wa_as]; exact sp64_le (by norm_num) (by omega)
      have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 1 := by
        rw [← sp64_wa_one]; exact sp64_lt hn h1
      have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
      have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
      have hz := sqAsinCRF_ziv (fm := fm) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
        (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_lt hn h)
        (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h))
      rw [va] at hz
      have hz' := zivIn_sgn hz x
      rw [arc_sgn_odd Real.arcsin_neg hx hn] at hz'
      have hlo' : 1 / 2 ^ 26 ≤ |val x| := by rw [hxa]; exact hlo
      have hhi' : |val x| < 1 := by rw [hxa]; exact hhi
      have hA0 : |val x| ≤ |Real.arcsin (val x)| := by
        have e := Real.sin_arcsin (x := val x) (by linarith only [(abs_le.1 hhi'.le).1])
          (by linarith only [(abs_le.1 hhi'.le).2])
        have := Real.abs_sin_le_abs (x := Real.arcsin (val x))
        rwa [e] at this
      have hA1 : |Real.arcsin (val x)| ≤ 2 := by
        rw [abs_le]
        constructor <;> linarith only [Real.neg_pi_div_two_le_arcsin (val x),
          Real.arcsin_le_pi_div_two (val x), Real.pi_le_four]
      unfold asin64SqInMainF; rw [sp64_absW]
      exact asin_strict hx (arc64InSel_encl hz' (le_trans (by norm_num)
        (hlo'.trans hA0)) (hA1.trans (by norm_num)) (hacc x hx hlo' hhi').2)
        (fun e => by rw [e, abs_zero] at hlo'; exact absurd hlo' (by norm_num)) hx1
    · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
      obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
      refine asin_strict hx ?_ (fun e => by rw [e, abs_zero, he, sp64_wa_one] at hxa; norm_num at hxa) hx1
      rw [sp64_bits] at h4
      rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul,
        Real.arcsin_one]
      exact pi2_encl (by linarith only) le_rfl
    · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
      obtain ⟨-, -, -, hxa⟩ := sp64_abs hx hn
      refine asin_strict hx ?_ (fun e => by rw [e, abs_zero, he, sp64_wa_one] at hxa; norm_num at hxa) hx1
      rw [sp64_bits] at h4
      rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4),
        neg_one_mul, Real.arcsin_neg, Real.arcsin_one]
      refine pi2_encl_neg ?_; rw [neg_neg]; exact pi2_encl (by linarith only) le_rfl
    · exfalso
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)
  · unfold asin64SqInF; rw [sp64_absW]
    have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
    have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
    rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩
  · have h := sp64_zero hx h0
    unfold asin64SqInF; rw [sp64_absW, h]; norm_num
    exact endsSF_zero_val x hx h0

end Mathri.Atan
