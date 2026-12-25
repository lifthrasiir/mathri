/-
`mathri_log_ndtrf_p0` (`Mathri.LogNdtr.lnFn`) keeps its promise in round-to-nearest, for any binary64
`erfc`, `log(1 + ·)` and `log` within 1, 1 and 2 ulp: the binary64 `y` that is rounded is within
`2^-26·|log Φ(x)|` of `log Φ(x)` (`near_spec`, `far_spec`; the kernels are far closer, `2^-33` and
`2^-31`), which makes `rnd(y)` faithful.
-/
module

public import Mathri.LogNdtr.F32.P0.Fn
public import Mathri.LogNdtr.Real
public import Mathri.Erfc.Spec
public import Mathri.Log.Spec
public import Mathri.Log1p.Spec
import Mathri.Erf.F32.Poly
import Mathri.F64.ModeDiv
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F32.Decode
import FloatLib.Tactic.FloatDecide
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.LogNdtr

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.F32 (inf32 ninf32 zero32)
open FloatLib.Floats.Formats.Flocq (bpow bpow_binaryRadix)

set_option exponentiation.threshold 2000

private theorem h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
private theorem hu : u = 1 / 2 ^ 53 := by norm_num [u]

/-- An ulp in the normal range. -/
private theorem ulp_rel {v : ℝ} (hv : 1 / 2 ^ 1000 ≤ |v|) : F64.ulp v ≤ 1 / 2 ^ 52 * |v| := by
  have hmin : Model.minNormalAt F64.fmt = (2 : ℝ) ^ (-1022 : ℤ) := by
    rw [Model.minNormalAt, bpow_binaryRadix]; rfl
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| := by
    refine le_trans ?_ hv
    rw [zpow_neg, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 by norm_cast]; norm_num
  have h := Model.ulpAt_le_of_minNormalAt_le F64.fmt (x := v) (hmin ▸ h0)
  rw [bpow_binaryRadix, F64.fmt_frac] at h
  refine h.trans (le_of_eq ?_)
  norm_num

/-! ## The constants -/

private theorem cC : Fin64 (f64w wC) ∧ |val (f64w wC) - 1 / √2| ≤ 1 / 2 ^ 53 * (1 / √2) := by
  obtain ⟨f, v⟩ := of_decodes (w := wC) (q := 6369051672525773 / 2 ^ 53) (by decide +kernel)
  have v' : val (f64w wC) = 6369051672525773 / 2 ^ 53 := by unfold f64w; rw [v]; push_cast; ring
  refine ⟨f, ?_⟩
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hs : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : 1 / √2 = √2 / 2 := by field_simp; nlinarith only [hs]
  have hl : 6369051672525772 / 2 ^ 52 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hh : √2 ≤ 6369051672525774 / 2 ^ 52 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hl2 : 12738103345051545 / 2 ^ 53 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hh2 : √2 ≤ 12738103345051546 / 2 ^ 53 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [v', e, abs_le]
  norm_num at hl2 hh2 hl hh ⊢
  constructor <;> linarith only [hl2, hh2, hl, hh]

private theorem cC' : Fin64 (f64w wC') ∧
    |val (f64w wC') - (√(2 * Real.pi))⁻¹| ≤ 1 / 2 ^ 45 * (√(2 * Real.pi))⁻¹ := by
  obtain ⟨f, v⟩ := of_decodes (w := wC') (q := 7186705221432913 / 2 ^ 54) (by decide +kernel)
  have v' : val (f64w wC') = 7186705221432913 / 2 ^ 54 := by
    unfold f64w; rw [v]; push_cast; ring
  refine ⟨f, ?_⟩
  set r := √(2 * Real.pi) with hr
  have h0 : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hp1 := Real.pi_gt_d20
  have hp2 := Real.pi_lt_d20
  have hl : 2.506628274631000 ≤ r := by
    apply Real.le_sqrt_of_sq_le; norm_num at hp1 ⊢; linarith only [hp1]
  have hh : r ≤ 2.506628274631001 := by
    rw [hr, Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; norm_num at hp2 ⊢; linarith only [hp2]
  have e : val (f64w wC') - r⁻¹ = (val (f64w wC') * r - 1) * r⁻¹ := by field_simp
  rw [e, abs_mul, abs_of_pos (inv_pos.2 h0)]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 h0).le
  rw [v', abs_le]
  norm_num at hl hh ⊢
  constructor <;> linarith only [hl, hh]

private theorem cHalf : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩
private theorem cOne : Fin64 (f64w wOne) ∧ val (f64w wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩
private theorem cThree : Fin64 (f64w wThree) ∧ val (f64w wThree) = 3 := by
  obtain ⟨f, v⟩ := of_decodes (w := wThree) (q := 3) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩

/-! ## The tail -/

/-- A nonzero finite binary32 is at least `2^-149` in magnitude. -/
private theorem abs_ge_min {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| := by
  obtain ⟨mm, ee, he, -, hee⟩ := F32.onGrid_val hx
  have hm : mm ≠ 0 := by rintro rfl; rw [he] at h0; simp at h0
  have h1 : (1 : ℝ) ≤ |(mm : ℝ)| := by exact_mod_cast Int.one_le_abs hm
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ ee := zpow_le_zpow_right₀ (by norm_num) hee
  rw [he, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ ee)]
  calc (1 : ℝ) / 2 ^ 149 = 1 * 2 ^ (-149 : ℤ) := by norm_num
    _ ≤ _ := mul_le_mul h1 h2 (by positivity) (abs_nonneg _)

/-- **`w`** within `2^-35` of `W = erfc(a/√2)/2`, relatively, for a binary32 `0 ≤ a ≤ 31`. -/
theorem tail_spec {E : Binary64 → Binary64} (hE : Mathri.Erfc.ErfcSpec64 E 0) {a : Binary32}
    (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a) (h31 : F32.val a ≤ 31) :
    Fin64 (tailM E (extM .nearest a)) ∧
      |val (tailM E (extM .nearest a)) - erfc (F32.val a / √2) / 2| ≤
        1 / 2 ^ 35 * (erfc (F32.val a / √2) / 2) ∧
      1 / 2 ^ 721 ≤ erfc (F32.val a / √2) / 2 ∧ erfc (F32.val a / √2) / 2 ≤ 1 / 2 := by
  obtain ⟨zf, zv⟩ := extM_spec .nearest ha
  obtain ⟨cf, ce⟩ := cC
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have h21 : 1.41 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hI : 0 < 1 / √2 := by positivity
  have hI1 : 1 / √2 ≤ 1 := by rw [div_le_one h2]; linarith only [h21]
  set A := F32.val a with hA
  set T := A / √2 with hT
  have eT : T = A * (1 / √2) := by rw [hT]; ring
  have hT0 : 0 ≤ T := div_nonneg h0 h2.le
  have hT22 : T ≤ 22 := by rw [hT, div_le_iff₀ h2]; linarith only [h21, h31]
  obtain ⟨c1, c2⟩ := abs_le.1 ce
  have hC0 : 1 / 2 * (1 / √2) ≤ val (f64w wC) := by linarith only [c1, hI]
  have hC1 : val (f64w wC) ≤ 2 := by linarith only [c2, hI1]
  have hCp : 0 < val (f64w wC) := by linarith only [hC0, hI]
  have hz : 0 ≤ A * val (f64w wC) := mul_nonneg h0 hCp.le
  have hz62 : A * val (f64w wC) ≤ 62 := by
    have := mul_le_mul h31 hC1 hCp.le (by norm_num); linarith only [this]
  obtain ⟨tf, tv⟩ := mulM_spec .nearest zf cf (by
    rw [zv, abs_of_nonneg hz, h1023]; exact hz62.trans (by norm_num))
  rw [zv] at tv
  set t := mul64M .nearest (extM .nearest a) (f64w wC) with htd
  have hCT : |A * val (f64w wC) - T| ≤ 1 / 2 ^ 53 * T := by
    rw [eT, ← mul_sub, abs_mul, abs_of_nonneg h0]
    have := mul_le_mul_of_nonneg_left ce h0
    linarith only [this]
  have ht : 0 ≤ val t ∧ |val t - T| ≤ 1 / 2 ^ 51 * T := by
    have tv' : val t = Model.roundAt F64.fmt (A * val (f64w wC)) .nearest := tv
    rcases h0.eq_or_lt with h | h
    · have hT' : T = 0 := by rw [eT, ← h, zero_mul]
      rw [tv', ← h, zero_mul, roundAtM_of_onGrid .nearest onGrid_zero, hT']
      simp
    · have hmin := abs_ge_min ha h.ne'
      rw [← hA, abs_of_pos h] at hmin
      have hlow : (2 : ℝ) ^ (-1022 : ℤ) ≤ |A * val (f64w wC)| := by
        rw [abs_of_nonneg hz]
        have hq : 1 / 4 ≤ val (f64w wC) := by
          have : 1 / 2 ≤ 1 / √2 := by
            apply one_div_le_one_div_of_le h2
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          linarith only [this, hC0]
        have := mul_le_mul hmin hq (by norm_num) h.le
        refine le_trans ?_ this
        rw [zpow_neg, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 by norm_cast]; norm_num
      have hr := roundAtM_relErr .nearest hlow
      rw [← tv', hu, abs_of_nonneg hz] at hr
      have hTp : 0 < T := div_pos h h2
      have h3 := abs_sub_le (val t) (A * val (f64w wC)) T
      have h4 := (abs_le.1 hCT).2
      have h5 : |val t - T| ≤ 1 / 2 ^ 51 * T := by linarith only [h3, h4, hr, hCT, hTp]
      refine ⟨?_, h5⟩
      have := (abs_le.1 h5).1
      linarith only [this, hTp]
  obtain ⟨ht0, htT⟩ := ht
  have hrel := erfc_rel hT0 hT22 ht0 htT
  have hW := erfc_ge hT0 hT22
  have hW1 : erfc T ≤ 1 := by
    unfold erfc; have := erf_zero ▸ strictMono_erf.monotone hT0; linarith only [this]
  have hWp := erfc_pos T
  obtain ⟨r1, r2⟩ := abs_le.1 hrel
  obtain ⟨ef, ee⟩ := hE.1 t tf
  rw [zpow_zero, one_mul] at ee
  have hetlo : 1 / 2 * erfc T ≤ erfc (val t) := by linarith only [r1, hWp]
  have hul := ulp_rel (v := erfc (val t)) (by
    rw [abs_of_pos (erfc_pos _)]
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 * (1 / 2 ^ 720) := by norm_num
    linarith only [this, hW, hetlo])
  rw [abs_of_pos (erfc_pos _)] at hul
  have hEe : |val (E t) - erfc T| ≤ 1.01 / 2 ^ 36 * erfc T := by
    have := abs_sub_le (val (E t)) (erfc (val t)) (erfc T)
    norm_num at this hul r2 hrel ee ⊢
    linarith only [this, hrel, ee, hul, r2, hWp]
  obtain ⟨hf, hv⟩ := cHalf
  have hEb : |val (E t)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (E t)) (erfc T)
    rw [abs_of_pos hWp] at this
    norm_num at this hEe
    linarith only [this, hEe, hW1, hWp]
  obtain ⟨wf, we⟩ := mulM_err (m := .nearest) ef hf (by
    rw [hv, abs_mul, h1023, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (1 : ℝ) ≤ 2 ^ 1023 := by norm_num
    linarith only [this, hEb])
  rw [hv, hu] at we
  have hη : 2 * η ≤ 1 / 2 ^ 100 * erfc T := by
    have : 2 * η ≤ 1 / 2 ^ 100 * (1 / 2 ^ 720) := by norm_num [η]
    linarith only [this, hW]
  refine ⟨wf, ?_, by linarith only [hW, show (1 : ℝ) / 2 ^ 721 = 1 / 2 ^ 720 / 2 by norm_num],
    by linarith only [hW1]⟩
  have h6 : |val (E t) * (1 / 2)| ≤ erfc T := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have := abs_sub_abs_le_abs_sub (val (E t)) (erfc T)
    rw [abs_of_pos hWp] at this
    norm_num at this hEe ⊢
    linarith only [this, hEe, hWp]
  have h7 : |val (E t) * (1 / 2) - erfc T / 2| ≤ 1.01 / 2 ^ 36 * (erfc T / 2) := by
    rw [show val (E t) * (1 / 2) - erfc T / 2 = (val (E t) - erfc T) * (1 / 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [hEe]
  have h8 := abs_sub_le (val (tailM E (extM .nearest a))) (val (E t) * (1 / 2)) (erfc T / 2)
  unfold tailM at h8 ⊢
  norm_num at we h6 h7 h8 hη ⊢
  linarith only [h8, we, h6, h7, hη, hWp]

/-- The value of `log Φ` near `0` on either side. -/
theorem logNdtrR_neg (a : ℝ) : logNdtrR (-a) = Real.log (erfc (a / √2) / 2) := by
  unfold logNdtrR; rw [ndtrR_eq, neg_neg]

theorem logNdtrR_pos (a : ℝ) : logNdtrR a = Real.log (1 - erfc (a / √2) / 2) := by
  unfold logNdtrR; rw [ndtrR_eq, neg_div]
  congr 1
  unfold erfc; rw [erf_neg]; ring

/-- What the last rounding needs of the binary64 `y` for `F = log Φ(x)`. -/
def NearF (y : Binary64) (F : ℝ) : Prop :=
  Fin64 y ∧ |val y - F| ≤ 1 / 2 ^ 26 * |F| ∧ |val y| ≤ F32.maxR ∧ -2 ^ 128 < F

private theorem maxR_big : (2 : ℝ) ^ 20 ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num

private theorem log_small {W : ℝ} (hW : 1 / 2 ^ 721 ≤ W) (hW2 : W ≤ 1 / 2) :
    |Real.log W| ≤ 721 := by
  have h0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have h1 : Real.log W ≤ 0 := Real.log_nonpos h0.le (by linarith only [hW2])
  have h2 := Real.log_le_log (by positivity) hW
  rw [one_div, Real.log_inv, Real.log_pow] at h2
  have h3 := Real.log_two_lt_d9
  rw [abs_of_nonpos h1]
  push_cast at h2
  norm_num at h3
  linarith only [h2, h3]

/-- **`x < 0`, `|x| ≤ 31`.** -/
theorem near_neg {E L : Binary64 → Binary64} (hE : Mathri.Erfc.ErfcSpec64 E 0)
    (hL : Mathri.Log.LogSpec64 L 1) {a : Binary32}
    (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a) (h31 : F32.val a ≤ 31) :
    NearF (L (tailM E (extM .nearest a))) (logNdtrR (-F32.val a)) := by
  obtain ⟨wf, we, hW, hW2⟩ := tail_spec hE ha h0 h31
  rw [logNdtrR_neg]
  set W := erfc (F32.val a / √2) / 2
  set w := tailM E (extM .nearest a)
  have hWp : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hwp : 0 < val w := by have := (abs_le.1 we).1; linarith only [this, hWp]
  obtain ⟨g1, g2⟩ := log_rel hWp hW2 (by norm_num) we
  obtain ⟨lf, le⟩ := hL.1 w wf hwp
  have hs := log_small hW hW2
  have hw1 : |Real.log (val w)| ≤ 2 * |Real.log W| := by
    have := abs_sub_abs_le_abs_sub (Real.log (val w)) (Real.log W)
    linarith only [this, g1, abs_nonneg (Real.log W)]
  have hw2 : 1 / 4 ≤ |Real.log (val w)| := by
    have := abs_sub_abs_le_abs_sub (Real.log W) (Real.log (val w))
    rw [abs_sub_comm] at this
    linarith only [this, g1, g2]
  have hul := ulp_rel (v := Real.log (val w)) (le_trans (by norm_num) hw2)
  rw [zpow_one] at le
  have h3 := abs_sub_le (val (L w)) (Real.log (val w)) (Real.log W)
  have h4 : |val (L w) - Real.log W| ≤ 1 / 2 ^ 26 * |Real.log W| := by
    linarith only [h3, le, hul, hw1, g1, abs_nonneg (Real.log W)]
  refine ⟨lf, h4, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (L w)) (Real.log W)
    have := maxR_big
    linarith
  · have := neg_abs_le (Real.log W)
    have h5 : (721 : ℝ) < 2 ^ 128 := by norm_num
    linarith only [this, hs, h5]

/-- **`0 ≤ x ≤ 31`.** -/
theorem near_pos {E L1 : Binary64 → Binary64} (hE : Mathri.Erfc.ErfcSpec64 E 0)
    (hL1 : Mathri.Log1p.Log1pSpec64 L1 0) {a : Binary32}
    (ha : F32.Fin32 a) (h0 : 0 ≤ F32.val a) (h31 : F32.val a ≤ 31) :
    NearF (L1 (-(tailM E (extM .nearest a)))) (logNdtrR (F32.val a)) := by
  obtain ⟨wf, we, hW, hW2⟩ := tail_spec hE ha h0 h31
  rw [logNdtrR_pos]
  set W := erfc (F32.val a / √2) / 2
  set w := tailM E (extM .nearest a)
  have hWp : 0 < W := lt_of_lt_of_le (by positivity) hW
  have hwu : val w ≤ 3 / 4 := by have := (abs_le.1 we).2; linarith only [this, hWp, hW2]
  obtain ⟨g1, g2, g3⟩ := log1p_rel hWp hW2 (by norm_num) we
  have nf := neg_fin wf
  have nv := val_neg wf
  obtain ⟨lf, le⟩ := hL1.1 (-w) nf (by rw [nv]; linarith only [hwu])
  rw [nv, zpow_zero, one_mul] at le
  set F := Real.log (1 - W)
  have hw1 : |Real.log (1 + -val w)| ≤ 2 * |F| := by
    have := abs_sub_abs_le_abs_sub (Real.log (1 + -val w)) F
    linarith only [this, g1, abs_nonneg F]
  have hw2 : 1 / 2 * |F| ≤ |Real.log (1 + -val w)| := by
    have := abs_sub_abs_le_abs_sub F (Real.log (1 + -val w))
    rw [abs_sub_comm] at this
    linarith only [this, g1, abs_nonneg F]
  have hul := ulp_rel (v := Real.log (1 + -val w)) (by
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 * (1 / 2 ^ 721) := by norm_num
    linarith only [this, hw2, g2, hW])
  have h3 := abs_sub_le (val (L1 (-w))) (Real.log (1 + -val w)) F
  have h4 : |val (L1 (-w)) - F| ≤ 1 / 2 ^ 26 * |F| := by
    linarith only [h3, le, hul, hw1, g1, abs_nonneg F]
  refine ⟨lf, h4, ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (L1 (-w))) F
    have := maxR_big
    linarith
  · have := neg_abs_le F
    have h5 : (1 : ℝ) < 2 ^ 128 := by norm_num
    linarith only [this, g3, hW2, h5]

/-! ## Far below zero -/

/-- `|log Q| ≤ 100` for `Q` in `[2^-70, 1]`. -/
private theorem log_mid {Q : ℝ} (h1 : 1 / 2 ^ 70 ≤ Q) (h2 : Q ≤ 1) : |Real.log Q| ≤ 70 := by
  have h0 : 0 < Q := lt_of_lt_of_le (by positivity) h1
  have h3 : Real.log Q ≤ 0 := Real.log_nonpos h0.le h2
  have h4 := Real.log_le_log (by positivity) h1
  rw [one_div, Real.log_inv, Real.log_pow] at h4
  have h5 := Real.log_two_lt_d9
  rw [abs_of_nonpos h3]
  push_cast at h4; norm_num at h5
  linarith only [h4, h5]

/-- **`x ≤ -30`**, up to the last value in range. -/
theorem far_spec {L : Binary64 → Binary64} (hL : Mathri.Log.LogSpec64 L 1) {a : Binary32}
    (ha : F32.Fin32 a) (h30 : 30 ≤ F32.val a) (hhi : F32.val a ≤ 11863282 * 2 ^ 41) :
    NearF (farM L (extM .nearest a)) (logNdtrR (-F32.val a)) := by
  obtain ⟨zf, zv⟩ := extM_spec .nearest ha
  obtain ⟨onf, ov⟩ := cOne
  obtain ⟨tf, tv⟩ := cThree
  obtain ⟨hf, hv⟩ := cHalf
  obtain ⟨cf, ce⟩ := cC'
  have hfar := logNdtr_far h30
  set A := F32.val a with hA
  set z := extM .nearest a
  have hA0 : 0 < A := by linarith only [h30]
  have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  have hA65 : A ≤ 2 ^ 65 := hhi.trans (by norm_num)
  have hs1 : 900 ≤ A * A := by nlinarith only [h30]
  have hs2 : A * A ≤ (11863282 * 2 ^ 41) * (11863282 * 2 ^ 41) := mul_le_mul hhi hhi hA0.le (by positivity)
  have hs3 : A * A ≤ 2 ^ 130 := hs2.trans (by norm_num)
  -- s = A², exactly
  obtain ⟨sf, sv⟩ := mulM_exact (m := .nearest) zf zf
    (by rw [zv, abs_of_pos (by positivity), h1023]; exact hs3.trans (by norm_num))
    (by
      rw [zv]
      obtain ⟨mm, ee, he, hm, hee⟩ := F32.onGrid_val ha
      rw [← hA] at he
      rw [he]
      have e : (mm : ℝ) * 2 ^ ee * (mm * 2 ^ ee) = ((mm * mm : ℤ) : ℝ) * 2 ^ (ee + ee) := by
        rw [zpow_add₀ (by norm_num)]; push_cast; ring
      rw [e]
      refine onGrid_of_int _ _ ?_ (by omega)
      rw [abs_mul]
      have h0 : 0 ≤ |mm| := abs_nonneg _
      have : |mm| * |mm| < 2 ^ 24 * 2 ^ 24 := by nlinarith only [hm, h0]
      omega)
  rw [zv] at sv
  have sv' : val (mul64M .nearest z z) = A * A := sv
  set s := mul64M .nearest z z
  -- v = 1/s
  have hv0 : 0 < 1 / (A * A) := by positivity
  have hv1 : 1 / (A * A) ≤ 1 / 900 := one_div_le_one_div_of_le (by norm_num) hs1
  obtain ⟨vf, ve⟩ := divM_err .nearest onf sf (by rw [sv']; positivity) (by
    rw [ov, sv', abs_of_pos hv0, h1023]; exact hv1.trans (by norm_num))
  rw [ov, sv', abs_of_pos hv0, hu] at ve
  have ve' : |val (div64M .nearest (f64w wOne) s) - 1 / (A * A)| ≤ 1 / 2 ^ 55 := by
    refine ve.trans ?_
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [hv1, hη, this]
  set v := div64M .nearest (f64w wOne) s
  set V := 1 / (A * A) with hV
  obtain ⟨v1, v2⟩ := abs_le.1 ve'
  have hvb : |val v| ≤ 1 / 100 := by
    rw [abs_le]; constructor <;> linarith only [v1, v2, hv0, hv1]
  have big : ∀ q : ℝ, |q| ≤ 100 → |q| ≤ 2 ^ (1023 : ℤ) := fun q hq => by
    rw [h1023]; exact hq.trans (by norm_num)
  have hη' : 2 * η ≤ 1 / 2 ^ 100 := hη.trans (by norm_num)
  -- p = 3v
  obtain ⟨pf, pe⟩ := mulM_err (m := .nearest) vf tf (big _ (by
    rw [tv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith only [hvb]))
  rw [tv, hu, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at pe
  set p := mul64M .nearest v (f64w wThree)
  have pe' : |val p - 3 * val v| ≤ 1 / 2 ^ 55 := by
    rw [mul_comm 3]; linarith only [pe, hvb, hη']
  obtain ⟨b1, b2⟩ := abs_le.1 hvb
  obtain ⟨p1, p2⟩ := abs_le.1 pe'
  -- r = 1 - p
  obtain ⟨rf, re⟩ := subM_err (m := .nearest) onf pf (big _ (by
    rw [ov, abs_le]; constructor <;> linarith only [p1, p2, b1, b2]))
  rw [ov, hu] at re
  set r := sub64M .nearest (f64w wOne) p
  have r0 : |1 - val p| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [p1, p2, b1, b2]
  have re' : |val r - (1 - 3 * val v)| ≤ 1 / 2 ^ 50 := by
    have h := abs_sub_le (val r) (1 - val p) (1 - 3 * val v)
    rw [show 1 - val p - (1 - 3 * val v) = -(val p - 3 * val v) by ring, abs_neg] at h
    linarith only [h, re, r0, pe', hη']
  obtain ⟨r1, r2⟩ := abs_le.1 re'
  have rb : |val r| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [r1, r2, b1, b2]
  -- k = v·r
  have vr : |val v * val r| ≤ 1 / 50 := by
    rw [abs_mul]; have := mul_le_mul hvb rb (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨kf, ke⟩ := mulM_err (m := .nearest) vf rf (big _ (by linarith only [vr]))
  rw [hu] at ke
  set k := mul64M .nearest v r
  have ke' : |val k - val v * val r| ≤ 1 / 2 ^ 55 := by linarith only [ke, vr, hη']
  obtain ⟨k1, k2⟩ := abs_le.1 ke'
  obtain ⟨w1, w2⟩ := abs_le.1 vr
  -- g = 1 - k
  obtain ⟨gf, ge⟩ := subM_err (m := .nearest) onf kf (big _ (by
    rw [ov, abs_le]; constructor <;> linarith only [k1, k2, w1, w2]))
  rw [ov, hu] at ge
  set g := sub64M .nearest (f64w wOne) k
  have g0 : |1 - val k| ≤ 2 := by rw [abs_le]; constructor <;> linarith only [k1, k2, w1, w2]
  have hG : |val g - farG V| ≤ 1 / 2 ^ 48 := by
    have e1 : |val v * val r - val v * (1 - 3 * val v)| ≤ 1 / 2 ^ 50 := by
      rw [← mul_sub, abs_mul]
      have := mul_le_mul hvb re' (abs_nonneg _) (by norm_num)
      linarith only [this]
    have e2 : |val v * (1 - 3 * val v) - V * (1 - 3 * V)| ≤ 1 / 2 ^ 54 := by
      rw [show val v * (1 - 3 * val v) - V * (1 - 3 * V) =
        (val v - V) * (1 - 3 * (val v + V)) by ring, abs_mul]
      have : |1 - 3 * (val v + V)| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith only [b1, b2, hv0, hv1]
      have := mul_le_mul ve' this (abs_nonneg _) (by positivity)
      linarith only [this]
    have t1 := abs_sub_le (val g) (1 - val k) (farG V)
    have t2 : 1 - val k - farG V = -((val k - val v * val r) +
        (val v * val r - val v * (1 - 3 * val v)) +
        (val v * (1 - 3 * val v) - V * (1 - 3 * V))) := by unfold farG; ring
    have t3 := abs_add_le ((val k - val v * val r) + (val v * val r - val v * (1 - 3 * val v)))
      (val v * (1 - 3 * val v) - V * (1 - 3 * V))
    have t4 := abs_add_le (val k - val v * val r) (val v * val r - val v * (1 - 3 * val v))
    rw [t2, abs_neg] at t1
    linarith only [t1, t3, t4, e1, e2, ke', ge, g0, hη']
  have hG1 : 9 / 10 ≤ farG V := by
    unfold farG; have := sq_nonneg V; linarith only [this, hv1]
  have hG2 : farG V ≤ 1 := by
    unfold farG; have := mul_nonneg hv0.le (by linarith only [hv1] : 0 ≤ 1 - 3 * V)
    rw [pow_two]; linarith only [this]
  -- c = C'/a
  set K := (√(2 * Real.pi))⁻¹ with hK
  have hr0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hK0 : 1 / 3 ≤ K := by
    rw [hK, one_div]
    refine inv_anti₀ hr0 ?_
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith only [this]
  have hK1 : K ≤ 1 := by
    rw [hK]; refine inv_le_one_of_one_le₀ ?_
    rw [Real.one_le_sqrt]; linarith only [Real.pi_gt_three]
  obtain ⟨c1, c2⟩ := abs_le.1 ce
  have hC0 : 1 / 4 ≤ val (f64w wC') := by linarith only [c1, hK0]
  have hC1 : val (f64w wC') ≤ 2 := by linarith only [c2, hK1]
  have hCa : 0 < val (f64w wC') / A := div_pos (by linarith only [hC0]) hA0
  have hCa1 : val (f64w wC') / A ≤ 1 := by rw [div_le_one hA0]; linarith only [hC1, h30]
  obtain ⟨df, de⟩ := divM_relErr .nearest cf zf (by rw [zv]; exact hA0.ne')
    (by rw [zv, abs_of_pos hCa]
        calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 4 / 2 ^ 65 := by
              rw [zpow_neg, show (2 : ℝ) ^ (1022 : ℤ) = 2 ^ 1022 by norm_cast]; norm_num
          _ ≤ _ := div_le_div₀ (by linarith only [hC0]) hC0 hA0 hA65)
    (big _ (by rw [zv, abs_of_pos hCa]; linarith only [hCa1]))
  rw [zv, abs_of_pos hCa, hu] at de
  set d := div64M .nearest (f64w wC') z
  have hKa0 : 0 < K / A := div_pos (by linarith only [hK0]) hA0
  have hKa1 : K / A ≤ 1 := by rw [div_le_one hA0]; linarith only [hK1, h30]
  have hKalo : 1 / 2 ^ 67 ≤ K / A := by
    calc (1 : ℝ) / 2 ^ 67 ≤ 1 / 3 / 2 ^ 65 := by norm_num
      _ ≤ _ := div_le_div₀ (by linarith only [hK0]) hK0 hA0 hA65
  have hCK : |val (f64w wC') / A - K / A| ≤ 1 / 2 ^ 45 * (K / A) := by
    rw [← sub_div, abs_div, abs_of_pos hA0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ce hA0.le
  have hdK : |val d - K / A| ≤ 1 / 2 ^ 44 * (K / A) := by
    have h1 := abs_sub_le (val d) (val (f64w wC') / A) (K / A)
    have h2 := le_abs_self (val (f64w wC') / A - K / A)
    linarith only [h1, h2, de, hCK, hKa0]
  -- q = c·g
  set Q := K / A * farG V with hQ
  have hdb : |val d| ≤ 2 * (K / A) := by
    have := abs_sub_abs_le_abs_sub (val d) (K / A)
    rw [abs_of_pos hKa0] at this; linarith only [this, hdK, hKa0]
  have hgb : |val g| ≤ 2 := by
    obtain ⟨q1, q2⟩ := abs_le.1 hG
    rw [abs_le]; constructor <;> linarith only [q1, q2, hG1, hG2]
  have hdg : |val d * val g| ≤ 4 * (K / A) := by
    rw [abs_mul]; have := mul_le_mul hdb hgb (abs_nonneg _) (by linarith only [hKa0])
    linarith only [this]
  obtain ⟨qf, qe⟩ := mulM_err (m := .nearest) df gf (big _ (by linarith only [hdg, hKa1]))
  rw [hu] at qe
  set q := mul64M .nearest d g
  have hQlo : 9 / 10 * (K / A) ≤ Q := by
    rw [hQ, mul_comm (K / A)]; exact mul_le_mul_of_nonneg_right hG1 hKa0.le
  have hQ0 : 0 < Q := by linarith only [hQlo, hKa0]
  have hqQ : |val q - Q| ≤ 1 / 2 ^ 40 * Q := by
    have t1 := abs_sub_le (val q) (val d * val g) Q
    have t2 : |(val d - K / A) * val g| ≤ 1 / 2 ^ 44 * (K / A) * 2 := by
      rw [abs_mul]; exact mul_le_mul hdK hgb (abs_nonneg _) (by positivity)
    have t3 : |K / A * (val g - farG V)| ≤ K / A * (1 / 2 ^ 48) := by
      rw [abs_mul, abs_of_pos hKa0]; exact mul_le_mul_of_nonneg_left hG hKa0.le
    have t4 := abs_add_le ((val d - K / A) * val g) (K / A * (val g - farG V))
    rw [show (val d - K / A) * val g + K / A * (val g - farG V) = val d * val g - Q by
      rw [hQ]; ring] at t4
    have t5 : 2 * η ≤ 1 / 2 ^ 60 * (K / A) := by
      have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 67) := by norm_num
      linarith only [this, hη, hKalo]
    linarith only [t1, t2, t3, t4, t5, qe, hdg, hQlo, hKa0]
  have hqp : 0 < val q := by have := (abs_le.1 hqQ).1; linarith only [this, hQ0]
  have hQ1 : Q ≤ 1 := by
    have := mul_le_mul hKa1 hG2 (by linarith only [hG1]) zero_le_one
    rw [hQ]; linarith only [this]
  have hlQ := log_mid (Q := Q) (by
    have : (1 : ℝ) / 2 ^ 70 ≤ 9 / 10 * (1 / 2 ^ 67) := by norm_num
    linarith only [this, hQlo, hKalo]) hQ1
  have hlq := abs_log_sub_le hQ0 (by norm_num) hqQ
  -- l = log q
  obtain ⟨lf, le⟩ := hL.1 q qf hqp
  have hlqb : |Real.log (val q)| ≤ 71 := by
    have := abs_sub_abs_le_abs_sub (Real.log (val q)) (Real.log Q)
    linarith only [this, hlQ, hlq]
  have hul : F64.ulp (Real.log (val q)) ≤ 1 / 2 ^ 40 := by
    have hz : Real.log (val q) ≠ 0 := by
      have hK30 : K / A ≤ 1 / 30 := by
        rw [div_le_iff₀ hA0]; linarith only [hK1, h30]
      have hQ30 := mul_le_mul hK30 hG2 (by linarith only [hG1]) (by norm_num)
      have h1 := Real.log_le_sub_one_of_pos hqp
      have h2 := (abs_le.1 hqQ).2
      have h3 : 1 / 2 ^ 40 * Q ≤ 1 / 2 * Q := mul_le_mul_of_nonneg_right (by norm_num) hQ0.le
      have : Real.log (val q) < 0 := by
        rw [← hQ] at hQ30; linarith only [h1, h2, h3, hQ30]
      exact this.ne
    have h := ulp_le_of_lt (E := 7) hz (by norm_num) (by
      refine lt_of_le_of_lt hlqb ?_; norm_num)
    exact h.trans (by norm_num)
  rw [zpow_one] at le
  set l := L q
  have hlb : |val l| ≤ 72 := by
    have := abs_sub_abs_le_abs_sub (val l) (Real.log (val q))
    linarith only [this, le, hul, hlqb]
  -- h = s/2, exactly
  have hhalf : A * A * (1 / 2) ≤ 2 ^ 130 := by linarith only [hs3, hs1]
  obtain ⟨xf, xv⟩ := mulM_err (m := .nearest) sf hf (by
    rw [sv', hv, abs_of_pos (by positivity), h1023]; exact hhalf.trans (by norm_num))
  rw [sv', hv, hu, abs_of_pos (by positivity : 0 < A * A * (1 / 2))] at xv
  set X := mul64M .nearest s (f64w wHalf)
  obtain ⟨x1, x2⟩ := abs_le.1 xv
  -- y = l - h
  obtain ⟨l1, l2⟩ := abs_le.1 hlb
  have hXb : |val l - val X| ≤ 2 * (A * A) := by
    rw [abs_le]; constructor <;> linarith only [l1, l2, x1, x2, hη', hs1]
  obtain ⟨yf, ye⟩ := subM_err (m := .nearest) lf xf (by
    rw [h1023]; refine hXb.trans ?_
    have : 2 * (2 : ℝ) ^ 130 ≤ 2 ^ 1023 := by norm_num
    linarith only [this, hs3])
  rw [hu] at ye
  set F := logNdtrR (-A)
  have hAA : 1 / A ^ 2 = V := by rw [hV, pow_two]
  rw [hAA, ← hQ, pow_two] at hfar
  obtain ⟨f1, f2⟩ := abs_le.1 hfar
  have hQn : Real.log Q ≤ 0 := Real.log_nonpos hQ0.le hQ1
  have hQl := (abs_le.1 hlQ).1
  norm_num at f1 f2
  have hF : A * A / 2 - 1 ≤ |F| := by
    rw [abs_of_nonpos (by linarith only [f2, hQn, hs1])]; linarith only [f2, hQn]
  have hFe : |val (sub64M .nearest l X) - F| ≤ 1 / 2 ^ 26 * |F| := by
    have t1 := abs_sub_le (val (sub64M .nearest l X)) (val l - val X) F
    have t2 := abs_sub_le (val l) (Real.log (val q)) (Real.log Q)
    have t3 : val l - val X - F = (val l - Real.log Q) - (val X - A * A * (1 / 2)) -
        (F - (-(A * A / 2) + Real.log Q)) := by ring
    have t4 := abs_sub ((val l - Real.log Q) - (val X - A * A * (1 / 2)))
        (F - (-(A * A / 2) + Real.log Q))
    have t5 := abs_sub (val l - Real.log Q) (val X - A * A * (1 / 2))
    rw [t3] at t1
    have : (2 : ℝ) * (1 / 2 ^ 40) ≤ 1 / 10 ^ 9 := by norm_num
    norm_num at hfar t1 t2 t4 t5 ye xv le hul hlq hXb hF hη' ⊢
    linarith only [t1, t2, t4, t5, ye, xv, le, hul, hlq, hfar, hXb, hF, hs1, hη']
  have hy2 : |val (sub64M .nearest l X)| ≤ F32.maxR := by
    have hm : F32.maxR = 16777215 * 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_cast
    have t1 := abs_sub_abs_le_abs_sub (val (sub64M .nearest l X)) (val l - val X)
    have t2 : |val l - val X| ≤ A * A * (1 / 2) * (1 + 1 / 2 ^ 52) + 100 := by
      rw [abs_le]; constructor <;> linarith only [l1, l2, x1, x2, hη', hs1]
    rw [hm]
    have hnum : (11863282 * 2 ^ 41) * (11863282 * 2 ^ 41) * (1 / 2) * (1 + 1 / 2 ^ 40) + 1000 ≤
        (16777215 * 2 ^ 104 : ℝ) := by norm_num
    have hs2' := mul_le_mul_of_nonneg_right hs2 (by positivity : (0 : ℝ) ≤ 1 / 2 * (1 + 1 / 2 ^ 40))
    linarith only [t1, t2, ye, hs2', hnum, hη', hs1, hXb]
  refine ⟨yf, hFe, hy2, ?_⟩
  have hnum : (11863282 * 2 ^ 41) * (11863282 * 2 ^ 41) * (1 / 2) + 1000 ≤ (2 ^ 128 : ℝ) := by norm_num
  linarith only [f1, hQl, hs2, hnum]

/-! ## The ends of the range -/

/-- **From `14.25` on**, `-2^-150 < log Φ(x) < 0`. -/
theorem top_real {x : ℝ} (hx : 57 / 4 ≤ x) : -(1 / 2 ^ 150) < logNdtrR x ∧ logNdtrR x < 0 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 (by norm_num)
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h22 : √2 ≤ 1.415 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [logNdtrR_pos]
  set T := x / √2 with hT
  have hT10 : 10 ≤ T := by rw [hT, le_div_iff₀ h2]; norm_num at h22 ⊢; linarith only [h22, hx]
  have hT0 : 0 < T := by linarith only [hT10]
  have hT2 : 3249 / 32 ≤ T ^ 2 := by
    rw [hT, div_pow, hsq]; nlinarith only [hx]
  have hpi : 1.77 ≤ √Real.pi := by
    rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]
    have := Real.pi_gt_d2; norm_num at this ⊢; linarith only [this]
  -- erfc T = e^(-T²)·erfcx T ≤ e^(-T²)/(10·1.77)
  have hX : erfcx T ≤ 1 / 17 := by
    have h := mul_erfcx_le hT0.le
    have h3 : 1 / √Real.pi ≤ 1 / 1.77 := one_div_le_one_div_of_le (by norm_num) hpi
    have h4 := mul_le_mul_of_nonneg_right hT10 (erfcx_pos T).le
    have h5 : (1 : ℝ) / 1.77 ≤ 10 / 17 := by norm_num
    linarith only [h, h3, h4, h5]
  have e2 : erfc T = Real.exp (-T ^ 2) * erfcx T := by
    unfold erfcx; rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h7 : (2.7182818 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith only [this]
  have hE : Real.exp (-T ^ 2) ≤ 1 / 2 ^ 146 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by positivity) ?_
    calc (2 : ℝ) ^ 146 ≤ 2.7182818 ^ 101 * (1 + 17 / 32) := by norm_num
      _ ≤ Real.exp 1 ^ 101 * Real.exp (17 / 32) := by
          refine mul_le_mul (pow_le_pow_left₀ (by norm_num) h7 _) ?_ (by norm_num) (by positivity)
          have := Real.add_one_le_exp (17 / 32 : ℝ); linarith only [this]
      _ = Real.exp (3249 / 32) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
      _ ≤ _ := Real.exp_le_exp.2 hT2
  have hW0 := erfc_pos T
  have hW : erfc T ≤ 1 / 2 ^ 150 := by
    rw [e2]
    have := mul_le_mul hE hX (erfcx_pos T).le (by positivity)
    refine this.trans (by norm_num)
  have hW2 : erfc T / 2 ≤ 1 / 2 := by
    have : (1 : ℝ) / 2 ^ 150 ≤ 1 := by norm_num
    linarith only [hW, this]
  have h1W : 0 < 1 - erfc T / 2 := by linarith only [hW2]
  constructor
  · have := Real.one_sub_inv_le_log_of_pos h1W
    have e : (1 - erfc T / 2)⁻¹ < 1 + erfc T := by
      rw [inv_lt_iff_one_lt_mul₀ h1W]
      have h9 : erfc T ≤ 1 / 2 := hW.trans (by norm_num)
      nlinarith only [hW0, h9]
    linarith only [this, e, hW]
  · exact Real.log_neg h1W (by linarith only [hW0])

/-- `log Φ(-a)` against `-a²/2` for `30 ≤ a`. -/
theorem far_bounds {a : ℝ} (ha : 30 ≤ a) (hhi : a ≤ 2 ^ 65) :
    -(a ^ 2 / 2) - 100 ≤ logNdtrR (-a) ∧ logNdtrR (-a) ≤ -(a ^ 2 / 2) := by
  have ha0 : 0 < a := by linarith only [ha]
  have h := logNdtr_far ha
  set v := 1 / a ^ 2 with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 900 := by
    rw [hv]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [ha])
  have hG1 : 9 / 10 ≤ farG v := by
    unfold farG; have := sq_nonneg v; linarith only [this, hv1]
  have hG2 : farG v ≤ 1 := by
    unfold farG; have := mul_nonneg hv0.le (by linarith only [hv1] : 0 ≤ 1 - 3 * v)
    rw [pow_two]; linarith only [this]
  have hr0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hK0 : 1 / 3 ≤ (√(2 * Real.pi))⁻¹ := by
    rw [one_div]
    refine inv_anti₀ hr0 ?_
    rw [Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_d2; norm_num at this ⊢; linarith only [this]
  have hK1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [Real.one_le_sqrt]; linarith only [Real.pi_gt_three]
  have hq0 : 0 < (√(2 * Real.pi))⁻¹ / a := by positivity
  have hq1 : (√(2 * Real.pi))⁻¹ / a ≤ 1 / 30 := by
    rw [div_le_iff₀ ha0]; linarith only [hK1, ha]
  have hq2 : 1 / 2 ^ 67 ≤ (√(2 * Real.pi))⁻¹ / a := by
    calc (1 : ℝ) / 2 ^ 67 ≤ 1 / 3 / 2 ^ 65 := by norm_num
      _ ≤ _ := div_le_div₀ (by linarith only [hK0]) hK0 ha0 hhi
  set q := (√(2 * Real.pi))⁻¹ / a * farG v with hq
  have hql : 1 / 2 ^ 70 ≤ q := by
    have := mul_le_mul hq2 hG1 (by norm_num) hq0.le
    refine le_trans ?_ this; norm_num
  have hqu : q ≤ 1 / 30 := by
    have := mul_le_mul hq1 hG2 (by linarith only [hG1]) (by norm_num); linarith only [this]
  have hqp : 0 < q := lt_of_lt_of_le (by positivity) hql
  have h70 := (abs_le.1 (log_mid hql (by linarith only [hqu]))).1
  have hneg : Real.log q ≤ -(1 / 2) := by
    have := Real.log_le_sub_one_of_pos hqp; linarith only [this, hqu]
  obtain ⟨h1, h3⟩ := abs_le.1 h
  norm_num at h1 h3
  constructor
  · linarith only [h1, h70]
  · linarith only [h3, hneg]

/-! ## The program -/

/-- The last rounding of a `y` near `F`. -/
theorem rnd_near {y : Binary64} {F : ℝ} (h : NearF y F) :
    F32.Fin32 (rndM .nearest y) ∧ |F32.val (rndM .nearest y) - F| ≤ F32.ulp F := by
  obtain ⟨yf, ye, ym, -⟩ := h
  obtain ⟨f, v⟩ := rnd_spec_max yf ym
  refine ⟨f, ?_⟩
  have hw : |F32.val (rndM .nearest y) - val y| ≤ |Model.roundAt F32.fmt (val y) - val y| := by
    have : F32.val (rndM .nearest y) = Model.roundAt F32.fmt (val y) := v
    rw [this]
  refine F32.faithful_of_le hw ((ye.trans ?_).trans (F32.half_ulp_rel F))
  have : (1 : ℝ) / 2 ^ 26 ≤ 2 ^ (-25 : ℤ) := by norm_num
  exact mul_le_mul_of_nonneg_right this (abs_nonneg F)

theorem wa_top : F32.wordAbs32 0x41640000 = 57 / 4 := by unfold F32.wordAbs32; norm_num
theorem wa_far : F32.wordAbs32 0x41f00000 = 30 := by unfold F32.wordAbs32; norm_num
theorem wa_last : F32.wordAbs32 0x5fb504f2 = 11863282 * 2 ^ 41 := by
  unfold F32.wordAbs32; norm_num
theorem wa_end : F32.wordAbs32 0x5fb504f3 = 11863283 * 2 ^ 41 := by
  unfold F32.wordAbs32; norm_num
theorem wa_out : F32.wordAbs32 0x5fb504f4 = 11863284 * 2 ^ 41 := by
  unfold F32.wordAbs32; norm_num

private theorem lt_w {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) {v : ℝ}
    (hv : F32.wordAbs32 c = v) (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ c) : |F32.val x| ≤ v := by
  have hcmp := F32.word_cmp32 hx hc
  rw [hv] at hcmp
  rcases h.lt_or_eq with h' | h'
  · exact (hcmp.1 h').le
  · exact (hcmp.2.1 h').le

private theorem ge_w {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c) {v : ℝ}
    (hv : F32.wordAbs32 c = v) (h : c ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) : v ≤ |F32.val x| := by
  have hcmp := F32.word_cmp32 hx hc
  rw [hv] at hcmp
  rcases h.lt_or_eq with h' | h'
  · exact (hcmp.2.2 h').le
  · exact (hcmp.2.1 h'.symm).ge

/-- `log Φ` is monotone enough: below `-0x1.6a09e8p+64` it is at most `-2^128`. -/
private theorem out_real {a : ℝ} (ha : 11863284 * 2 ^ 41 ≤ a) : logNdtrR (-a) ≤ -2 ^ 128 := by
  have h30 : 30 ≤ a := le_trans (by norm_num) ha
  have ha0 : 0 < a := by linarith only [h30]
  have h := logNdtr_far h30
  set v := 1 / a ^ 2 with hv
  have hv0 : 0 < v := by positivity
  have hv1 : v ≤ 1 / 900 := by
    rw [hv]; exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [h30])
  have hG1 : 9 / 10 ≤ farG v := by
    unfold farG; have := sq_nonneg v; linarith only [this, hv1]
  have hG2 : farG v ≤ 1 := by
    unfold farG; have := mul_nonneg hv0.le (by linarith only [hv1] : 0 ≤ 1 - 3 * v)
    rw [pow_two]; linarith only [this]
  have hr0 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hK1 : (√(2 * Real.pi))⁻¹ ≤ 1 := by
    refine inv_le_one_of_one_le₀ ?_
    rw [Real.one_le_sqrt]; linarith only [Real.pi_gt_three]
  have hq0 : 0 < (√(2 * Real.pi))⁻¹ / a := by positivity
  have hq1 : (√(2 * Real.pi))⁻¹ / a ≤ 1 / 30 := by
    rw [div_le_iff₀ ha0]; linarith only [hK1, h30]
  have hqp : 0 < (√(2 * Real.pi))⁻¹ / a * farG v := mul_pos hq0 (by linarith only [hG1])
  have hqu : (√(2 * Real.pi))⁻¹ / a * farG v ≤ 1 / 30 := by
    have := mul_le_mul hq1 hG2 (by linarith only [hG1]) (by norm_num); linarith only [this]
  have hneg := Real.log_le_sub_one_of_pos hqp
  have h3 := (abs_le.1 h).2
  have h6 : (1 : ℝ) / 10 ^ 7 ≤ 1 / 10 := by norm_num
  have h4 : (11863284 * 2 ^ 41) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  have h5 : (2 : ℝ) ^ 128 ≤ (11863284 * 2 ^ 41) ^ 2 / 2 := by norm_num
  linarith only [h3, hneg, hqu, h4, h5, h6]

/-- **Every finite input.** -/
theorem lnF_fin {E L1 L : Binary64 → Binary64} (hE : Mathri.Erfc.ErfcSpec64 E 0)
    (hL1 : Mathri.Log1p.Log1pSpec64 L1 0) (hL : Mathri.Log.LogSpec64 L 1) {x : Binary32}
    (hx : F32.Fin32 x) :
    (-2 ^ 128 < logNdtrR (F32.val x) → F32.Fin32 (lnF E L1 L x) ∧
      |F32.val (lnF E L1 L x) - logNdtrR (F32.val x)| ≤ F32.ulp (logNdtrR (F32.val x))) ∧
    (logNdtrR (F32.val x) ≤ -2 ^ 128 → lnF E L1 L x = ninf32) := by
  have hw := F32.bits32_lt x
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  have hab := F32.toNatBits_abs32 x
  obtain ⟨s1, s2, -, -⟩ := F32.val_word_sign x hx
  have hmask : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [F32.word_abs_toNat _ hw, BitVec.toNat_ofNat]; omega
  have hA : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 31) : Binary32) =
      ExecFloat.Binary.abs x := by
    rw [← hab, ExecFloat.Binary.ofNatBits_toNatBits]
  unfold lnF
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this)]
  -- a `y` near the value serves both claims
  have near : ∀ y : Binary64, NearF y (logNdtrR (F32.val x)) →
      (-2 ^ 128 < logNdtrR (F32.val x) → F32.Fin32 (rndM .nearest y) ∧
        |F32.val (rndM .nearest y) - logNdtrR (F32.val x)| ≤ F32.ulp (logNdtrR (F32.val x))) ∧
      (logNdtrR (F32.val x) ≤ -2 ^ 128 → rndM .nearest y = ninf32) := fun y hy =>
    ⟨fun _ => rnd_near hy, fun h => absurd hy.2.2.2 (not_lt.2 h)⟩
  unfold valF
  dsimp only
  rw [hmask, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 32), hA]
  by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left hp]
    have hx0 := s1 hp
    rw [abs_of_nonneg hx0] at hav
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wTop
    · rw [ite_eq_left ht]
      have hb := lt_w hx (by norm_num) wa_top ht.le
      rw [abs_of_nonneg hx0] at hb
      have h := near_pos hE hL1 haf (by rw [hav]; exact hx0) (by rw [hav]; linarith only [hb])
      rw [hav] at h
      exact near _ h
    · rw [ite_eq_right ht]
      unfold wTop at ht
      have hb := ge_w hx (by norm_num) wa_top (by omega)
      rw [abs_of_nonneg hx0] at hb
      obtain ⟨t1, t2⟩ := top_real hb
      have hz : rndM .nearest (f64w wNTiny) = ExecFloat.Binary.ofNatBits 0x80000000 := by
        float_decide [rndM, f64w, wNTiny]
      obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
      rw [hz]
      refine ⟨fun _ => ⟨zf, ?_⟩, fun h => ?_⟩
      · rw [zv, Rat.cast_zero, zero_sub, abs_neg, abs_of_neg t2]
        obtain ⟨c, hc, hcv, -, -⟩ := F32.ulp_spec (logNdtrR (F32.val x))
        have h1 : (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ c := zpow_le_zpow_right₀ (by norm_num) hc
        have h2 : (1 : ℝ) / 2 ^ 150 ≤ 2 ^ (-149 : ℤ) := by norm_num
        rw [hcv]
        calc -logNdtrR (F32.val x) ≤ 1 / 2 ^ 150 := by linarith only [t1]
          _ ≤ 2 ^ (-149 : ℤ) := h2
          _ ≤ 2 ^ c := h1
      · have h2 : (1 : ℝ) / 2 ^ 150 < 2 ^ 128 := by norm_num
        linarith only [t1, h, h2]
  · rw [ite_eq_right hp]
    have hx0 := s2 (by omega)
    rw [abs_of_nonpos hx0] at hav
    have hxe : F32.val x = -(-F32.val x) := (neg_neg _).symm
    by_cases hf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wFar
    · rw [ite_eq_left hf]
      have hb := lt_w hx (by norm_num) wa_far hf.le
      rw [abs_of_nonpos hx0] at hb
      have h := near_neg hE hL haf (by rw [hav]; linarith only [hx0])
        (by rw [hav]; linarith only [hb])
      rw [hav, neg_neg] at h
      exact near _ h
    · rw [ite_eq_right hf]
      unfold wFar at hf
      have hb := ge_w hx (by norm_num) wa_far (by omega)
      rw [abs_of_nonpos hx0] at hb
      by_cases he : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wEnd
      · rw [ite_eq_left he]
        unfold wEnd at he
        have hh := lt_w hx (by norm_num) wa_last (by omega)
        rw [abs_of_nonpos hx0] at hh
        have h := far_spec hL haf (by rw [hav]; exact hb) (by rw [hav]; exact hh)
        rw [hav, neg_neg] at h
        exact near _ h
      · rw [ite_eq_right he]
        unfold wEnd at he
        by_cases hq : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x5fb504f3
        · rw [ite_eq_left (by rw [hq]; rfl)]
          have hav2 : -F32.val x = 11863283 * 2 ^ 41 := by
            have := (F32.word_cmp32 hx (c := 0x5fb504f3) (by norm_num)).2.1 hq
            rwa [wa_end, abs_of_nonpos hx0] at this
          obtain ⟨b1, b2⟩ := far_bounds (a := 11863283 * 2 ^ 41) (by norm_num) (by norm_num)
          rw [← hav2, neg_neg, hav2] at b1 b2
          have n1 : ((11863283 : ℝ) * 2 ^ 41) ^ 2 / 2 + 100 < 2 ^ 128 := by norm_num
          have n2 : (2 : ℝ) ^ 127 ≤ ((11863283 : ℝ) * 2 ^ 41) ^ 2 / 2 := by norm_num
          have hz : rndM .nearest (f64w wNMax) = ExecFloat.Binary.ofNatBits 0xff7fffff := by
            float_decide [rndM, f64w, wNMax]
          obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0xff7fffff) (q := -(16777215 * 2 ^ 104))
            (by decide +kernel)
          rw [hz]
          refine ⟨fun _ => ⟨zf, ?_⟩, fun h => absurd h (not_le.2 (by linarith only [b1, n1]))⟩
          have hul := F32.ulp_ge_pow (v := logNdtrR (F32.val x)) (E := 127) (by
            have hz2 : (2 : ℝ) ^ (127 : ℤ) = 2 ^ 127 := by norm_cast
            rw [hz2, abs_of_nonpos (by linarith only [b2, n2, show (0 : ℝ) < 2 ^ 127 by positivity])]
            linarith only [b2, n2])
          refine le_trans ?_ hul
          rw [zv]; push_cast
          rw [abs_le]
          have n4 : -(2 ^ 104 : ℝ) ≤ -(16777215 * 2 ^ 104) + ((11863283 : ℝ) * 2 ^ 41) ^ 2 / 2 := by
            norm_num
          have n5 : -(16777215 * 2 ^ 104) + ((11863283 : ℝ) * 2 ^ 41) ^ 2 / 2 + 100 ≤ 2 ^ 104 := by
            norm_num
          constructor
          · linarith only [b2, n4]
          · linarith only [b1, n5]
        · rw [ite_eq_right (by
            intro h
            have := congrArg BitVec.toNat h
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
            unfold wEnd at this
            omega)]
          have hb2 := ge_w hx (by norm_num) wa_out (by omega)
          rw [abs_of_nonpos hx0] at hb2
          have h := out_real hb2
          rw [neg_neg] at h
          refine ⟨fun h' => absurd h (not_le.2 h'), fun _ => ?_⟩
          float_decide [rndM, f64w, wNBig, ninf32]

/-- The non-finite inputs. -/
theorem lnF_special (E L1 L : Binary64 → Binary64) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (lnF E L1 L x) = true) ∧
    lnF E L1 L inf32 = zero32 ∧ lnF E L1 L ninf32 = ninf32 := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold lnF
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold lnF inf32 zero32; simp +decide only [ite_true, ite_false]
  · unfold lnF ninf32; simp +decide only [ite_true, ite_false]

/-- **`mathri_log_ndtrf_p0` keeps its promise**, from those of the three programs it calls. -/
theorem lnFn_spec {E L1 L : Mathri.IR.Fn1D} (hE : Mathri.Erfc.ErfcSpec64 E.run 0)
    (hL1 : Mathri.Log1p.Log1pSpec64 L1.run 0) (hL : Mathri.Log.LogSpec64 L.run 1) (name : String) :
    LogNdtrSpec32 (lnFn E L1 L name).run 0 := by
  rw [show (lnFn E L1 L name).run = lnF E.run L1.run L.run from funext (lnFn_run E L1 L name)]
  obtain ⟨s1, s2, s3⟩ := lnF_special E.run L1.run L.run
  refine ⟨fun x hx h => ?_, fun x hx h => (lnF_fin hE hL1 hL hx).2 h, s1, s2, s3⟩
  rw [zpow_zero, one_mul]
  exact (lnF_fin hE hL1 hL hx).1 h

end Mathri.LogNdtr
