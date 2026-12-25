/-
The kernel of `mathri_log_ndtrf_p0` for `|x| ≤ 31` (`near_neg`, `near_pos`): `w` within `2^-35` of
`erfc(|x|/√2)/2`, and its logarithms.
-/
module

public import Mathri.Special.LogNdtr.F32.P0.Const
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

namespace Mathri.Special.LogNdtr

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.F32 (inf32 ninf32 zero32)
open FloatLib.Floats.Formats.Flocq (bpow bpow_binaryRadix)

set_option exponentiation.threshold 2000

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

end Mathri.Special.LogNdtr
