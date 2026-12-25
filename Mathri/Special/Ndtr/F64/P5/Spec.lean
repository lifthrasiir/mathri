/-
`mathri_ndtr_p5` (`Mathri.Special.Ndtr.ndtr64F`): within `2^5` ulp of `Φ(x)` in round-to-nearest, with no
axiom (`p5_spec`).

* `z ≥ 7/16`: `Φ(-a)` from `Mathri.Special.Ndtr.big64_spec`, `26·2^-53` relatively;
* `z < 7/16`: an absolute `2^-50` (`erfSmall_spec`), against `ulp Φ(x) ≥ 2^-55`;
* from `38.5` on, `Φ(-a) ≤ 2^-1074` (`tail64`).
-/
module

public import Mathri.Special.Ndtr.F64.P5.Fn
public import Mathri.Special.Ndtr.Spec
import Mathri.Special.Ndtr.F64.P5.Kernel
import all Mathri.Special.Ndtr.F32.Kernel
import Mathri.Special.Real.ErfcxLip
import Mathri.F64.TwoSum
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Mode
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

/-! ## The other inputs -/

/-- From `38.5` on, `Φ(-a) ≤ 2^-1074`. -/
private theorem tail64 {a : ℝ} (h : 77 / 2 ≤ a) : ndtr (-a) ≤ 2 ^ (-1074 : ℤ) := by
  have h1 := pow_le_pow_left₀ (by norm_num) h 2
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) h
  have hk := (abs_le.1 inv_sqrt2).2
  have ht : 27 ≤ a / √2 := by
    rw [show a / √2 = a * (1 / √2) by ring]
    have := mul_le_mul h (by linarith only [hk] :
      6369051672525772 / 2 ^ 53 ≤ 1 / √(2 : ℝ)) (by norm_num) ha0.le
    norm_num at this ⊢; linarith only [this]
  have hX := erfcx_le_one (le_trans (by norm_num) ht : 0 ≤ a / √2)
  have hX0 := erfcx_pos (a / √2)
  have hm := mul_erfcx_le (le_trans (by norm_num) ht : 0 ≤ a / √2)
  have hpi : 1 / √Real.pi ≤ 57 / 100 := by
    have := two_div_sqrt_pi
    rw [show 2 / √Real.pi = 2 * (1 / √Real.pi) by ring] at this; linarith only [this]
  have hX2 : erfcx (a / √2) ≤ 1 / 47 := by
    have := mul_le_mul_of_nonneg_right ht hX0.le
    linarith only [this, hm, hpi]
  have hE : Real.exp (-(a ^ 2 / 2)) ≤ 2 ^ (-1068 : ℤ) := by
    have e : (2 : ℝ) ^ (-1068 : ℤ) = Real.exp (-(((1068 : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), zpow_neg]; norm_num
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_lt_d9
    push_cast
    norm_num at h1 this ⊢
    linarith only [this, h1]
  have h3 := mul_le_mul hE hX2 hX0.le (by positivity)
  rw [ndtr_neg_eq]
  have h4 : (2 : ℝ) ^ (-1068 : ℤ) = 64 * 2 ^ (-1074 : ℤ) := by
    rw [show (-1068 : ℤ) = 6 + -1074 by norm_num, zpow_add₀ (by norm_num)]; norm_num
  rw [h4] at h3
  have h5 : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
  linarith only [h3, h5]

/-- The small path: `1/2 ± e` within `2^-50`, and `Φ(-a) ≥ 1/4`. -/
private theorem small64_spec {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 60 ≤ val a)
    (h2 : val a ≤ 64) (hz : val (a * f64w wK) ≤ 7 / 16) :
    let e := erfSmall .nearest (a * f64w wK) * f64w wHalf64
    (Fin64 (f64w wHalf64 + e) ∧ |val (f64w wHalf64 + e) - ndtr (val a)| ≤ 1 / 2 ^ 50) ∧
    (Fin64 (f64w wHalf64 - e) ∧ |val (f64w wHalf64 - e) - ndtr (-val a)| ≤ 1 / 2 ^ 50) ∧
      1 / 4 ≤ ndtr (-val a) := by
  intro e
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨zf, ze, z0, -, z2⟩ := z_spec fa h1 h2
  obtain ⟨yf, ye⟩ := erfSmall_spec .nearest zf (by
    have : (1 : ℝ) / 2 ^ 149 ≤ 1 / 2 ^ 60 * (7 / 10) := by norm_num
    linarith only [z2, h1, this]) hz
  set z := a * f64w wK
  set y := erfSmall .nearest z
  have hB : (Erf.erfB : ℝ) = 1 / 2 ^ 50 := by unfold Erf.erfB; push_cast; ring
  rw [hB] at ye
  have hpi := two_div_sqrt_pi
  have hF0 : 0 ≤ erf (val z) := erf_nonneg z0.le
  have hF4 : erf (val z) ≤ 499 / 1000 := by
    have h := abs_erf_sub_erf_le (val z) 0
    rw [erf_zero, sub_zero, sub_zero, abs_of_nonneg hF0, abs_of_pos z0] at h
    have := mul_le_mul hpi.le hz z0.le (by norm_num)
    linarith only [h, this]
  have hF' : |erf (val z) - erf (val a / √2)| ≤ 1 / 2 ^ 52 := by
    have h := abs_erf_sub_erf_le (val z) (val a / √2)
    have h3 := mul_le_mul hpi.le ze (abs_nonneg _) (by norm_num)
    linarith only [h, h3, hz]
  have hya : |val y| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val y) (erf (val z))
    rw [abs_of_nonneg hF0] at this; linarith only [this, ye, hF4]
  obtain ⟨hhf, hhv⟩ := half64_spec
  obtain ⟨ef, ee, eb⟩ := rm_mul (B := 1) .nearest yf hhf hya (by rw [hhv]; norm_num [abs_le])
    (by norm_num)
  rw [hhv] at ee
  have hbig : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have ea : |val e| ≤ 3 := le_trans eb (by norm_num)
  obtain ⟨e1, e2⟩ := abs_le.1 ea
  obtain ⟨af, ae⟩ := addM_err (m := .nearest) hhf (b := e) ef (by
    rw [hhv]; exact le_trans (abs_le.2 ⟨by linarith only [e1], by linarith only [e2]⟩) hbig)
  obtain ⟨bf, be⟩ := subM_err (m := .nearest) hhf (b := e) ef (by
    rw [hhv]; exact le_trans (abs_le.2 ⟨by linarith only [e2], by linarith only [e1]⟩) hbig)
  rw [hhv] at ae be
  rw [show (1 / 2 : ℝ) - val e = 1 / 2 + -1 * val e by ring] at be
  have hF : erf (val z) ≤ 1 / 2 := by linarith only [hF4]
  refine ⟨⟨af, ?_⟩, ⟨bf, ?_⟩, ?_⟩
  · rw [ndtr_eq_erf]
    have h := small_real hF0 hF ye hF' ee (.inl rfl) (by rw [one_mul]; exact ae)
    rw [one_mul] at h; exact h
  · rw [ndtr_neg, ndtr_eq_erf]
    have h := small_real hF0 hF ye hF' ee (.inr rfl) be
    rw [show (1 / 2 : ℝ) + -1 * (erf (val a / √2) / 2) = 1 - (1 / 2 + erf (val a / √2) / 2) by
      ring] at h
    exact h
  · rw [ndtr_neg, ndtr_eq_erf]
    linarith only [(abs_le.1 hF').1, hF4]

/-- An absolute `2^-50` is within `2^5` ulp from `1/4` on. -/
private theorem ulp_abs {F d : ℝ} (hF : 1 / 4 ≤ F) (h : d ≤ 1 / 2 ^ 50) : d ≤ 2 ^ (5 : ℤ) * ulp F := by
  have hg := ulp_ge F
  rw [abs_of_pos (by linarith only [hF]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
  norm_num at hg h ⊢
  linarith only [hg, h, hF]

private theorem one64 : Fin64 (f64w 0x3ff0000000000000) ∧ val (f64w 0x3ff0000000000000) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

private theorem zero64' : Fin64 (f64w 0) ∧ val (f64w 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

private theorem wa1 : wordAbs 0x4043400000000000 = 77 / 2 := by unfold wordAbs; norm_num
private theorem wa2 : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
private theorem wa3 : wordAbs 0x3fdc000000000000 = 7 / 16 := by unfold wordAbs; norm_num

/-- The result `r` itself. -/
private theorem neg_real {F e E U : ℝ} (hF : 0 < F) (h : E ≤ 26 / 2 ^ 53 * F + e)
    (hg : 1 / 2 ^ 53 * F ≤ U) (hu : 2 * e ≤ U) : E ≤ 2 ^ (5 : ℤ) * U := by
  norm_num at h hg ⊢
  linarith only [hF, h, hg, hu]

/-- `1 - r` for `G = Φ(-a) ≤ 1/2`. -/
private theorem pos_bound {G r e : ℝ} (hG : 0 < G) (hG1 : G ≤ 1 / 2)
    (he : e ≤ 1 / 2 ^ 70) (h : |r - G| ≤ 26 / 2 ^ 53 * G + e) : |1 - r| ≤ 1 + 1 / 2 ^ 70 := by
  obtain ⟨r1, r2⟩ := abs_le.1 h
  norm_num at he r1 r2 ⊢
  exact abs_le.2 ⟨by linarith only [r2, hG, hG1, he], by linarith only [r1, hG, he]⟩

private theorem pos_real {G r d e U : ℝ} (hG : 0 < G) (hG1 : G ≤ 1 / 2)
    (he : e ≤ 1 / 2 ^ 70) (h : |r - G| ≤ 26 / 2 ^ 53 * G + e)
    (hd : |d - (1 - r)| ≤ 2 * (1 / 2 ^ 53) * |1 - r| + 2 * e) (hg : 1 / 2 ^ 53 * (1 - G) ≤ U) :
    |d - (1 - G)| ≤ 2 ^ (5 : ℤ) * U := by
  have hb := pos_bound hG hG1 he h
  obtain ⟨r1, r2⟩ := abs_le.1 h
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  norm_num at he r1 r2 d1 d2 hb hg ⊢
  exact abs_le.2 ⟨by linarith only [r1, r2, hG, hG1, he, hb, d1, d2, hg],
    by linarith only [r1, r2, hG, hG1, he, hb, d1, d2, hg]⟩

/-- **Every finite input.** -/
private theorem fin64_spec {x : Binary64} (hx : Fin64 x) :
    Fin64 (ndtr64F x) ∧ |val (ndtr64F x) - ndtr (val x)| ≤ 2 ^ (5 : ℤ) * ulp (ndtr (val x)) := by
  obtain ⟨fa, va, wa⟩ := mag_spec hx
  have hsg := val_word_sign x hx
  have hf : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
    have := (fin_iff_word64 x).1 hx
    have := toNatBits_lt64 x
    omega
  have hux : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
  have c1 : (0x4043400000000000#64).toNat = 0x4043400000000000 := rfl
  have c2 : (0x3c30000000000000#64).toNat = 0x3c30000000000000 := rfl
  have c3 : (0x3fdc000000000000#64).toNat = 0x3fdc000000000000 := rfl
  have c4 : (0x8000000000000000#64).toNat = 2 ^ 63 := rfl
  have c5 : (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 := rfl
  have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    ax_toNat x
  unfold ndtr64F
  dsimp only
  rw [hax, hux, c1, c2, c3, c4, c5]
  set a := f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63) with had
  have ha0 : 0 ≤ val a := by rw [va]; exact abs_nonneg _
  have wa' : ExecFloat.Binary.toNatBits a % 2 ^ 63 = ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    rw [wa]; exact Nat.mod_mod _ _
  have hu0 := ulp64_ge_min (ndtr (val x))
  have hη : (2 : ℝ) ^ (-1074 : ℤ) = 2 * η := by
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl, show (-1074 : ℤ) = 1 + -1075 by norm_num,
      zpow_add₀ (by norm_num), zpow_one]
  have hη0 : (0 : ℝ) < η := by rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl]; positivity
  -- the sign
  have hs : (ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ val x = val a) ∨
      (¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 ∧ val x = -val a) := by
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · exact .inl ⟨h, by rw [va, abs_of_nonneg (hsg.1 h)]⟩
    · exact .inr ⟨h, by rw [va, abs_of_nonpos (hsg.2.1 (by omega)), neg_neg]⟩
  have hge : 1 / 2 ≤ ndtr (val a) := by
    have := ndtr_mono ha0; rwa [ndtr_zero] at this
  have hle : ndtr (-val a) ≤ 1 / 2 := by rw [ndtr_neg]; linarith only [hge]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x4043400000000000
  · rw [ite_eq_left h1]
    have ha2 := mag_lt fa ha0 (by norm_num) wa1 (by rw [wa']; exact h1)
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000
    · -- `1/2`
      rw [ite_eq_left h2]
      have h3 := mag_lt fa ha0 (by norm_num) wa2 (by rw [wa']; exact h2)
      obtain ⟨hhf, hhv⟩ := half64_spec
      have ht0 : 0 ≤ val a / √2 := by positivity
      have ht : val a / √2 ≤ val a := div_le_self ha0 (Real.one_le_sqrt.2 (by norm_num))
      have h4 := abs_erf_sub_erf_le (val a / √2) 0
      rw [erf_zero, sub_zero, sub_zero, abs_of_nonneg (erf_nonneg ht0), abs_of_nonneg ht0] at h4
      have h5 := mul_le_mul two_div_sqrt_pi.le (ht.trans h3.le) ht0 (by norm_num)
      have h6 := erf_nonneg ht0
      have h7 : ndtr (val a) - 1 / 2 ≤ 1 / 2 ^ 58 := by
        rw [ndtr_eq_erf]; norm_num at h5 ⊢; linarith only [h4, h5]
      refine ⟨hhf, ?_⟩
      rw [hhv]
      have h8 : (1 : ℝ) / 2 ^ 58 ≤ 1 / 2 ^ 50 := by norm_num
      have h9 : (1 : ℝ) / 2 ^ 58 ≤ 1 / 4 := by norm_num
      rcases hs with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e]
      · refine ulp_abs (by linarith only [hge]) (abs_le.2 ⟨?_, ?_⟩)
        · linarith only [h7, h8]
        · linarith only [hge, show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity]
      · rw [ndtr_neg]
        refine ulp_abs (by linarith only [h7, h9]) (abs_le.2 ⟨?_, ?_⟩)
        · linarith only [hge, show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity]
        · linarith only [h7, h8]
    · rw [ite_eq_right h2]
      have h3 := le_mag fa ha0 (by norm_num) wa2 (by rw [wa']; omega)
      obtain ⟨zf, ze, z0, z1, z2⟩ := z_spec fa h3 (by linarith only [ha2])
      have hzb : (bits64 (a * f64w wK)).toNat = ExecFloat.Binary.toNatBits (a * f64w wK) :=
        sp64_bits _
      have hw63 : ExecFloat.Binary.toNatBits (a * f64w wK) < 2 ^ 63 := by
        by_contra h
        have := (val_word_sign _ zf).2.1 (by omega); linarith only [this, z0]
      rw [hzb]
      by_cases h4 : ExecFloat.Binary.toNatBits (a * f64w wK) < 0x3fdc000000000000
      · -- the small path
        rw [ite_eq_left h4]
        have h5 := mag_lt zf z0.le (by norm_num) wa3 (by rw [Nat.mod_eq_of_lt hw63]; exact h4)
        obtain ⟨⟨f1, b1⟩, ⟨f2, b2⟩, b3⟩ := small64_spec fa h3 (by linarith only [ha2]) h5.le
        rcases hs with ⟨hp, e⟩ | ⟨hp, e⟩ <;> rw [e]
        · rw [ite_eq_left hp]; exact ⟨f1, ulp_abs (by linarith only [hge]) b1⟩
        · rw [ite_eq_right hp]; exact ⟨f2, ulp_abs b3 b2⟩
      · -- the big path
        rw [ite_eq_right h4]
        have h5 := le_mag zf z0.le (by norm_num) wa3 (by rw [Nat.mod_eq_of_lt hw63]; omega)
        have h6 : 1 / 2 ^ 28 ≤ val a := by norm_num at h5 ⊢; linarith only [h5, z1]
        obtain ⟨rf, re⟩ := big64_spec fa h6 ha2.le h5 (by omega)
        set r := big64 a (a * f64w wK)
        have hG0 := ndtr_pos (-val a)
        rcases hs with ⟨hp, e⟩ | ⟨hp, e⟩ <;> rw [e]
        · rw [ite_eq_left hp]
          obtain ⟨of', ov⟩ := one64
          have hη1 : η ≤ 1 / 2 ^ 70 := by norm_num [η]
          obtain ⟨df, de⟩ := subM_err (m := .nearest) of' (b := r) rf (by
            rw [ov]; exact (pos_bound hG0 hle hη1 re).trans (by norm_num))
          rw [ov, show u = 1 / 2 ^ 53 by norm_num [u]] at de
          have hN : ndtr (val a) = 1 - ndtr (-val a) := by rw [ndtr_neg]; ring
          have hg := ulp_ge (ndtr (val a))
          rw [abs_of_pos (by linarith only [hge]),
            show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
          rw [hN] at hg ⊢
          exact ⟨df, pos_real hG0 hle hη1 re de (by linarith only [hg])⟩
        · rw [ite_eq_right hp]
          have hg := ulp_ge (ndtr (-val a))
          rw [abs_of_pos hG0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hg
          rw [e, hη] at hu0
          exact ⟨rf, neg_real hG0 re (by linarith only [hg]) hu0⟩
  · -- the tail
    rw [ite_eq_right h1, ite_eq_left (by omega)]
    have h3 := le_mag fa ha0 (by norm_num) wa1 (by rw [wa']; omega)
    have h4 := tail64 h3
    have hG0 := ndtr_pos (-val a)
    have hu5 : ulp (ndtr (val x)) ≤ 2 ^ (5 : ℤ) * ulp (ndtr (val x)) := by
      have : 0 ≤ ulp (ndtr (val x)) := le_trans (by positivity) hu0
      norm_num; linarith only [this]
    rcases hs with ⟨hp, e⟩ | ⟨hp, e⟩
    · rw [ite_eq_left hp]
      refine ⟨one64.1, le_trans ?_ (le_trans hu0 hu5)⟩
      rw [one64.2, e, show (1 : ℝ) - ndtr (val a) = ndtr (-val a) by rw [ndtr_neg],
        abs_of_pos hG0]
      exact h4
    · rw [ite_eq_right hp]
      refine ⟨zero64'.1, le_trans ?_ (le_trans hu0 hu5)⟩
      rw [zero64'.2, e, zero_sub, abs_neg, abs_of_pos hG0]
      exact h4

/-- **`mathri_ndtr_p5`**: within `2^5` ulp of `Φ(x)`. -/
theorem p5_spec (name : String) : Spec64 (⟨name, ndtr64IR⟩ : IR.Fn1D).run 5 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · rw [ndtr64IR_run]; exact fin64_spec hx
  · rw [ndtr64IR_run]
    have hn := sp64_nan_word hx
    have hax : (bits64 x &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := ax_toNat x
    have c1 : (0x4043400000000000#64).toNat = 0x4043400000000000 := rfl
    have c5 : (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 := rfl
    unfold ndtr64F
    dsimp only
    rw [hax, c1, c5, ite_eq_right (by omega), ite_eq_right (by omega)]
    decide +kernel
  · rw [ndtr64IR_run]; decide +kernel
  · rw [ndtr64IR_run]; decide +kernel

end Mathri.Special.Ndtr
