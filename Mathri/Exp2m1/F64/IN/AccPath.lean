/-
**The accurate paths of the binary64 `exp2m1_in` truncate strictly** (axiom
`Mathri.TMD.exp2m1_in_tmd`) away from the tiny inputs: on a finite `x` that is no integer, the series
for `2^-53 ≤ |x| < 23/256` (`e2AccSZPath_trunc`), and `expm1`'s differences of `2^X` on `exp2`'s
exact `Y = (x + 2048)·2^128` for `23/256 ≤ x ≤ 1024 - 2^-45` (`e2AccPZPath_trunc`) and
`-54 < x ≤ -23/256` (`e2AccNZPath_trunc`).

Each value lies within `2^-118·|2^x - 1|` of `|2^x - 1|` (`cr`'s bounds: `emBD_real`, `emNV_real`,
`smV_real` with `e2_close`), and the axiom puts every binary64 farther: as in `expm1_in`
(`Mathri.Expm1.emB_trunc`, `Mathri.Sinh.arcOutZ_trunc`, `Mathri.Expm1.arcOutZ_neg_trunc`).
-/
module

public import Mathri.Exp2m1.F64.IN.LinIR
public import Mathri.Exp2m1.F64.IN.TMD
public import Mathri.F64.EndsZ
public import Mathri.Expm1.F64.Fn
import Mathri.Exp2m1.F64.CR.AccPath
import Mathri.Exp2m1.F64.CR.AccS
import Mathri.Exp2m1.F64.CR.ExpPath
import Mathri.Expm1.F64.CR.AccP
import Mathri.Expm1.F64.CR.AccN
import Mathri.Expm1.F64.IN.AccPath
import Mathri.Exp2.F64.CR.AccRed
import Mathri.Exp2.F64.Spec
import Mathri.Sinh.F64.IN.SinhAccOut
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Atan.F64.IN.LinAcc
import Mathri.Real.Exp2
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.Exp2 Mathri.Expm1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Atan (aF arcA arcS arcOutZ)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- **The axiom's far side** on a finite `x` of the range that is no integer. -/
theorem e2_far {x : Binary64} (hx : Fin64 x) (hlo : -54 < val x) (hhi : val x < 1024)
    (hint : ∀ n : ℤ, val x ≠ n) :
    ∀ y : Binary64, Fin64 y →
      |(2 : ℝ) ^ val x - 1| / 2 ^ 118 < |val y - ((2 : ℝ) ^ val x - 1)| :=
  Mathri.TMD.exp2m1_in_tmd x hx hlo hhi hint

/-- The far side for `-v`. -/
theorem far_negv {v B : ℝ} (h : ∀ y : Binary64, Fin64 y → B < |val y - v|) :
    ∀ y : Binary64, Fin64 y → B < |val y - -v| := by
  intro y fy
  have := h (-y) (neg_fin fy)
  rwa [val_neg fy, show -val y - v = -(val y - -v) by ring, abs_neg] at this

/-! ## `|x| ≥ 23/256` -/

set_option maxRecDepth 100000 in
/-- **The accurate path on `[23/256, 1024 - 2^-45]`.** -/
theorem e2AccPZPath_trunc {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true)
    {x : Binary64} (hx : Fin64 x) (ha : 23 / 256 ≤ val x) (hhi : val x ≤ 1024 - 1 / 2 ^ 45)
    (hint : ∀ n : ℤ, val x ≠ n) :
    TruncOK (accPZF D (wordOf x)) ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨hE1, hE2, hY⟩ := a64Red_spec hx (by linarith only [ha]) (by linarith only [hhi])
    (by rw [abs_of_pos (by linarith only [ha])]; linarith only [ha])
  have hX2 := two_rpow_17 ha
  have hfar := e2_far hx (by linarith only [ha]) (by linarith only [hhi]) hint
  rw [abs_of_pos (by linarith only [hX2])] at hfar
  obtain ⟨hip1, -, hYl, hD1, hD2, herr⟩ := emBD_real hD (le_of_eq hY) (by rw [hY]; linarith only)
    (by linarith only [ha]) (by linarith only [hhi]) hX2
  have hw : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := ow_toNat (toNatBits_lt64 x)
  have hok : E2POK D (a64Red (wordOf x).toNat) := by rw [hw]; exact ⟨hYl, hip1, hD1, hD2⟩
  rw [accPZF_eval hL (by rw [hw]; exact hE1) (by rw [hw]; exact hE2) hok, hw]
  exact emB_trunc hD1 hD2 hip1 (by linarith only [hX2])
    (by have := Mathri.Exp2.two_rpow_hi hhi; linarith only [this]) herr hfar

set_option maxRecDepth 100000 in
/-- **The accurate path on `(-54, -23/256]`.** -/
theorem e2AccNZPath_trunc {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true)
    {x : Binary64} (hx : Fin64 x) (ha : val x ≤ -(23 / 256)) (hlo : -54 < val x)
    (hint : ∀ n : ℤ, val x ≠ n) :
    TruncOK (accNZF D (wordOf x)) ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨hE1, hE2, hY⟩ := a64Red_spec hx (by linarith only [hlo]) (by linarith only [ha])
    (by rw [abs_of_neg (by linarith only [ha])]; linarith only [ha])
  have hX2 := two_rpow_16 ha
  have hX3 : (0 : ℝ) < 2 ^ val x := Real.rpow_pos_of_pos (by norm_num) _
  have hfar0 := e2_far hx hlo (by linarith only [ha]) hint
  rw [abs_of_neg (by linarith only [hX2, hX3])] at hfar0
  have hfar : ∀ y : Binary64, Fin64 y →
      (1 - (2 : ℝ) ^ val x) / 2 ^ 118 < |val y - (1 - 2 ^ val x)| := by
    intro y fy
    have := hfar0 (-y) (neg_fin fy)
    rw [val_neg fy, show -val y - ((2 : ℝ) ^ val x - 1) = -(val y - (1 - 2 ^ val x)) by ring, abs_neg,
      show -((2 : ℝ) ^ val x - 1) = 1 - 2 ^ val x by ring] at this
    exact this
  obtain ⟨hip1, hip2, hYl, hV1, hV2, herr⟩ := emNV_real hD (le_of_eq hY) (by rw [hY]; linarith only)
    (by linarith only [hlo]) (by linarith only [ha]) (by linarith only [hX2])
  have hw : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := ow_toNat (toNatBits_lt64 x)
  have hok : E2NOK D (a64Red (wordOf x).toNat) := by rw [hw]; exact ⟨hYl, hip1, hip2, hV1, hV2⟩
  rw [accNZF_eval hL (by rw [hw]; exact hE1) (by rw [hw]; exact hE2) hok, hw,
    show (2 : ℝ) ^ val x - 1 = -(1 - 2 ^ val x) by ring]
  have hs0 : 0 < 1 - (2 : ℝ) ^ val x := by linarith only [hX2, hX3]
  set V := emNV D (a64Red (ExecFloat.Binary.toNatBits x))
  have hV2' : V < 2 ^ 191 := by
    have e := (abs_le.1 herr).2
    have : (V : ℝ) / 2 ^ 190 < 2 := by
      have : (1 - (2 : ℝ) ^ val x) / 2 ^ 118 ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hX3]
      linarith only [e, this, hX3]
    have : (V : ℝ) < 2 ^ 191 := by
      rw [div_lt_iff₀ (by positivity)] at this; linarith only [this]
    exact_mod_cast this
  exact arcOutZ_neg_trunc hV1 hV2
    (Mathri.Sinh.arcOutZ_trunc hV1 hV2' hs0 herr (by linarith only [hs0]) hfar)

/-! ## `2^-53 ≤ |x| < 23/256` -/

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000 in
/-- **The series**: the accurate path on `2^-53 ≤ |x| < 23/256`. -/
theorem e2AccSZPath_trunc {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 53 ≤ |val x|)
    (ha1 : |val x| < 23 / 256) :
    TruncOK (accSZF (wordOf x)) ((2 : ℝ) ^ val x - 1) := by
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  obtain ⟨-, -, -, -, hA, hsgn⟩ := Mathri.Atan.arc_word hx (by linarith only [ha0])
  set w := ExecFloat.Binary.toNatBits x with hwd
  set t := |val x| with htd
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨hab, hle⟩ := e2A_real hA ha0
  set a := (e2A w : ℝ) / 2 ^ 190 with had
  set b := t * Real.log 2 with hbd
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 / 16 := by nlinarith only [ha1, hl1, ht0]
  have hb2 : 1 / 2 ^ 53 * 0.6931471803 ≤ b := by nlinarith only [ha0, hl0, ht0]
  have ha0' : 1 / 2 ^ 54 ≤ a := by
    have := (abs_le.1 hab).1
    have : b / 2 ^ 130 ≤ b / 2 := by gcongr; norm_num
    linarith only [‹-(b / 2 ^ 130) ≤ a - b›, this, hb2]
  have ha1' : a < 1 / 16 := by
    have : t * Real.log 2 < 1 / 16 := by nlinarith only [ha1, hl1, ht0]
    linarith only [hle, this]
  have hAa : (e2A w : ℝ) = a * 2 ^ 190 := by rw [had]; field_simp
  obtain ⟨hX, hY, hV1, hV2, herr⟩ := smV_real (sg := arcS w) hAa ha0' ha1'
  set σ : ℝ := if arcS w then -1 else 1 with hσd
  have hσ : σ = 1 ∨ σ = -1 := by
    rw [hσd]; cases arcS w
    · exact Or.inl rfl
    · exact Or.inr rfl
  have herr' := e2_close hσ hb0 hb1 hab herr
  have hE : (2 : ℝ) ^ val x = Real.exp (σ * b) := by
    rw [Real.rpow_def_of_pos (by norm_num), hsgn, hbd]; ring_nf
  -- the conditions of the program
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 x
  have ha192 : arcA w < 2 ^ 192 := by
    have : (arcA w : ℝ) < 2 ^ 192 := by rw [hA]; nlinarith only [ha1, ht0]
    exact_mod_cast this
  have ha8 : e2A w * 8 ≤ aF := by
    have : (e2A w : ℝ) * 8 ≤ 2 ^ 190 := by rw [hAa]; nlinarith only [ha1']
    have : ((e2A w * 8 : ℕ) : ℝ) ≤ ((aF : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; simp only [aF, Nat.cast_pow, Nat.cast_ofNat]; linarith only [this]
    exact_mod_cast this
  have hok : E2SOK w := ⟨hw64, ha192, ha8, hX, hY, hV1, hV2⟩
  have hev : accSZF (wordOf x) = ExecFloat.Binary.ofNatBits (e2AccSZW w) := accSZF_eval hok
  rw [hev, hE]
  have hfar := e2_far hx (by linarith only [neg_abs_le (val x), ha1])
    (by linarith only [le_abs_self (val x), ha1]) (fun n hn => by
      rw [htd, hn] at ha0 ha1
      rcases lt_trichotomy n 0 with h | h | h
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.2 h
        rw [abs_of_neg (by linarith only [this])] at ha1; linarith only [ha1, this]
      · rw [h] at ha0; norm_num at ha0
      · have : (1 : ℝ) ≤ n := by exact_mod_cast h
        rw [abs_of_pos (by linarith only [this])] at ha1; linarith only [ha1, this])
  rw [hE] at hfar
  set v := Real.exp (σ * b) - 1 with hvd
  -- `|v| < 1`, `v ≠ 0`
  have hσb : |σ * b| = b := by
    rcases hσ with h | h <;> rw [h] <;> simp [abs_of_pos hb0]
  have hq := Real.abs_exp_sub_one_le (x := σ * b) (by rw [hσb]; linarith only [hb1])
  rw [hσb, ← hvd] at hq
  have hv1 : |v| < 1 := by linarith only [hq, hb1]
  have hv0 : 0 < |v| := by
    rw [abs_pos]; intro h0
    have e : Real.exp (σ * b) = 1 := by linarith only [h0, hvd]
    rw [Real.exp_eq_one_iff] at e
    rcases hσ with h | h <;> rw [h] at e <;> linarith only [e, hb0]
  have hV2' : smV (arcS w) (e2A w) < 2 ^ 191 := by
    have e := (abs_le.1 herr').2
    have : (smV (arcS w) (e2A w) : ℝ) / 2 ^ 190 < 2 := by
      have : |v| / 2 ^ 118 ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hv1]
      linarith only [e, this, hv1]
    have : (smV (arcS w) (e2A w) : ℝ) < 2 ^ 191 := by
      rw [div_lt_iff₀ (by positivity)] at this; linarith only [this]
    exact_mod_cast this
  unfold e2AccSZW
  set V := smV (arcS w) (e2A w) with hVd
  clear_value V
  by_cases hs : arcS w = true
  · have hσ1 : σ = -1 := by rw [hσd, hs]; rfl
    have hvn : v < 0 := by
      rw [hvd, hσ1]
      have := Real.exp_lt_one_iff.2 (show -1 * b < 0 by linarith only [hb0]); linarith only [this]
    rw [hs]
    rw [abs_of_neg hvn] at herr' hfar hv0
    have t := Mathri.Sinh.arcOutZ_trunc hV1 hV2' hv0 herr' (by linarith only [hv0]) (far_negv hfar)
    have := arcOutZ_neg_trunc hV1 hV2 t
    rwa [neg_neg] at this
  · have hσ1 : σ = 1 := by rw [hσd, Bool.eq_false_iff.2 hs]; rfl
    have hvp : 0 < v := by
      rw [hvd, hσ1, one_mul]; have := Real.add_one_le_exp b
      have : Real.exp b ≠ 1 + b := by
        intro e
        have := Real.add_one_lt_exp hb0.ne'
        linarith only [this, e]
      have := Real.add_one_lt_exp hb0.ne'
      linarith only [this, hb0]
    rw [Bool.eq_false_iff.2 hs]
    rw [abs_of_pos hvp] at herr' hfar hv0
    exact Mathri.Sinh.arcOutZ_trunc hV1 hV2' hv0 herr' (by linarith only [hv0]) hfar

end Mathri.Exp2m1
