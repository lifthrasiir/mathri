/-
**The accurate paths of the binary64 `expm1_in` truncate strictly** (axiom
`Mathri.TMD.expm1_in_tmd`): on a finite `x`, `expm1_accurate_small_in` for `2^-54 ≤ |x| < 1/16`
(`emAccSZ_trunc`: the listed inputs by their brackets, the others by the series),
`expm1_accurate_in` for `1/16 ≤ x ≤ (1024 - 2^-45)·log 2` (`emAccPZPath_trunc`) and
`expm1_accurate_neg_in` for `-0x1.2b708872320e2p+5 < x ≤ -1/16` (`emAccNZPath_trunc`).

Each value lies within `2^-118·|e^x - 1|` of `|e^x - 1|` (`cr`'s bounds: `emSV_real`, `emBD_real`,
`emNV_real`), and the axiom puts every binary64 farther: `atan`'s truncating output truncates
`|e^x - 1|` (`Mathri.Sinh.arcOutZ_trunc`), the sign bit negates it, and the difference of `exp`
on `x ≥ 1/16` truncates `(e^x - 1)·2^-k` in `[1/64, 2)` first, then scales the word by `2^k`
(`emB_trunc`, after `Mathri.Sinh.shB_trunc`).
-/
module

public import Mathri.Expm1.F64.IN.LinAcc
public import Mathri.Expm1.F64.Shell
public import Mathri.F64.EndsZ
import Mathri.Expm1.F64.CR.AccS
import Mathri.Expm1.F64.CR.AccN
import Mathri.Expm1.F64.CR.AccP
import Mathri.Sinh.F64.IN.SinhAccOut
import Mathri.Sinh.F64.IN.FastCosh
import Mathri.Sinh.F64.CR.Ziv
import Mathri.Sinh.F64.CR.SinhAccBSpec
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Atan.F64.IN.LinAcc
import Mathri.Exp.F64.CR.AccRed
import Mathri.Exp2.F64.Spec
import Mathri.Real.Exp
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.EndsS

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Atan (aF arcA arcS arcOutZ)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The listed inputs lie below `2^-36` in magnitude, their words and ends are words, and the ends
are adjacent. -/
theorem expm1InHard_ok : ∀ h ∈ Mathri.TMD.expm1InHard,
    h.1 % 2 ^ 63 < 0x3db0000000000000 ∧ adjW h.2.1 h.2.2 = true ∧ zW h.2.1 h.2.2 < 2 ^ 64 ∧
      h.1 < 2 ^ 64 := by
  decide +kernel

/-- **The axiom's far side**, for an `x` that is not listed. -/
private theorem em_far {x : Binary64} (hx : Fin64 x) (ha : 1 / 2 ^ 54 ≤ |val x|) (hlo : -emLoT < val x)
    (hhi : val x < 1024 * Real.log 2)
    (hn : ∀ h ∈ Mathri.TMD.expm1InHard, ExecFloat.Binary.toNatBits x ≠ h.1) :
    ∀ y : Binary64, Fin64 y → |Real.exp (val x) - 1| / 2 ^ 118 < |val y - (Real.exp (val x) - 1)| :=
  Mathri.TMD.expm1_in_tmd.1 x hx ha (by unfold emLoT at hlo; exact hlo) hhi hn

/-- No listed input from `1/16` up in magnitude. -/
private theorem not_listed {x : Binary64} (hx : Fin64 x) (ha : 1 / 16 ≤ |val x|) :
    ∀ h ∈ Mathri.TMD.expm1InHard, ExecFloat.Binary.toNatBits x ≠ h.1 := by
  intro h hh he
  have h1 := (expm1InHard_ok h hh).1
  rw [← he] at h1
  have := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 (by omega)
  rw [wordAbs_emPoly] at this
  linarith only [this, ha]

/-- The far side for `-v`. -/
private theorem far_neg {v B : ℝ} (h : ∀ y : Binary64, Fin64 y → B < |val y - v|) :
    ∀ y : Binary64, Fin64 y → B < |val y - -v| := by
  intro y fy
  have := h (-y) (neg_fin fy)
  rwa [val_neg fy, show -val y - v = -(val y - -v) by ring, abs_neg] at this

/-! ## The sign bit -/

theorem arcOutZ_true (V : ℕ) : arcOutZ V true = arcOutZ V false + 2 ^ 63 := by
  unfold arcOutZ Mathri.Log2.c64BitsZ
  simp only [↓reduceIte, Bool.false_eq_true]
  split_ifs <;> omega

/-- **The negative output** truncates `-s` when the positive one truncates `s`. -/
theorem arcOutZ_neg_trunc {V : ℕ} (hV1 : 2 ^ 134 ≤ V) (hV2 : V < 2 ^ 192) {s : ℝ}
    (h : TruncOK (ExecFloat.Binary.ofNatBits (arcOutZ V false) : Binary64) s) :
    TruncOK (ExecFloat.Binary.ofNatBits (arcOutZ V true) : Binary64) (-s) := by
  have hl := Mathri.Atan.arcOutZ_lt hV1 hV2 true
  rw [arcOutZ_true] at hl ⊢
  obtain ⟨n1, n2⟩ := neg_word (w := arcOutZ V false + 2 ^ 63) (by omega) hl
  rw [Nat.add_sub_cancel] at n1 n2
  have f := n1.2 h.1
  exact truncOK_congr (truncOK_neg h) f (by rw [n2 f, val_neg h.1])

/-! ## `[1/16, (1024 - 2^-45)·log 2]` -/

/-- **The difference, truncated**: `atan`'s truncation of `D/2^128` scaled by `2^(ip - 2048)` is a
strict truncation of `s` when `D·2^(ip - 2176)` is within `2^-118·s` of `s`. -/
theorem emB_trunc {Dv ip : ℕ} (hD1 : 2 ^ 123 ≤ Dv) (hD2 : Dv < 2 ^ 129) (hip1 : 2048 ≤ ip)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48))
    (herr : |(Dv : ℝ) * 2 ^ ((ip : ℤ) - 2048 - 128) - s| ≤ s / 2 ^ 118)
    (hfar : ∀ w : Binary64, Fin64 w → s / 2 ^ 118 < |val w - s|) :
    TruncOK (ExecFloat.Binary.ofNatBits
      ((arcOutZ (Dv * 2 ^ 62) false + (ip - 2048) * 2 ^ 52) % 2 ^ 64) : Binary64) s := by
  set k : ℤ := ((ip - 2048 : ℕ) : ℤ) with hkd
  have hk0 : 0 ≤ k := by positivity
  have hK0 : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have hKi : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by rw [← zpow_add₀ (by norm_num)]; simp
  set s' := s * 2 ^ (-k) with hs'd
  have hKi0 : (0 : ℝ) < 2 ^ (-k) := two_zpow_pos (-k)
  have hs's : s' * 2 ^ k = s := by rw [hs'd, mul_assoc, mul_comm ((2 : ℝ) ^ (-k)), hKi, mul_one]
  have hs'0 : 0 < s' := mul_pos hs0 hKi0
  have hc : (Dv : ℝ) * 2 ^ ((ip : ℤ) - 2048 - 128) = (Dv : ℝ) / 2 ^ 128 * 2 ^ k := by
    rw [show ((ip : ℤ) - 2048 - 128) = k - 128 by rw [hkd]; push_cast [hip1]; ring,
      zpow_sub₀ (by norm_num)]
    norm_num; field_simp
  have hV : (((Dv * 2 ^ 62 : ℕ) : ℝ)) / 2 ^ 190 = (Dv : ℝ) / 2 ^ 128 := by
    push_cast; field_simp; norm_num
  have herr' : |(((Dv * 2 ^ 62 : ℕ) : ℝ)) / 2 ^ 190 - s'| ≤ s' / 2 ^ 118 := by
    rw [hV]
    have e : (Dv : ℝ) / 2 ^ 128 - s' = ((Dv : ℝ) * 2 ^ ((ip : ℤ) - 2048 - 128) - s) * 2 ^ (-k) := by
      rw [hc, hs'd, sub_mul, mul_assoc, hKi, mul_one]
    rw [e, abs_mul, abs_of_pos hKi0]
    calc _ ≤ s / 2 ^ 118 * 2 ^ (-k) := mul_le_mul_of_nonneg_right herr hKi0.le
      _ = s' / 2 ^ 118 := by rw [hs'd]; ring
  clear_value s'
  have hT1 : (1 : ℝ) / 32 ≤ (Dv : ℝ) / 2 ^ 128 := by
    rw [le_div_iff₀ (by positivity)]
    have : ((2 ^ 123 : ℕ) : ℝ) ≤ Dv := by exact_mod_cast hD1
    push_cast at this; linarith only [this]
  have he' := abs_le.1 herr'
  rw [hV] at he'
  have hs'1 : 1 / 64 ≤ s' := by linarith only [he'.2, hT1, hs'0]
  have hfar' : ∀ w : Binary64, Fin64 w → s' / 2 ^ 118 < |val w - s'| := by
    intro w fw
    by_contra hn
    rw [not_lt] at hn
    have hn' := abs_le.1 hn
    have hw1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val w := by
      have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 128 := by
        rw [show (1 : ℝ) / 128 = 2 ^ (-7 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h7 : s' / 2 ^ 118 ≤ s' / 2 := div_le_div_of_nonneg_left hs'0.le (by norm_num) (by norm_num)
      exact this.trans (by linarith only [hn'.1, hs'1, h7])
    have hw2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val w * 2 ^ k := le_trans hw1 (le_mul_of_one_le_right
      (by linarith only [hw1, two_zpow_pos (-1022 : ℤ)]) (one_le_zpow₀ (by norm_num) hk0))
    have hwk : val w * 2 ^ k ≤ s * (1 + 1 / 2 ^ 118) := by
      have := mul_le_mul_of_nonneg_right (show val w ≤ s' * (1 + 1 / 2 ^ 118) by linarith only [hn'.2])
        hK0.le
      rw [mul_right_comm, hs's] at this; exact this
    have hw3 : val w * 2 ^ k < 2 ^ (1024 : ℤ) := by
      have hz : (0 : ℝ) < 2 ^ (1024 : ℤ) := by positivity
      nlinarith only [hwk, hs1, hz, hs0]
    obtain ⟨f2, v2⟩ := scale_word fw k hw1 hw2 hw3
    have := hfar _ f2
    rw [v2, ← hs's, ← sub_mul, abs_mul, abs_of_pos hK0] at this
    have h2 := mul_le_mul_of_nonneg_right hn hK0.le
    rw [div_mul_eq_mul_div] at h2
    linarith only [this, h2]
  have hB : s' / 2 ^ 118 < s' := by linarith only [hs'0]
  have hV1 : 2 ^ 134 ≤ Dv * 2 ^ 62 := by
    calc 2 ^ 134 ≤ 2 ^ 123 * 2 ^ 62 := by norm_num
      _ ≤ Dv * 2 ^ 62 := Nat.mul_le_mul_right _ hD1
  have hV2 : Dv * 2 ^ 62 < 2 ^ 191 := by
    calc Dv * 2 ^ 62 < 2 ^ 129 * 2 ^ 62 := Nat.mul_lt_mul_of_pos_right hD2 (by positivity)
      _ ≤ 2 ^ 191 := by norm_num
  have t0 := Mathri.Sinh.arcOutZ_trunc hV1 hV2 hs'0 herr' hB hfar'
  obtain ⟨fE, vE⟩ := Mathri.Sinh.wE50_spec
  have hcE := Mathri.Sinh.truncOK_abs_ge t0 fE (by
    rw [vE, abs_of_pos hs'0, abs_of_pos (show (0 : ℝ) < 1 / 2 ^ 50 by norm_num)]; linarith only [hs'1])
  have hc0 : 0 < val (ExecFloat.Binary.ofNatBits (arcOutZ (Dv * 2 ^ 62) false) : Binary64) := by
    have := t0.2.1
    by_contra hn; rw [not_lt] at hn; nlinarith only [this, hn, hs'0]
  have hc : (2 : ℝ) ^ (-1022 : ℤ) ≤
      val (ExecFloat.Binary.ofNatBits (arcOutZ (Dv * 2 ^ 62) false) : Binary64) := by
    rw [vE, abs_of_pos (show (0 : ℝ) < 1 / 2 ^ 50 by norm_num), abs_of_pos hc0] at hcE
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 50 := by
      rw [show (1 : ℝ) / 2 ^ 50 = 2 ^ (-50 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact this.trans hcE
  have t1 := Mathri.Sinh.truncOK_scale t0 hc hk0 (by
    rw [hs's]; have : (0 : ℝ) < 2 ^ (1024 : ℤ) := by positivity
    nlinarith only [hs1, this])
  rw [hs's, hkd, Mathri.Sinh.shAccB_word _ _ (Mathri.Atan.arcOutZ_lt (by omega) (by omega) false)] at t1
  exact t1

/-- `|x| < 1075·log 2` and `log 2 < 1`, from the exp path's range. -/
private theorem em_range {x : ℝ} (hlo : -emLoT < x) (hhi : x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2) :
    |x| < 1075 * Real.log 2 := by
  have h1 := Real.log_two_gt_d9
  have h2 : emLoT < 1075 * Real.log 2 := by unfold emLoT; norm_num; linarith only [h1]
  rw [abs_lt]; constructor <;> nlinarith only [hlo, hhi, h1, h2]

set_option maxRecDepth 100000 in
/-- **The accurate path on `[1/16, (1024 - 2^-45)·log 2]`.** -/
theorem emAccPZPath_trunc {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) {x : Binary64} (hx : Fin64 x) (ha : 1 / 16 ≤ val x)
    (hhi : val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2) :
    TruncOK (emAccPZF I D (wordOf x)) (Real.exp (val x) - 1) := by
  have hL0 := Mathri.Real.log2_pos
  have hL1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have hT : (0 : ℝ) < emLoT := by unfold emLoT; norm_num
  have hp : 0 < val x := lt_of_lt_of_le (by norm_num) ha
  have habs : |val x| = val x := abs_of_pos hp
  set W := ExecFloat.Binary.toNatBits x with hWd
  set X := val x / Real.log 2 with hXd
  have hX1 : X ≤ 1024 - 1 / 2 ^ 45 := by rw [hXd, div_le_iff₀ hL0]; exact hhi
  have hX0 : 1 / 2 ^ 26 ≤ X := by
    rw [hXd, le_div_iff₀ hL0]; nlinarith only [ha, hL1, hL0]
  have hEX : Real.exp (val x) = (2 : ℝ) ^ X := Mathri.Real.exp_eq_two_rpow _
  have hX2 : 17 / 16 ≤ (2 : ℝ) ^ X := by
    rw [← hEX]; have := Real.add_one_le_exp (val x); linarith only [this, ha]
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae64Red_spec_abs hI hx (em_range (by linarith only [hp, hT]) hhi)
    (by rw [habs]; linarith only [ha])
  have hfar := em_far hx (by rw [habs]; linarith only [ha]) (by linarith only [hp, hT])
    (by nlinarith only [hhi, hL0]) (not_listed hx (by rw [habs]; exact ha))
  rw [hEX, abs_of_pos (by linarith only [hX2])] at hfar
  obtain ⟨hip1, -, hY, hD1, hD2, herr⟩ := emBD_real hD hY1 hY2 hX0 (by linarith only [hX1]) hX2
  have hok : EmPOK I D W := ⟨toNatBits_lt64 x, hE1, hE2, hY, hip1, hD1, hD2⟩
  have hev : emAccPZF I D (wordOf x) = ExecFloat.Binary.ofNatBits (emAccPZW D (ae64Red I W)) :=
    emAccPZF_eval hI hL hok
  rw [hev, hEX]
  exact emB_trunc hD1 hD2 hip1 (by linarith only [hX2])
    (by have := Mathri.Exp2.two_rpow_hi hX1; linarith only [this]) herr hfar

set_option maxRecDepth 100000 in
/-- **The accurate path on `(-0x1.2b708872320e2p+5, -1/16]`.** -/
theorem emAccNZPath_trunc {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) {x : Binary64} (hx : Fin64 x) (ha : val x ≤ -(1 / 16))
    (hlo : -emLoT < val x) :
    TruncOK (emAccNZF I D (wordOf x)) (Real.exp (val x) - 1) := by
  have hL0 := Mathri.Real.log2_pos
  have hL1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith only [this]
  have hL2 : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have hT : emLoT < 37.5 := by unfold emLoT; norm_num
  have hn : val x < 0 := lt_of_le_of_lt ha (by norm_num)
  have habs : |val x| = -val x := abs_of_neg hn
  set W := ExecFloat.Binary.toNatBits x with hWd
  set X := val x / Real.log 2 with hXd
  have hX1 : X ≤ -(1 / 16) := by
    rw [hXd, div_le_iff₀ hL0]; nlinarith only [ha, hL1, hL0]
  have hX0 : -54.5 ≤ X := by
    rw [hXd, le_div_iff₀ hL0]; nlinarith only [hlo, hT, hL2]
  have hEX : Real.exp (val x) = (2 : ℝ) ^ X := Mathri.Real.exp_eq_two_rpow _
  have hX2 : (2 : ℝ) ^ X ≤ 16 / 17 := by
    rw [← hEX]
    have h1 := Real.add_one_le_exp (-val x)
    have h2 : Real.exp (val x) * Real.exp (-val x) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos (val x)
    nlinarith only [h1, h2, h3, ha]
  have hX3 : (0 : ℝ) < 2 ^ X := Real.rpow_pos_of_pos (by norm_num) X
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae64Red_spec_abs hI hx
    (em_range hlo (by nlinarith only [hn, hL0])) (by rw [habs]; linarith only [ha])
  have hfar0 := em_far hx (by rw [habs]; linarith only [ha]) hlo (by nlinarith only [hn, hL0])
    (not_listed hx (by rw [habs]; linarith only [ha]))
  rw [hEX, abs_of_neg (by linarith only [hX2])] at hfar0
  have hfar : ∀ y : Binary64, Fin64 y → (1 - (2 : ℝ) ^ X) / 2 ^ 118 < |val y - (1 - 2 ^ X)| := by
    intro y fy
    have := hfar0 (-y) (neg_fin fy)
    rw [val_neg fy, show -val y - ((2 : ℝ) ^ X - 1) = -(val y - (1 - 2 ^ X)) by ring, abs_neg,
      show -((2 : ℝ) ^ X - 1) = 1 - 2 ^ X by ring] at this
    exact this
  obtain ⟨hip1, hip2, hY, hV1, hV2, herr⟩ := emNV_real hD hY1 hY2 hX0 hX1 hX2
  have hok : EmNOK I D W := ⟨toNatBits_lt64 x, hE1, hE2, hY, hip1, hip2, hV1, hV2⟩
  have hev : emAccNZF I D (wordOf x) = ExecFloat.Binary.ofNatBits (emAccNZW D (ae64Red I W)) :=
    emAccNZF_eval hI hL hok
  rw [hev, hEX, show (2 : ℝ) ^ X - 1 = -(1 - 2 ^ X) by ring]
  have hs0 : 0 < 1 - (2 : ℝ) ^ X := by linarith only [hX2]
  have hV2' : emNV D (ae64Red I W) < 2 ^ 191 := by
    have e := (abs_le.1 herr).2
    have : (emNV D (ae64Red I W) : ℝ) / 2 ^ 190 < 2 := by
      have : (1 - (2 : ℝ) ^ X) / 2 ^ 118 ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hX3]
      linarith only [e, this, hX3]
    have : (emNV D (ae64Red I W) : ℝ) < 2 ^ 191 := by
      rw [div_lt_iff₀ (by positivity)] at this; linarith only [this]
    exact_mod_cast this
  exact arcOutZ_neg_trunc hV1 hV2
    (Mathri.Sinh.arcOutZ_trunc hV1 hV2' hs0 herr (by linarith only [hs0]) hfar)

/-! ## `2^-54 ≤ |x| < 1/16` -/

set_option maxRecDepth 100000 in
/-- **The series** on an `x` that is not listed. -/
theorem emAccSZPath_trunc {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 54 ≤ |val x|)
    (ha1 : |val x| < 1 / 16) (hn : ∀ h ∈ Mathri.TMD.expm1InHard, ExecFloat.Binary.toNatBits x ≠ h.1) :
    TruncOK (emAccSZ0IR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x) (.cons (wordOf x) .nil))) (Real.exp (val x) - 1) := by
  obtain ⟨-, -, -, -, hA, hsgn⟩ := Mathri.Atan.arc_word hx (by linarith only [ha0])
  set w := ExecFloat.Binary.toNatBits x with hwd
  obtain ⟨hX, hY, hV1, hV2, herr⟩ := emSV_real hA ha0 ha1
  rw [← hsgn] at herr
  have ha8 : arcA w * 8 ≤ aF := by
    have : (arcA w : ℝ) * 8 ≤ 2 ^ 190 := by rw [hA]; nlinarith only [ha1]
    have : ((arcA w * 8 : ℕ) : ℝ) ≤ ((aF : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; simp only [aF, Nat.cast_pow, Nat.cast_ofNat]; linarith only [this]
    exact_mod_cast this
  have hok : EmSOK w := ⟨toNatBits_lt64 x, ha8, hX, hY, hV1, hV2⟩
  rw [show wordOf x = ow w from rfl, emAccSZ0_eval hok]
  have hfar := em_far hx ha0 (by
      have : (1 : ℝ) < emLoT := by unfold emLoT; norm_num
      linarith only [ha1, neg_abs_le (val x), this])
    (by have := Real.log_two_gt_d9; linarith only [ha1, le_abs_self (val x), this]) hn
  set v := Real.exp (val x) - 1 with hvd
  have hb := Real.abs_exp_sub_one_sub_id_le (x := val x) (by linarith only [ha1, abs_nonneg (val x)])
  have hb' := abs_le.1 hb
  rw [← hvd] at hb'
  have hsq : val x ^ 2 ≤ |val x| / 16 := by
    rw [← sq_abs]; nlinarith only [ha1, abs_nonneg (val x)]
  have hp : 0 < |val x| := lt_of_lt_of_le (by norm_num) ha0
  have hv1 : |v| < 1 := by
    rw [abs_lt]; constructor <;> linarith only [hb'.1, hb'.2, hsq, ha1, neg_abs_le (val x), le_abs_self (val x)]
  have hV2' : emSV w < 2 ^ 191 := by
    have e := (abs_le.1 herr).2
    have : (emSV w : ℝ) / 2 ^ 190 < 2 := by
      have : |v| / 2 ^ 118 ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hv1]
      linarith only [e, this, hv1]
    have : (emSV w : ℝ) < 2 ^ 191 := by
      rw [div_lt_iff₀ (by positivity)] at this; linarith only [this]
    exact_mod_cast this
  have hv0 : 0 < |v| := by
    rw [abs_pos]; intro h0
    have e : Real.exp (val x) = 1 := by rw [hvd] at h0; linarith only [h0]
    rw [Real.exp_eq_one_iff] at e
    rw [e, abs_zero] at hp; exact lt_irrefl 0 hp
  unfold emAccSZW
  by_cases hs : arcS w = true
  · rw [hs] at hsgn ⊢
    simp only [↓reduceIte, neg_one_mul] at hsgn
    have hvn : v < 0 := by linarith only [hb'.2, hsgn, hsq, hp]
    rw [abs_of_neg hvn] at herr hfar hv0
    have t := Mathri.Sinh.arcOutZ_trunc hV1 hV2' hv0 herr (by linarith only [hv0]) (far_neg hfar)
    have := arcOutZ_neg_trunc hV1 hV2 t
    rwa [neg_neg] at this
  · rw [Bool.eq_false_iff.2 hs] at hsgn ⊢
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hsgn
    have hvp : 0 < v := by linarith only [hb'.1, hsgn, hsq, hp]
    rw [abs_of_pos hvp] at herr hfar hv0
    exact Mathri.Sinh.arcOutZ_trunc hV1 hV2' hv0 herr (by linarith only [hv0]) hfar

set_option maxRecDepth 100000 in
/-- **`expm1_accurate_small_in`**: the listed inputs by their brackets, the others by the series. -/
theorem emAccSZ_trunc {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 54 ≤ |val x|)
    (ha1 : |val x| < 1 / 16) :
    TruncOK (emAccSZF (wordOf x)) (Real.exp (val x) - 1) := by
  have hwx : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (toNatBits_lt64 x)
  rw [emAccSZF_eq]
  refine excIR_eval _ (fun r => TruncOK r (Real.exp (val x) - 1)) _ _ _ _ _ _ ?_ ?_ ?_
  · intro p hp _ hpa
    simp only [Exp.evalP, BitVec.xor_zero]
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    obtain ⟨-, hadj, hz, -⟩ := expm1InHard_ok h hh
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz]
    have ea : x = ExecFloat.Binary.ofNatBits h.1 := by
      rw [← hpa, hwx, ExecFloat.Binary.ofNatBits_toNatBits]
    obtain ⟨h1, h2⟩ := Mathri.TMD.expm1_in_tmd.2 h hh
    rw [← ea] at h1 h2
    exact truncOK_of_adjW hadj h1 h2
  · intro hne
    refine emAccSZPath_trunc hx ha0 ha1 fun h hh he => ?_
    exact hne (h.1, zW h.2.1 h.2.2) (List.mem_map.2 ⟨h, hh, rfl⟩) (by rw [hwx, he])
  · intro p hp
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    exact (expm1InHard_ok h hh).2.2.2

end Mathri.Expm1
