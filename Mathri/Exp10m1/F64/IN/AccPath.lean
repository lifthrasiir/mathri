/-
**The accurate path of the binary64 `exp10m1_in` truncates strictly** (axiom
`Mathri.TMD.exp10m1_in_tmd`), on a finite `x ≠ 0` from the lower end up to `1024·log10 2`, but the
integers `1 … 15` (`accZ_trunc`):

* `|x| < 1/32` (`accZ_S`): `cr`'s series puts `z = N·2^(ie' - 2176)` within `2^-124·y` below
  `y = |10^x - 1|` (`Mathri.Exp10m1.asN_spec`); the axiom leaves no binary64 in `[z, y]`, so the
  truncating output truncates `y` (`outZ_trunc`), and the sign bit of `x` gives that of `10^x - 1`;
* the listed inputs: the end toward zero of their brackets;
* `x ≥ 1/32` (`accZ_P`) and `x ≤ -1/32` (`accZ_N`): `expm1_in`'s truncations of `2^X - 1`
  (`Mathri.Expm1.emB_trunc`, `Mathri.Sinh.arcOutZ_trunc`) on `X = x·log2 10`, with the bounds of
  `cr` (`Mathri.Expm1.emBD_real`, `emNV_real`) on `exp10`'s reduction.
-/
module

public import Mathri.Exp10m1.F64.IN.LinAcc
public import Mathri.Exp10m1.F64.IN.TMD
public import Mathri.Exp10m1.Spec
public import Mathri.Expm1.F64.Fn
public import Mathri.Expm1.F64.IN.LinAcc
public import Mathri.F64.EndsZ
import Mathri.Exp10m1.F64.IN.OutZ
import Mathri.Exp10m1.F64.IN.Shell
import Mathri.Exp10m1.F64.CR.AccSPath
import Mathri.Exp10m1.F64.CR.AccSReal
import Mathri.Exp10m1.F64.Spec
import Mathri.Expm1.F64.IN.AccPath
import Mathri.Expm1.F64.CR.AccP
import Mathri.Expm1.F64.CR.AccN
import Mathri.Sinh.F64.IN.SinhAccOut
import Mathri.Exp10.F64.Spec
import Mathri.Exp10.Real
import Mathri.Exp.F64.Spec
import Mathri.Exp2.F64.Spec
import Mathri.Real.Exp2
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.EndsS
import Mathri.F64.ExcIR

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Exp (word_le ae64Red)
open Mathri.Atan (arcE arcM)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The listed inputs lie at `|x| ≥ 1/32`, their words and ends are words, and the ends are
adjacent. -/
theorem exp10m1InHard_ok : ∀ h ∈ Mathri.TMD.exp10m1InHard,
    0x3fa0000000000000 ≤ h.1 % 2 ^ 63 ∧ adjW h.2.1 h.2.2 = true ∧ zW h.2.1 h.2.2 < 2 ^ 64 ∧
      h.1 < 2 ^ 64 := by
  decide +kernel

/-- No listed input below `1/32`. -/
theorem not_hard_S {W : ℕ} (h : W % 2 ^ 63 < 0x3fa0000000000000) :
    ∀ h ∈ Mathri.TMD.exp10m1InHard, W ≠ h.1 := by
  intro p hp he
  have := (exp10m1InHard_ok p hp).1
  rw [← he] at this
  omega

/-- The far side for `-v`. -/
private theorem far_neg {v B : ℝ} (h : ∀ y : Binary64, Fin64 y → B < |val y - v|) :
    ∀ y : Binary64, Fin64 y → B < |val y - -v| := by
  intro y fy
  have := h (-y) (neg_fin fy)
  rwa [val_neg fy, show -val y - v = -(val y - -v) by ring, abs_neg] at this

/-! ## `0 < |x| < 1/32` -/

set_option maxRecDepth 100000 in
/-- **The accurate path on `0 < |x| < 1/32`.** -/
theorem accZ_S (I : ℕ) (D : A64Data) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (ha : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fa0000000000000) :
    TruncOK (accZF I D (Mathri.Expm1.wordOf x)) (e10m1 (val x)) := by
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  have h1 : |val x| < 1 / 32 := by
    have := (word_cmp hx (c := 0x3fa0000000000000) (by norm_num)).1 ha
    rwa [show wordAbs 0x3fa0000000000000 = 1 / 32 by unfold wordAbs; norm_num] at this
  obtain ⟨hE1, hE2, hzr⟩ := as_word hx h0 h1
  set w := wS W with hwd
  set ng := decide (2 ^ 63 ≤ W) with hng
  obtain ⟨g1, g2⟩ := ln10_mem'
  have hax : 0 < |val x| := abs_pos.2 h0
  have hz : zr w ≤ 29 / 400 * 2 ^ 128 := by
    rw [hzr]
    have : |val x| * Real.log 10 ≤ 29 / 400 := by nlinarith only [h1, g2, hax, g1]
    nlinarith only [this]
  obtain ⟨t1, t2, n1, n2⟩ := asN_spec (ng := ng) hE2 hz
  have hok : ASOK ng w := ⟨toNatBits_lt64 _, hE1, hE2, t1, t2⟩
  have hev : accZF I D (Mathri.Expm1.wordOf x) = ExecFloat.Binary.ofNatBits (asWZ ng w) :=
    accZF_S I D hW ha hok
  rw [hev]
  -- the sign, and `y = |10^x - 1|`
  have hvs := val_word_sign x hx
  have hsg : (if ng then -1 else 1) * (zr w / 2 ^ 128) = val x * Real.log 10 := by
    rw [hzr, mul_div_assoc, div_self (by positivity), mul_one]
    by_cases hs : W < 2 ^ 63
    · have hd : ng = false := by rw [hng]; simp; omega
      rw [hd, abs_of_nonneg (hvs.1 hs)]; simp
    · have hd : ng = true := by rw [hng]; simp; omega
      rw [hd, abs_of_nonpos (hvs.2.1 (by omega))]; simp
  have hE10 : Real.exp (val x * Real.log 10) = (10 : ℝ) ^ val x := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hsg, hE10] at n1 n2
  set Y := (10 : ℝ) ^ val x - 1 with hYd
  set y := |Y| with hyd
  -- the axiom on `y`
  have hlo : -(285971887188207 / 2 ^ 44 : ℝ) < val x := by
    have := neg_abs_le (val x); linarith only [this, h1]
  have hhi : (10 : ℝ) ^ val x - 1 < 2 ^ 1024 := by
    have : (10 : ℝ) ^ val x ≤ 10 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [le_abs_self (val x), h1])
    rw [Real.rpow_one] at this; linarith only [this]
  have hfar := Mathri.TMD.exp10m1_in_tmd.1 x hx h0 hlo hhi (not_exact_S ha) (not_hard_S ha)
  rw [← hYd] at hfar
  have hfary : ∀ g : Binary64, Fin64 g → y / 2 ^ 118 < |val g - y| := by
    rcases le_or_gt 0 Y with hp | hn
    · rw [hyd, abs_of_nonneg hp]; rw [abs_of_nonneg hp] at hfar; exact hfar
    · rw [hyd, abs_of_neg hn]; rw [abs_of_neg hn] at hfar; exact far_neg hfar
  -- the output
  have hB : asB ng w ≤ 1 := by unfold asB; omega
  have hN : 2 ^ 128 ≤ asN ng w ∧ asN ng w < 2 ^ 129 := by
    unfold asN; unfold asB at hB ⊢
    split_ifs with h <;> omega
  have hNe : (asN ng w : ℝ) * 2 ^ asB ng w * 2 ^ ((arcE w : ℤ) - 1662) =
      ((2 ^ 128 + asN ng w % 2 ^ 128 : ℕ) : ℝ) * 2 ^ (((arcE w + 514 + asB ng w : ℕ) : ℤ) - 2176) := by
    rw [show 2 ^ 128 + asN ng w % 2 ^ 128 = asN ng w by omega]
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 2; push_cast; ring
  rw [hNe] at n1 n2
  have hmin : (2 : ℝ) ^ (-1074 : ℤ) ≤ y := by
    refine le_trans ?_ n2
    have hN0 : (2 : ℝ) ^ 128 ≤ ((2 ^ 128 + asN ng w % 2 ^ 128 : ℕ) : ℝ) := by push_cast; linarith only
      [(Nat.cast_nonneg (asN ng w % 2 ^ 128) : (0 : ℝ) ≤ _)]
    have hz0 : (0 : ℝ) < 2 ^ (((arcE w + 514 + asB ng w : ℕ) : ℤ) - 2176) := by positivity
    have e : (2 : ℝ) ^ (-1074 : ℤ) ≤ 2 ^ 128 * 2 ^ (((arcE w + 514 + asB ng w : ℕ) : ℤ) - 2176) := by
      rw [show (2 : ℝ) ^ 128 = 2 ^ (128 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      have h975 : 975 ≤ arcE w + 514 + asB ng w := by omega
      have : (975 : ℤ) ≤ ((arcE w + 514 + asB ng w : ℕ) : ℤ) := by exact_mod_cast h975
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact e.trans (mul_le_mul_of_nonneg_right hN0 hz0.le)
  have hie1 : 973 ≤ arcE w + 514 + asB ng w := by omega
  have hie2 : arcE w + 514 + asB ng w ≤ 3071 := by omega
  have t := outZ_trunc (R := asN ng w % 2 ^ 128) (ie' := arcE w + 514 + asB ng w)
    (Nat.mod_lt _ (by norm_num)) hie1 hie2 hmin n1 n2 hfary
  have hlow : a64OutIn (asN ng w % 2 ^ 128) (arcE w + 514 + asB ng w) % 2 ^ 63 < 2 ^ 63 :=
    Nat.mod_lt _ (by norm_num)
  unfold asWZ
  by_cases hs : W < 2 ^ 63
  · have hd : ng = false := by rw [hng]; simp; omega
    rw [hd]; rw [hd] at t
    simp only [Bool.false_eq_true, ite_false, add_zero]
    have hp : 0 ≤ val x := hvs.1 hs
    have : (1 : ℝ) ≤ 10 ^ val x := Real.one_le_rpow (by norm_num) hp
    rw [hyd, abs_of_nonneg (by rw [hYd]; linarith only [this])] at t
    exact t
  · have hd : ng = true := by rw [hng]; simp; omega
    rw [hd]; rw [hd] at t hlow
    simp only [ite_true]
    obtain ⟨nf, nv⟩ := neg_word
      (w := a64OutIn (asN true w % 2 ^ 128) (arcE w + 514 + asB true w) % 2 ^ 63 + 2 ^ 63)
      (by omega) (by omega)
    rw [Nat.add_sub_cancel] at nf nv
    have f2 := nf.2 t.1
    have hn : val x ≤ 0 := hvs.2.1 (by omega)
    have : (10 : ℝ) ^ val x ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) hn
    rw [hyd, abs_of_nonpos (by rw [hYd]; linarith only [this])] at t
    have t' := truncOK_neg t
    rw [neg_neg] at t'
    exact truncOK_congr t' f2 (by rw [nv f2, val_neg t.1])

/-! ## `|x| ≥ 1/32` -/

private theorem wa32 : wordAbs 0x3fa0000000000000 = 1 / 32 := by unfold wordAbs; norm_num

/-- `2^X ≥ 1 + X·log 2`. -/
private theorem two_rpow_ge (X : ℝ) : 1 + X * (6931 / 10000) ≤ (2 : ℝ) ^ X ∨ X < 0 := by
  rcases lt_or_ge X 0 with h | h
  · exact Or.inr h
  left
  rw [Mathri.Real.two_rpow_eq]
  have h1 := Real.add_one_le_exp (X * Real.log 2)
  have h2 : (6931 / 10000 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  nlinarith only [h1, h2, h]

set_option maxRecDepth 100000 in
/-- **The accurate path on `1/32 ≤ x < 0x1.34413509f79ffp8`**, `x` neither listed nor an integer. -/
theorem accZ_P {I : ℕ} (hI : Mathri.Exp10.AE10Inst I) {D : A64Data} (hD : A64DataOK D = true)
    {x : Binary64} (hx : Fin64 x)
    (ha : 0x3fa0000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (hs : ExecFloat.Binary.toNatBits x < 0x40734413509f79ff)
    (hex : Mathri.TMD.exp10m1Exact64.contains (ExecFloat.Binary.toNatBits x) = false)
    (hn : ∀ h ∈ Mathri.TMD.exp10m1InHard, ExecFloat.Binary.toNatBits x ≠ h.1) :
    EmP10OK I D (ExecFloat.Binary.toNatBits x) ∧
      TruncOK (ExecFloat.Binary.ofNatBits (Mathri.Expm1.emAccPZW D (ae64Red I (ExecFloat.Binary.toNatBits x))))
        (e10m1 (val x)) := by
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  have h0 : 2 ^ 52 ≤ W % 2 ^ 63 := by omega
  have hp := (sign_word hx h0).1 (by omega)
  have hge := word_ge hx (c := 0x3fa0000000000000) (by norm_num) (by omega)
  rw [wa32, abs_of_pos hp] at hge
  have hle := word_le hx (c := 0x40734413509f79fe) (by norm_num) (by omega)
  rw [Exp10.wordAbs_hiT', abs_of_pos hp] at hle
  set L := Real.log 10 / Real.log 2 with hLd
  have hL1 : (33219 / 10000 : ℝ) < L := Exp10.log2_10_mem.1
  set X := val x * L with hXd
  have hX1 : X ≤ 1024 - 1 / 2 ^ 45 := (ge_mul hle).trans Exp10.hiT_le
  have hX0' : 1 / 32 * (33219 / 10000) ≤ X := by nlinarith only [hge, hL1]
  have hX0 : 1 / 2 ^ 26 ≤ X := le_trans (by norm_num) hX0'
  have hEX : (10 : ℝ) ^ val x = 2 ^ X := Exp10.exp10_eq_two_rpow _
  have hX2 : 17 / 16 ≤ (2 : ℝ) ^ X := by
    rcases two_rpow_ge X with h | h
    · linarith only [h, hX0']
    · linarith only [h, hX0']
  have hlt : (2 : ℝ) ^ X < 2 ^ (1024 : ℕ) := by
    have := Mathri.Real.two_rpow_lt (show X < ((1024 : ℕ) : ℝ) by push_cast; linarith only [hX1])
    rwa [Real.rpow_natCast] at this
  obtain ⟨hE1, hE2, hY1, hY2⟩ := Mathri.Exp10.ae10Red_spec hI hx
    (by rw [abs_lt]; constructor <;> linarith only [hX1, hX0]) (by rw [abs_of_pos hp]; linarith only [hge])
  have hfar := Mathri.TMD.exp10m1_in_tmd.1 x hx hp.ne' (by linarith only [hp])
    (by rw [hEX]; linarith only [hlt]) hex hn
  rw [hEX, abs_of_pos (by linarith only [hX2])] at hfar
  obtain ⟨hip1, -, hY, hD1, hD2, herr⟩ :=
    Mathri.Expm1.emBD_real hD hY1 hY2 hX0 (by linarith only [hX1]) hX2
  refine ⟨⟨hW, hE1, hE2, hY, hip1, hD1, hD2⟩, ?_⟩
  rw [e10m1_eq]
  exact Mathri.Expm1.emB_trunc hD1 hD2 hip1 (by linarith only [hX2])
    (by have := Mathri.Exp2.two_rpow_hi hX1; linarith only [this]) herr hfar

set_option maxRecDepth 100000 in
/-- **The accurate path on `-0x1.041704c068efp4 < x ≤ -1/32`**, `x` not listed. -/
theorem accZ_N {I : ℕ} (hI : Mathri.Exp10.AE10Inst I) {D : A64Data} (hD : A64DataOK D = true)
    {x : Binary64} (hx : Fin64 x)
    (ha : 0x3fa0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)
    (hlo : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403041704c068ef0)
    (hn : ∀ h ∈ Mathri.TMD.exp10m1InHard, ExecFloat.Binary.toNatBits x ≠ h.1) :
    EmN10OK I D (ExecFloat.Binary.toNatBits x) ∧
      TruncOK (ExecFloat.Binary.ofNatBits (Mathri.Expm1.emAccNZW D (ae64Red I (ExecFloat.Binary.toNatBits x))))
        (e10m1 (val x)) := by
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  have h0 : 2 ^ 52 ≤ W % 2 ^ 63 := by omega
  have hneg := (sign_word hx h0).2 hs
  have hge := word_ge hx (c := 0x3fa0000000000000) (by norm_num) (by omega)
  rw [wa32, abs_of_neg hneg] at hge
  have hle := word_le hx (c := 0x403041704c068eef) (by norm_num) (by omega)
  rw [aM54', abs_of_neg hneg] at hle
  have hlt' := (word_cmp hx (c := 0x403041704c068ef0) (by norm_num)).1 hlo
  rw [aM54, abs_of_neg hneg] at hlt'
  set L := Real.log 10 / Real.log 2 with hLd
  have hL1 : (33219 / 10000 : ℝ) < L := Exp10.log2_10_mem.1
  set X := val x * L with hXd
  have hX0 : -54.5 ≤ X := by
    have := ge_mul hle; rw [neg_mul] at this
    have h2 := M54_le
    have : -(val x * L) ≤ 54 := by linarith only [this, h2]
    linarith only [this]
  have hX1' : X ≤ -(1 / 32 * (33219 / 10000)) := by nlinarith only [hge, hL1]
  have hX1 : X ≤ -(1 / 16) := hX1'.trans (by norm_num)
  have hEX : (10 : ℝ) ^ val x = 2 ^ X := Exp10.exp10_eq_two_rpow _
  have hX3 := Mathri.Real.two_rpow_pos X
  have hX2 : (2 : ℝ) ^ X ≤ 16 / 17 := by
    have hmul : (2 : ℝ) ^ X * 2 ^ (-X) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    rcases two_rpow_ge (-X) with h | h
    · nlinarith only [h, hX1', hmul, hX3]
    · linarith only [h, hX1']
  obtain ⟨hE1, hE2, hY1, hY2⟩ := Mathri.Exp10.ae10Red_spec hI hx
    (by rw [abs_lt]; constructor <;> linarith only [hX1, hX0]) (by rw [abs_of_neg hneg]; linarith only [hge])
  have hex : Mathri.TMD.exp10m1Exact64.contains W = false := by
    rcases hc : Mathri.TMD.exp10m1Exact64.contains W with _ | _
    · rfl
    · have hm : W ∈ Mathri.TMD.exp10m1Exact64 := by simpa using hc
      have := (exp10m1Exact64_ge W hm).2
      omega
  have hfar0 := Mathri.TMD.exp10m1_in_tmd.1 x hx hneg.ne (by linarith only [hlt'])
    (by rw [hEX]; norm_num; linarith only [hX2]) hex hn
  rw [hEX, abs_of_neg (by linarith only [hX2])] at hfar0
  have hfar : ∀ y : Binary64, Fin64 y → (1 - (2 : ℝ) ^ X) / 2 ^ 118 < |val y - (1 - 2 ^ X)| := by
    intro y fy
    have := hfar0 (-y) (neg_fin fy)
    rw [val_neg fy, show -val y - ((2 : ℝ) ^ X - 1) = -(val y - (1 - 2 ^ X)) by ring, abs_neg,
      show -((2 : ℝ) ^ X - 1) = 1 - 2 ^ X by ring] at this
    exact this
  obtain ⟨hip1, hip2, hY, hV1, hV2, herr⟩ := Mathri.Expm1.emNV_real hD hY1 hY2 hX0 hX1 hX2
  refine ⟨⟨hW, hE1, hE2, hY, hip1, hip2, hV1, hV2⟩, ?_⟩
  rw [e10m1_eq, show (2 : ℝ) ^ X - 1 = -(1 - 2 ^ X) by ring]
  have hs0 : 0 < 1 - (2 : ℝ) ^ X := by linarith only [hX2]
  have hV2' : Mathri.Expm1.emNV D (ae64Red I W) < 2 ^ 191 := by
    have e := (abs_le.1 herr).2
    have : (Mathri.Expm1.emNV D (ae64Red I W) : ℝ) / 2 ^ 190 < 2 := by
      have : (1 - (2 : ℝ) ^ X) / 2 ^ 118 ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith only [hX3]
      linarith only [e, this, hX3]
    have : (Mathri.Expm1.emNV D (ae64Red I W) : ℝ) < 2 ^ 191 := by
      rw [div_lt_iff₀ (by positivity)] at this; linarith only [this]
    exact_mod_cast this
  exact Mathri.Expm1.arcOutZ_neg_trunc hV1 hV2
    (Mathri.Sinh.arcOutZ_trunc hV1 hV2' hs0 herr (by linarith only [hs0]) hfar)

/-! ## The cold function -/

set_option maxRecDepth 100000 in
/-- **`exp10m1_accurate_in` truncates strictly**, on a finite `x ≠ 0` from the lower end up to
`0x1.34413509f79ffp8`, but the integers `1 … 15`. -/
theorem accZ_trunc {I : ℕ} (hI : Mathri.Exp10.AE10Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0)
    (hr : ExecFloat.Binary.toNatBits x < 0x40734413509f79ff ∨
      (2 ^ 63 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403041704c068ef0))
    (hex : Mathri.TMD.exp10m1Exact64.contains (ExecFloat.Binary.toNatBits x) = false) :
    TruncOK (accZF I D (Mathri.Expm1.wordOf x)) (e10m1 (val x)) := by
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  by_cases ha : W % 2 ^ 63 < 0x3fa0000000000000
  · exact accZ_S I D hx h0 ha
  have hev := accZF_L I D hW (by omega)
  rw [show Mathri.Expm1.wordOf x = ow W from rfl, hev]
  refine excIR_eval _ (fun r => TruncOK r (e10m1 (val x))) _ _ _ _ _ _ ?_ ?_ ?_
  · intro p hp _ hpa
    simp only [Exp.evalP, BitVec.xor_zero]
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    obtain ⟨-, hadj, hz, -⟩ := exp10m1InHard_ok h hh
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hz]
    have ea : x = ExecFloat.Binary.ofNatBits h.1 := by
      rw [← hpa, ow_toNat hW]; exact (ExecFloat.Binary.ofNatBits_toNatBits x).symm
    obtain ⟨h1, h2⟩ := Mathri.TMD.exp10m1_in_tmd.2 h hh
    rw [← ea] at h1 h2
    exact truncOK_of_adjW hadj h1 h2
  · intro hne
    have hn : ∀ h ∈ Mathri.TMD.exp10m1InHard, W ≠ h.1 := fun h hh he =>
      hne (h.1, zW h.2.1 h.2.2) (List.mem_map.2 ⟨h, hh, rfl⟩) (by rw [ow_toNat hW]; exact he)
    by_cases hs : W < 2 ^ 63
    · obtain ⟨hok, t⟩ := accZ_P hI hD hx (by omega) (by omega) hex hn
      rw [accZL_P hI hL hs hok]; exact t
    · obtain ⟨hok, t⟩ := accZ_N hI hD hx (by omega) (by omega) (by omega) hn
      rw [accZL_N hI hL (by omega) hok]; exact t
  · intro p hp
    obtain ⟨h, hh, rfl⟩ := List.mem_map.1 hp
    exact (exp10m1InHard_ok h hh).2.2.2

end Mathri.Exp10m1
