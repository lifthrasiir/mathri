/-
**The accurate path of the correctly rounded binary64 `exp10m1` keeps its promise for `|x| ≥ 1/32`**
(axiom `Mathri.TMD.exp10m1_tmd`): `expm1`'s differences of `2^X` (`Mathri.Expm1.emAccP_spec`,
`emAccN_spec`) on `X = x·log2 10`, so `2^X = 10^x`, from `exp10`'s reduction
(`Mathri.Exp10.ae10Red_spec`); `x = 16`, where `10^16 - 1` is a midpoint, rounds `10^16 + (-1)`.
-/
module

public import Mathri.Exp10m1.F64.CR.LinAcc
public import Mathri.Exp10m1.F64.CR.TMD
public import Mathri.Expm1.F64.CR.AccP
public import Mathri.Expm1.F64.CR.AccN
public import Mathri.Expm1.F64.Fn
public import Mathri.Exp10m1.Spec
import Mathri.Exp10m1.F64.Spec
import Mathri.Exp10.F64.Spec
import Mathri.Exp10.Real
import Mathri.Exp.F64.Spec
import Mathri.Real.Exp2
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Exp (word_le ae64Red)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `2^X ≥ 1 + X·log 2`. -/
private theorem two_rpow_ge (X : ℝ) : 1 + X * (6931 / 10000) ≤ (2 : ℝ) ^ X ∨ X < 0 := by
  rcases lt_or_ge X 0 with h | h
  · exact Or.inr h
  left
  rw [Mathri.Real.two_rpow_eq]
  have h1 := Real.add_one_le_exp (X * Real.log 2)
  have h2 : (6931 / 10000 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  nlinarith only [h1, h2, h]

private theorem wa32 : wordAbs 0x3fa0000000000000 = 1 / 32 := by unfold wordAbs; norm_num

private theorem L_ge : (33219 / 10000 : ℝ) < Real.log 10 / Real.log 2 := Exp10.log2_10_mem.1

set_option maxRecDepth 100000 in
/-- **The accurate path on `1/32 ≤ x < 0x1.34413509f79ffp8`, `x ≠ 16`.** -/
theorem accPath_P {I : ℕ} (hI : Mathri.Exp10.AE10Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) {x : Binary64} (hx : Fin64 x)
    (ha : 0x3fa0000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (hs : ExecFloat.Binary.toNatBits x < 0x40734413509f79ff)
    (h16 : ExecFloat.Binary.toNatBits x ≠ 0x4030000000000000) :
    Fin64 (accF I D (Mathri.Expm1.wordOf x)) ∧
      val (accF I D (Mathri.Expm1.wordOf x)) = Model.roundAt fmt (e10m1 (val x)) := by
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  have hm : W % 2 ^ 63 = W := Nat.mod_eq_of_lt (by omega)
  have h0 : 2 ^ 52 ≤ W % 2 ^ 63 := by omega
  have hp := (sign_word hx h0).1 (by omega)
  have hge := word_ge hx (c := 0x3fa0000000000000) (by norm_num) (by omega)
  rw [wa32, abs_of_pos hp] at hge
  have hle := word_le hx (c := 0x40734413509f79fe) (by norm_num) (by omega)
  rw [Exp10.wordAbs_hiT', abs_of_pos hp] at hle
  set L := Real.log 10 / Real.log 2 with hLd
  have hL1 := L_ge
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
  have htmd := Mathri.TMD.exp10m1_tmd x hx hp.ne' (by linarith only [hp])
    (by rw [hEX]; linarith only [hlt]) h16
  unfold Mathri.TMD.exp10m1B at htmd
  rw [hEX, abs_of_pos (by linarith only [hX2])] at htmd
  obtain ⟨hip1, -, hY, hD1, hD2, hfin, hval⟩ := Mathri.Expm1.emAccP_spec hD hY1 hY2 hX0 hX1 hX2 htmd
  have hok : EmP10OK I D W := ⟨hW, hE1, hE2, hY, hip1, hD1, hD2⟩
  have hev : accF I D (Mathri.Expm1.wordOf x) = ExecFloat.Binary.ofNatBits (Mathri.Expm1.emAccPW D (ae64Red I W)) :=
    accF_P hI hL ha (by omega) h16 hok
  rw [hev, e10m1_eq]
  exact ⟨hfin, hval⟩

set_option maxRecDepth 100000 in
/-- **The accurate path on `-0x1.041704c068efp4 < x ≤ -1/32`.** -/
theorem accPath_N {I : ℕ} (hI : Mathri.Exp10.AE10Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) {x : Binary64} (hx : Fin64 x)
    (ha : 0x3fa0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x)
    (hlo : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x403041704c068ef0) :
    Fin64 (accF I D (Mathri.Expm1.wordOf x)) ∧
      val (accF I D (Mathri.Expm1.wordOf x)) = Model.roundAt fmt (e10m1 (val x)) := by
  set W := ExecFloat.Binary.toNatBits x with hWd
  have hW := toNatBits_lt64 x
  have h0 : 2 ^ 52 ≤ W % 2 ^ 63 := by omega
  have hn := (sign_word hx h0).2 hs
  have hge := word_ge hx (c := 0x3fa0000000000000) (by norm_num) (by omega)
  rw [wa32, abs_of_neg hn] at hge
  have hle := word_le hx (c := 0x403041704c068eef) (by norm_num) (by omega)
  rw [aM54', abs_of_neg hn] at hle
  have hlt' := (word_cmp hx (c := 0x403041704c068ef0) (by norm_num)).1 hlo
  rw [aM54, abs_of_neg hn] at hlt'
  set L := Real.log 10 / Real.log 2 with hLd
  have hL1 := L_ge
  set X := val x * L with hXd
  have hX0 : -54.5 ≤ X := by
    have := ge_mul hle; rw [neg_mul] at this
    have h2 := M54_le
    have : -(val x * L) ≤ 54 := by linarith only [this, h2]
    linarith only [this]
  have hX1' : X ≤ -(1 / 32 * (33219 / 10000)) := by nlinarith only [hge, hL1]
  have hX1 : X ≤ -(1 / 16) := hX1'.trans (by norm_num)
  have hEX : (10 : ℝ) ^ val x = 2 ^ X := Exp10.exp10_eq_two_rpow _
  have hX2 : (2 : ℝ) ^ X ≤ 16 / 17 := by
    have hmul : (2 : ℝ) ^ X * 2 ^ (-X) = 1 := by
      rw [← Real.rpow_add (by norm_num)]; simp
    have hpos := Mathri.Real.two_rpow_pos X
    rcases two_rpow_ge (-X) with h | h
    · nlinarith only [h, hX1', hmul, hpos]
    · linarith only [h, hX1']
  obtain ⟨hE1, hE2, hY1, hY2⟩ := Mathri.Exp10.ae10Red_spec hI hx
    (by rw [abs_lt]; constructor <;> linarith only [hX1, hX0]) (by rw [abs_of_neg hn]; linarith only [hge])
  have htmd := Mathri.TMD.exp10m1_tmd x hx hn.ne (by linarith only [hlt'])
    (by rw [hEX]; have := Mathri.Real.two_rpow_pos X; norm_num; linarith only [hX2]) (by omega)
  unfold Mathri.TMD.exp10m1B at htmd
  rw [hEX, abs_of_neg (by linarith only [hX2]), neg_sub] at htmd
  obtain ⟨hip1, hip2, hY, hV1, hV2, hfin, hval⟩ := Mathri.Expm1.emAccN_spec hD hY1 hY2 hX0 hX1 hX2 htmd
  have hok : EmN10OK I D W := ⟨hW, hE1, hE2, hY, hip1, hip2, hV1, hV2⟩
  have hev : accF I D (Mathri.Expm1.wordOf x) = ExecFloat.Binary.ofNatBits (Mathri.Expm1.emAccNW D (ae64Red I W)) :=
    accF_N hI hL ha hs hok
  rw [hev, e10m1_eq]
  exact ⟨hfin, hval⟩

/-- **The accurate path at `x = 16`**: `RN(10^16 + (-1)) = RN(10^16 - 1)`. -/
theorem accPath_16 (I : ℕ) (D : A64Data) {x : Binary64}
    (h16 : ExecFloat.Binary.toNatBits x = 0x4030000000000000) :
    Fin64 (accF I D (Mathri.Expm1.wordOf x)) ∧
      val (accF I D (Mathri.Expm1.wordOf x)) = Model.roundAt fmt (e10m1 (val x)) := by
  have hw : Mathri.Expm1.wordOf x = ow 0x4030000000000000 := by
    unfold Mathri.Expm1.wordOf; rw [h16]
  have hx16 : x = ExecFloat.Binary.ofNatBits 0x4030000000000000 := by
    rw [← h16, ExecFloat.Binary.ofNatBits_toNatBits]
  obtain ⟨-, v16⟩ := of_decodes (w := 0x4030000000000000) (q := 16) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := wE16) (q := 10 ^ 16) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wM1) (q := -1) (by decide +kernel)
  have hp : (ExecFloat.Binary.ofNatBits wE16 + ExecFloat.Binary.ofNatBits wM1 : Binary64) =
      ExecFloat.Binary.ofNatBits wE16 := by decide +kernel
  have fs : Fin64 (ExecFloat.Binary.ofNatBits wE16 + ExecFloat.Binary.ofNatBits wM1 : Binary64) := by
    rw [hp]; exact f1
  rw [hw, accF_16, hx16, v16]
  refine ⟨fs, ?_⟩
  rw [add_val fs, v1, v2]
  unfold e10m1
  congr 1
  rw [show ((16 : ℚ) : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  push_cast; ring

end Mathri.Exp10m1
