/-
The accurate paths of the binary64 `sinh_in` (axiom `Mathri.TMD.sinh_in_tmd`): on a finite `x` with
`2^-26 ≤ |x| < 1/16`, the series of `mathri_sinh_cr` (`Mathri.Sinh.shAccSV_real`, within
`2^-120·sinh a`), and from `1/16` up to the overflow word the difference of `exp`
(`Mathri.Sinh.shBD_real`, within `2^-118·sinh a`), each with `atan`'s truncating output
(`Mathri.Sinh.arcOutZ_trunc`, `shB_trunc`), truncate `sinh |x|` strictly (`shAccSPathIn_spec`,
`shAccBPathIn_spec`).
-/
module

public import Mathri.Sinh.F64.IN.SinhLinAccS
public import Mathri.Sinh.F64.IN.SinhLinAccB
public import Mathri.Sinh.F64.IN.TMD
public import Mathri.F64.EndsZ
public import Mathri.Exp.F64.CR.AccRed
import Mathri.Sinh.F64.IN.SinhAccOut
import Mathri.Sinh.F64.CR.SinhAccSSpec
import Mathri.Sinh.F64.CR.AccPath
import Mathri.Sinh.F64.SinhSpec
import Mathri.Sinh.F64.Spec
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Real.Sinh
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem wordAbs_polyIn : wordAbs 0x3fb0000000000000 = 1 / 16 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- **The accurate path on `2^-26 ≤ |x| < 1/16`**, other than the exceptions: the word program's
range of exponents, and a strict truncation of `sinh |x|`. -/
theorem shAccSPathIn_spec {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3fafffffffffffff)
    (hne : ∀ h ∈ Mathri.TMD.sinhInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    967 ≤ Mathri.Atan.arcE (ExecFloat.Binary.toNatBits x % 2 ^ 63) ∧
      Mathri.Atan.arcE (ExecFloat.Binary.toNatBits x % 2 ^ 63) ≤ 1018 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (shAccSInW (ExecFloat.Binary.toNatBits x % 2 ^ 63)) : Binary64)
        (Real.sinh |val x|) := by
  have ha1 := word_ge hx (c := 0x3e50000000000000) (by norm_num) hw1
  rw [wordAbs_tinyC] at ha1
  have ha2 := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 (by omega)
  rw [wordAbs_polyIn] at ha2
  have fa := abs_fin hx
  have va := val_abs hx
  have hWa := toNatBits_abs64 x
  obtain ⟨-, hE1, -, -, hA, -⟩ := Mathri.Atan.arc_word fa
    (by rw [va, abs_abs]; linarith only [ha1])
  rw [va, abs_abs] at hA
  rw [hWa] at hE1 hA
  have hE2 : Mathri.Atan.arcE (ExecFloat.Binary.toNatBits x % 2 ^ 63) ≤ 1018 := by
    show ExecFloat.Binary.toNatBits x % 2 ^ 63 % 2 ^ 63 / 2 ^ 52 ≤ 1018
    rw [Nat.mod_mod_of_dvd _ (dvd_refl _)]; omega
  refine ⟨le_trans (by norm_num) hE1, hE2, ?_⟩
  obtain ⟨hS1, -, herr⟩ := shAccSV_real hA ha1 ha2.le
  have hp : 0 < |val x| := by linarith only [ha1]
  have hs0 : 0 < Real.sinh |val x| := Real.sinh_pos_iff.2 hp
  -- `sinh |x| < 1`
  have hs1 : Real.sinh |val x| < 1 := by
    have ht := abs_le.1 (Mathri.Real.sinh_taylor9 hp.le (by linarith only [ha2]))
    have h1 : |val x| ≤ 1 / 16 := ha2.le
    have p3 : |val x| ^ 3 ≤ 1 := pow_le_one₀ hp.le (by linarith only [h1])
    have p5 : |val x| ^ 5 ≤ 1 := pow_le_one₀ hp.le (by linarith only [h1])
    have p7 : |val x| ^ 7 ≤ 1 := pow_le_one₀ hp.le (by linarith only [h1])
    have p9 : |val x| ^ 9 ≤ 1 := pow_le_one₀ hp.le (by linarith only [h1])
    have p11 : |val x| ^ 11 ≤ 1 := pow_le_one₀ hp.le (by linarith only [h1])
    linarith only [ht.2, h1, p3, p5, p7, p9, p11]
  have hV2 : shAccSV (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 2 ^ 191 := by
    have e := (abs_le.1 herr).2
    have : (shAccSV (ExecFloat.Binary.toNatBits x % 2 ^ 63) : ℝ) < ((2 ^ 191 : ℕ) : ℝ) := by
      have h2 : (shAccSV (ExecFloat.Binary.toNatBits x % 2 ^ 63) : ℝ) / 2 ^ 190 < 2 := by
        have h3 : Real.sinh |val x| / 2 ^ 120 ≤ Real.sinh |val x| :=
          div_le_self hs0.le (by norm_num)
        linarith only [e, hs1, h3]
      rw [div_lt_iff₀ (by positivity)] at h2
      rw [show ((2 ^ 191 : ℕ) : ℝ) = 2 * 2 ^ 190 by norm_num]; exact h2
    exact_mod_cast this
  -- the axiom, on `|x|`
  have hsa : Real.sinh (val (ExecFloat.Binary.abs x)) = Real.sinh |val x| := by rw [va]
  have hfar := Mathri.TMD.sinh_in_tmd.1 (ExecFloat.Binary.abs x) fa
    (by rw [va]; linarith only [ha1]) (by show _ < _; rw [hWa]; omega)
    (fun h hh => by rw [hWa]; exact hne h hh)
  rw [hsa, abs_of_pos hs0] at hfar
  exact arcOutZ_trunc hS1 hV2 hs0 herr (by linarith only [hs0])
    (fun w fw => lt_of_le_of_lt (div_le_div_of_nonneg_left hs0.le (by norm_num) (by norm_num))
      (hfar w fw))

set_option maxRecDepth 100000 in
/-- **The accurate path from `1/16` up to the overflow word**, other than the exceptions: the facts
its word program needs (`ShAccBOK`), and a strict truncation of `sinh |x|`. -/
theorem shAccBPathIn_spec {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true)
    {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408633ce8fb9f87d)
    (hne : ∀ h ∈ Mathri.TMD.sinhInHard, ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ h.1) :
    ShAccBOK I D (ExecFloat.Binary.toNatBits x % 2 ^ 63) ∧
      TruncOK (ExecFloat.Binary.ofNatBits (shAccBInW D (ae64Red I (ExecFloat.Binary.toNatBits x % 2 ^ 63))
        (ae64Red I (ExecFloat.Binary.toNatBits x % 2 ^ 63 + 2 ^ 63))) : Binary64) (Real.sinh |val x|) := by
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hL1 := chLog2_gt
  have ha1 := word_ge hx (c := 0x3fb0000000000000) (by norm_num) hw1
  rw [wordAbs_polyIn] at ha1
  have ha2 := word_le hx (c := 0x408633ce8fb9f87d) (by norm_num) hw2
  rw [wordAbs_hiC'] at ha2
  have fa := abs_fin hx
  have va := val_abs hx
  set W := ExecFloat.Binary.toNatBits x % 2 ^ 63 with hWd
  have hWa : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = W := toNatBits_abs64 x
  have hW63 : W < 2 ^ 63 := Nat.mod_lt _ (by positivity)
  set X := |val x| / Real.log 2 with hXd
  have hX1 : X ≤ 1025 - 1 / 2 ^ 44 := by rw [hXd, div_le_iff₀ hL0]; linarith only [ha2, hiC_le]
  have hX0 : 1 / 2 ^ 26 ≤ X := by
    rw [hXd, le_div_iff₀ hL0]
    have : Real.log 2 < 1 := by linarith only [chLog2_lt]
    nlinarith only [ha1, this, hL0]
  have hX2 : 9 / 8 ≤ (2 : ℝ) ^ X * (2 : ℝ) ^ X := by
    rw [hXd, ← Mathri.Real.exp_eq_two_rpow]
    have := Real.add_one_le_exp |val x|
    nlinarith only [this, ha1]
  -- the two reductions
  obtain ⟨hE1, hE2, hY1, hY2⟩ := ae64Red_spec_abs hI fa
    (by rw [va, abs_abs]; nlinarith only [ha2, hL1]) (by rw [va, abs_abs]; linarith only [ha1])
  rw [hWa] at hE1 hE2 hY1 hY2
  rw [va] at hY1 hY2
  set Yp := ae64Red I W with hYpd
  have hYp2 : Yp + 2 ≤ 2 ^ 140 := by
    have : (Yp : ℝ) + 2 ≤ ((2 ^ 140 : ℕ) : ℝ) := by push_cast; linarith only [hY1, hX1]
    exact_mod_cast this
  have hneg := ae64Red_neg I hW63 hYp2
  set Yn := ae64Red I (W + 2 ^ 63) with hYnd
  have hYn : (Yn : ℝ) = 2 ^ 140 - 2 - Yp := by
    have : ((Yn + Yp + 2 : ℕ) : ℝ) = ((2 ^ 140 : ℕ) : ℝ) := by rw [hneg]
    push_cast at this; linarith only [this]
  have e140 : (2 : ℝ) ^ 140 = 4096 * 2 ^ 128 := by norm_num
  have hn1 : (Yn : ℝ) ≤ (-X + 2048) * 2 ^ 128 := by rw [hYn]; linarith only [hY2, e140]
  have hn2 : (-X + 2048) * 2 ^ 128 ≤ (Yn : ℝ) + 2 := by rw [hYn]; linarith only [hY1, e140]
  -- the axiom, on `|x|`
  have hsh := sinh_two |val x|
  have hp : 0 < |val x| := by linarith only [ha1]
  have hs0 : 0 < Real.sinh |val x| := Real.sinh_pos_iff.2 hp
  have hsa : Real.sinh (val (ExecFloat.Binary.abs x)) = Real.sinh |val x| := by rw [va]
  have hfar := Mathri.TMD.sinh_in_tmd.1 (ExecFloat.Binary.abs x) fa
    (by rw [va]; linarith only [ha1]) (by show _ < _; rw [hWa]; omega)
    (fun h hh => by rw [hWa]; exact hne h hh)
  rw [hsa, abs_of_pos hs0, hsh] at hfar
  obtain ⟨hip1, -, hYp, hYn', hD1, hD2, herr⟩ := shBD_real hD hY1 hY2 hn1 hn2 hX0 hX1 hX2
  refine ⟨⟨hW63, hE1, hE2, hYp, hYn', hip1, hD1, hD2⟩, ?_⟩
  rw [hsh] at hs0 ⊢
  have hEhi := two_rpow_hi1025 hX1
  have hF0 : 0 < (2 : ℝ) ^ (-X) := Mathri.Real.two_rpow_pos (-X)
  exact shB_trunc hD1 hD2 hip1 hs0 (by linarith only [hEhi, hF0]) herr hfar

end Mathri.Sinh
