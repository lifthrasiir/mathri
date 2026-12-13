/-
**The accurate paths of the correctly rounded binary64 `sinh` keep their promise** (axiom
`Mathri.TMD.sinh_tmd`): on a finite `x` with `2^-26 ≤ |x| < 1/16`, the series on the word of
`a = |x|` (`shAccSPath_spec`), and from `1/16` up to the overflow word the difference of `exp`
(`shAccBPath_spec`), are finite and hold `RN(sinh |x|)`.

The axiom applies to `|x|` (`shCR_tmd`: `sinh |x| ≤ cosh x < 2^1024`). The series lies within
`2^-120·sinh a` of `sinh a` (`Mathri.Sinh.shAccSV_real`) and `atan`'s output rounds it; the
difference rounds right by `Mathri.Sinh.shAccB_spec`, on the reductions of `exp` as in `cosh`
(`Mathri.Sinh.chAccPathF_spec`), with `4^X = e^(2a) ≥ (1 + a)^2 ≥ 9/8`.
-/
module

import Mathri.Sinh.F64.CR.SinhAccSSpec
public import Mathri.Sinh.F64.CR.SinhLinAccS
import Mathri.Sinh.F64.CR.SinhAccBSpec
public import Mathri.Sinh.F64.CR.SinhLinAccB
import Mathri.Sinh.F64.CR.SinhTMD
public import Mathri.Sinh.F64.CR.AccPath
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Sinh.F64.SinhSpec
import Mathri.Atan.F64.CR.AccOut
import Mathri.F64.Abs
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow_toNat)
open Mathri.IR

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The accurate path on `[2^-26, 1/16)`, as a function of the word. -/
def shAccSF (w : BitVec 64) : Binary64 :=
  (shAccSCall []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

/-- By the call's lemma on both sides: unfolding the closed program instead takes the kernel half a
minute. -/
theorem shAccSCall_ir : AccIR shAccSCall shAccSF := fun _Γ ρ w =>
  (Mathri.Atan.arc_call_top _ "sinh_accurate_small" .cold (shAccSIR [.u64]) w ρ).trans
    (Mathri.Atan.arc_call_top _ "sinh_accurate_small" .cold (shAccSIR [.u64]) w .nil).symm

/-- The accurate path on `[1/16, ∞)`, as a function of the word. -/
def shAccBF (I : ℕ) (D : A64Data) (w : BitVec 64) : Binary64 :=
  (shAccBCall I D []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w .nil)

theorem shAccBCall_ir (I : ℕ) (D : A64Data) : AccIR (shAccBCall I D) (shAccBF I D) := fun _Γ ρ w =>
  (call_top _ "sinh_accurate" .cold (shAccBIR I D [.u64]) w ρ).trans
    (call_top _ "sinh_accurate" .cold (shAccBIR I D [.u64]) w .nil).symm

/-- The axiom on `|x|`. -/
private theorem shCR_tmd {x : Binary64} (hx : Fin64 x) (ha : 1 / 2 ^ 26 ≤ |val x|)
    (hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408633ce8fb9f87d) :
    Model.roundAt fmt (Real.sinh |val x| - Real.sinh |val x| / 2 ^ 118) =
      Model.roundAt fmt (Real.sinh |val x| + Real.sinh |val x| / 2 ^ 118) := by
  have fa := abs_fin hx
  have va := val_abs hx
  have hs0 : 0 ≤ Real.sinh |val x| := Real.sinh_nonneg_iff.2 (abs_nonneg _)
  have hlt : |Real.sinh (val (ExecFloat.Binary.abs x))| < 2 ^ 1024 := by
    rw [va, abs_of_nonneg hs0]
    have h1 := Real.sinh_lt_cosh |val x|
    rw [Real.cosh_abs] at h1
    exact h1.trans (cosh_lt_of_word hx (by omega))
  have h := Mathri.TMD.sinh_tmd _ fa (by rw [va, abs_abs]; exact ha) hlt
  unfold Mathri.TMD.sinhB at h
  rwa [va, abs_of_nonneg hs0] at h

theorem wordAbs_polyC : wordAbs 0x3fb0000000000000 = 1 / 16 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- **The accurate path on `2^-26 ≤ |x| < 1/16`.** -/
theorem shAccSPath_spec {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x3fafffffffffffff) :
    Fin64 (shAccSF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))) ∧
      val (shAccSF (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))) =
        Model.roundAt fmt (Real.sinh |val x|) := by
  have ha1 := word_ge hx (c := 0x3e50000000000000) (by norm_num) hw1
  rw [wordAbs_tinyC] at ha1
  have ha2 := (word_cmp hx (c := 0x3fb0000000000000) (by norm_num)).1 (by omega)
  rw [wordAbs_polyC] at ha2
  have fa := abs_fin hx
  have va := val_abs hx
  have hWa := toNatBits_abs64 x
  set w := ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) with hwd
  obtain ⟨-, hE1, -, -, hA, -⟩ := Mathri.Atan.arc_word fa
    (by rw [va, abs_abs]; linarith only [ha1])
  rw [va, abs_abs] at hA
  have hE2 : Mathri.Atan.arcE w ≤ 1018 := by
    show w % 2 ^ 63 / 2 ^ 52 ≤ 1018
    rw [hWa, Nat.mod_mod_of_dvd _ (dvd_refl _)]; omega
  have hw64 : (BitVec.ofNat 64 w).toNat = w :=
    ow_toNat (by rw [hWa]; exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by norm_num))
  have hev : shAccSF (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits (shAccSW w) := by
    unfold shAccSF
    rw [shAccSCall_eval _ _ (by rw [hw64]; exact le_trans (by norm_num) hE1) (by rw [hw64]; exact hE2), hw64]
  obtain ⟨hS1, hS2, herr⟩ := shAccSV_real hA ha1 ha2.le
  obtain ⟨fo, vo⟩ := Mathri.Atan.arcOut_spec hS1 hS2 false
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at vo
  rw [hev]
  refine ⟨fo, ?_⟩
  rw [show shAccSW w = Mathri.Atan.arcOut (shAccSV w) false from rfl, vo]
  have hs0 : 0 ≤ Real.sinh |val x| := Real.sinh_nonneg_iff.2 (abs_nonneg _)
  exact round_eq_of_tmd64 (by positivity) (shCR_tmd hx ha1 (by omega))
    (herr.trans (div_le_div_of_nonneg_left hs0 (by norm_num) (by norm_num)))

set_option maxRecDepth 100000 in
/-- **The accurate path from `1/16` up to the overflow word.** -/
theorem shAccBPath_spec {I : ℕ} (hI : AE64Inst I) {D : A64Data} (hD : A64DataOK D = true)
    (hL : A64LinOK D = true) {x : Binary64} (hx : Fin64 x)
    (hw1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3fb0000000000000)
    (hw2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ 0x408633ce8fb9f87d) :
    Fin64 (shAccBF I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))) ∧
      val (shAccBF I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)))) =
        Model.roundAt fmt (Real.sinh |val x|) := by
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hL1 := chLog2_gt
  have ha1 := word_ge hx (c := 0x3fb0000000000000) (by norm_num) hw1
  rw [wordAbs_polyC] at ha1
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
  -- the axiom
  have hsh := sinh_two |val x|
  have htmd := shCR_tmd hx (by linarith only [ha1]) hw2
  rw [hsh] at htmd
  obtain ⟨hip1, -, hYp, hYn', hD1, hD2, hfin, hval⟩ :=
    shAccB_spec hD (Yp := Yp) (Yn := Yn) (X := X) hY1 hY2 hn1 hn2 hX0 hX1 hX2 htmd
  have hok : ShAccBOK I D W := ⟨hW63, hE1, hE2, hYp, hYn', hip1, hD1, hD2⟩
  have hev : shAccBF I D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x))) =
      ExecFloat.Binary.ofNatBits (shAccBW D Yp Yn) := by
    unfold shAccBF
    rw [hWa]
    exact shAccBCall_eval _ hI hL .nil hok
  rw [hev, hsh]
  exact ⟨hfin, hval⟩

end Mathri.Sinh
