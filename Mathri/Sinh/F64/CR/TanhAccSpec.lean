/-
**The accurate path of the correctly rounded binary64 `tanh` rounds right** (axiom
`Mathri.TMD.tanh_tmd`):

* `thAccPoly_spec`: on the word of `a ∈ [2^-27, 1/8)` (as the polynomial fast path calls it), the
  listed input of the axiom returns its listed word, any other runs the series; the bracket of
  `tanh a` at `2^-118·tanh a` rounds one way by the axiom from `2^-26` up, by
  `Mathri.Sinh.thCR_b27` below;
* `thAccExp_spec`: on the word of `-(a + a)`, `a ∈ [1/8, 0x40330fc1931f09ca)` (as the exp fast path
  calls it), the exponential runs.

Either way `thCRDiv` is within `2^-119·tanh a·F` of `tanh a·F` (`Mathri.Sinh.thCRDiv_spec`) and the
output rounds right (`Mathri.Sinh.thCR_out`).
-/
module

public import Mathri.Sinh.F64.CR.TanhLinAcc
public import Mathri.Sinh.F64.CR.TanhAccSer
public import Mathri.Sinh.F64.CR.TanhAccExp
import Mathri.Sinh.F64.CR.TanhTiny
public import Mathri.Sinh.F64.CR.TanhTMD
public import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Atan.F64.SpecWord
import Mathri.Sinh.F64.TanhKernel

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (aF arcA arcOut ArcAccData ArcAccInst ArcLinOK)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The series and the output, on a positive `a ∈ [2^-27, 1/8)` whose bracket rounds one way. -/
private theorem thAccSer_ok {D : ArcAccData} (hD : ArcAccInst D) {a : Binary64} (fa : Fin64 a)
    (h0 : 1 / 2 ^ 27 ≤ val a) (h1 : val a < 1 / 8)
    (hR : Model.roundAt fmt (Real.tanh (val a) - Real.tanh (val a) / 2 ^ 118) =
      Model.roundAt fmt (Real.tanh (val a) + Real.tanh (val a) / 2 ^ 118)) :
    ThSerOK D (ExecFloat.Binary.toNatBits a) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (arcOut (thCRDiv D (thSerXY (ExecFloat.Binary.toNatBits a)).1
        (thSerXY (ExecFloat.Binary.toNatBits a)).2) false) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut (thCRDiv D (thSerXY (ExecFloat.Binary.toNatBits a)).1
        (thSerXY (ExecFloat.Binary.toNatBits a)).2) false) : Binary64) =
        Model.roundAt fmt (Real.tanh (val a)) := by
  have ha : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨-, -, -, -, hA, -⟩ := Mathri.Atan.arc_word fa (by rw [abs_of_pos ha]; linarith only [h0])
  rw [abs_of_pos ha] at hA
  set w := ExecFloat.Binary.toNatBits a
  obtain ⟨hx1, hx2, hyx, hq⟩ := thSer_spec hA h0 h1
  have hT := thCR_tanh_ge ha.le h1.le
  have hT0 : 1 / 2 ^ 28 ≤ Real.tanh (val a) := by linarith only [hT, h0]
  have hT1 : Real.tanh (val a) ≤ 1 := (Real.tanh_lt_one _).le
  have hV := thCRDiv_spec hD hx1 hx2 hT0 hq
  obtain ⟨hf, hv, hv1, hv2⟩ := thCR_out hT0 hT1 hV hR
  have ha8 : arcA w * 8 ≤ aF := by
    have : (arcA w : ℝ) * 8 ≤ 2 ^ 190 := by rw [hA]; nlinarith only [h1]
    have : ((arcA w * 8 : ℕ) : ℝ) ≤ ((aF : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; simp only [aF, Nat.cast_pow, Nat.cast_ofNat]; linarith only [this]
    exact_mod_cast this
  exact ⟨⟨ha8, hx1, hx2, hyx, hv1, hv2⟩, hf, hv⟩

private theorem thCR_tanh_ninth {a : ℝ} (h0 : 1 / 8 ≤ a) : 1 / 9 ≤ Real.tanh a := by
  have hE := exp_m2a_le h0
  have hE0 := Real.exp_pos (-2 * a)
  rw [tanh_exp, le_div_iff₀ (by linarith only [hE0])]
  linarith only [hE]

/-- The exponential and the output, on `m = -2a`, `a ∈ [1/8, 20]`, whose bracket rounds one way. -/
private theorem thAccExp_ok {I : ℕ} (hI : AE64Inst I) {E : A64Data} (hE : A64DataOK E = true)
    {D : ArcAccData} (hD : ArcAccInst D) {m : Binary64} (fm : Fin64 m) {a : ℝ}
    (hm : val m = -(2 * a)) (ha0 : 1 / 8 ≤ a) (ha1 : a ≤ 20)
    (hR : Model.roundAt fmt (Real.tanh a - Real.tanh a / 2 ^ 118) =
      Model.roundAt fmt (Real.tanh a + Real.tanh a / 2 ^ 118)) :
    ThExpOK I E D (ExecFloat.Binary.toNatBits m) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (arcOut (thCRDiv D
        (thExpXY E (ae64Red I (ExecFloat.Binary.toNatBits m))).1
        (thExpXY E (ae64Red I (ExecFloat.Binary.toNatBits m))).2) false) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut (thCRDiv D
        (thExpXY E (ae64Red I (ExecFloat.Binary.toNatBits m))).1
        (thExpXY E (ae64Red I (ExecFloat.Binary.toNatBits m))).2) false) : Binary64) =
        Model.roundAt fmt (Real.tanh a) := by
  obtain ⟨he1, he2, hy, hie1, hie2, hr, hp, hq⟩ := thExpAcc_spec hI hE fm hm ha0 ha1
  set Y := ae64Red I (ExecFloat.Binary.toNatBits m)
  have hx1 : 2 ^ 197 ≤ (thExpXY E Y).1 := by simp only [thExpXY]; omega
  have hx2 : (thExpXY E Y).1 < 2 ^ 199 := by simp only [thExpXY]; omega
  have hyx : (thExpXY E Y).2 ≤ (thExpXY E Y).1 := by simp only [thExpXY]; omega
  have hT9 := thCR_tanh_ninth ha0
  have hT0 : 1 / 2 ^ 28 ≤ Real.tanh a := le_trans (by norm_num) hT9
  have hT1 : Real.tanh a ≤ 1 := (Real.tanh_lt_one _).le
  have hV := thCRDiv_spec hD hx1 hx2 hT0 hq
  obtain ⟨hf, hv, hv1, hv2⟩ := thCR_out hT0 hT1 hV hR
  exact ⟨⟨he1, he2, hy, le_trans (by norm_num) hie1, hie2, hr, hp, hx1, hx2, hyx, hv1, hv2⟩, hf, hv⟩

private theorem thCR_hardR : Fin64 (ExecFloat.Binary.ofNatBits wThHardR : Binary64) := by
  refine (fin_iff_word64 _).2 ?_
  rw [toNatBits_ofNatBits_lt _ (by norm_num)]; norm_num

/-- **The accurate path on the word of `a ∈ [2^-27, 1/8)`.** -/
theorem thAccPoly_spec {I : ℕ} (E : A64Data) {D : ArcAccData} (hD : ArcAccInst D)
    (hL : ArcLinOK D = true) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 27 ≤ val a)
    (h1 : val a < 1 / 8) :
    Fin64 (thAccF I E D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a))) ∧
      val (thAccF I E D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a))) =
        Model.roundAt fmt (Real.tanh (val a)) := by
  have ha : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  set w := ExecFloat.Binary.toNatBits a with hwd
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  have hwt : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64]
  obtain ⟨hn52, -, -, -, -, hsg⟩ := Mathri.Atan.arc_word fa (by rw [abs_of_pos ha]; linarith only [h0])
  have hw63 : w < 2 ^ 63 := by
    by_contra hc
    have : Mathri.Atan.arcS w = true := by simp only [Mathri.Atan.arcS]; simp; omega
    rw [this] at hsg
    have := abs_nonneg (val a); simp at hsg; linarith only [hsg, ha, this]
  have hlt : w < 0x40330fc1931f09ca := by
    by_contra hc
    rw [← hwd, Nat.mod_eq_of_lt hw63] at hn52
    obtain ⟨-, -, -, hv⟩ := Mathri.F64.sp64_abs fa (by rw [← hwd, Nat.mod_eq_of_lt hw63]; exact hn52)
    rw [← hwd, Nat.mod_eq_of_lt hw63, abs_of_pos ha] at hv
    have := Mathri.F64.sp64_le (a := 0x3fc0000000000000) (c := w) (by norm_num) (by omega)
    rw [← hv, show wordAbs 0x3fc0000000000000 = 1 / 8 by unfold wordAbs; norm_num] at this
    linarith only [this, h1]
  by_cases hh : w = wThHard
  · -- the listed input
    have htmd := Mathri.TMD.tanh_tmd a fa (by
      have : (2 : ℝ) ^ (-26 : ℤ) ≤ val a := by
        have := Mathri.F64.sp64_le (a := 0x3e50000000000000) (c := w) (by norm_num) (by rw [hh]; norm_num)
        rw [Mathri.Atan.sp64_wa_as] at this
        obtain ⟨-, -, -, hv⟩ := Mathri.F64.sp64_abs fa (by rw [Nat.mod_eq_of_lt hw63, hh]; norm_num)
        rw [Nat.mod_eq_of_lt hw63, abs_of_pos ha] at hv
        rw [hv]; norm_num at this ⊢; exact this
      norm_num at this ⊢; exact this) hlt
    rw [← hwd, hh] at htmd
    simp only [Mathri.TMD.tanhHard, List.lookup, wThHard] at htmd
    simp only [beq_self_eq_true] at htmd
    rw [hh, show (BitVec.ofNat 64 wThHard) = BitVec.ofNat 64 wThHard from rfl, thAccF_hard]
    exact ⟨thCR_hardR, htmd.symm ▸ rfl⟩
  · -- the series
    have hR : Model.roundAt fmt (Real.tanh (val a) - Real.tanh (val a) / 2 ^ 118) =
        Model.roundAt fmt (Real.tanh (val a) + Real.tanh (val a) / 2 ^ 118) := by
      by_cases h26 : val a < 1 / 2 ^ 26
      · exact thCR_b27 fa h0 h26
      · have htmd := Mathri.TMD.tanh_tmd a fa (not_lt.1 h26) hlt
        rw [← hwd] at htmd
        have hn : Mathri.TMD.tanhHard.lookup w = none := by
          simp only [Mathri.TMD.tanhHard, List.lookup]
          have : (w == 0x3e9e0000000000e1) = false := by
            simpa [beq_iff_eq] using hh
          rw [this]
        rw [hn] at htmd
        exact htmd
    obtain ⟨hok, hf, hv⟩ := thAccSer_ok hD fa h0 h1 hR
    rw [thAccF_ser I E hL (by rw [hwt]; exact hw63) (by rw [hwt]; exact hh)
      (by rw [hwt]; exact hok), hwt]
    exact ⟨hf, hv⟩

/-- **The accurate path on the word of `-(a + a)`, `a ∈ [1/8, 0x40330fc1931f09ca)`.** -/
theorem thAccExp_spec {I : ℕ} (hI : AE64Inst I) {E : A64Data} (hE : A64DataOK E = true)
    (hEL : A64LinOK E = true) {D : ArcAccData} (hD : ArcAccInst D) (hL : ArcLinOK D = true)
    {a : Binary64} (fa : Fin64 a) (h0 : 1 / 8 ≤ val a) (h1 : val a ≤ 20)
    (hlt : ExecFloat.Binary.toNatBits a < 0x40330fc1931f09ca) :
    Fin64 (thAccF I E D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-(a + a))))) ∧
      val (thAccF I E D (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-(a + a))))) =
        Model.roundAt fmt (Real.tanh (val a)) := by
  have ha : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨fm, vm⟩ := th_m fa (by rw [abs_of_pos ha]; linarith only [h1])
  set m := -(a + a)
  set w := ExecFloat.Binary.toNatBits m with hwd
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 m
  have hwt : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw64]
  have hm0 : val m < 0 := by rw [vm]; linarith only [ha]
  obtain ⟨-, -, -, -, -, hsg⟩ := Mathri.Atan.arc_word fm (by rw [abs_of_neg hm0, vm]; linarith only [h0])
  have hw63 : 2 ^ 63 ≤ w := by
    by_contra hc
    have : Mathri.Atan.arcS w = false := by simp only [Mathri.Atan.arcS]; simp; omega
    rw [this] at hsg
    have := abs_nonneg (val m); simp at hsg; linarith only [hsg, hm0, this]
  -- the axiom: `a` is not the listed input
  have htmd := Mathri.TMD.tanh_tmd a fa (le_trans (by norm_num) h0) hlt
  have hne : ExecFloat.Binary.toNatBits a ≠ 0x3e9e0000000000e1 := by
    intro hc
    have : val a < 1 / 8 := by
      obtain ⟨-, -, -, hv⟩ := Mathri.F64.sp64_abs fa (by
        have : ExecFloat.Binary.toNatBits a % 2 ^ 63 = 0x3e9e0000000000e1 := by
          rw [hc]; exact Nat.mod_eq_of_lt (by norm_num)
        rw [this]; norm_num)
      have hw' : ExecFloat.Binary.toNatBits a % 2 ^ 63 = 0x3e9e0000000000e1 := by
        rw [hc]; exact Nat.mod_eq_of_lt (by norm_num)
      rw [hw', abs_of_pos ha] at hv
      have := Mathri.F64.sp64_lt (a := 0x3e9e0000000000e1) (c := 0x3fc0000000000000) (by norm_num)
        (by norm_num)
      rw [← hv, show wordAbs 0x3fc0000000000000 = 1 / 8 by unfold wordAbs; norm_num] at this
      exact this
    linarith only [this, h0]
  have hn : Mathri.TMD.tanhHard.lookup (ExecFloat.Binary.toNatBits a) = none := by
    simp only [Mathri.TMD.tanhHard, List.lookup]
    have : (ExecFloat.Binary.toNatBits a == 0x3e9e0000000000e1) = false := by
      simpa [beq_iff_eq] using hne
    rw [this]
  rw [hn] at htmd
  obtain ⟨hok, hf, hv⟩ := thAccExp_ok hI hE hD fm vm h0 h1 htmd
  rw [thAccF_exp hI hEL hL (by rw [hwt]; exact hw63) (by rw [hwt]; exact hok), hwt]
  exact ⟨hf, hv⟩

end Mathri.Sinh
