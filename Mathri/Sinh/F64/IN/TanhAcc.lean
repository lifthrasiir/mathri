/-
The accurate path of the binary64 `tanh_in` (axiom `Mathri.TMD.tanh_in_tmd`): on a positive `a`
other than the exceptions, the series of `mathri_tanh_cr` on the word of `a ∈ [2^-26, 1/8)`
(`thAccSerIn_spec`) and its exponential on the word of `-2a`, `a ∈ [1/8, 19)` (`thAccExpIn_spec`).
Either way the quotient `V` is within `2^-119·tanh a·F` of `tanh a·F` (`Mathri.Sinh.thCRDiv_spec`),
and `atan`'s truncating output (`Mathri.Sinh.arcOutZ_trunc`) truncates `tanh a` strictly, as no
binary64 lies within `2^-118·tanh a` of it.
-/
module

public import Mathri.Sinh.F64.IN.TanhLinAcc
public import Mathri.Sinh.F64.IN.TMD
public import Mathri.F64.EndsZ
public import Mathri.Exp2.F64.CR.AccKernel
import Mathri.Sinh.F64.IN.SinhAccOut
import Mathri.Sinh.F64.CR.TanhAccSer
import Mathri.Sinh.F64.CR.TanhAccExp
import Mathri.Sinh.F64.TanhKernel
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Real.Tanh
import Mathri.Sinh.F64.CR.TanhAccSpec

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (arcA arcOutZ ArcAccData ArcAccInst ArcLinOK)

set_option exponentiation.threshold 2000

/-- **The truncating output**: `V` within `2^-119·T·F` of `T·F`, `T ∈ [2^-28, 1]`, and no binary64
within `2^-118·T` of `T`. -/
private theorem thIn_out {V : ℕ} {T : ℝ} (hT0 : 1 / 2 ^ 28 ≤ T) (hT1 : T ≤ 1)
    (hV : |(V : ℝ) - T * 2 ^ 190| ≤ T * 2 ^ 190 / 2 ^ 119)
    (hfar : ∀ y : Binary64, Fin64 y → T / 2 ^ 118 < |val y - T|) :
    2 ^ 134 ≤ V ∧ V < 2 ^ 192 ∧ TruncOK (ExecFloat.Binary.ofNatBits (arcOutZ V false) : Binary64) T := by
  have hV' := abs_le.1 hV
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT0
  have hlo : 2 ^ 134 ≤ V := by
    have : (2 : ℝ) ^ 134 ≤ V := by
      have : (2 : ℝ) ^ 134 * 2 ≤ 1 / 2 ^ 28 * 2 ^ 190 := by norm_num
      nlinarith only [hV'.1, hT0, this]
    exact_mod_cast this
  have hhi : V < 2 ^ 191 := by
    have : (V : ℝ) < 2 ^ 191 := by nlinarith only [hV'.2, hT1, hT]
    exact_mod_cast this
  refine ⟨hlo, lt_trans hhi (by norm_num), arcOutZ_trunc hlo hhi hT (B := T / 2 ^ 119) ?_
    (by linarith only [hT]) fun y fy => lt_of_le_of_lt (by linarith only [hT]) (hfar y fy)⟩
  have e : (V : ℝ) / 2 ^ 190 - T = ((V : ℝ) - T * 2 ^ 190) / 2 ^ 190 := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190), div_le_iff₀ (by positivity)]
  have : T * 2 ^ 190 / 2 ^ 119 = T / 2 ^ 119 * 2 ^ 190 := by ring
  rw [← this]; exact hV

/-- No binary64 within `2^-118·tanh a` of `tanh a`, by the axiom. -/
private theorem thIn_far {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a < 19)
    (hne : ∀ h ∈ Mathri.TMD.tanhInHard, ExecFloat.Binary.toNatBits a ≠ h.1) :
    ∀ y : Binary64, Fin64 y → Real.tanh (val a) / 2 ^ 118 < |val y - Real.tanh (val a)| := by
  have hT : 0 < Real.tanh (val a) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.2 (lt_of_lt_of_le (by norm_num) h0)) (Real.cosh_pos _)
  have := Mathri.TMD.tanh_in_tmd.1 a fa h0 h1 hne
  rwa [abs_of_pos hT] at this

/-- **The series**, on the word of `a ∈ [2^-26, 1/8)` other than the exceptions. -/
theorem thAccSerIn_spec (pool : ℕ → FloatLib.Floats.Binary32) (I : ℕ) (E : A64Data) {D : ArcAccData}
    (hD : ArcAccInst D) (hL : ArcLinOK D = true) {a : Binary64} (fa : Fin64 a)
    (h63 : ExecFloat.Binary.toNatBits a < 2 ^ 63) (h0 : 1 / 2 ^ 26 ≤ val a) (h1 : val a < 1 / 8)
    (hne : ∀ h ∈ Mathri.TMD.tanhInHard, ExecFloat.Binary.toNatBits a ≠ h.1) {Γ : List Ty} (ρ : Env Γ) :
    TruncOK ((thAccInCall I E D Γ).evalP pool (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits a)) ρ))
      (Real.tanh (val a)) := by
  have ha : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  have h0' : 1 / 2 ^ 27 ≤ val a := le_trans (by norm_num) h0
  obtain ⟨-, -, -, -, hA, -⟩ := Mathri.Atan.arc_word fa (by rw [abs_of_pos ha]; linarith only [h0])
  rw [abs_of_pos ha] at hA
  set w := ExecFloat.Binary.toNatBits a with hwd
  have hwt : (BitVec.ofNat 64 w).toNat = w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 a)]
  obtain ⟨hx1, hx2, hyx, hq⟩ := thSer_spec hA h0' h1
  have hT := thCR_tanh_ge ha.le h1.le
  have hT0 : 1 / 2 ^ 28 ≤ Real.tanh (val a) := by linarith only [hT, h0']
  have hT1 : Real.tanh (val a) ≤ 1 := (Real.tanh_lt_one _).le
  have hV := thCRDiv_spec hD hx1 hx2 hT0 hq
  obtain ⟨hv1, hv2, htr⟩ := thIn_out hT0 hT1 hV (thIn_far fa h0 (by linarith only [h1]) hne)
  have ha8 : arcA w * 8 ≤ Mathri.Atan.aF := by
    have : (arcA w : ℝ) * 8 ≤ 2 ^ 190 := by rw [hA]; nlinarith only [h1]
    have : ((arcA w * 8 : ℕ) : ℝ) ≤ ((Mathri.Atan.aF : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; simp only [Mathri.Atan.aF, Nat.cast_pow, Nat.cast_ofNat]; linarith only [this]
    exact_mod_cast this
  rw [thAccInCall_ser pool I E hL ρ (by rw [hwt]; exact h63)
    (by rw [hwt]; exact ⟨ha8, hx1, hx2, hyx, hv1, hv2⟩), hwt]
  exact htr

/-- **The exponential**, on the word of `-(a + a)`, `a ∈ [1/8, 19)`. -/
theorem thAccExpIn_spec (pool : ℕ → FloatLib.Floats.Binary32) {I : ℕ} (hI : AE64Inst I) {E : A64Data}
    (hE : A64DataOK E = true) (hEL : A64LinOK E = true) {D : ArcAccData} (hD : ArcAccInst D)
    (hL : ArcLinOK D = true) {a : Binary64} (fa : Fin64 a) (h0 : 1 / 8 ≤ val a) (h1 : val a < 19)
    (hne : ∀ h ∈ Mathri.TMD.tanhInHard, ExecFloat.Binary.toNatBits a ≠ h.1) {Γ : List Ty} (ρ : Env Γ) :
    TruncOK ((thAccInCall I E D Γ).evalP pool
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (-(a + a)))) ρ)) (Real.tanh (val a)) := by
  have ha : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨fm, vm⟩ := th_m fa (by rw [abs_of_pos ha]; linarith only [h1])
  set m := -(a + a)
  set w := ExecFloat.Binary.toNatBits m with hwd
  have hwt : (BitVec.ofNat 64 w).toNat = w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 m)]
  have hm0 : val m < 0 := by rw [vm]; linarith only [ha]
  obtain ⟨-, -, -, -, -, hsg⟩ := Mathri.Atan.arc_word fm (by rw [abs_of_neg hm0, vm]; linarith only [h0])
  have hw63 : 2 ^ 63 ≤ w := by
    by_contra hc
    have : Mathri.Atan.arcS w = false := by simp only [Mathri.Atan.arcS]; simp; omega
    rw [this] at hsg
    have := abs_nonneg (val m); simp at hsg; linarith only [hsg, hm0, this]
  obtain ⟨he1, he2, hy, hie1, hie2, hr, hp, hq⟩ := thExpAcc_spec hI hE fm vm h0 (by linarith only [h1])
  set Y := ae64Red I w
  have hx1 : 2 ^ 197 ≤ (thExpXY E Y).1 := by simp only [thExpXY]; omega
  have hx2 : (thExpXY E Y).1 < 2 ^ 199 := by simp only [thExpXY]; omega
  have hyx : (thExpXY E Y).2 ≤ (thExpXY E Y).1 := by simp only [thExpXY]; omega
  have hT9 := thCR_tanh_ninth h0
  have hT0 : 1 / 2 ^ 28 ≤ Real.tanh (val a) := le_trans (by norm_num) hT9
  have hT1 : Real.tanh (val a) ≤ 1 := (Real.tanh_lt_one _).le
  have hV := thCRDiv_spec hD hx1 hx2 hT0 hq
  obtain ⟨hv1, hv2, htr⟩ := thIn_out hT0 hT1 hV (thIn_far fa (le_trans (by norm_num) h0) h1 hne)
  rw [thAccInCall_exp pool hI hEL hL ρ (by rw [hwt]; exact hw63)
    (by rw [hwt]; exact ⟨he1, he2, hy, le_trans (by norm_num) hie1, hie2, hr, hp, hx1, hx2, hyx, hv1, hv2⟩),
    hwt]
  exact htr

end Mathri.Sinh
