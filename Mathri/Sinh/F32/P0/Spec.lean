/-
The binary32 `sinh` and `cosh` `p0` programs (`Mathri.Sinh.F32.P0.Fn`) keep their promise in every
rounding mode, with no axiom, with FMA (`sinhfFnFma_faithful`, `coshfFnFma_faithful`) and without
(`sinhfFnB_faithful`, `coshfFnB_faithful`): their kernels are within `2^-41·sinh a` and
`2^-44·cosh a` (`Mathri.Sinh.sinhKerGM_spec`, `Mathri.Sinh.coshKerGM_spec`), on the `exp` kernels
of `Mathri.Exp.F32.P0.Spec` and the polynomials of `Mathri.Sinh.F32.P0.Poly` and
`Mathri.Sinh.F32.AnyMode.Poly`, and the last rounding `Mathri.F32.rndBF` is at least as close as
rounding to nearest, so faithful (`rndBF_faithful_nonneg`). The ends of the range do not round; at
`±0` the program returns `x` once the kernel at `+0` rounds to `+0` in each mode. The shells' ends
are those of `Mathri.Sinh.F32.AnyMode.Spec`, copied here.
-/
module

public import Mathri.Sinh.F32.Spec
public import Mathri.Sinh.F32.P0.Fn
import Mathri.Sinh.F32.AnyMode.Poly
import Mathri.Sin.F32.P0.Faithful
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (nan32_isNaN sgnOr wordOf inf32 ninf32)
open Mathri.Atan (odd_sign zeros_of)
open Mathri.Exp (EfKerOK EfInst efKerFmaM_spec efKerM_spec)
open Mathri.Exp2 (e2PolyOK63)

/-- A kernel within `2^-26` of `F ≥ 0` and below `2^128·(1 - 2^-21)`, rounded by
`Mathri.F32.rndBF m`: within an ulp of `F` (as `Mathri.F32.rndWF_faithful_nonneg`). -/
theorem rndBF_faithful_nonneg (m : Mode) {K : Binary64} {F c : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F)
    (hb : |val K - F| ≤ c * F) (hc : c ≤ 1 / 2 ^ 26) (hhi : val K ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) :
    F32.Fin32 (F32.rndBF m K) ∧ |F32.val (F32.rndBF m K) - F| ≤ F32.ulp F := by
  have hcF : c * F ≤ F / 2 ^ 26 := by
    have := mul_le_mul_of_nonneg_right hc hF0; linarith only [this]
  have hlo := (abs_le.1 hb).1
  have hr : |val K| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq, abs_of_nonneg (by linarith only [hlo, hcF, hF0])]
    rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]; linarith only [hhi]
  obtain ⟨f, hw⟩ := F32.rndBF_spec m hK hr
  refine ⟨f, F32.faithful_of_le hw ((?_ : |val K - F| ≤ 2 ^ (-25 : ℤ) * |F|).trans
    (F32.half_ulp_rel F))⟩
  rw [abs_of_nonneg hF0, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
  linarith only [hb, hcF, hF0]

/-- `Mathri.Exp.efKerM m` as an `exp` kernel of `Mathri.Exp.EfKerOK`. -/
theorem efKerM_ok (m : Mode) {E : Mathri.Exp.EfWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst E c1 c2 c3 c4 c5 n il) (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) :
    EfKerOK (Mathri.Exp.efKerM m E) :=
  fun _ hx hlo hhi => efKerM_spec m hI hP hx hlo hhi

/-! ## sinhf -/

private theorem sinhfGW_ends (fin : BitVec 32 → Binary32) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (sinhfGW fin x) = true) ∧
    sinhfGW fin inf32 = inf32 ∧ sinhfGW fin ninf32 = ninf32 ∧
    (∀ x : Binary32, F32.Fin32 x → 2 ^ 128 ≤ Real.sinh (F32.val x) → sinhfGW fin x = inf32) ∧
    (∀ x : Binary32, F32.Fin32 x → Real.sinh (F32.val x) ≤ -2 ^ 128 →
      sinhfGW fin x = ninf32) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h => ?_, fun x hx h => ?_⟩
  · unfold sinhfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · unfold sinhfGW; simp +decide only [ite_true, ite_false]
  · unfold sinhfGW; simp +decide only [ite_true, ite_false]
  · have hs : 2 ^ 128 ≤ |Real.sinh (F32.val x)| := h.trans (le_abs_self _)
    have hp : 0 < F32.val x := Real.sinh_pos_iff.1 (by linarith only [h])
    have hw : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      by_contra hc; have := (F32.val_word_sign x hx).2.1 (by omega); linarith only [this, hp]
    unfold sinhfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_below hx hs)),
      ite_eq_left_of_eq_true _ _ (eq_true (fin_lt_inf hx)), sgnInf_eq,
      ite_eq_left_of_eq_true _ _ (eq_true hw)]
  · have hs : 2 ^ 128 ≤ |Real.sinh (F32.val x)| := by
      rw [abs_of_neg (by linarith only [h])]; linarith only [h]
    have hn : F32.val x < 0 := Real.sinh_neg_iff.1 (by linarith only [h])
    have hw : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
      intro hc; have := (F32.val_word_sign x hx).1 hc; linarith only [this, hn]
    unfold sinhfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false (not_below hx hs)),
      ite_eq_left_of_eq_true _ _ (eq_true (fin_lt_inf hx)), sgnInf_eq,
      ite_eq_right_of_eq_false _ _ (eq_false hw)]

/-- `±0` give `±0` once the result at `ax = 0` is `+0`. -/
private theorem sinhfGW_zeros {fin : BitVec 32 → Binary32} (h : fin 0#32 = ExecFloat.Binary.ofNatBits 0) :
    ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → sinhfGW fin x = x := by
  apply zeros_of
  · have e : wordOf (ExecFloat.Binary.ofNatBits 0 : Binary32) &&& 0x7fffffff#32 = 0#32 := by decide
    unfold sinhfGW; rw [e, h]; decide
  · have e : wordOf (ExecFloat.Binary.ofNatBits 0x80000000 : Binary32) &&& 0x7fffffff#32 = 0#32 := by
      decide
    unfold sinhfGW; rw [e, h]; decide

/-- **The `sinhf` shell is faithful** around a kernel within `2^-41·sinh a`, rounded by
`Mathri.F32.rndBF m`. -/
private theorem sinhfGB_faithful (m : Mode) {K : BitVec 32 → Binary64}
    (hK : ∀ x : Binary32, F32.Fin32 x → |F32.val x| ≤ 11719932 / 131072 → F32.val x ≠ 0 →
      Fin64 (K (wordOf x &&& 0x7fffffff#32)) ∧
      |val (K (wordOf x &&& 0x7fffffff#32)) - Real.sinh (|F32.val x|)| ≤
        1 / 2 ^ 41 * Real.sinh (|F32.val x|) ∧
      val (K (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21))
    (hz : F32.rndBF m (K 0#32) = ExecFloat.Binary.ofNatBits 0) :
    SinhSpec32 (sinhfGW (fun ax => F32.rndBF m (K ax))) 0 := by
  have hzs := sinhfGW_zeros (fin := fun ax => F32.rndBF m (K ax)) hz
  obtain ⟨hn, hi, hni, ho, hno⟩ := sinhfGW_ends (fun ax => F32.rndBF m (K ax))
  refine ⟨fun x hx hs => ?_, ho, hno, hi, hni, hn, hzs⟩
  by_cases h0 : F32.val x = 0
  · rw [hzs x hx h0, h0, Real.sinh_zero, sub_zero, abs_zero]
    exact ⟨hx, mul_nonneg (by positivity) (ulp_nonneg 0)⟩
  have hb := below_thr_sinh hx hs
  have e : sinhfGW (fun ax => F32.rndBF m (K ax)) x =
      sgnOr (F32.rndBF m (K (wordOf x &&& 0x7fffffff#32))) (wordOf x) := by
    unfold sinhfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
  rw [e]
  obtain ⟨fK, eK, hK⟩ := hK x hx (abs_le_thr hx hb) h0
  have hF0 : 0 ≤ Real.sinh (|F32.val x|) := Real.sinh_nonneg_iff.2 (abs_nonneg _)
  obtain ⟨f, eW⟩ := rndBF_faithful_nonneg m fK hF0 eK (by norm_num) hK
  obtain ⟨f', e'⟩ := odd_sign Real.sinh_neg hx f
  refine ⟨f', ?_⟩
  rw [e', abs_mul, zpow_zero, one_mul]
  have hu : F32.ulp (Real.sinh (F32.val x)) = F32.ulp (Real.sinh (|F32.val x|)) := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (hs0 h)]
    · rw [abs_of_nonpos (hs1 (by omega)), Real.sinh_neg, Mathri.Sin.ulp_neg]
  rw [hu]
  have : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> simp
  rw [this, one_mul]; exact eW

/-- **`mathri_sinhf_p0` with FMA is faithful in every rounding mode**, with no axiom. -/
theorem sinhfFnFma_faithful {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) (m : Mode)
    (hz : F32.rndBF m (sinhKerGM m (Mathri.Exp.efKerFmaM m S.E) (shPolyFmaM m S) 0#32) =
      ExecFloat.Binary.ofNatBits 0) :
    SinhSpec32 ((sinhfFnFma S name).runM m) 0 := by
  rw [show (sinhfFnFma S name).runM m = _ from funext (sinhfFnFma_runM m S name)]
  exact sinhfGB_faithful m (fun _ hx hr h0 => sinhKerGM_spec m (efKerFmaM_spec m hI.exp hP)
    (fun _ ha h0 h1 => shPolyFmaM_spec m hI.poly ha h0 h1) hx hr h0) hz

/-- **`mathri_sinhf_p0` without FMA is faithful in every rounding mode**, with no axiom. -/
theorem sinhfFnB_faithful {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) (m : Mode)
    (hz : F32.rndBF m (sinhKerGM m (Mathri.Exp.efKerM m S.E) (shPolyM m S) 0#32) =
      ExecFloat.Binary.ofNatBits 0) :
    SinhSpec32 ((sinhfFnB S name).runM m) 0 := by
  rw [show (sinhfFnB S name).runM m = _ from funext (sinhfFnB_runM m S name)]
  exact sinhfGB_faithful m (fun _ hx hr h0 => sinhKerGM_spec m (efKerM_ok m hI.exp hP)
    (fun _ ha h0 h1 => shPolyM_spec m hI.poly ha h0 h1) hx hr h0) hz

/-! ## coshf -/

private theorem coshfGW_ends (fin : BitVec 32 → Binary32) :
    (∀ x : Binary32, F32.Fin32 x → 2 ^ 128 ≤ Real.cosh (F32.val x) → coshfGW fin x = inf32) ∧
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (coshfGW fin x) = true) ∧
    coshfGW fin inf32 = inf32 ∧ coshfGW fin ninf32 = inf32 := by
  refine ⟨fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · have hnb : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x42b2d4fd#32).toNat := by
      intro hc
      have := (small_of_le (abs_nonneg _) (abs_le_thr hx hc)).1
      rw [Real.cosh_abs] at this
      linarith only [this, h]
    unfold coshfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnb),
      ite_eq_left_of_eq_true _ _ (eq_true (fin_lt_inf hx))]
    rfl
  · unfold coshfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · unfold coshfGW; simp +decide only [ite_true, ite_false]
  · unfold coshfGW; simp +decide only [ite_true, ite_false]

/-- **The `coshf` shell is faithful** around `cosh`'s kernel on an `exp` kernel `EK`, rounded by
`Mathri.F32.rndBF m`. -/
private theorem coshfGB_faithful (m : Mode) {EK : Binary32 → Binary64} (hE : EfKerOK EK) :
    CoshSpec32 (coshfGW (fun ax => F32.rndBF m (coshKerGM m EK ax))) 0 := by
  refine ⟨fun x hx hs => ?_, coshfGW_ends _⟩
  have hb := below_thr hx hs
  have e : coshfGW (fun ax => F32.rndBF m (coshKerGM m EK ax)) x =
      F32.rndBF m (coshKerGM m EK (wordOf x &&& 0x7fffffff#32)) := by
    unfold coshfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
  rw [e]
  obtain ⟨fK, eK, hK⟩ := coshKerGM_spec m hE hx (abs_le_thr hx hb)
  have hF0 : 0 ≤ Real.cosh (F32.val x) := (Real.cosh_pos _).le
  obtain ⟨f, eW⟩ := rndBF_faithful_nonneg m fK hF0 eK (by norm_num) hK
  exact ⟨f, by rw [zpow_zero, one_mul]; exact eW⟩

/-- **`mathri_coshf_p0` with FMA is faithful in every rounding mode**, with no axiom. -/
theorem coshfFnFma_faithful {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst S.E c1 c2 c3 c4 c5 n il)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) (m : Mode) :
    CoshSpec32 ((coshfFnFma S name).runM m) 0 := by
  rw [show (coshfFnFma S name).runM m = _ from funext (coshfFnFma_runM m S name)]
  exact coshfGB_faithful m (efKerFmaM_spec m hI hP)

/-- **`mathri_coshf_p0` without FMA is faithful in every rounding mode**, with no axiom. -/
theorem coshfFnB_faithful {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il : ℚ}
    (hI : EfInst S.E c1 c2 c3 c4 c5 n il)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) (m : Mode) :
    CoshSpec32 ((coshfFnB S name).runM m) 0 := by
  rw [show (coshfFnB S name).runM m = _ from funext (coshfFnB_runM m S name)]
  exact coshfGB_faithful m (efKerM_ok m hI hP)

end Mathri.Sinh
