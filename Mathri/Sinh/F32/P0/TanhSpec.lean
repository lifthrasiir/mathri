/-
The binary32 `tanh` `p0` programs (`Mathri.Sinh.F32.P0.Fn`) keep their promise in every rounding
mode, with no axiom, with FMA (`tanhfFnFma_faithful`) and without (`tanhfFnB_faithful`): the
kernel is within `2^-34·tanh a` (`Mathri.Sinh.tanhKerGM_spec`), and the last rounding
`Mathri.F32.rndBF` is at least as close as rounding to nearest. From `|x| ≥ 10` the program returns
`±1`, which is `RN(tanh x)`. At `±0` it returns `x` once the kernel at `+0` rounds to `+0` in each
mode. The shell's ends are those of `Mathri.Sinh.F32.AnyMode.Tanh`, copied here.
-/
module

public import Mathri.Sinh.F32.P0.Spec
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ax_toNat nan32_isNaN sgnOr wordOf inf32 ninf32)
open Mathri.Atan (odd_sign zeros_of)
open Mathri.Exp (EfKerOK efKerFmaM_spec)
open Mathri.Exp2 (e2PolyOK63)

private theorem tanhfGW_ends (fin : BitVec 32 → Binary32) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (tanhfGW fin x) = true) ∧
    tanhfGW fin inf32 = one32 ∧ tanhfGW fin ninf32 = none32 := by
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · unfold tanhfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · unfold tanhfGW; simp +decide only [ite_true, ite_false]
  · unfold tanhfGW; simp +decide only [ite_true, ite_false]

/-- `±0` give `±0` once the result at `ax = 0` is `+0`. -/
private theorem tanhfGW_zeros {fin : BitVec 32 → Binary32} (h : fin 0#32 = ExecFloat.Binary.ofNatBits 0) :
    ∀ x : Binary32, F32.Fin32 x → F32.val x = 0 → tanhfGW fin x = x := by
  apply zeros_of
  · have e : wordOf (ExecFloat.Binary.ofNatBits 0 : Binary32) &&& 0x7fffffff#32 = 0#32 := by decide
    unfold tanhfGW; rw [e, h]; decide
  · have e : wordOf (ExecFloat.Binary.ofNatBits 0x80000000 : Binary32) &&& 0x7fffffff#32 = 0#32 := by
      decide
    unfold tanhfGW; rw [e, h]; decide

/-- From `|x| ≥ 10`: `±1`, which is `RN(tanh x)`. -/
private theorem tanhfGW_big (fin : BitVec 32 → Binary32) {x : Binary32} (hx : F32.Fin32 x)
    (hbig : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat) :
    F32.Fin32 (tanhfGW fin x) ∧
      F32.val (tanhfGW fin x) = Model.roundAt F32.fmt (Real.tanh (F32.val x)) := by
  have hw : F32.wordAbs32 0x41200000 = 10 := by unfold F32.wordAbs32; norm_num
  have hc := F32.word_cmp32 hx (c := 0x41200000) (by norm_num)
  rw [hw, ← ax_toNat] at hc
  have h10 : 10 ≤ |F32.val x| := by
    have : ¬ (wordOf x &&& 0x7fffffff#32).toNat < 0x41200000 := hbig
    rcases Nat.lt_or_ge 0x41200000 (wordOf x &&& 0x7fffffff#32).toNat with h1 | h1
    · exact (hc.2.2 h1).le
    · exact (hc.2.1 (by omega)).ge
  unfold tanhfGW
  rw [ite_eq_right_of_eq_false _ _ (eq_false hbig),
    ite_eq_left_of_eq_true _ _ (eq_true (fin_lt_inf hx)), sgnOne_sgnOr]
  obtain ⟨f1, v1⟩ := one32_val
  exact odd_rn Real.tanh_neg hx f1 (by rw [v1, tanh_rn_one h10])

/-- **The `tanhf` shell is faithful** around a kernel within `2^-34·tanh a` below `10`, rounded by
`Mathri.F32.rndBF m`. -/
private theorem tanhfGB_faithful (m : Mode) {K : BitVec 32 → Binary64}
    (hK : ∀ x : Binary32, F32.Fin32 x →
      (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat → F32.val x ≠ 0 →
      Fin64 (K (wordOf x &&& 0x7fffffff#32)) ∧
      |val (K (wordOf x &&& 0x7fffffff#32)) - Real.tanh (|F32.val x|)| ≤
        1 / 2 ^ 34 * Real.tanh (|F32.val x|))
    (hz : F32.rndBF m (K 0#32) = ExecFloat.Binary.ofNatBits 0) :
    TanhSpec32 (tanhfGW (fun ax => F32.rndBF m (K ax))) 0 := by
  have hzs := tanhfGW_zeros (fin := fun ax => F32.rndBF m (K ax)) hz
  obtain ⟨hn, hi, hni⟩ := tanhfGW_ends (fun ax => F32.rndBF m (K ax))
  refine ⟨fun x hx => ?_, hi, hni, hn, hzs⟩
  by_cases h0 : F32.val x = 0
  · rw [hzs x hx h0, h0, Real.tanh_zero, sub_zero, abs_zero]
    exact ⟨hx, mul_nonneg (by positivity) (ulp_nonneg 0)⟩
  by_cases hb : (wordOf x &&& 0x7fffffff#32).toNat < (0x41200000#32).toNat
  · have e : tanhfGW (fun ax => F32.rndBF m (K ax)) x =
        sgnOr (F32.rndBF m (K (wordOf x &&& 0x7fffffff#32))) (wordOf x) := by
      unfold tanhfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
    rw [e]
    obtain ⟨fK, eK⟩ := hK x hx hb h0
    have hF0 := tanh_nonneg' (abs_nonneg (F32.val x))
    have hK' : val (K (wordOf x &&& 0x7fffffff#32)) ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
      have := (abs_le.1 eK).2
      have h1 := Real.tanh_lt_one (|F32.val x|)
      linarith only [this, h1, hF0]
    obtain ⟨f, eW⟩ := rndBF_faithful_nonneg m fK hF0 eK (by norm_num) hK'
    obtain ⟨f', e'⟩ := odd_sign Real.tanh_neg hx f
    refine ⟨f', ?_⟩
    rw [e', abs_mul, zpow_zero, one_mul]
    have hu : F32.ulp (Real.tanh (F32.val x)) = F32.ulp (Real.tanh (|F32.val x|)) := by
      obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
      by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
      · rw [abs_of_nonneg (hs0 h)]
      · rw [abs_of_nonpos (hs1 (by omega)), Real.tanh_neg, Mathri.Sin.ulp_neg]
    rw [hu]
    have : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> simp
    rw [this, one_mul]; exact eW
  · obtain ⟨f, v⟩ := tanhfGW_big (fun ax => F32.rndBF m (K ax)) hx hb
    refine ⟨f, ?_⟩
    rw [v, zpow_zero, one_mul]
    exact F32.faithful (by rw [sub_self, abs_zero]; exact div_nonneg (ulp_nonneg _) (by norm_num))

/-- **`mathri_tanhf_p0` with FMA is faithful in every rounding mode**, with no axiom. -/
theorem tanhfFnFma_faithful {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) (m : Mode)
    (hz : F32.rndBF m (tanhKerGM m (Mathri.Exp.efKerFmaM m S.E) (shPolyFmaM m S) 0#32) =
      ExecFloat.Binary.ofNatBits 0) :
    TanhSpec32 ((tanhfFnFma S name).runM m) 0 := by
  rw [show (tanhfFnFma S name).runM m = _ from funext (tanhfFnFma_runM m S name)]
  exact tanhfGB_faithful m (fun _ hx hb h0 => tanhKerGM_spec m (efKerFmaM_spec m hI.exp hP)
    (fun _ ha h0 h1 => shPolyFmaM_spec m hI.poly ha h0 h1) hx hb h0) hz

/-- **`mathri_tanhf_p0` without FMA is faithful in every rounding mode**, with no axiom. -/
theorem tanhfFnB_faithful {S : ShWords} {c1 c2 c3 c4 c5 : ℚ} {n : ℕ} {il d3 d5 d7 d9 : ℚ}
    (hI : ShInst S c1 c2 c3 c4 c5 n il d3 d5 d7 d9)
    (hP : e2PolyOK63 c1 c2 c3 c4 c5 (1 / 2 ^ 50) = true) (name : String) (m : Mode)
    (hz : F32.rndBF m (tanhKerGM m (Mathri.Exp.efKerM m S.E) (shPolyM m S) 0#32) =
      ExecFloat.Binary.ofNatBits 0) :
    TanhSpec32 ((tanhfFnB S name).runM m) 0 := by
  rw [show (tanhfFnB S name).runM m = _ from funext (tanhfFnB_runM m S name)]
  exact tanhfGB_faithful m (fun _ hx hb h0 => tanhKerGM_spec m (efKerM_ok m hI.exp hP)
    (fun _ ha h0 h1 => shPolyM_spec m hI.poly ha h0 h1) hx hb h0) hz

end Mathri.Sinh
