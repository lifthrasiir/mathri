/-
The binary32 `atan` `p0` program is faithful in every rounding mode, with no axiom, around any core
`K` of `Mathri.Atan.AtCoreOK` (`atanfGB_faithful`, as `Mathri.Atan.F32.AnyMode.Spec` has it, with
the last rounding `Mathri.F32.rndBF`, at least as close as `RN`, `Mathri.F32.rndBF_spec`): around
the core with FMA it is `mathri_atanf_p0` (`atanfFnFma_faithful`), around the FMA-free core its
FMA-free variant (`atanfFnB_faithful`).
-/
module

public import Mathri.Atan.F32.P0.AtanFn
import Mathri.Atan.F32.AnyMode.Tiny
public import Mathri.Atan.F32.Spec
import Mathri.Sin.F32.P0.Faithful
import Mathri.F32.RndW
import Mathri.F64.Err
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ax_toNat fin_ax nan32_isNaN nan_ax sgnOr wordOf)

/-- A kernel within `2^-30·F` of `F ∈ [0, 4]`, rounded by `rndBF m` and made nonnegative: within
an ulp of `F`. -/
private theorem rndB_abs (m : Mode) {K : Binary64} {F : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F)
    (hF4 : F ≤ 4) (hb : |val K - F| ≤ F / 2 ^ 30) :
    F32.Fin32 (ExecFloat.Binary.abs (F32.rndBF m K)) ∧
      |F32.val (ExecFloat.Binary.abs (F32.rndBF m K)) - F| ≤ F32.ulp F := by
  have hKa : |val K| ≤ 5 := by
    have := abs_le_of_sub hb; rw [abs_of_nonneg hF0] at this; linarith only [this, hF4]
  obtain ⟨f, hw⟩ := F32.rndBF_spec m hK (hKa.trans (by rw [F32.posMax_eq]; norm_num))
  have hu := F32.half_ulp_rel F
  rw [abs_of_nonneg hF0] at hu
  have h1 : F / 2 ^ 30 ≤ 2 ^ (-25 : ℤ) * F := by
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]; linarith only [hF0]
  have hf := F32.faithful_of_le hw (hb.trans (h1.trans hu))
  refine ⟨F32.abs_fin f, ?_⟩
  rw [F32.val_abs f]
  refine le_trans ?_ hf
  have := abs_abs_sub_abs_le (F32.val (F32.rndBF m K)) F
  rwa [abs_of_nonneg (a := F) hF0] at this

/-- The odd functions off the tiny branch: the sign of `x` on a nonnegative result within an ulp
of `g |x|`. -/
private theorem oddB_faithful (m : Mode) {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32}
    (hx : F32.Fin32 x)
    {K : Binary64} (hK : Fin64 K) (hF0 : 0 ≤ g (|F32.val x|)) (hF4 : g (|F32.val x|) ≤ 4)
    (hb : |val K - g (|F32.val x|)| ≤ g (|F32.val x|) / 2 ^ 30) :
    F32.Fin32 (sgnOr (ExecFloat.Binary.abs (F32.rndBF m K)) (wordOf x)) ∧
      |F32.val (sgnOr (ExecFloat.Binary.abs (F32.rndBF m K)) (wordOf x)) - g (F32.val x)| ≤
        2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  obtain ⟨f, e⟩ := rndB_abs m hK hF0 hF4 hb
  obtain ⟨f', e'⟩ := odd_sign hodd hx f
  refine ⟨f', ?_⟩
  rw [e', abs_mul, zpow_zero, one_mul]
  have hu : F32.ulp (g (F32.val x)) = F32.ulp (g (|F32.val x|)) := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (hs0 h)]
    · rw [abs_of_nonpos (hs1 (by omega)), hodd, ulp_neg]
  rw [hu]
  have : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> simp
  rw [this, one_mul]; exact e

/-- The tiny branch: `x` itself, within `2^-24·g |x|` of `g |x|`. -/
private theorem oddW_tiny {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32}
    (hF0 : 0 ≤ g (|F32.val x|))
    (hb : |(|F32.val x|) - g (|F32.val x|)| ≤ 1 / 2 ^ 24 * g (|F32.val x|)) :
    |F32.val x - g (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  rw [zpow_zero, one_mul]
  have hu := F32.ulp_ge (g (F32.val x))
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  rcases le_total 0 (F32.val x) with h | h
  · rw [abs_of_nonneg h] at hb hF0
    rw [abs_of_nonneg hF0] at hu
    exact hb.trans hu
  · have ex : F32.val x = -|F32.val x| := by rw [abs_of_nonpos h, neg_neg]
    generalize |F32.val x| = a at ex hb hF0
    rw [ex, hodd, ulp_neg, show -a - -g a = -(a - g a) by ring, abs_neg]
    rw [ex, hodd, abs_neg, abs_of_nonneg hF0, ulp_neg] at hu
    exact hb.trans hu

/-- A zero `x` is in the tiny branch. -/
private theorem zero_tiny {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := by
  obtain ⟨-, -, hnz, -⟩ := F32.val_word_sign x hx
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by by_contra h; exact hnz h h0
  rw [ax_toNat, hw]; decide

/-! ## atanf -/

private theorem atanfGB_ends (m : Mode) (ker : BitVec 32 → Binary64) :
    AtanEnds32 (atanfGB m ker) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h1 := nan_ax hx
    have h0 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    unfold atanfGB
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h0),
      ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact nan32_isNaN
  · unfold atanfGB; simp +decide only [ite_true, ite_false]
  · unfold atanfGB; simp +decide only [ite_true, ite_false]
  · unfold atanfGB; rw [ite_eq_left_of_eq_true _ _ (eq_true (zero_tiny hx h0))]

/-- **`atanf` around a core of `AtCoreOK` is faithful in the mode `m`.** -/
private theorem atanfGB_faithful (m : Mode) {K : Binary64 → Binary64} (hK : AtCoreOK K) :
    AtanSpec32 (atanfGB m (atanKerGM m K)) 0 := by
  refine ⟨fun x hx => ?_, atanfGB_ends m _⟩
  have hA0 := abs_nonneg (F32.val x)
  obtain ⟨h0, h2⟩ := atan_bnd _ hA0
  by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
  · have e : atanfGB m (atanKerGM m K) x = x := by
      unfold atanfGB; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    rw [e]
    exact ⟨hx, oddW_tiny Real.arctan_neg h0 (tiny_atan_real hA0 (tiny_lt hx ht))⟩
  · have e : atanfGB m (atanKerGM m K) x = sgnOr (ExecFloat.Binary.abs (F32.rndBF m
        (atanKerGM m K (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
      unfold atanfGB
      rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
        ite_eq_left_of_eq_true _ _ (eq_true (fin_ax hx))]
    rw [e]
    obtain ⟨hk, hb⟩ := atanKerGM_spec m hK hx (tiny_ge hx ht)
    exact oddB_faithful m Real.arctan_neg hx hk h0 h2 hb

/-! ## The programs -/

section
variable {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) (name : String) (m : Mode)
include hI

/-- **`mathri_atanf_p0` is faithful in every rounding mode**, with no axiom. -/
theorem atanfFnFma_faithful : AtanSpec32 ((atanfFnFma W name).runM m) 0 := by
  rw [show (atanfFnFma W name).runM m = _ from funext (atanfFnFma_runM m W name)]
  exact atanfGB_faithful m (atKFmaM_ok m hI)

/-- **The FMA-free `mathri_atanf_p0` is faithful in every rounding mode**, with no axiom. -/
theorem atanfFnB_faithful : AtanSpec32 ((atanfFnB W name).runM m) 0 := by
  rw [show (atanfFnB W name).runM m = _ from funext (atanfFnB_runM m W name)]
  exact atanfGB_faithful m (atKM_ok m hI)

end

/-- A program faithful in every mode is in round-to-nearest. -/
theorem fn1_rn {S : (Binary32 → Binary32) → Prop} {f : Fn1} (h : S (f.runM .nearest)) :
    S f.run := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Atan
