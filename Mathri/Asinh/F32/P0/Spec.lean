/-
The binary32 `asinh`, `acosh` and `atanh` `p0` programs are faithful in every rounding mode, with
no axiom, around any binary64 `log2` kernel of `Mathri.Asinh.LKerOK` (`asinhfGB_faithful`, …, as
`Mathri.Asinh.F32.AnyMode.Spec` has them, with the last rounding `Mathri.F32.rndBF`, at least as
close as `RN`, `Mathri.F32.rndBF_spec`): around the kernel with FMA they are `mathri_asinhf_p0`,
`mathri_acoshf_p0`, `mathri_atanhf_p0` (`asinhfFnFma_faithful`, …), around the FMA-free kernel
their FMA-free variants (`asinhfFnB_faithful`, …).
-/
module

public import Mathri.Asinh.F32.P0.Fn
import Mathri.F32.EFT
import Mathri.F32.InShellSpec
import Mathri.Real.HypTiny
public import Mathri.Asinh.F32.Spec
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (fin_ax nan32_isNaN sgnOr wordOf)
open Mathri.Atan (odd_sign dom_ax)
open Mathri.Sinh (sgnInf nan_ge ulp_nonneg)

set_option maxRecDepth 10000

/-- A kernel within `2^-28·F` of `F ≥ 0` and below `2^7`, rounded by `rndBF m`: within an ulp of
`F`. -/
private theorem rndB_near (m : Mode) {K : Binary64} {F : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F)
    (hb : |val K - F| ≤ F / 2 ^ 28) (hhi : val K ≤ 2 ^ 7) :
    F32.Fin32 (F32.rndBF m K) ∧ |F32.val (F32.rndBF m K) - F| ≤ F32.ulp F := by
  have hKa : |val K| ≤ 2 ^ 7 := by
    rw [abs_le]; constructor
    · have := abs_le.1 hb; linarith only [this.1, hF0]
    · exact hhi
  obtain ⟨f, hw⟩ := F32.rndBF_spec m hK (hKa.trans (by rw [F32.posMax_eq]; norm_num))
  have hu := F32.half_ulp_rel F
  rw [abs_of_nonneg hF0] at hu
  have h1 : F / 2 ^ 28 ≤ 2 ^ (-25 : ℤ) * F := by
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]; linarith only [hF0]
  exact ⟨f, F32.faithful_of_le hw (hb.trans (h1.trans hu))⟩

/-- The same, made nonnegative. -/
private theorem rndB_abs (m : Mode) {K : Binary64} {F : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F)
    (hb : |val K - F| ≤ F / 2 ^ 28) (hhi : val K ≤ 2 ^ 7) :
    F32.Fin32 (ExecFloat.Binary.abs (F32.rndBF m K)) ∧
      |F32.val (ExecFloat.Binary.abs (F32.rndBF m K)) - F| ≤ F32.ulp F := by
  obtain ⟨f, hf⟩ := rndB_near m hK hF0 hb hhi
  refine ⟨F32.abs_fin f, ?_⟩
  rw [F32.val_abs f]
  refine le_trans ?_ hf
  have := abs_abs_sub_abs_le (F32.val (F32.rndBF m K)) F
  rwa [abs_of_nonneg (a := F) hF0] at this

/-- `sgnOr` of the rounded kernel at `|x|`, for an odd function. -/
private theorem oddB_faithful (m : Mode) {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32}
    (hx : F32.Fin32 x) {K : Binary64} (hK : Fin64 K) (hF0 : 0 ≤ g (|F32.val x|))
    (hb : |val K - g (|F32.val x|)| ≤ g (|F32.val x|) / 2 ^ 28) (hhi : val K ≤ 2 ^ 7) :
    F32.Fin32 (sgnOr (ExecFloat.Binary.abs (F32.rndBF m K)) (wordOf x)) ∧
      |F32.val (sgnOr (ExecFloat.Binary.abs (F32.rndBF m K)) (wordOf x)) - g (F32.val x)| ≤
        2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  obtain ⟨f, e⟩ := rndB_abs m hK hF0 hb hhi
  obtain ⟨f', e'⟩ := odd_sign hodd hx f
  refine ⟨f', ?_⟩
  rw [e', abs_mul, zpow_zero, one_mul]
  have hu : F32.ulp (g (F32.val x)) = F32.ulp (g (|F32.val x|)) := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (hs0 h)]
    · rw [abs_of_nonpos (hs1 (by omega)), hodd, Mathri.Sin.ulp_neg]
  rw [hu]
  have : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> simp
  rw [this, one_mul]; exact e

/-- **`x` itself below `2^-12`** for an odd `g` within `t³/2` of `t` and at least
`t·(1 - 2^-24)`. -/
private theorem tinyW_faithful {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t)
    (hg : ∀ t, 0 < t → t < 1 / 4096 → |g t - t| ≤ t ^ 3 / 2 ∧ t * (1 - 1 / 2 ^ 24) ≤ g t)
    {x : Binary32} (ht : |F32.val x| < 1 / 4096) :
    |F32.val x - g (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  rw [zpow_zero, one_mul]
  have g0 : g 0 = 0 := by have := hodd 0; rw [neg_zero] at this; linarith only [this]
  rcases lt_trichotomy (F32.val x) 0 with hn | hz | hp
  · set t := -F32.val x
    have h0 : 0 < t := by linarith only [hn]
    have ht' : t < 1 / 4096 := by rw [abs_of_neg hn] at ht; exact ht
    obtain ⟨h1, h2⟩ := hg t h0 ht'
    rw [show F32.val x = -t by ring, hodd, Mathri.Sin.ulp_neg,
      show -t - -g t = g t - t by ring]
    exact tiny_core h0 ht' h1 h2
  · rw [hz, g0, sub_zero, abs_zero]; exact ulp_nonneg _
  · have ht' : F32.val x < 1 / 4096 := by rw [abs_of_pos hp] at ht; exact ht
    obtain ⟨h1, h2⟩ := hg _ hp ht'
    rw [abs_sub_comm]
    exact tiny_core hp ht' h1 h2
where
  tiny_core {t G : ℝ} (h0 : 0 < t) (ht : t < 1 / 4096) (h1 : |G - t| ≤ t ^ 3 / 2)
      (h2 : t * (1 - 1 / 2 ^ 24) ≤ G) : |G - t| ≤ F32.ulp G := by
    have hu := F32.half_ulp_rel G
    rw [abs_of_nonneg (by nlinarith only [h0, h2]),
      show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hu
    have ht2 : t ^ 3 ≤ t * (1 / 2 ^ 24) := by
      have : t ^ 2 ≤ (1 / 4096) ^ 2 := pow_le_pow_left₀ h0.le ht.le 2
      nlinarith only [this, h0]
    nlinarith only [hu, ht2, h1, h2, h0]

/-! ## asinhf -/

private theorem asinhfGB_ends (m : Mode) (ker : BitVec 32 → Binary64) :
    AsinhEnds32 (asinhfGB m ker) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold asinhfGB; simp +decide only [ite_true, ite_false]
  · unfold asinhfGB; simp +decide only [ite_true, ite_false]
  · unfold asinhfGB
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · have ht := (F32.tiny_test hx).2 (by rw [h0, abs_zero]; norm_num)
    unfold asinhfGB
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fin_ax hx)),
      ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- **`asinhf` in any mode**, faithful, for a kernel within `2^-28` from `2^-12` up. -/
private theorem asinhfGB_faithful (m : Mode) {ker : BitVec 32 → Binary64}
    (hk : KerMOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.arsinh |F32.val x|)
      (fun x => 1 / 2 ^ 12 ≤ |F32.val x|)) : AsinhSpec32 (asinhfGB m ker) 0 := by
  refine ⟨fun x hx => ?_, asinhfGB_ends m ker⟩
  unfold asinhfGB
  rw [ite_eq_left_of_eq_true _ _ (eq_true (fin_ax hx))]
  by_cases ht : |F32.val x| < 1 / 4096
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((F32.tiny_test hx).2 ht))]
    refine ⟨hx, tinyW_faithful Real.arsinh_neg (fun t h0 h1 => ?_) ht⟩
    obtain ⟨a1, a2⟩ := Mathri.Real.arsinh_tiny h0 h1
    have : t ^ 3 ≤ t * (1 / 2 ^ 24) := by
      have : t ^ 2 ≤ (1 / 4096) ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
      nlinarith only [this, h0]
    refine ⟨by rw [abs_of_neg (by linarith only [a2])]; linarith only [a1], ?_⟩
    linarith only [a1, this, h0]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht ((F32.tiny_test hx).1 h)))]
    obtain ⟨fK, hF0, eK, hK⟩ := hk x hx (by
      have := not_lt.1 ht; norm_num at this ⊢; exact this)
    exact oddB_faithful m Real.arsinh_neg hx fK hF0 eK hK

/-! ## atanhf -/

private theorem atanhfGB_ends (m : Mode) (ker : BitVec 32 → Binary64) :
    AtanhEnds32 (atanhfGB m ker) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold atanhfGB; simp +decide only [ite_true, ite_false]
  · unfold atanhfGB; simp +decide only [ite_true, ite_false]
  · have h : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat :=
      fun h => hx (dom_ax.1 h)
    have h' : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat :=
      fun h' => h (lt_trans h' (by decide))
    unfold atanhfGB
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact nan32_isNaN
  · unfold atanhfGB
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · have ht := (F32.tiny_test hx).2 (by rw [h0, abs_zero]; norm_num)
    unfold atanhfGB
    rw [ite_eq_left_of_eq_true _ _ (eq_true (lt_one_ax hx (by rw [h0, abs_zero]; norm_num))),
      ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- **`atanhf` in any mode**, faithful, for a kernel within `2^-28` from `2^-12` up. -/
private theorem atanhfGB_faithful (m : Mode) {ker : BitVec 32 → Binary64}
    (hk : KerMOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.artanh |F32.val x|)
      (fun x => 1 / 2 ^ 12 ≤ |F32.val x| ∧ |F32.val x| < 1)) : AtanhSpec32 (atanhfGB m ker) 0 := by
  refine ⟨fun x hx h1 => ?_, atanhfGB_ends m ker⟩
  unfold atanhfGB
  rw [ite_eq_left_of_eq_true _ _ (eq_true (lt_one_ax hx h1))]
  by_cases ht : |F32.val x| < 1 / 4096
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((F32.tiny_test hx).2 ht))]
    refine ⟨hx, tinyW_faithful artanh_odd (fun t h0 h1 => ?_) ht⟩
    obtain ⟨a1, a2⟩ := Mathri.Real.artanh_tiny h0 h1
    refine ⟨by rw [abs_of_pos (by linarith only [a1])]; linarith only [a2], ?_⟩
    have : t * (1 / 2 ^ 24) ≥ 0 := by positivity
    linarith only [a1, this]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht ((F32.tiny_test hx).1 h)))]
    obtain ⟨fK, hF0, eK, hK⟩ := hk x hx ⟨by
      have := not_lt.1 ht; norm_num at this ⊢; exact this, h1⟩
    exact oddB_faithful m artanh_odd hx fK hF0 eK hK

/-! ## acoshf -/

private theorem acoshfGB_ends (m : Mode) (ker : BitVec 32 → Binary64) :
    AcoshEnds32 (acoshfGB m ker) := by
  refine ⟨?_, fun x hx hi => ?_⟩
  · unfold acoshfGB; simp +decide only [ite_true, ite_false]
  have hb := F32.bits32_lt x
  have h1 : ¬ (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat :=
    fun h => hx (acosh_dom.1 h)
  have h2 : ¬ (wordOf x - 0x3f800000#32).toNat < (0x40000001#32).toNat := by
    intro h
    have e : (wordOf x - 0x3f800000#32).toNat = 0x40000000 := by
      have := h1; simp only [show (0x40000000#32).toNat = 0x40000000 from rfl,
        show (0x40000001#32).toNat = 0x40000001 from rfl] at this h; omega
    have ew : ExecFloat.Binary.toNatBits x = 0x7f800000 := by
      rw [BitVec.toNat_sub, F32.wordOf_toNat] at e; simp only [BitVec.toNat_ofNat] at e
      omega
    apply hi
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ew]; rfl
  unfold acoshfGB
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  exact nan32_isNaN

/-- **`acoshf` in any mode**, faithful, for a kernel within `2^-28`. -/
private theorem acoshfGB_faithful (m : Mode) {ker : BitVec 32 → Binary64}
    (hk : KerMOK ker wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x)) :
    AcoshSpec32 (acoshfGB m ker) 0 := by
  refine ⟨fun x hx h1 => ?_, acoshfGB_ends m ker⟩
  unfold acoshfGB
  rw [ite_eq_left_of_eq_true _ _ (eq_true (acosh_dom.2 ⟨hx, h1⟩)), zpow_zero, one_mul]
  obtain ⟨fK, hF0, eK, hK⟩ := hk x hx h1
  exact rndB_near m fK hF0 eK hK

/-! ## The programs -/

section
open Mathri.Log2 (L64Words L64Inst l64PolyOK7)
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
  (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
  (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (name : String)
include hI hP

/-- **`mathri_asinhf_p0` in every mode.** -/
theorem asinhfFnFma_faithful (m : Mode) : AsinhSpec32 ((asinhfFnFma W name).runM m) 0 := by
  rw [show (asinhfFnFma W name).runM m = asinhfGB m (asinhKerGM m (l64fKerM m W)) from
    funext (asinhfFnFma_runM m W name)]
  exact asinhfGB_faithful m (asinhKerGM_ok m (l64fKerM_ok m hI hP))

/-- **`mathri_atanhf_p0` in every mode.** -/
theorem atanhfFnFma_faithful (m : Mode) : AtanhSpec32 ((atanhfFnFma W name).runM m) 0 := by
  rw [show (atanhfFnFma W name).runM m = atanhfGB m (atanhKerGM m (l64fKerM m W)) from
    funext (atanhfFnFma_runM m W name)]
  exact atanhfGB_faithful m (atanhKerGM_ok m (l64fKerM_ok m hI hP))

/-- **`mathri_acoshf_p0` in every mode.** -/
theorem acoshfFnFma_faithful (m : Mode) : AcoshSpec32 ((acoshfFnFma W name).runM m) 0 := by
  rw [show (acoshfFnFma W name).runM m = acoshfGB m (acoshKerGM m (l64fKerM m W)) from
    funext (acoshfFnFma_runM m W name)]
  exact acoshfGB_faithful m (acoshKerGM_ok m (l64fKerM_ok m hI hP))

/-- **The FMA-free `mathri_asinhf_p0` in every mode.** -/
theorem asinhfFnB_faithful (m : Mode) : AsinhSpec32 ((asinhfFnB W name).runM m) 0 := by
  rw [show (asinhfFnB W name).runM m = asinhfGB m (asinhKerGM m (l64nKerM m W)) from
    funext (asinhfFnB_runM m W name)]
  exact asinhfGB_faithful m (asinhKerGM_ok m (l64nKerM_ok m hI hP))

/-- **The FMA-free `mathri_atanhf_p0` in every mode.** -/
theorem atanhfFnB_faithful (m : Mode) : AtanhSpec32 ((atanhfFnB W name).runM m) 0 := by
  rw [show (atanhfFnB W name).runM m = atanhfGB m (atanhKerGM m (l64nKerM m W)) from
    funext (atanhfFnB_runM m W name)]
  exact atanhfGB_faithful m (atanhKerGM_ok m (l64nKerM_ok m hI hP))

/-- **The FMA-free `mathri_acoshf_p0` in every mode.** -/
theorem acoshfFnB_faithful (m : Mode) : AcoshSpec32 ((acoshfFnB W name).runM m) 0 := by
  rw [show (acoshfFnB W name).runM m = acoshfGB m (acoshKerGM m (l64nKerM m W)) from
    funext (acoshfFnB_runM m W name)]
  exact acoshfGB_faithful m (acoshKerGM_ok m (l64nKerM_ok m hI hP))

end

/-- A program run in round-to-nearest is the program. -/
theorem fn1_rn {S : (Binary32 → Binary32) → Prop} {f : Fn1} (h : S (f.runM .nearest)) :
    S f.run := by
  rwa [show f.runM .nearest = f.run from funext (Fn1.runM_nearest _)] at h

end Mathri.Asinh
