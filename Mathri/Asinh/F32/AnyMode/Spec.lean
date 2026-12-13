/-
The binary32 `asinh`, `acosh` and `atanh` programs that keep their promise in every rounding mode
(`Mathri.Asinh.asinhfFnW` and the like): faithful in every mode, with no axiom. The kernels are
within `2^-28` (`asinhKerM_ok` and the like) and the last rounding is on the words
(`Mathri.F32.rndWF`, the same in every mode), at least as close as rounding to nearest
(`F32.faithful_of_le`). Below `2^-12`, `asinhf` and `atanhf` return `x`, within `|x|³/2` of the
function and so within one ulp, and `±0` exactly.
-/
import Mathri.Asinh.F32.AnyMode.Kernel
import Mathri.Asinh.F32.AnyMode.Fn
import Mathri.F64.ModeDiv
import Mathri.F64.ModeSqrt
import Mathri.F32.EFT
import Mathri.Sin.F32.IN.Spec
import Mathri.Real.HypTiny

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (wordOf sgnOr fin_ax nan32_isNaN odd_sign dom_ax nan32)
open Mathri.Sinh (sgnInf nan_ge ulp_nonneg)

set_option maxRecDepth 10000

/-- Binary64 division in any mode (`Mathri.F64.divM_spec`). -/
theorem divMOK : DivMOK := fun m _ _ fa fb hb hr => divM_spec m fa fb hb hr

/-- Binary64 square root in any mode (`Mathri.F64.sqrtM_spec`). -/
theorem sqrtMOK : SqrtMOK := fun m _ fa h0 => sqrtM_spec m fa h0

/-- **The last rounding on the words**, faithful from a kernel within `2^-28`. -/
theorem rndW_faithful {K : Binary64} {F : ℝ} (hK : Fin64 K) (hF0 : 0 ≤ F)
    (hb : |val K - F| ≤ F / 2 ^ 28) (hhi : val K ≤ 2 ^ 7) :
    F32.Fin32 (F32.rndWF K) ∧ |F32.val (F32.rndWF K) - F| ≤ F32.ulp F := by
  have hK0 : 0 ≤ val K := by have := (abs_le.1 hb).1; linarith only [this, hF0]
  have hr : |val K| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq, abs_of_nonneg hK0]; norm_num; linarith only [hhi]
  obtain ⟨f, hw⟩ := F32.rndWF_spec hK hr
  refine ⟨f, F32.faithful_of_le hw ?_⟩
  have h := Mathri.Sin.half_ulp_rel F
  rw [abs_of_nonneg hF0, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at h
  linarith only [h, hb, hF0]

/-- `sgnOr` of the rounded kernel at `|x|`, for an odd function. -/
theorem oddW_faithful {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32} (hx : F32.Fin32 x)
    {K : Binary64} (hK : Fin64 K) (hF0 : 0 ≤ g (|F32.val x|))
    (hb : |val K - g (|F32.val x|)| ≤ g (|F32.val x|) / 2 ^ 28) (hhi : val K ≤ 2 ^ 7) :
    F32.Fin32 (sgnOr (F32.rndWF K) (wordOf x)) ∧
      |F32.val (sgnOr (F32.rndWF K) (wordOf x)) - g (F32.val x)| ≤
        2 ^ (0 : ℤ) * F32.ulp (g (F32.val x)) := by
  obtain ⟨f, e⟩ := rndW_faithful hK hF0 hb hhi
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

/-- **`x` itself below `2^-12`** for an odd `g` within `t³/2` of `t` and at least `t·(1 - 2^-24)`. -/
theorem tinyW_faithful {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t)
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
    have hu := Mathri.Sin.half_ulp_rel G
    rw [abs_of_nonneg (by nlinarith only [h0, h2]),
      show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at hu
    have ht2 : t ^ 3 ≤ t * (1 / 2 ^ 24) := by
      have : t ^ 2 ≤ (1 / 4096) ^ 2 := pow_le_pow_left₀ h0.le ht.le 2
      nlinarith only [this, h0]
    nlinarith only [hu, ht2, h1, h2, h0]

/-! ## asinhf -/

theorem asinhfGW_ends (ker : BitVec 32 → Binary64) : AsinhEnds32 (asinhfGW ker) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold asinhfGW; simp +decide only [ite_true, ite_false]
  · unfold asinhfGW; simp +decide only [ite_true, ite_false]
  · unfold asinhfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · have ht := (Mathri.Sin.tiny_test hx).2 (by rw [h0, abs_zero]; norm_num)
    unfold asinhfGW
    rw [ite_eq_left_of_eq_true _ _ (eq_true (fin_ax hx)),
      ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- **`asinhf` in any mode**, faithful, for a kernel within `2^-28` from `2^-12` up. -/
theorem asinhfGW_faithful {ker : BitVec 32 → Binary64}
    (hk : KerMOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.arsinh |F32.val x|)
      (fun x => 1 / 2 ^ 12 ≤ |F32.val x|)) : AsinhSpec32 (asinhfGW ker) 0 := by
  refine ⟨fun x hx => ?_, asinhfGW_ends ker⟩
  unfold asinhfGW
  rw [ite_eq_left_of_eq_true _ _ (eq_true (fin_ax hx))]
  by_cases ht : |F32.val x| < 1 / 4096
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((Mathri.Sin.tiny_test hx).2 ht))]
    refine ⟨hx, tinyW_faithful Real.arsinh_neg (fun t h0 h1 => ?_) ht⟩
    obtain ⟨a1, a2⟩ := Mathri.Real.arsinh_tiny h0 h1
    have : t ^ 3 ≤ t * (1 / 2 ^ 24) := by
      have : t ^ 2 ≤ (1 / 4096) ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
      nlinarith only [this, h0]
    refine ⟨by rw [abs_of_neg (by linarith only [a2])]; linarith only [a1], ?_⟩
    linarith only [a1, this, h0]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht ((Mathri.Sin.tiny_test hx).1 h)))]
    obtain ⟨fK, hF0, eK, hK⟩ := hk x hx (by
      have := not_lt.1 ht; norm_num at this ⊢; exact this)
    exact oddW_faithful Real.arsinh_neg hx fK hF0 eK hK

/-! ## atanhf -/

theorem atanhfGW_ends (ker : BitVec 32 → Binary64) : AtanhEnds32 (atanhfGW ker) := by
  refine ⟨?_, ?_, fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · unfold atanhfGW; simp +decide only [ite_true, ite_false]
  · unfold atanhfGW; simp +decide only [ite_true, ite_false]
  · have h : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat :=
      fun h => hx (dom_ax.1 h)
    have h' : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat :=
      fun h' => h (lt_trans h' (by decide))
    unfold atanhfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false h'), ite_eq_right_of_eq_false _ _ (eq_false h)]
    exact nan32_isNaN
  · unfold atanhfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide))),
      ite_eq_right_of_eq_false _ _ (eq_false (nan_ge hx (by decide)))]
    exact nan32_isNaN
  · have ht := (Mathri.Sin.tiny_test hx).2 (by rw [h0, abs_zero]; norm_num)
    unfold atanhfGW
    rw [ite_eq_left_of_eq_true _ _ (eq_true (lt_one_ax hx (by rw [h0, abs_zero]; norm_num))),
      ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- **`atanhf` in any mode**, faithful, for a kernel within `2^-28` from `2^-12` up. -/
theorem atanhfGW_faithful {ker : BitVec 32 → Binary64}
    (hk : KerMOK ker (fun x => wordOf x &&& 0x7fffffff#32) (fun x => Real.artanh |F32.val x|)
      (fun x => 1 / 2 ^ 12 ≤ |F32.val x| ∧ |F32.val x| < 1)) : AtanhSpec32 (atanhfGW ker) 0 := by
  refine ⟨fun x hx h1 => ?_, atanhfGW_ends ker⟩
  unfold atanhfGW
  rw [ite_eq_left_of_eq_true _ _ (eq_true (lt_one_ax hx h1))]
  by_cases ht : |F32.val x| < 1 / 4096
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((Mathri.Sin.tiny_test hx).2 ht))]
    refine ⟨hx, tinyW_faithful artanh_odd (fun t h0 h1 => ?_) ht⟩
    obtain ⟨a1, a2⟩ := Mathri.Real.artanh_tiny h0 h1
    refine ⟨by rw [abs_of_pos (by linarith only [a1])]; linarith only [a2], ?_⟩
    have : t * (1 / 2 ^ 24) ≥ 0 := by positivity
    linarith only [a1, this]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht ((Mathri.Sin.tiny_test hx).1 h)))]
    obtain ⟨fK, hF0, eK, hK⟩ := hk x hx ⟨by
      have := not_lt.1 ht; norm_num at this ⊢; exact this, h1⟩
    exact oddW_faithful artanh_odd hx fK hF0 eK hK

/-! ## acoshf -/

theorem acoshfGW_ends (ker : BitVec 32 → Binary64) : AcoshEnds32 (acoshfGW ker) := by
  refine ⟨?_, fun x hx hi => ?_⟩
  · unfold acoshfGW; simp +decide only [ite_true, ite_false]
  have hb := Mathri.Atan.bits32_lt x
  have h1 : ¬ (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat :=
    fun h => hx (acosh_dom.1 h)
  have h2 : ¬ (wordOf x - 0x3f800000#32).toNat < (0x40000001#32).toNat := by
    intro h
    have e : (wordOf x - 0x3f800000#32).toNat = 0x40000000 := by
      have := h1; simp only [show (0x40000000#32).toNat = 0x40000000 from rfl,
        show (0x40000001#32).toNat = 0x40000001 from rfl] at this h; omega
    have ew : ExecFloat.Binary.toNatBits x = 0x7f800000 := by
      rw [BitVec.toNat_sub, Mathri.Atan.wordOf_toNat] at e; simp only [BitVec.toNat_ofNat] at e
      omega
    apply hi
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ew]; rfl
  unfold acoshfGW
  rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2)]
  exact nan32_isNaN

/-- **`acoshf` in any mode**, faithful, for a kernel within `2^-28`. -/
theorem acoshfGW_faithful {ker : BitVec 32 → Binary64}
    (hk : KerMOK ker wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x)) :
    AcoshSpec32 (acoshfGW ker) 0 := by
  refine ⟨fun x hx h1 => ?_, acoshfGW_ends ker⟩
  unfold acoshfGW
  rw [ite_eq_left_of_eq_true _ _ (eq_true (acosh_dom.2 ⟨hx, h1⟩)), zpow_zero, one_mul]
  obtain ⟨fK, hF0, eK, hK⟩ := hk x hx h1
  exact rndW_faithful fK hF0 eK hK

/-! ## The programs -/

section
open Mathri.Log2 (L64Words L64Inst l64PolyOK7)
variable {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
  (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
  (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (name : String)
include hI hP

/-- **`asinhf_p0` in every mode.** -/
theorem asinhfFnW_any (m : Mode) : AsinhSpec32 ((asinhfFnW W name).runM m) 0 := by
  rw [show (asinhfFnW W name).runM m = asinhfGW (asinhKerM m W) from
    funext (asinhfFnW_runM m W name)]
  exact asinhfGW_faithful (asinhKerM_ok m divMOK sqrtMOK hI hP)

theorem asinhfFnW_rn : AsinhSpec32 (asinhfFnW W name).run 0 := by
  have h := asinhfFnW_any hI hP name .nearest
  rwa [show (asinhfFnW W name).runM .nearest = (asinhfFnW W name).run from
    funext (Fn1.runM_nearest _)] at h

/-- **`atanhf_p0` in every mode.** -/
theorem atanhfFnW_any (m : Mode) : AtanhSpec32 ((atanhfFnW W name).runM m) 0 := by
  rw [show (atanhfFnW W name).runM m = atanhfGW (atanhKerM m W) from
    funext (atanhfFnW_runM m W name)]
  exact atanhfGW_faithful (atanhKerM_ok m divMOK hI hP)

theorem atanhfFnW_rn : AtanhSpec32 (atanhfFnW W name).run 0 := by
  have h := atanhfFnW_any hI hP name .nearest
  rwa [show (atanhfFnW W name).runM .nearest = (atanhfFnW W name).run from
    funext (Fn1.runM_nearest _)] at h

/-- **`acoshf_p0` in every mode.** -/
theorem acoshfFnW_any (m : Mode) : AcoshSpec32 ((acoshfFnW W name).runM m) 0 := by
  rw [show (acoshfFnW W name).runM m = acoshfGW (acoshKerM m W) from
    funext (acoshfFnW_runM m W name)]
  exact acoshfGW_faithful (acoshKerM_ok m divMOK sqrtMOK hI hP)

theorem acoshfFnW_rn : AcoshSpec32 (acoshfFnW W name).run 0 := by
  have h := acoshfFnW_any hI hP name .nearest
  rwa [show (acoshfFnW W name).runM .nearest = (acoshfFnW W name).run from
    funext (Fn1.runM_nearest _)] at h

end

end Mathri.Asinh
