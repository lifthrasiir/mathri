/-
The FMA-free SPMD `cosf` (`Mathri.Sin.ncFn`) is faithful in every rounding mode, with no axiom, for
any kernel instance `P` (`ncFn_faithful`): its binary64 result is within `2^-25·|cos x|`
(`Mathri.Sin.ncMain_bound`, the kernel of `sinf` at the index `i + 64`), and its last rounding is
within one ulp (`Mathri.Sin.rndB_faithful`). Below `2^-12` it returns `1`, `RN(cos x)`.
-/
module

public import Mathri.Sin.F32.P0.NoFma.Spec
public import Mathri.Cos.Spec
import Mathri.Sin.F32.P0.AnySpec
import Mathri.Cos.F32.CR.Fn

@[expose] public section

namespace Mathri.Cos

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Tan
  Mathri.Sin
open Mathri.F32 (word_abs_toNat)

/-- **`cosf` is faithful in every rounding mode**, with no axiom. -/
theorem ncFn_faithful {P : NFPoly} (hP : NFInst P) {Q : CRTab} {W : CRWords} (hI : CRInst Q W)
    (name : String) (m : Mode) : CosSpecFull ((ncFn P W name).runM m) 0 := by
  have hw : ∀ x : Binary32, ExecFloat.Binary.toNatBits x < 2 ^ 32 := fun x =>
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have hinf : (0x7f800000#32).toNat = 255 * 2 ^ 23 := rfl
  obtain ⟨htf, htv⟩ := Mathri.F32.of_decodes (w := 0x39800000) (q := 1 / 4096) (by decide +kernel)
  obtain ⟨h1f, h1v⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  have hrun : (ncFn P W name).runM m = ncFM m P W := funext (ncFn_runM m P W name)
  rw [hrun]
  refine ⟨?_, ?_⟩
  · intro x hx
    rw [zpow_zero, one_mul]
    have hfw := (F32.fin_iff_word x).1 hx
    have hfinlt : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold ncFM
    rw [word_abs_toNat _ (hw x), hinf]
    simp only [hfinlt, ↓reduceIte]
    by_cases ht : ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x39800000 : Binary32)
    · -- tiny inputs: `1 = RN(cos x)`
      simp only [ht, ite_true]
      refine ⟨h1f, ?_⟩
      have : |F32.val x| < 1 / 4096 := by
        have := (F32.lt_iff (F32.abs_fin hx) htf).1 ht
        rw [F32.val_abs hx, htv] at this; push_cast at this; exact this
      have e := roundAt_cos_tiny this
      rw [h1v, show ((1 : ℚ) : ℝ) = 1 by norm_num, ← e]
      exact F32.faithful (by rw [sub_self, abs_zero]; linarith [ulp_nonneg32 (Real.cos (F32.val x))])
    have hlo : 1 / 4096 ≤ |F32.val x| := by
      by_contra hc
      push Not at hc
      apply ht
      rw [F32.lt_iff (F32.abs_fin hx) htf, F32.val_abs hx, htv]; push_cast; exact hc
    simp only [ht, ↓reduceIte]
    obtain ⟨fq, eq⟩ := ncMain_bound m hP hI x hx hlo
    exact rndB_faithful m fq (Real.abs_cos_le_one _) eq
  · intro x hx
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 255 := by
      by_contra h; exact hx ((F32.fin_iff_word x).2 h)
    have hlt : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 255 * 2 ^ 23 := by have := hw x; omega
    unfold ncFM
    rw [word_abs_toNat _ (hw x), hinf]; simp only [hlt, ite_false]
    decide

/-- The same in round-to-nearest. -/
theorem ncFn_faithful_rn {P : NFPoly} (hP : NFInst P) {Q : CRTab} {W : CRWords}
    (hI : CRInst Q W) (name : String) : CosSpecFull (ncFn P W name).run 0 := by
  have h := ncFn_faithful hP hI name .nearest
  rwa [show (ncFn P W name).runM .nearest = (ncFn P W name).run from
    funext (Fn1.runM_nearest _)] at h

end Mathri.Cos