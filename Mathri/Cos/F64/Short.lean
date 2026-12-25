/-
The binary64 `cos` on the shell of the fast `pN` programs (`Mathri.Sin.F64.Short`): the `sin` kernels at
the row `k + 64`, since `cos x = sin(x + 64·π/128)`.
-/
module

public import Mathri.Sin.F64.Short
public import Mathri.Cos.Spec
import Mathri.Cos.F64.Lower
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Cos

open Mathri.Sin Mathri.F64 FloatLib.Floats

/-- **`cos`**: over a slow path within `2^p` ulps, within `2^p` ulps. -/
theorem shCos_spec {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hk : ShKerOK ker p)
    {slow : Binary64 → Binary64} (hs : CosSpec64 slow p) :
    CosSpec64 (shF 0x3e40000000000000#64 64#32 ker slow) p := by
  have key := shF_cases (lo := 0x3e40000000000000#64) (T0 := 996) rfl (by norm_num) (by norm_num)
    (off := 64#32) (.inr rfl) hk slow
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rcases key x with h | ⟨-, -, h⟩
    · rw [h]; exact hs.1 x hx
    · have e : Real.sin (val x + ((64#32).toNat : ℝ) * Real.pi / 128) = Real.cos (val x) := by
        rw [← Real.sin_add_pi_div_two]; congr 2
        rw [show ((64#32).toNat : ℝ) = 64 by norm_num [show (64#32).toNat = 64 from rfl]]; ring
      rw [e] at h
      exact h (d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx))
  · rcases key x with h | ⟨h, -⟩
    · rw [h]; exact hs.2 x hx
    · exact absurd h hx

/-- A `cos` within `2^q` ulps, `q ≤ p`, is one within `2^p`. -/
theorem CosSpec64.mono {f : Binary64 → Binary64} {q p : ℤ} (h : CosSpec64 f q) (hq : q ≤ p) :
    CosSpec64 f p :=
  ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) hq)
    ((mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ)) (abs_nonneg _)).trans (ulp_ge _)))⟩, h.2⟩

end Mathri.Cos
