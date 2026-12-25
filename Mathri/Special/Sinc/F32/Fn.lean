/-
`sincf` from a binary64 `sin` within `2^p` ulp, `p ≤ 9`, whose body the program calls
(`sfFn`): `1` below `|x| < 2^-14`, then `rnd(sin(X)/X)` with `X = x` in binary64. The numerator is
within `2^-43` relatively, the quotient within `2^-42`, and the one binary32 rounding makes the result
faithful (`sfFn_spec`). It has an FMA only where `sin` has.
-/
module

public import Mathri.Special.Sinc.Spec
public import Mathri.Sin.Spec
public import Mathri.Special.F32.WideShell
public import Mathri.Special.F64.CallD
import Mathri.Special.Sinc.Real
import Mathri.F32.Class
import Mathri.F64.Class
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Sinc.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `rnd(sin(X)/X)` in the context `[X, …]`, `sin` the program `s` as the C function `cn`. -/
def sfK (cn : String) (s : Fn1D) : Exp [.f64, .u32, .f32] .f32 :=
  .rnd (.div64 (callD cn s (v# 0)) (v# 0))

/-- The program. -/
def sfFn (name cn : String) (s : Fn1D) : Fn1 :=
  ⟨name, F32.wideIR (0x38800000#32) (0x3f800000#32) (0#32) (sfK cn s)⟩

theorem sfFn_run (name cn : String) (s : Fn1D) :
    (sfFn name cn s).run =
      F32.wideF (0x38800000#32) (0x3f800000#32) (0#32) (fun _ X _ => rndF (s.run X / X)) :=
  F32.wideIR_run _ _ _ _ _ _ fun _ _ _ => rfl

theorem thr : F32.wordAbs32 (0x38800000#32).toNat = 1 / 2 ^ 14 := by
  rw [show (0x38800000#32).toNat = 0x38800000 from rfl, F32.wordAbs32]; norm_num

/-- `1` is within an ulp of a `v` within `2^-30` of it. -/
theorem one_p0 {v : ℝ} (h : |1 - v| ≤ 1 / 2 ^ 30) :
    F32.Fin32 one32 ∧ |F32.val one32 - v| ≤ 2 ^ (0 : ℤ) * F32.ulp v := by
  obtain ⟨f, e⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  refine ⟨f, ?_⟩
  rw [one32, e, zpow_zero, one_mul]
  push_cast
  have h1 := F32.ulp_ge v
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at h1
  have h2 := (abs_le.1 h).2
  have h3 := le_abs_self v
  norm_num at h h1 h2 ⊢
  linarith only [h, h1, h2, h3]

/-- **The kernel**: `rnd(sin(X)/X)` for a finite `|X| ≥ 2^-14`. -/
theorem sf_core {s : Binary64 → Binary64} {p : ℤ} (hs : Sin.SinSpec64 s p) (hp : p ≤ 9)
    {X : Binary64} (fX : Fin64 X) (h : 1 / 2 ^ 14 ≤ |val X|) :
    F32.Fin32 (rndF (s X / X)) ∧
      |F32.val (rndF (s X / X)) - Real.sinc (val X)| ≤ 2 ^ (0 : ℤ) * F32.ulp (Real.sinc (val X)) := by
  have hX0 : val X ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h; norm_num at h
  obtain ⟨fS, hS⟩ := hs.1 X fX
  have h1 := rel_of_ulp hp hS
  have h2 := quot_err (by positivity) h (by positivity) h1
  rw [← Real.sinc_of_ne_zero hX0] at h2
  have hv := Real.abs_sinc_le_one (val X)
  set v := Real.sinc (val X)
  set q := val (s X) / val X
  have h3 : (1 : ℝ) / 2 ^ 1000 / (1 / 2 ^ 14) ≤ 1 / 2 ^ 300 := by
    rw [div_div_eq_mul_div, div_one, div_mul_eq_mul_div, one_mul,
      div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h300 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 210 := by
    apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 210 := by
    apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h210 : (0 : ℝ) < 1 / 2 ^ 210 := by positivity
  have h200 : (4 : ℝ) * (1 / 2 ^ 210) ≤ 1 / 2 ^ 200 := by norm_num
  have h201 : (1 : ℝ) / 2 ^ 210 ≤ 1 / 4 := by norm_num
  have h0 := abs_nonneg v
  have hq : |q| ≤ |v| + 1 / 2 ^ 43 * |v| + 1 / 2 ^ 210 := by
    have := abs_sub_abs_le_abs_sub q v
    linarith only [this, h2, h3, h300]
  have big : (2 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have fq : Fin64 (s X / X) := div_fin fS fX hX0 (by
    have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this, hq, hv, h201, h0])
  have h4 := rn64 q
  have h5 : |val (s X / X) - v| ≤ 1 / 2 ^ 41 * |v| + 4 * (1 / 2 ^ 210) := by
    rw [div_val fX fq]
    have := abs_sub_le (Model.roundAt fmt q) q v
    linarith only [this, h4, h2, h3, h300, h1000, hq, h0, h210]
  refine rnd_p0 fq ?_ ?_
  · have := abs_sub_abs_le_abs_sub (val (s X / X)) v
    linarith only [this, h5, hv, h0, h200, h201, big]
  · linarith only [h5, h200, h0]

/-- **`sincf` within an ulp** on every finite input. -/
theorem sfFn_spec {s : Fn1D} {p : ℤ} (hs : Sin.SinSpec64 s.run p) (hp : p ≤ 9) (name cn : String) :
    SincSpec32 (sfFn name cn s).run 0 := by
  have ht : 2 ^ 23 ≤ (0x38800000#32).toNat := by decide
  have ht' : (0x38800000#32).toNat ≤ 0x7f800000 := by decide
  rw [sfFn_run]
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, (F32.wideF_inf ht').1, (F32.wideF_inf ht').2,
    fun x hx => F32.wideF_nan ht' hx⟩
  · rcases lt_or_ge |F32.val x| (F32.wordAbs32 (0x38800000#32).toNat) with h | h
    · rw [F32.wideF_small ht hx h]
      rw [thr] at h
      refine one_p0 ((sinc_small (h.le.trans (by norm_num))).trans ?_)
      rw [← sq_abs]
      have := mul_self_le_mul_self (abs_nonneg _) h.le
      norm_num at this ⊢
      linarith only [this]
    · rw [F32.wideF_fin ht hx h]
      obtain ⟨fX, eX⟩ := ext_spec hx
      rw [thr, ← eX] at h
      rw [← eX]
      exact sf_core hs hp fX h
  · refine F32.wideF_small ht hx ?_
    rw [h0, abs_zero, thr]; positivity

end Mathri.Special.Sinc.F32
