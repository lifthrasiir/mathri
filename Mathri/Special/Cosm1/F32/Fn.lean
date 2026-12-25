/-
`cosm1f` from a binary64 `sin` within `2^p` ulp, `p ≤ 9`, whose body the program calls
(`cfFn`): `+0` below `|x| < 2^-75`, where `x²/2` is below half the least subnormal, then
`rnd((-2·S)·S)` with `S = sin(x/2)` in binary64, `x/2` exact. `S` is within `2^-43` relatively, the
product within `2^-38`, and the one binary32 rounding makes the result faithful (`cfFn_spec`). It has an
FMA only where `sin` has.
-/
module

public import Mathri.Special.Cosm1.Spec
public import Mathri.Sin.Spec
public import Mathri.Special.F32.WideShell
public import Mathri.Special.F64.CallD
import Mathri.Special.Cosm1.Real
import Mathri.Special.Real.RelErr
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Cosm1

namespace F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `rnd((-2·S)·S)`, `S = sin(X/2)`, in the context `[X, …]`, `sin` the program `s` as the C function
`cn`. -/
def cfK (cn : String) (s : Fn1D) : Exp [.f64, .u32, .f32] .f32 :=
  .let_ "" (callD cn s (.mul64 (v# 0) (.f64 0x3fe0000000000000)))
    (.rnd (.mul64 (.mul64 (.f64 0xc000000000000000) (v# 0)) (v# 0)))

/-- The model of `cfK`. -/
def cfKF (s : Binary64 → Binary64) (X : Binary64) : Binary32 :=
  let S := s (X * d64 0x3fe0000000000000)
  rndF (d64 0xc000000000000000 * S * S)

/-- The program. -/
def cfFn (name cn : String) (s : Fn1D) : Fn1 :=
  ⟨name, F32.wideIR (0x1a000000#32) (0#32) (0x7fc00000#32) (cfK cn s)⟩

theorem cfFn_run (name cn : String) (s : Fn1D) :
    (cfFn name cn s).run =
      F32.wideF (0x1a000000#32) (0#32) (0x7fc00000#32) (fun _ X _ => cfKF s.run X) :=
  F32.wideIR_run _ _ _ _ _ _ fun _ _ _ => rfl

theorem thr : F32.wordAbs32 (0x1a000000#32).toNat = 1 / 2 ^ 75 := by
  rw [show (0x1a000000#32).toNat = 0x1a000000 from rfl, F32.wordAbs32]; norm_num

/-- `2^1023` is a large bound. -/
theorem big {z : ℝ} (h : |z| ≤ 2 ^ 200) : |z| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
              exact pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- Half of a binary32 is exact in binary64. -/
theorem half_spec {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (extF x * d64 0x3fe0000000000000) ∧
      val (extF x * d64 0x3fe0000000000000) = F32.val x / 2 := by
  obtain ⟨fX, eX⟩ := ext_spec hx
  obtain ⟨fh, eh⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at eh
  obtain ⟨m, e, hv, hm, he⟩ := F32.onGrid_val hx
  have hb := F32.abs_val_lt x hx
  have e1 : F32.val x * (1 / 2) = m * 2 ^ (e - 1) := by
    rw [hv, zpow_sub_one₀ (by norm_num)]; ring
  have f : Fin64 (extF x * d64 0x3fe0000000000000) := by
    refine mul_fin fX fh (big ?_)
    rw [eX, eh, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (2 : ℝ) ^ (128 : ℤ) ≤ 2 ^ 200 := by norm_num
    have h0 := abs_nonneg (F32.val x)
    linarith only [hb, this, h0]
  refine ⟨f, ?_⟩
  rw [mul_exact f ?_, eX, eh]
  · ring
  · rw [eX, eh, e1]
    exact onGrid_of_int m (e - 1) (hm.trans (by norm_num)) (by omega)

/-- **The kernel**, with no bound on `x`. -/
theorem cf_core {s : Binary64 → Binary64} {p : ℤ} (hs : Sin.SinSpec64 s p) (hp : p ≤ 9)
    {x : Binary32} (hx : F32.Fin32 x) :
    F32.Fin32 (cfKF s (extF x)) ∧
      |F32.val (cfKF s (extF x)) - cosm1R (F32.val x)| ≤
        2 ^ (0 : ℤ) * F32.ulp (cosm1R (F32.val x)) := by
  obtain ⟨fY, eY⟩ := half_spec hx
  unfold cfKF
  simp only
  set Y := extF x * d64 0x3fe0000000000000
  obtain ⟨fS, hS⟩ := hs.1 Y fY
  have h1 := rel_of_ulp hp hS
  rw [cosm1_half, ← eY]
  have hs1 := Real.abs_sin_le_one (val Y)
  set t := Real.sin (val Y)
  set S := s Y
  obtain ⟨f2, e2⟩ := of_decodes (w := 0xc000000000000000) (q := -2) (by decide +kernel)
  push_cast at e2
  have b0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
  have b1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 210 := by
    apply one_div_le_one_div_of_le (by positivity); exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have b2 : (100 : ℝ) * (1 / 2 ^ 210) ≤ 1 / 2 ^ 200 := by norm_num
  have b3 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 4 := by norm_num
  have rn : ∀ z : ℝ, |Model.roundAt fmt z - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1000 := rn64
  generalize (1 : ℝ) / 2 ^ 1000 = β at *
  have t0 := abs_nonneg t
  have hSb : |val S| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val S) t
    linarith only [this, h1, hs1, t0, b1, b2, b3]
  have fw : Fin64 (d64 0xc000000000000000 * S) := mul_fin f2 fS (big (by
    rw [e2, abs_mul, abs_neg, abs_two]; linarith only [hSb, show (4 : ℝ) ≤ 2 ^ 200 by norm_num]))
  have hw : |val (d64 0xc000000000000000 * S) - -2 * t| ≤ 1 / 2 ^ 41 * |(-2 * t)| + 4 * β := by
    rw [mul_val fw, e2]
    have h2 := rn (-2 * val S)
    have h3 := abs_sub_le (Model.roundAt fmt (-2 * val S)) (-2 * val S) (-2 * t)
    have h4 : |-2 * val S - -2 * t| = 2 * |val S - t| := by
      rw [← mul_sub, abs_mul, abs_neg, abs_two]
    have h5 : |(-2 : ℝ) * val S| = 2 * |val S| := by rw [abs_mul, abs_neg, abs_two]
    have h6 : |(-2 : ℝ) * t| = 2 * |t| := by rw [abs_mul, abs_neg, abs_two]
    have h7 := abs_sub_abs_le_abs_sub (val S) t
    have h8 : (1 : ℝ) / 2 ^ 53 * (2 * |val S|) ≤ 1 / 2 ^ 53 * (4 * |t| + 2 * β) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith only [h7, h1, t0, b0]
    rw [h5] at h2
    rw [h6]
    linarith only [h2, h3, h4, h8, h1, t0, b0]
  have h1' : |val S - t| ≤ 1 / 2 ^ 41 * |t| + 4 * β := by linarith only [h1, t0, b0]
  have hP := Mathri.Real.prod_err (by positivity) (by norm_num) (by linarith only [b0])
    (by linarith only [b1, b2, b3]) (by rw [abs_mul, abs_neg, abs_two]; linarith only [hs1])
    (by linarith only [hs1]) hw h1'
  set v := -2 * t * t
  set P := val (d64 0xc000000000000000 * S) * val S
  have hv : |v| ≤ 2 := by
    rw [show v = -2 * (t * t) by simp only [v]; ring, abs_mul, abs_mul, abs_neg, abs_two]
    have := mul_le_mul hs1 hs1 t0 (by norm_num)
    linarith only [this]
  have v0 := abs_nonneg v
  have hPb : |P| ≤ 2 * |v| + 28 * β := by
    have := abs_sub_abs_le_abs_sub P v
    linarith only [this, hP, v0]
  have fP : Fin64 (d64 0xc000000000000000 * S * S) := mul_fin fw fS (big (by
    linarith only [hPb, hv, b1, b2, b3, show (6 : ℝ) ≤ 2 ^ 200 by norm_num]))
  have hR : |val (d64 0xc000000000000000 * S * S) - v| ≤ 1 / 2 ^ 38 * |v| + 40 * β := by
    rw [mul_val fP]
    have h2 := rn P
    have h3 := abs_sub_le (Model.roundAt fmt P) P v
    linarith only [h2, h3, hP, hPb, v0, b0]
  refine rnd_p0 fP ?_ ?_
  · have := abs_sub_abs_le_abs_sub (val (d64 0xc000000000000000 * S * S)) v
    linarith only [this, hR, hv, v0, b1, b2, b3, show (6 : ℝ) ≤ 2 ^ (127 : ℤ) by norm_num]
  · linarith only [hR, v0, b1, b2]

/-- **`cosm1f` within an ulp** on every finite input. -/
theorem cfFn_spec {s : Fn1D} {p : ℤ} (hs : Sin.SinSpec64 s.run p) (hp : p ≤ 9) (name cn : String) :
    Cosm1Spec32 (cfFn name cn s).run 0 := by
  have ht : 2 ^ 23 ≤ (0x1a000000#32).toNat := by decide
  have ht' : (0x1a000000#32).toNat ≤ 0x7f800000 := by decide
  rw [cfFn_run]
  refine ⟨fun x hx => ?_, fun x hx h0 => ?_, ?_, ?_, fun x hx => F32.wideF_nan ht' hx⟩
  · rcases lt_or_ge |F32.val x| (F32.wordAbs32 (0x1a000000#32).toNat) with h | h
    · rw [F32.wideF_small ht hx h]
      rw [thr] at h
      obtain ⟨f, e⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
      refine ⟨f, ?_⟩
      rw [show (0#32).toNat = 0 from rfl, e, Rat.cast_zero, zero_sub, abs_neg, zpow_zero, one_mul]
      refine (cosm1_le _).trans ?_
      obtain ⟨c, hc, hu, -, -⟩ := F32.ulp_spec (cosm1R (F32.val x))
      rw [hu]
      refine le_trans ?_ (zpow_le_zpow_right₀ (by norm_num) hc)
      rw [← sq_abs]
      have := mul_self_le_mul_self (abs_nonneg _) h.le
      norm_num at this ⊢
      linarith only [this]
    · rw [F32.wideF_fin ht hx h]
      exact cf_core hs hp hx
  · refine F32.wideF_small ht hx ?_
    rw [h0, abs_zero, thr]; positivity
  · rw [(F32.wideF_inf ht').1]; exact F32.nan32_isNaN
  · rw [(F32.wideF_inf ht').2]; exact F32.nan32_isNaN

end F32

end Mathri.Special.Cosm1
