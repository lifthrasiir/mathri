/-
The binary32 `log10f_pN` as a scaled `log2f` program: `RN(f(x)·C)`, `C = RN(log10 2)`, for a
program `f` of `log2f` within `2^N` ulp, `N ≥ 2` (`lgsFn`). Within `2^(N+1)` ulp of `log10 x`
(`lgsFn_spec`), with no axiom:

    |RN(y·C) - log10 x| ≤ u·|y·C| + C·|y - log2 x| + |log2 x|·|C - log10 2|
                       ≤ ulp + 1.21·2^N ulp + 0.84 ulp

in ulps of `log10 x`: `log10 x = λ·log2 x` with `λ = log10 2 > 1/4`, so the ulp of `log2 x` is at
most four ulps of `log10 x` (`ulp_le_four`). The special results of `f` (`-∞`, NaN, `+∞`) keep
under the product by `C > 0`.

The same in any rounding mode `m`, with `2u` in place of `u` (`lgsFn_specM`).
-/
module

public import Mathri.Log10.Spec
public import Mathri.Log2.F32.P1.Fn
import Mathri.Log10.F32.Spec
import Mathri.Log2.F32.Spec
import Mathri.F32.EFT
import Mathri.F32.ModeErr
public import Mathri.IR.Mode
public import Mathri.F32.Decode
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Log10

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics

/-- `C = RN(log10 2)` in binary32. -/
def lgS32 : Nat := 0x3e9a209b

/-- `f`, times `C`, printed as `name`. -/
def lgsFn (f : IR.Fn1) (name : String) : IR.Fn1 := ⟨name, .mul f.body (.f32 lgS32)⟩

theorem lgsFn_runM (m : IR.Mode) (f : IR.Fn1) (name : String) (x : Binary32) :
    (lgsFn f name).runM m x = ExecFloat.Binary.mul (f.runM m x) (d32 lgS32) m := rfl

private theorem lgS32_dec : F32.decodes lgS32 (10100891 / 33554432) = true := by decide +kernel

/-- `ulp v ≤ 2^(E-24)` for a nonzero `v` below `2^E`, `E ≥ -125`. -/
private theorem ulp_le_of_lt {v : ℝ} {E : ℤ} (hv : v ≠ 0) (hE : -125 ≤ E) (h : |v| < 2 ^ E) :
    F32.ulp v ≤ 2 ^ (E - 24) := by
  set M := magnitude binaryRadix v
  have hME : M ≤ E := magnitude_le_of_abs_lt_bpow binaryRadix v E hv (by rw [bpow_two]; exact h)
  have : F32.ulp v = 2 ^ (max (M - 24) (-149)) := by
    unfold F32.ulp Model.ulpAt
    rw [ulp.of_ne_zero _ _ _ hv]
    unfold cexp Model.fexpOf fltExp
    simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub]
    push_cast; rfl
  rw [this]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **The ulp of `Y` is at most four ulps of `Z = λ·Y`**, `λ > 0.301`, `|Z| ≥ 2^-26`. -/
private theorem ulp_le_four {Y Z : ℝ} (hZ : Z = Y * Real.logb 10 2) (hZ0 : 1 / 2 ^ 26 ≤ |Z|) :
    ulp Y ≤ 4 * ulp Z := by
  have hl1 := lg2_gt
  have hl2 := lg2_lt
  have hZp : 0 < |Z| := lt_of_lt_of_le (by norm_num) hZ0
  set E := Int.log 2 |Z|
  have hE1 : (2 : ℝ) ^ E ≤ |Z| := Int.zpow_log_le_self (by norm_num) hZp
  have hE2 : |Z| < (2 : ℝ) ^ (E + 1) := Int.lt_zpow_succ_log_self (by norm_num) |Z|
  have hEl : -26 ≤ E := by
    have : (2 : ℝ) ^ (-26 : ℤ) < 2 ^ (E + 1) :=
      calc (2 : ℝ) ^ (-26 : ℤ) = 1 / 2 ^ 26 := by norm_num
        _ ≤ |Z| := hZ0
        _ < _ := hE2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hY0 : Y ≠ 0 := by rintro rfl; rw [zero_mul] at hZ; rw [hZ, abs_zero] at hZ0; norm_num at hZ0
  have hYl : |Y| < 2 ^ (E + 3) := by
    have e : |Z| = |Y| * Real.logb 10 2 := by rw [hZ, abs_mul, abs_of_pos lg2_pos]
    have h8 : (2 : ℝ) ^ (E + 3) = 2 ^ (E + 1) * 4 := by
      rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]; norm_num; ring
    rw [h8]
    nlinarith only [e, hE2, hl1, abs_nonneg Y]
  have h1 := ulp_le_of_lt hY0 (by omega) hYl
  have h2 := ulp_ge_pow hE1
  have h3 : (2 : ℝ) ^ (E + 3 - 24) = 4 * 2 ^ (E - 23) := by
    rw [show E + 3 - 24 = (E - 23) + 2 by ring, zpow_add₀ (by norm_num)]; norm_num; ring
  linarith only [h1, h2, h3]

/-- `-∞·C = -∞`. -/
private theorem ninf_mul (m : IR.Mode) : ExecFloat.Binary.mul ninf32 (d32 lgS32) m = ninf32 := by
  cases m <;> decide +kernel

/-- `+∞·C = +∞`. -/
private theorem inf_mul (m : IR.Mode) : ExecFloat.Binary.mul inf32 (d32 lgS32) m = inf32 := by
  cases m <;> decide +kernel

private theorem nan_mul (m : IR.Mode) {y : Binary32} (h : ExecFloat.Binary.isNaN y = true) :
    ExecFloat.Binary.isNaN (ExecFloat.Binary.mul y (d32 lgS32) m) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_mul]
  exact Model.isNaN_mul_of_isNaN (Or.inl h) _

/-- `C - log10 2 ∈ [0, 2^-26]`. -/
private theorem lgS32_err : 0 ≤ ((10100891 / 33554432 : ℚ) : ℝ) - Real.logb 10 2 ∧
    ((10100891 / 33554432 : ℚ) : ℝ) - Real.logb 10 2 ≤ 1 / 2 ^ 26 := by
  obtain ⟨h1, h2⟩ := lg2_256
  have hp : (0 : ℝ) < 2 ^ 256 := by positivity
  push_cast
  constructor
  · have : ((lg2N256 : ℝ) + 2) ≤ 10100891 / 33554432 * 2 ^ 256 := by unfold lg2N256; norm_num
    have h3 : Real.logb 10 2 * 2 ^ 256 < 10100891 / 33554432 * 2 ^ 256 := by linarith only [h2, this]
    have := lt_of_mul_lt_mul_right h3 hp.le
    linarith only [this]
  · have : (10100891 / 33554432 - 1 / 2 ^ 26) * 2 ^ 256 ≤ (lg2N256 : ℝ) := by
      unfold lg2N256; norm_num
    have h3 : (10100891 / 33554432 - 1 / 2 ^ 26) * 2 ^ 256 ≤ Real.logb 10 2 * 2 ^ 256 := by
      linarith only [h1, this]
    have := le_of_mul_le_mul_right h3 hp
    linarith only [this]

/-- The bound in ulps of `log10 x`, `x ≠ 1`. -/
private theorem lgs32_real {r yc y Y Z c lam U Uy η' : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hZ : Z = Y * lam) (hl1 : 30102 / 100000 < lam) (hc0 : 0 ≤ c - lam) (hc1 : c - lam ≤ 1 / 2 ^ 26)
    (hcl : c ≤ 30104 / 100000) (hyc : yc = y * c)
    (hr : |r - yc| ≤ 2 / 2 ^ 24 * |yc| + η') (hη : η' ≤ 1 / 2 ^ 98 * U)
    (hy : |y - Y| ≤ 2 ^ N * Uy) (hUy : Uy ≤ 4 * U) (hU : 1 / 2 ^ 24 * |Z| ≤ U)
    (hN20 : (2 : ℝ) ^ N ≤ 2 ^ 20) :
    |r - Z| ≤ 2 ^ N * 2 * U := by
  have hc0' : 0 < c := by linarith only [hl1, hc0]
  have hU0 : 0 ≤ U := le_trans (by positivity) hU
  have hYZ : |Y| * lam = |Z| := by
    rw [hZ, abs_mul, abs_of_pos (show (0 : ℝ) < lam by linarith only [hl1])]
  have hY : |Y| ≤ 3333 / 1000 * |Z| := by
    have := mul_le_mul_of_nonneg_left hl1.le (abs_nonneg Y); linarith only [this, hYZ, abs_nonneg Z]
  have e1 : |y * c - Y * c| ≤ c * (2 ^ N * (4 * U)) := by
    rw [← sub_mul, abs_mul, abs_of_pos hc0', mul_comm]
    exact mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left hUy (by positivity)))
      hc0'.le
  have e2 : |Y * c - Z| ≤ |Y| / 2 ^ 26 := by
    rw [hZ, ← mul_sub, abs_mul, abs_of_nonneg hc0]
    have := mul_le_mul_of_nonneg_left hc1 (abs_nonneg Y)
    linarith only [this]
  have e3 : c * (2 ^ N * (4 * U)) ≤ 30104 / 100000 * 4 * (2 ^ N * U) := by
    have := mul_le_mul_of_nonneg_right hcl (by positivity : (0 : ℝ) ≤ 2 ^ N * (4 * U))
    linarith only [this]
  have hyc' : |yc| ≤ |Z| + |Y| / 2 ^ 26 + 30104 / 100000 * 4 * (2 ^ N * U) := by
    rw [hyc]
    have := abs_sub_abs_le_abs_sub (y * c) Z
    have := abs_sub_le (y * c) (Y * c) Z
    linarith only [this, e1, e2, e3, abs_sub_abs_le_abs_sub (y * c) Z]
  have hNU : 2 ^ N * U ≤ 2 ^ 20 * U := mul_le_mul_of_nonneg_right hN20 hU0
  have h4 : (4 : ℝ) ≤ 2 ^ N := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN; norm_num at this; linarith only [this]
  have h4U : 4 * U ≤ 2 ^ N * U := mul_le_mul_of_nonneg_right h4 hU0
  have t1 := abs_sub_le r yc Z
  have t2 := abs_sub_le (y * c) (Y * c) Z
  rw [← hyc] at t2 e1
  rw [show (2 : ℝ) ^ N * 2 * U = 2 * (2 ^ N * U) by ring]
  set P := (2 : ℝ) ^ N * U
  linarith only [t1, t2, hr, hη, e1, e2, e3, hyc', hY, hU, hNU, h4U, hU0, abs_nonneg Z,
    abs_nonneg Y]

set_option maxHeartbeats 400000 in
/-- **`log10f` from `log2f`**: `f(x)·C`, rounded in any mode, is within `2^(N+1)` ulp of `log10 x` when `f` is
within `2^N` ulp of `log2 x`, `2 ≤ N ≤ 20`. -/
theorem lgs32_spec (m : IR.Mode) {g : Binary32 → Binary32} {N : ℕ} (hN : 2 ≤ N) (hN2 : N ≤ 20)
    (hg : Log2Spec32 g N) : Log10Spec32 (fun x => ExecFloat.Binary.mul (g x) (d32 lgS32) m) ((N : ℤ) + 1) := by
  obtain ⟨hgs, hz, hneg, hnan, hinf, hninf⟩ := hg
  obtain ⟨fC, vC⟩ := F32.of_decodes lgS32_dec
  refine ⟨fun x hx hpos => ?_, fun x hx h => by simp only []; rw [hz x hx h]; exact ninf_mul m,
    fun x hx h => nan_mul m (hneg x hx h), fun x hx => nan_mul m (hnan x hx),
    by simp only []; rw [hinf]; exact inf_mul m, nan_mul m hninf⟩
  obtain ⟨fy, ey⟩ := hgs x hx hpos
  simp only []
  set Y := Real.logb 2 (val x)
  set y := g x
  have hl1 := lg2_gt
  have hl2 := lg2_lt
  obtain ⟨hc0, hc1⟩ := lgS32_err
  have hZ : Real.logb 10 (val x) = Y * Real.logb 10 2 := logb10_eq _
  set c : ℝ := ((10100891 / 33554432 : ℚ) : ℝ) with hcd
  have hcl : c ≤ 30104 / 100000 := by rw [hcd]; norm_num
  have hYb : |Y| ≤ 150 := Mathri.Log2.abs_logb2_le hx hpos
  have hN' : (2 : ℝ) ^ N ≤ 2 ^ 20 := pow_le_pow_right₀ (by norm_num) hN2
  rw [zpow_natCast] at ey
  have hulY : F32.ulp Y ≤ 2 ^ (-16 : ℤ) := by
    by_cases hY0 : Y = 0
    · rw [hY0]; unfold F32.ulp; rw [Model.ulpAt_zero, fmt_minSub, bpow_two]; norm_num
    · exact (ulp_le_of_lt (E := 8) hY0 (by norm_num) (by
        have : (2 : ℝ) ^ (8 : ℤ) = 256 := by norm_num
        rw [this]; linarith only [hYb])).trans (by norm_num)
  have hyb : |val y| ≤ 200 := by
    have h1 : (2 : ℝ) ^ N * F32.ulp Y ≤ 2 ^ 20 * 2 ^ (-16 : ℤ) :=
      mul_le_mul hN' hulY (le_trans (by positivity) (ulp_ge Y)) (by positivity)
    have := abs_sub_abs_le_abs_sub (val y) Y
    norm_num at h1
    linarith only [this, ey, h1, hYb]
  have hycb : |val y * val (d32 lgS32)| ≤ 4096 := by
    rw [vC, abs_mul, abs_of_pos (show (0 : ℝ) < c by rw [hcd]; norm_num)]
    have := mul_le_mul hyb hcl (show (0 : ℝ) ≤ c by rw [hcd]; norm_num) (by norm_num)
    exact this.trans (by norm_num)
  obtain ⟨fr, er, -⟩ := mulM_step m fy fC hycb
  rw [vC] at er
  refine ⟨fr, ?_⟩
  rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
  simp only [d32] at *
  by_cases hY0 : Y = 0
  · -- `x = 1`
    have hZ0 : Real.logb 10 (val x) = 0 := by rw [hZ, hY0, zero_mul]
    rw [hZ0, sub_zero]
    rw [hY0, sub_zero] at ey
    have hu0 : F32.ulp (0 : ℝ) = 2 ^ (-149 : ℤ) := by
      unfold F32.ulp; rw [Model.ulpAt_zero, fmt_minSub, bpow_two]
    rw [hu0] at ey
    rw [hu0]
    have hc' : |c| ≤ 30104 / 100000 := by
      rw [abs_of_pos (show (0 : ℝ) < c by rw [hcd]; norm_num)]; exact hcl
    have h1 : |val y * c| ≤ 2 ^ N * 2 ^ (-149 : ℤ) * (30104 / 100000) := by
      rw [abs_mul]; exact mul_le_mul ey hc' (abs_nonneg _) (by positivity)
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul y (ExecFloat.Binary.ofNatBits lgS32) m)) (val y * c)
    have h4 : (4 : ℝ) ≤ 2 ^ N := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN; norm_num at this; linarith only [this]
    have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := by positivity
    have hη : (2 : ℝ) * (1 / 2 ^ 150) ≤ 2 ^ (-149 : ℤ) := by norm_num
    have h5 : 2 / 2 ^ 24 * |val y * c| ≤ |val y * c| :=
      mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
    have hP := mul_le_mul_of_nonneg_right h4 hp.le
    rw [show (2 : ℝ) ^ N * 2 * 2 ^ (-149 : ℤ) = 2 * (2 ^ N * 2 ^ (-149 : ℤ)) by ring]
    rw [show (2 : ℝ) ^ N * 2 ^ (-149 : ℤ) * (30104 / 100000) =
      30104 / 100000 * (2 ^ N * 2 ^ (-149 : ℤ)) by ring] at h1
    set P := (2 : ℝ) ^ N * 2 ^ (-149 : ℤ)
    clear_value P c
    have k1 : |val (ExecFloat.Binary.mul y (ExecFloat.Binary.ofNatBits lgS32) m)| ≤
        |val y * c| + (2 / 2 ^ 24 * |val y * c| + 2 * (1 / 2 ^ 150)) := by
      have k0 := (abs_sub_abs_le_abs_sub _ _).trans er
      linarith only [k0]
    have k2 : |val y * c| + (2 / 2 ^ 24 * |val y * c| + 2 * (1 / 2 ^ 150)) ≤ 2 * |val y * c| + 2 * (1 / 2 ^ 150) := by
      linarith only [h5]
    have k3 : 2 * |val y * c| + 2 * (1 / 2 ^ 150) ≤ 2 * (30104 / 100000 * P) + 2 ^ (-149 : ℤ) := by
      linarith only [h1, hη]
    have k5 : 2 * (30104 / 100000 * P) + 2 ^ (-149 : ℤ) ≤ 2 * P := by
      generalize (2 : ℝ) ^ (-149 : ℤ) = t at hP hp ⊢
      linarith only [hP, hp]
    exact k1.trans (k2.trans (k3.trans k5))
  · have hx1 : val x ≠ 1 := fun h => hY0 (by rw [show Y = Real.logb 2 (val x) from rfl, h,
      Real.logb_one])
    have hZ0 := (log10_ok x hx hpos).2.2 hx1
    have hU := ulp_le_four hZ hZ0
    have hUg := ulp_ge (Real.logb 10 (val x))
    have hUg' : 1 / 2 ^ 24 * |Real.logb 10 (val x)| ≤ F32.ulp (Real.logb 10 (val x)) := by
      have : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
      rw [← this]; exact hUg
    have hη : (2 : ℝ) * (1 / 2 ^ 150) ≤ 1 / 2 ^ 98 * F32.ulp (Real.logb 10 (val x)) := by
      have h2 := mul_le_mul_of_nonneg_left hZ0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24)
      linarith only [h2, hUg']
    exact lgs32_real hN hZ hl1 hc0 hc1 hcl rfl er hη ey hU hUg' hN'

/-- **`log10f_pN`** as a program, in any mode: `f`, within `2^N` ulp of `log2`, times `C`. -/
theorem lgsFn_specM (m : IR.Mode) {f : IR.Fn1} {N : ℕ} (hN : 2 ≤ N) (hN2 : N ≤ 20) (hf : Log2Spec32 (f.runM m) N)
    (name : String) : Log10Spec32 ((lgsFn f name).runM m) ((N : ℤ) + 1) := by
  rw [show (lgsFn f name).runM m = fun x => ExecFloat.Binary.mul (f.runM m x) (d32 lgS32) m from
    funext (lgsFn_runM m f name)]
  exact lgs32_spec m hN hN2 hf

/-- The same in round-to-nearest. -/
theorem lgsFn_spec {f : IR.Fn1} {N : ℕ} (hN : 2 ≤ N) (hN2 : N ≤ 20) (hf : Log2Spec32 f.run N)
    (name : String) : Log10Spec32 (lgsFn f name).run ((N : ℤ) + 1) := by
  rw [← funext (IR.Fn1.runM_nearest f)] at hf
  rw [← funext (IR.Fn1.runM_nearest (lgsFn f name))]
  exact lgsFn_specM .nearest hN hN2 hf name

end Mathri.Log10
