/-
The binary64 `log10_pN` as a scaled `log2` program: `RN(f(x)·LH)`, `LH = RN(log10 2)`, for a
program `f` of `log2` within `2^N` ulp, `2 ≤ N ≤ 40` (`lgsFnD`). Within `2^(N+1)` ulp of
`log10 x` (`lgsFnD_spec`), with no axiom, as the binary32 `Mathri.Log10.lgs32_spec`:

    |RN(y·LH) - log10 x| ≤ u·|y·LH| + LH·|y - log2 x| + |log2 x|·|LH - log10 2|
                        ≤ ulp + 1.21·2^N ulp + 0.21 ulp

in ulps of `log10 x`. The special results of `f` keep under the product by `LH > 0`.
-/
module

public import Mathri.Log10.Spec
public import Mathri.F64.Ops
import Mathri.Log10.Real
import Mathri.Log2.F64.Spec
import Mathri.Real.Log2
import Mathri.F64.EFT
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Log10

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `LH = RN(log10 2)` in binary64. -/
def lgS64 : Nat := 0x3fd34413509f79ff

/-- `f`, times `LH`, printed as `name`. -/
def lgsFnD (f : IR.Fn1D) (name : String) : IR.Fn1D := ⟨name, .mul64 f.body (.f64 lgS64)⟩

theorem lgsFnD_run (f : IR.Fn1D) (name : String) (x : Binary64) :
    (lgsFnD f name).run x = f.run x * d64 lgS64 := rfl

private theorem lgS64_dec :
    F64.decodes lgS64 (5422874305198591 / 18014398509481984) = true := by decide +kernel

/-- `LH - log10 2 ∈ [0, 2^-57]`. -/
private theorem lgS64_err : 0 ≤ ((5422874305198591 / 18014398509481984 : ℚ) : ℝ) - Real.logb 10 2 ∧
    ((5422874305198591 / 18014398509481984 : ℚ) : ℝ) - Real.logb 10 2 ≤ 1 / 2 ^ 57 := by
  obtain ⟨h1, h2⟩ := lg2_256
  have hp : (0 : ℝ) < 2 ^ 256 := by positivity
  push_cast
  constructor
  · have : ((lg2N256 : ℝ) + 2) ≤ 5422874305198591 / 18014398509481984 * 2 ^ 256 := by
      unfold lg2N256; norm_num
    have h3 : Real.logb 10 2 * 2 ^ 256 < 5422874305198591 / 18014398509481984 * 2 ^ 256 := by
      linarith only [h2, this]
    have := lt_of_mul_lt_mul_right h3 hp.le
    linarith only [this]
  · have : (5422874305198591 / 18014398509481984 - 1 / 2 ^ 57) * 2 ^ 256 ≤ (lg2N256 : ℝ) := by
      unfold lg2N256; norm_num
    have h3 : (5422874305198591 / 18014398509481984 - 1 / 2 ^ 57) * 2 ^ 256 ≤
        Real.logb 10 2 * 2 ^ 256 := by linarith only [h1, this]
    have := le_of_mul_le_mul_right h3 hp
    linarith only [this]

/-- `log2` of a positive finite binary64 other than `1` is at least `2^-53` in magnitude. -/
private theorem logb2_ne_ge {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) (h1 : val x ≠ 1) :
    1 / 2 ^ 53 ≤ |Real.logb 2 (val x)| := by
  by_cases hf : 1 / 32 ≤ |val x - 1|
  · exact le_trans (by norm_num) (Mathri.Real.logb2_far hpos hf)
  · have hn : |val x - 1| < 1 / 32 := lt_of_not_ge hf
    have hlo : 1 / 2 ≤ val x := by linarith only [(abs_lt.1 hn).1]
    have hd := Mathri.Log2.near1_grid (onGrid_val hx) hlo h1
    have := Mathri.Real.logb2_near hpos (by linarith only [(abs_lt.1 hn).2])
    linarith only [this, hd]

/-- **The ulp of `Y` is at most four ulps of `Z = λ·Y`**, `λ > 0.301`, `|Z| ≥ 2^-60`. -/
private theorem ulp_le_four {Y Z : ℝ} (hZ : Z = Y * Real.logb 10 2) (hZ0 : 1 / 2 ^ 60 ≤ |Z|) :
    ulp Y ≤ 4 * ulp Z := by
  have hl1 := lg2_gt
  have hZp : 0 < |Z| := lt_of_lt_of_le (by norm_num) hZ0
  set E := Int.log 2 |Z|
  have hE1 : (2 : ℝ) ^ E ≤ |Z| := Int.zpow_log_le_self (by norm_num) hZp
  have hE2 : |Z| < (2 : ℝ) ^ (E + 1) := Int.lt_zpow_succ_log_self (by norm_num) |Z|
  have hEl : -60 ≤ E := by
    have : (2 : ℝ) ^ (-60 : ℤ) < 2 ^ (E + 1) :=
      calc (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 := by norm_num
        _ ≤ |Z| := hZ0
        _ < _ := hE2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hY0 : Y ≠ 0 := by rintro rfl; rw [zero_mul] at hZ; rw [hZ, abs_zero] at hZ0; norm_num at hZ0
  have hYl : |Y| < 2 ^ (E + 3) := by
    have e : |Z| = |Y| * Real.logb 10 2 := by
      rw [hZ, abs_mul, abs_of_pos (show (0 : ℝ) < Real.logb 10 2 from lg2_pos)]
    have h8 : (2 : ℝ) ^ (E + 3) = 2 ^ (E + 1) * 4 := by
      rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]; norm_num; ring
    rw [h8]
    nlinarith only [e, hE2, hl1, abs_nonneg Y]
  have h1 := ulp_le_of_lt hY0 (by omega) hYl
  have h2 := ulp_ge_pow hE1
  have h3 : (2 : ℝ) ^ (E + 3 - 53) = 4 * 2 ^ (E - 52) := by
    rw [show E + 3 - 53 = (E - 52) + 2 by ring, zpow_add₀ (by norm_num)]; norm_num; ring
  linarith only [h1, h2, h3]

private theorem ninf_mul : ninf64 * d64 lgS64 = ninf64 := by decide +kernel

private theorem inf_mul : inf64 * d64 lgS64 = inf64 := by decide +kernel

private theorem nan_mul {y : Binary64} (h : ExecFloat.Binary.isNaN y = true) :
    ExecFloat.Binary.isNaN (y * d64 lgS64) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hMul]
  exact Model.isNaN_mul_of_isNaN (Or.inl h) _

/-- The bound in ulps of `log10 x`, `x ≠ 1`. -/
private theorem lgs64_real {r yc y Y Z c lam U Uy η' : ℝ} {N : ℕ} (hN : 2 ≤ N)
    (hZ : Z = Y * lam) (hl1 : 30102 / 100000 < lam) (hc0 : 0 ≤ c - lam) (hc1 : c - lam ≤ 1 / 2 ^ 57)
    (hcl : c ≤ 30104 / 100000) (hyc : yc = y * c)
    (hr : |r - yc| ≤ 1 / 2 ^ 53 * |yc| + η') (hη : η' ≤ 1 / 2 ^ 100 * U)
    (hy : |y - Y| ≤ 2 ^ N * Uy) (hUy : Uy ≤ 4 * U) (hU : 1 / 2 ^ 53 * |Z| ≤ U)
    (hN40 : (2 : ℝ) ^ N ≤ 2 ^ 40) :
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
  have e2 : |Y * c - Z| ≤ |Y| / 2 ^ 57 := by
    rw [hZ, ← mul_sub, abs_mul, abs_of_nonneg hc0]
    have := mul_le_mul_of_nonneg_left hc1 (abs_nonneg Y)
    linarith only [this]
  have e3 : c * (2 ^ N * (4 * U)) ≤ 30104 / 100000 * 4 * (2 ^ N * U) := by
    have := mul_le_mul_of_nonneg_right hcl (by positivity : (0 : ℝ) ≤ 2 ^ N * (4 * U))
    linarith only [this]
  have hyc' : |yc| ≤ |Z| + |Y| / 2 ^ 57 + 30104 / 100000 * 4 * (2 ^ N * U) := by
    rw [hyc]
    have := abs_sub_le (y * c) (Y * c) Z
    linarith only [this, e1, e2, e3, abs_sub_abs_le_abs_sub (y * c) Z]
  have hNU : 2 ^ N * U ≤ 2 ^ 40 * U := mul_le_mul_of_nonneg_right hN40 hU0
  have h4 : (4 : ℝ) ≤ 2 ^ N := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN; norm_num at this; linarith only [this]
  have h4U : 4 * U ≤ 2 ^ N * U := mul_le_mul_of_nonneg_right h4 hU0
  have t1 := abs_sub_le r yc Z
  have t2 := abs_sub_le (y * c) (Y * c) Z
  rw [← hyc] at t2 e1
  rw [show (2 : ℝ) ^ N * 2 * U = 2 * (2 ^ N * U) by ring]
  set P := (2 : ℝ) ^ N * U
  clear_value P
  linarith only [t1, t2, hr, hη, e1, e2, e3, hyc', hY, hU, hNU, h4U, hU0, abs_nonneg Z,
    abs_nonneg Y]

set_option maxHeartbeats 400000 in
/-- **`log10` from `log2`**: `RN(f(x)·LH)` is within `2^(N+1)` ulp of `log10 x` when `f` is
within `2^N` ulp of `log2 x`, `2 ≤ N ≤ 40`. -/
theorem lgs64_spec {g : Binary64 → Binary64} {N : ℕ} (hN : 2 ≤ N) (hN2 : N ≤ 40)
    (hg : Log2Spec64 g N) : Log10Spec64 (fun x => g x * d64 lgS64) ((N : ℤ) + 1) := by
  obtain ⟨hgs, hz, hneg, hnan, hinf, hninf⟩ := hg
  obtain ⟨fC, vC⟩ := F64.of_decodes lgS64_dec
  refine ⟨fun x hx hpos => ?_, fun x hx h => by simp only []; rw [hz x hx h]; exact ninf_mul,
    fun x hx h => nan_mul (hneg x hx h), fun x hx => nan_mul (hnan x hx),
    by simp only []; rw [hinf]; exact inf_mul, nan_mul hninf⟩
  obtain ⟨fy, ey⟩ := hgs x hx hpos
  simp only []
  set Y := Real.logb 2 (val x)
  set y := g x
  have hl1 := lg2_gt
  obtain ⟨hc0, hc1⟩ := lgS64_err
  have hZ : Real.logb 10 (val x) = Y * Real.logb 10 2 := logb10_eq _
  set c : ℝ := ((5422874305198591 / 18014398509481984 : ℚ) : ℝ) with hcd
  have hcp : (0 : ℝ) < c := by rw [hcd]; norm_num
  have hcl : c ≤ 30104 / 100000 := by rw [hcd]; norm_num
  have hYb : |Y| ≤ 1074 := Mathri.Log2.abs_logb2_le64 hx hpos
  have hN' : (2 : ℝ) ^ N ≤ 2 ^ 40 := pow_le_pow_right₀ (by norm_num) hN2
  rw [zpow_natCast] at ey
  have hulY : ulp Y ≤ 2 ^ (-42 : ℤ) := by
    by_cases hY0 : Y = 0
    · rw [hY0]; unfold ulp; rw [Model.ulpAt_zero, fmt_minSub, bpow_two]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · exact (ulp_le_of_lt (E := 11) hY0 (by norm_num) (by
        have : (2 : ℝ) ^ (11 : ℤ) = 2048 := by norm_num
        rw [this]; linarith only [hYb])).trans (by norm_num)
  have hyb : |val y| ≤ 1100 := by
    have h1 : (2 : ℝ) ^ N * ulp Y ≤ 2 ^ 40 * 2 ^ (-42 : ℤ) :=
      mul_le_mul hN' hulY (le_trans (by positivity) (ulp_ge Y)) (by positivity)
    have := abs_sub_abs_le_abs_sub (val y) Y
    norm_num at h1
    linarith only [this, ey, h1, hYb]
  have hycb : |val y * val (d64 lgS64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [vC, abs_mul, abs_of_pos hcp]
    have := mul_le_mul hyb hcl hcp.le (by norm_num)
    exact this.trans (le_trans (by norm_num : (1100 * (30104 / 100000) : ℝ) ≤ 2 ^ (10 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have fr := mul_fin fy fC hycb
  have er : |val (y * d64 lgS64) - val y * c| ≤ 1 / 2 ^ 53 * |val y * c| + F64.η := by
    rw [mul_val fr, vC]
    have := roundAt_err (val y * c)
    rw [show F64.u = 1 / 2 ^ 53 by unfold F64.u; norm_num] at this
    exact this
  refine ⟨fr, ?_⟩
  rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
  by_cases hY0 : Y = 0
  · -- `x = 1`
    have hZ0 : Real.logb 10 (val x) = 0 := by rw [hZ, hY0, zero_mul]
    rw [hZ0, sub_zero]
    rw [hY0, sub_zero] at ey
    have hu0 : ulp (0 : ℝ) = 2 ^ (-1074 : ℤ) := by
      unfold ulp; rw [Model.ulpAt_zero, fmt_minSub, bpow_two]
    rw [hu0] at ey
    rw [hu0]
    have hc' : |c| ≤ 30104 / 100000 := by rw [abs_of_pos hcp]; exact hcl
    have h1 : |val y * c| ≤ 30104 / 100000 * (2 ^ N * 2 ^ (-1074 : ℤ)) := by
      rw [abs_mul, mul_comm (30104 / 100000 : ℝ)]
      exact mul_le_mul ey hc' (abs_nonneg _) (by positivity)
    have h4 : (4 : ℝ) ≤ 2 ^ N := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN; norm_num at this; linarith only [this]
    have hp : (0 : ℝ) < 2 ^ (-1074 : ℤ) := by positivity
    have hη : F64.η ≤ 2 ^ (-1074 : ℤ) := by
      unfold F64.η; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h5 : 1 / 2 ^ 53 * |val y * c| ≤ |val y * c| :=
      mul_le_of_le_one_left (abs_nonneg _) (by norm_num)
    have hP := mul_le_mul_of_nonneg_right h4 hp.le
    rw [show (2 : ℝ) ^ N * 2 * 2 ^ (-1074 : ℤ) = 2 * (2 ^ N * 2 ^ (-1074 : ℤ)) by ring]
    set P := (2 : ℝ) ^ N * 2 ^ (-1074 : ℤ)
    clear_value P c
    have k1 : |val (y * d64 lgS64)| ≤ |val y * c| + (1 / 2 ^ 53 * |val y * c| + F64.η) := by
      have k0 := (abs_sub_abs_le_abs_sub _ _).trans er
      linarith only [k0]
    have k5 : 2 * |val y * c| + F64.η ≤ 2 * P := by
      generalize (2 : ℝ) ^ (-1074 : ℤ) = t at hP hp hη ⊢
      linarith only [h1, hη, hP, hp]
    exact k1.trans (by linarith only [h5, k5])
  · have hx1 : val x ≠ 1 := fun h => hY0 (by rw [show Y = Real.logb 2 (val x) from rfl, h,
      Real.logb_one])
    have hYl := logb2_ne_ge hx hpos hx1
    have hZ0 : 1 / 2 ^ 60 ≤ |Real.logb 10 (val x)| := by
      rw [hZ, abs_mul, abs_of_pos lg2_pos]
      have := mul_le_mul hYl hl1.le (by norm_num) (abs_nonneg _)
      exact le_trans (by norm_num) this
    have hU := ulp_le_four hZ hZ0
    have hUg' : 1 / 2 ^ 53 * |Real.logb 10 (val x)| ≤ ulp (Real.logb 10 (val x)) := by
      have : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
      rw [← this]; exact ulp_ge _
    have hη : F64.η ≤ 1 / 2 ^ 100 * ulp (Real.logb 10 (val x)) := by
      have h0 : F64.η ≤ 1 / 2 ^ 100 * (1 / 2 ^ 53 * (1 / 2 ^ 60)) := by
        unfold F64.η
        rw [show (1 : ℝ) / 2 ^ 100 * (1 / 2 ^ 53 * (1 / 2 ^ 60)) = 2 ^ (-213 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      have h2 := mul_le_mul_of_nonneg_left hZ0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
      exact h0.trans (mul_le_mul_of_nonneg_left (h2.trans hUg') (by positivity))
    exact lgs64_real hN hZ hl1 hc0 hc1 hcl rfl er hη ey hU hUg' hN'

/-- **`log10_pN`** as a program: `f`, within `2^N` ulp of `log2`, times `LH`. -/
theorem lgsFnD_spec {f : IR.Fn1D} {N : ℕ} (hN : 2 ≤ N) (hN2 : N ≤ 40) (hf : Log2Spec64 f.run N)
    (name : String) : Log10Spec64 (lgsFnD f name).run ((N : ℤ) + 1) := by
  rw [show (lgsFnD f name).run = fun x => f.run x * d64 lgS64 from funext (lgsFnD_run f name)]
  exact lgs64_spec hN hN2 hf

end Mathri.Log10
