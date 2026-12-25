/-
The binary32 `log10p1f_pN` (`Mathri.Log10p1.F32.PnFn`) against the promise of `log10p1f`
(`Log10p1Spec32`), with no axiom: where the test holds, the fast path of `log1pf_pN`, within
`2^N` ulp of `log(1 + x)` (`Mathri.Log1p.l1p32Fast_spec`, `l1pn32Fast_spec` in base `e`), times
`C = RN(1/ln 10)` is within `2^(N+1)` ulp of `log10(1 + x)`, `3 ≤ N ≤ 20` (`l10p1_32_scale`):

    |RN(y·C) - Z| ≤ u·|y·C| + C·|y - Y| + |Y|·|C - λ|
                  ≤ ulp + 1.74·2^N ulp + 0.58 ulp

in ulps of `Z = log10(1 + x) = λ·Y`, `Y = log(1 + x)`, `λ = 1/ln 10 > 1/4`, so that the ulp of
`Y` is at most four ulps of `Z`. Elsewhere the faithful `slow` (`log10p1f_p0`), which owns every
special input (`l10p1_32F_spec`).
-/
module

public import Mathri.Log10p1.F32.PnFn
public import Mathri.Log1p.F32.PnKernel
public import Mathri.Log10p1.Spec
import Mathri.Log10p1.Real
import Mathri.Log1p.Real
import Mathri.Log1p.F32.PnCore
import Mathri.Log1p.F32.PnSpec
import Mathri.F32.Class
import Mathri.F32.Decode
import Mathri.F32.Directed
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Log10p1

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Log1p
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.Log2 (LP32Words baseL d32)

private theorem wInvLn10_dec : F32.decodes wInvLn10 (14572505 / 33554432) = true := by
  decide +kernel

/-- `C - 1/ln 10 ∈ [0, 2^-26]`, and `1/ln 10 > 0.4342`. -/
private theorem wInvLn10_err : 0 ≤ ((14572505 / 33554432 : ℚ) : ℝ) - 1 / Real.log 10 ∧
    ((14572505 / 33554432 : ℚ) : ℝ) - 1 / Real.log 10 ≤ 1 / 2 ^ 26 ∧
    4342 / 10000 < 1 / Real.log 10 := by
  have h := invLn10_near
  rw [abs_le] at h
  unfold invLn10Q at h
  push_cast at h ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [h.1, h.2]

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

/-- **The ulp of `Y` is at most four ulps of `Z = λ·Y`**, `λ > 0.4342`, `|Z| ≥ 2^-28`. -/
private theorem ulp_le_four {Y Z lam : ℝ} (hl : 4342 / 10000 < lam) (hZ : Z = Y * lam)
    (hZ0 : 1 / 2 ^ 28 ≤ |Z|) : ulp Y ≤ 4 * ulp Z := by
  have hZp : 0 < |Z| := lt_of_lt_of_le (by norm_num) hZ0
  set E := Int.log 2 |Z|
  have hE1 : (2 : ℝ) ^ E ≤ |Z| := Int.zpow_log_le_self (by norm_num) hZp
  have hE2 : |Z| < (2 : ℝ) ^ (E + 1) := Int.lt_zpow_succ_log_self (by norm_num) |Z|
  have hEl : -28 ≤ E := by
    have : (2 : ℝ) ^ (-28 : ℤ) < 2 ^ (E + 1) :=
      calc (2 : ℝ) ^ (-28 : ℤ) = 1 / 2 ^ 28 := by norm_num
        _ ≤ |Z| := hZ0
        _ < _ := hE2
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
    omega
  have hY0 : Y ≠ 0 := by rintro rfl; rw [zero_mul] at hZ; rw [hZ, abs_zero] at hZ0; norm_num at hZ0
  have hYl : |Y| < 2 ^ (E + 3) := by
    have hl0 : (0 : ℝ) < lam := by linarith only [hl]
    have e : |Z| = |Y| * lam := by rw [hZ, abs_mul, abs_of_pos hl0]
    have h8 : (2 : ℝ) ^ (E + 3) = 2 ^ (E + 1) * 4 := by
      rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num)]; norm_num; ring
    rw [h8]
    nlinarith only [e, hE2, hl, abs_nonneg Y]
  have h1 := ulp_le_of_lt hY0 (by omega) hYl
  have h2 := ulp_ge_pow hE1
  have h3 : (2 : ℝ) ^ (E + 3 - 24) = 4 * 2 ^ (E - 23) := by
    rw [show E + 3 - 24 = (E - 23) + 2 by ring, zpow_add₀ (by norm_num)]; norm_num; ring
  linarith only [h1, h2, h3]

/-- The bound in ulps of `Z`. -/
private theorem scale_real {r yc y Y Z c lam U Uy η' : ℝ} {N : ℕ} (hN : 3 ≤ N)
    (hZ : Z = Y * lam) (hl1 : 4342 / 10000 < lam) (hc0 : 0 ≤ c - lam) (hc1 : c - lam ≤ 1 / 2 ^ 26)
    (hcl : c ≤ 4343 / 10000) (hyc : yc = y * c)
    (hr : |r - yc| ≤ 1 / 2 ^ 24 * |yc| + η') (hη : η' ≤ 1 / 2 ^ 90 * U)
    (hy : |y - Y| ≤ 2 ^ N * Uy) (hUy : Uy ≤ 4 * U) (hU : 1 / 2 ^ 24 * |Z| ≤ U) :
    |r - Z| ≤ 2 ^ N * 2 * U := by
  have hc0' : 0 < c := by linarith only [hl1, hc0]
  have hU0 : 0 ≤ U := le_trans (by positivity) hU
  have hYZ : |Y| * lam = |Z| := by
    rw [hZ, abs_mul, abs_of_pos (show (0 : ℝ) < lam by linarith only [hl1])]
  have hY : |Y| ≤ 2304 / 1000 * |Z| := by
    have := mul_le_mul_of_nonneg_left hl1.le (abs_nonneg Y); linarith only [this, hYZ, abs_nonneg Z]
  have e1 : |y * c - Y * c| ≤ c * (2 ^ N * (4 * U)) := by
    rw [← sub_mul, abs_mul, abs_of_pos hc0', mul_comm]
    exact mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_left hUy (by positivity)))
      hc0'.le
  have e2 : |Y * c - Z| ≤ |Y| / 2 ^ 26 := by
    rw [hZ, ← mul_sub, abs_mul, abs_of_nonneg hc0]
    have := mul_le_mul_of_nonneg_left hc1 (abs_nonneg Y)
    linarith only [this]
  have e3 : c * (2 ^ N * (4 * U)) ≤ 4343 / 10000 * 4 * (2 ^ N * U) := by
    have := mul_le_mul_of_nonneg_right hcl (by positivity : (0 : ℝ) ≤ 2 ^ N * (4 * U))
    linarith only [this]
  have hyc' : |yc| ≤ |Z| + |Y| / 2 ^ 26 + 4343 / 10000 * 4 * (2 ^ N * U) := by
    rw [hyc]
    have := abs_sub_le (y * c) (Y * c) Z
    linarith only [this, e1, e2, e3, abs_sub_abs_le_abs_sub (y * c) Z]
  have h8 : (8 : ℝ) ≤ 2 ^ N := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hN; norm_num at this; linarith only [this]
  have h8U : 8 * U ≤ 2 ^ N * U := mul_le_mul_of_nonneg_right h8 hU0
  have t1 := abs_sub_le r yc Z
  have t2 := abs_sub_le (y * c) (Y * c) Z
  rw [← hyc] at t2 e1
  rw [show (2 : ℝ) ^ N * 2 * U = 2 * (2 ^ N * U) by ring]
  set P := (2 : ℝ) ^ N * U
  linarith only [t1, t2, hr, hη, e1, e2, e3, hyc', hY, hU, h8U, hU0, abs_nonneg Z, abs_nonneg Y]

/-- **`log10(1 + x)` from `log(1 + x)`**: `RN(y·C)` is within `2^(N+1)` ulp of `log10(1 + v)` when
the finite `y` is within `2^N` ulp of `log(1 + v)`, `|v| ≥ 2^-24`, `v > -1`, `N ≥ 3`. -/
theorem l10p1_32_scale {y : Binary32} {v : ℝ} {N : ℕ} (hN : 3 ≤ N) (hv : 1 / 2 ^ 24 ≤ |v|)
    (h1 : -1 < v) (fy : Fin32 y)
    (ey : |val y - Real.log (1 + v)| ≤ 2 ^ (N : ℤ) * ulp (Real.log (1 + v))) :
    Fin32 (y * d32 wInvLn10) ∧
      |val (y * d32 wInvLn10) - l10p1 v| ≤ 2 ^ ((N : ℤ) + 1) * ulp (l10p1 v) := by
  obtain ⟨fC, vC⟩ := F32.of_decodes wInvLn10_dec
  obtain ⟨hc0, hc1, hl1⟩ := wInvLn10_err
  set c : ℝ := ((14572505 / 33554432 : ℚ) : ℝ) with hcd
  have hcp : (0 : ℝ) < c := by rw [hcd]; norm_num
  have hcl : c ≤ 4343 / 10000 := by rw [hcd]; norm_num
  set Y := Real.log (1 + v)
  set lam := 1 / Real.log 10
  have hZ : l10p1 v = Y * lam := l10p1_eq v
  have hYlo : 1 / 2 ^ 25 ≤ |Y| := by
    have := log1p_abs_ge h1 (by norm_num) hv (by norm_num : (1 / 2 ^ 24 : ℝ) ≤ 1)
    linarith only [this]
  have hZ0 : 1 / 2 ^ 28 ≤ |l10p1 v| := by
    rw [hZ, abs_mul, abs_of_pos (by linarith only [hl1] : (0 : ℝ) < lam)]
    nlinarith only [hYlo, hl1]
  have hycb : |val y * val (d32 wInvLn10)| ≤ 2 ^ (127 : ℤ) := by
    rw [vC, abs_mul, abs_of_pos hcp]
    have hm := abs_val_le_max fy
    rw [F32.maxR, F32.posMax_eq] at hm
    have := mul_le_mul hm hcl hcp.le (by positivity)
    exact this.trans (by norm_num)
  have fr := mul_fin fy fC hycb
  have er := mul_err fr
  rw [vC] at er
  refine ⟨fr, ?_⟩
  rw [zpow_add₀ (by norm_num), zpow_natCast, zpow_one]
  rw [zpow_natCast] at ey
  have hU := ulp_le_four hl1 hZ hZ0
  have hUg := ulp_ge (l10p1 v)
  have hUg' : 1 / 2 ^ 24 * |l10p1 v| ≤ F32.ulp (l10p1 v) := by
    have : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
    rw [← this]; exact hUg
  have hη : F32.η ≤ 1 / 2 ^ 90 * F32.ulp (l10p1 v) := by
    have h2 := mul_le_mul_of_nonneg_left hZ0 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 24)
    rw [F32.η_eq]
    have h3 := hUg'
    norm_num at h2 h3 ⊢
    linarith only [h2, h3]
  rw [F32.u_eq, show (1 / 16777216 : ℝ) = 1 / 2 ^ 24 by norm_num] at er
  exact scale_real hN hZ hl1 hc0 hc1 hcl rfl er hη ey hU hUg'

/-- **`log10p1f_pN`**: `fast` times `C` where the test holds, within `2^(N+1)` ulp when `fast` is
within `2^N` ulp of `log(1 + x)`, and the faithful `slow` elsewhere: `Log10p1Spec32`. -/
theorem l10p1_32F_spec {fast slow : Binary32 → Binary32} {N : ℕ} (hN : 3 ≤ N)
    (hf : ∀ x : Binary32, Fin32 x → 1 / 2 ^ 24 ≤ |val x| → |val x| < 2 ^ 23 → -1 < val x →
      Fin32 (fast x) ∧
        |val (fast x) - Real.log (1 + val x)| ≤ 2 ^ (N : ℤ) * ulp (Real.log (1 + val x)))
    (hs : Log10p1Spec32 slow 0) : Log10p1Spec32 (l10p1_32F fast slow) ((N : ℤ) + 1) := by
  have hslow : ∀ x, ¬ l1p32Test x = 1#32 → l10p1_32F fast slow x = slow x := fun x h => by
    unfold l10p1_32F; rw [ite_eq_right h]
  obtain ⟨hs1, hm1, hlt, hinf, hz⟩ := hs
  refine ⟨fun x hx h1 => ?_, ?_, fun x h hi => ?_, ?_, fun x hx h0 => ?_⟩
  · by_cases ht : l1p32Test x = 1#32
    · obtain ⟨-, hlo, hhi, -⟩ := l1p32_dom ht
      unfold l10p1_32F; rw [ite_eq_left ht]
      obtain ⟨fy, ey⟩ := hf x hx hlo hhi h1
      exact l10p1_32_scale hN hlo h1 fy ey
    · rw [hslow x ht]
      exact F32.close_mono (hs1 x hx h1) (by omega)
  · rw [hslow _ (by rw [l1p32Test_iff]; decide)]; exact hm1
  · rw [hslow x (fun ht => by
      obtain ⟨hf, -, -, g⟩ := l1p32_dom ht
      exact h ⟨hf, g.le⟩)]
    exact hlt x h hi
  · rw [hslow _ (by rw [l1p32Test_iff]; decide)]; exact hinf
  · rw [hslow x (fun ht => by
      obtain ⟨-, hlo, -, -⟩ := l1p32_dom ht
      rw [h0, abs_zero] at hlo; norm_num at hlo)]
    exact hz x hx h0

/-- **`log10p1f_pN` with FMA** as a program, around a faithful `f0` (`log10p1f_p0`), on the data of
a `log1pf_pN` kernel within `2^N` ulp. -/
theorem l10p1_32Fn_spec {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ} (hN : 3 ≤ N)
    (hI : L1P32Inst false P ch cs φ N) {f0 : Mathri.IR.Fn1} (hs : Log10p1Spec32 f0.run 0)
    (name : String) : Log10p1Spec32 (l10p1_32Fn P f0.body name).run ((N : ℤ) + 1) := by
  rw [show (l10p1_32Fn P f0.body name).run = l10p1_32F (l1p32Fast P) f0.run from
    funext (l10p1_32Fn_run P (fun _ => rfl) name)]
  refine l10p1_32F_spec hN (fun x hx hlo hhi h1 => ?_) hs
  have := l1p32Fast_spec hI hx hlo hhi h1
  rwa [Log2.baseL_false, div_one] at this

/-- **`log10p1f_pN` without FMA** as a program, around a faithful `f0`. -/
theorem l10p1n32Fn_spec {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ} (hN : 3 ≤ N)
    (hI : L1P32Inst false P ch cs φ N) {f0 : Mathri.IR.Fn1} (hs : Log10p1Spec32 f0.run 0)
    (name : String) : Log10p1Spec32 (l10p1n32Fn P f0.body name).run ((N : ℤ) + 1) := by
  rw [show (l10p1n32Fn P f0.body name).run = l10p1_32F (l1pn32Fast P) f0.run from
    funext (l10p1n32Fn_run P (fun _ => rfl) name)]
  refine l10p1_32F_spec hN (fun x hx hlo hhi h1 => ?_) hs
  have := l1pn32Fast_spec hI hx hlo hhi h1
  rwa [Log2.baseL_false, div_one] at this

/-- **`log10p1f_pN_h2`** (`Mathri.Log1p.F32.PnHorn2`) as a program, around a faithful `f0`. -/
theorem l10p1_32H2Fn_spec (nf : Bool) {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ} (hN : 3 ≤ N)
    (hI : L1P32Inst false P ch cs φ N) (hE : horn2OK cs = true) {f0 : Mathri.IR.Fn1}
    (hs : Log10p1Spec32 f0.run 0) (name : String) :
    Log10p1Spec32 (l10p1_32H2Fn nf P f0.body name).run ((N : ℤ) + 1) := by
  rw [show (l10p1_32H2Fn nf P f0.body name).run = l10p1_32F (l1p32H2Fast nf P) f0.run from
    funext (l10p1_32H2Fn_run nf P (fun _ => rfl) name)]
  refine l10p1_32F_spec hN (fun x hx hlo hhi h1 => ?_) hs
  have := l1p32H2Fast_spec nf hI hE hx hlo hhi h1
  rwa [Log2.baseL_false, div_one] at this

end Mathri.Log10p1
