/-
The reduction by one FMA in binary64 (docs/expf.md), in any rounding mode, for a constant `C` in
binary32 near `log2 B` and `Λ` in binary64 near `1/log2 B`:

    s  = fma(x, C, 1.5·2^(23-b));  kd = s - 1.5·2^(23-b)     k/2^b, within 2^-b of x·C
    r  = fma(-kd, Λ, x)

`r` is the rounding of `x - (k/2^b)·Λ`, which is at most `ρ = X·|1 - C·Λ| + Λ·2^-b` for `|x| ≤ X`
(`redInv_spec`): `k/2^b` has few bits, so the product needs no second constant.
-/
module

public import Mathri.Exp2.F32.CR.RedM
import Mathri.Exp2.F32.CR.Tail8
import Mathri.F64.Err

@[expose] public section

namespace Mathri.FastM

set_option exponentiation.threshold 2000

open Mathri.IR (Mode)
open Mathri.F64 FloatLib.Floats

/-- `r = fma(-(s - B), Λ, x)`. -/
noncomputable def redInvF (m : Mode) (b wL : ℕ) (x s : Binary32) : Binary64 :=
  fma64M m (-(redKd m b s)) (ExecFloat.Binary.ofNatBits wL) (extM m x)

theorem redInv_spec (m : Mode) {b : ℕ} (hb : b ≤ 10) {x : Binary32} (hx : F32.Fin32 x)
    {wC wL : ℕ} {C Λ X e l ρ : ℝ} (hC : F32.Fin32 (f32w wC) ∧ F32.val (f32w wC) = C)
    (hΛ : Fin64 (f64w wL) ∧ val (f64w wL) = Λ) (hX : |F32.val x| ≤ X)
    (hXC : X * |C| * 2 ^ b ≤ 2097152) (he : |1 - C * Λ| ≤ e) (hl : |Λ| ≤ l)
    (hρ : X * e + (2 : ℝ) ^ (-(b : ℤ)) * l ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ k : ℤ, |k| ≤ 2097153 ∧ (ExecFloat.Binary.toNatBits (redFS m b wC x) : ℤ) = wBig b + k ∧
      |F32.val x * C - k * (2 : ℝ) ^ (-(b : ℤ))| ≤ (2 : ℝ) ^ (-(b : ℤ)) ∧
      |F32.val x - k * (2 : ℝ) ^ (-(b : ℤ)) * Λ| ≤ ρ ∧
      Fin64 (redInvF m b wL x (redFS m b wC x)) ∧
      |val (redInvF m b wL x (redFS m b wC x)) - (F32.val x - k * (2 : ℝ) ^ (-(b : ℤ)) * Λ)| ≤
        1 / 2 ^ 52 * ρ + 1 / 2 ^ 1000 := by
  obtain ⟨cf, cv⟩ := hC
  obtain ⟨lf, lv⟩ := hΛ
  obtain ⟨k, hk, hbits, hkf, hkv, hkx⟩ := redFma_spec m hb hx cf (by
    rw [cv, abs_mul]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX (abs_nonneg _))
      (by positivity)).trans hXC)
  rw [cv] at hkx
  obtain ⟨xf, xv⟩ := extM_spec m hx
  set s := redFS m b wC x
  set K := (k : ℝ) * (2 : ℝ) ^ (-(b : ℤ)) with hK
  have hnf := neg_fin hkf
  have hnv : val (-(redKd m b s)) = -K := by rw [val_neg hkf, hkv]
  have hz : |F32.val x - K * Λ| ≤ ρ := by
    have e' : F32.val x - K * Λ = F32.val x * (1 - C * Λ) + (F32.val x * C - K) * Λ := by ring
    rw [e']
    refine (abs_add_le _ _).trans (le_trans ?_ hρ)
    exact add_le_add (pm hX he) (pm hkx hl)
  have ez : -K * Λ + F32.val x = F32.val x - K * Λ := by ring
  obtain ⟨rf, re⟩ := fmaM_err' m hnf lf xf (by
    rw [xv, lv, hnv, ez]
    exact (hz.trans hρ1).trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [xv, lv, hnv, ez, two_u] at re
  refine ⟨k, hk, hbits, hkx, hz, rf, re.trans ?_⟩
  have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 52)
  linarith only [this, two_η]

end Mathri.FastM
