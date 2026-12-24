/-
The reduction of the first stage of the correctly rounded binary64 `sin`, `cos` and `tan`:

    kf0 = fma(x, 128/π, SHIFT);  k = kf0 - SHIFT
    rh = fma(k, -P1, x)          exact
    rl = k·(-P2);  r = rh + rl

`π/128 = P1 + P2` to `2^-113`, with no third part, so the error is absolute: `1.4·2^-106·|x|`. The
result is relatively accurate only where `|sin x|` is not far below `|x|`, which the first stage
checks on its result (`qk_gate`).
-/
module

import Mathri.Sin.F64.CW
import Mathri.Sin.F64.Core
public import Mathri.Sin.F64.CR.QuickKernel

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

def wqNP2 : Nat := 0xbc31a62633145c07

/-- `(kf0, rh, rl, r)`. -/
def qkRed (x : Binary64) : Binary64 × Binary64 × Binary64 × Binary64 :=
  let kf0 := ExecFloat.Binary.fma x (ExecFloat.Binary.ofNatBits wMK) (ExecFloat.Binary.ofNatBits wC)
  let kf := kf0 - (ExecFloat.Binary.ofNatBits wC : Binary64)
  let rh := ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wNP1) x
  let rl := kf * (ExecFloat.Binary.ofNatBits wqNP2 : Binary64)
  (kf0, rh, rl, rh + rl)

private theorem wqNP2_val : Fin64 (ExecFloat.Binary.ofNatBits wqNP2 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wqNP2 : Binary64) = -qP2 := by
  have := of_decodes (w := wqNP2) (q := -qP2) (by decide +kernel)
  push_cast at this; exact this

/-- `|K| ≤ 81.5·|x|`, as `K` is within `1/2` of `x·128/π` and `|K| ≥ 1` or `K = 0`. -/
private theorem qk_K_le {X : ℝ} {K : ℤ}
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2) :
    |(K : ℝ)| ≤ 815 / 10 * |X| := by
  by_cases hK0 : K = 0
  · rw [hK0, Int.cast_zero, abs_zero]; positivity
  have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by exact_mod_cast Int.one_le_abs hK0
  have h := abs_sub_abs_le_abs_sub (K : ℝ) (X * (5734161139222659 / 140737488355328))
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h
  linarith only [h, hKp, hK1, abs_nonneg X]

/-- **The short reduction**, `ρ = rh + rl`. -/
theorem qkRed_spec {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 27 ≤ |val x|)
    (hhi : |val x| < 2 ^ 30) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (qkRed x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 (qkRed x).2.1 ∧ Fin64 (qkRed x).2.2.1 ∧ Fin64 (qkRed x).2.2.2 ∧
      |val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (qkRed x).2.1| ≤ 1 / 80 ∧
      (val (qkRed x).2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (qkRed x).2.1|) ∧
      |val (qkRed x).2.1 + val (qkRed x).2.2.1| ≤ 1 / 81 ∧
      |val (qkRed x).2.2.2 - (val (qkRed x).2.1 + val (qkRed x).2.2.1)| ≤
        3 / 2 * (1 / 9007199254740992) * |val (qkRed x).2.1 + val (qkRed x).2.2.1| + 1 / 2 ^ 190 ∧
      |val (qkRed x).2.2.1| ≤ 71 / 100 * (1 / 2 ^ 53) * |val x| ∧
      |val (qkRed x).2.1 + val (qkRed x).2.2.1 - (val x - K * Real.pi / 128)| ≤
        14 / 10 * (1 / 2 ^ 106) * |val x| := by
  obtain ⟨K, hidx, -, hkff, hkv, hKp, hKb⟩ := d1CW_index hx hhi
  obtain ⟨⟨hNP1f, hNP1v⟩, -, -⟩ := d1CW_consts
  obtain ⟨hNP2f, hNP2v⟩ := wqNP2_val
  refine ⟨K, hidx, ?_⟩
  have hd : (qkRed x).2 = (ExecFloat.Binary.fma ((d1CWF x).1 - ExecFloat.Binary.ofNatBits wC)
      (ExecFloat.Binary.ofNatBits wNP1) x,
      ((d1CWF x).1 - ExecFloat.Binary.ofNatBits wC) * ExecFloat.Binary.ofNatBits wqNP2,
      ExecFloat.Binary.fma ((d1CWF x).1 - ExecFloat.Binary.ofNatBits wC)
        (ExecFloat.Binary.ofNatBits wNP1) x +
      ((d1CWF x).1 - ExecFloat.Binary.ofNatBits wC) * ExecFloat.Binary.ofNatBits wqNP2) := rfl
  rw [hd]
  dsimp only
  set kf := (d1CWF x).1 - (ExecFloat.Binary.ofNatBits wC : Binary64)
  set NP1 : Binary64 := ExecFloat.Binary.ofNatBits wNP1
  set NP2 : Binary64 := ExecFloat.Binary.ofNatBits wqNP2
  set rh := ExecFloat.Binary.fma kf NP1 x with hrh
  set rl := kf * NP2 with hrl
  have hX0 := abs_nonneg (val x)
  have hKb' : |(K : ℝ)| ≤ 2 ^ 36 := by exact_mod_cast hKb
  have hKx := qk_K_le hKp
  obtain ⟨-, hrb, hr0⟩ := d1CW_r_bounds hhi hKp
  -- `rh = x - K·P1`, exactly
  obtain ⟨hz1, j1, hj1, hr1g⟩ := d1CW_r1_grid (onGrid_val hx) hKb' hKp hr0
  have frh : Fin64 rh := fma_fin hkff hNP1f hx (by
    rw [hkv, hNP1v]; refine fin_le ?_
    rw [show (K : ℝ) * -(qP1 : ℝ) + val x = val x - K * qP1 by ring]; linarith only [hz1])
  have vrh : val rh = val x - K * qP1 := by
    rw [hrh, fma_exact frh (by rw [hkv, hNP1v]; convert hr1g using 1; ring), hkv, hNP1v]; ring
  -- `rl`
  have hq2 : |(-qP2 : ℝ)| ≤ 957 / 10 ^ 21 := by unfold qP2; push_cast; norm_num [abs_le]
  have hKP2 : |(K : ℝ) * -qP2| ≤ 703 / 1000 * (1 / 2 ^ 53) * |val x| := by
    refine (pm hKx hq2).trans ?_; linarith only [hX0]
  have hKP2' : |(K : ℝ) * -qP2| ≤ 1 := by linarith only [hKP2, hhi]
  have frl : Fin64 rl := mul_fin hkff hNP2f (by rw [hkv, hNP2v]; exact fin_le (by linarith only [hKP2']))
  have erl : |val rl - K * -qP2| ≤ 1 / 9007199254740992 * |(K : ℝ) * -qP2| + 1 / 2 ^ 200 := by
    rw [hrl, mul_val frl, hkv, hNP2v]; exact weaken_η (roundAt_err _)
  have brl : |val rl| ≤ 71 / 100 * (1 / 2 ^ 53) * |val x| := by
    have := abs_le_of_sub erl; linarith only [this, hKP2, hlo]
  -- the error
  have hq3 : |((K : ℝ) * (Real.pi / 128 - qP1 - qP2))| ≤ 65 / 100 * (1 / 2 ^ 106) * |val x| := by
    have h3 : |Real.pi / 128 - qP1 - qP2| ≤ 1 / 2 ^ 113 := by
      have := d1_P123
      have hq : |(qP3 : ℝ)| ≤ 1 / 2 ^ 114 := by unfold qP3; push_cast; norm_num [abs_le]
      have e : Real.pi / 128 - qP1 - qP2 = (Real.pi / 128 - (qP1 + qP2 + qP3)) + qP3 := by ring
      rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [this, hq]
    refine (pm hKx h3).trans ?_; linarith only [hX0]
  have hred : |val rh + val rl - (val x - K * Real.pi / 128)| ≤ 14 / 10 * (1 / 2 ^ 106) * |val x| := by
    have e : val rh + val rl - (val x - K * Real.pi / 128) =
        (val rl - K * -qP2) + K * (Real.pi / 128 - qP1 - qP2) := by rw [vrh]; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [erl, hKP2, hq3, hlo]
  have brh : |val rh| ≤ 12274 / 1000000 := by rw [vrh]; exact hz1
  have bρ : |val rh + val rl| ≤ 1 / 81 := by
    refine (abs_add_le _ _).trans ?_; linarith only [brh, brl, hhi]
  have fr : Fin64 (rh + rl) := add_fin frh frl (fin_le (by linarith only [bρ]))
  refine ⟨frh, frl, fr, ?_, by linarith only [brh], ?_, bρ, ?_, brl, hred⟩
  · have := Real.pi_pos
    refine hrb.trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  · -- `rh` is a multiple of `2^-59`, or `x` itself
    rcases hj1 with h | h
    · by_cases hj0 : j1 = 0
      · left; rw [vrh, h, hj0, Int.cast_zero, zero_mul]
      · right
        have : (1 : ℝ) ≤ |(j1 : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
        rw [vrh, h, abs_mul, show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num,
          abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 59)]
        linarith only [this]
    · right
      rw [vrh, h, Int.cast_zero, zero_mul, sub_zero]; linarith only [hlo]
  · rw [add_val fr]
    have := weaken_η (roundAt_err (val rh + val rl))
    linarith only [this, abs_nonneg (val rh + val rl)]

/-- **The gate.** The short reduction's error is `1.4·2^-106·|x|` and `|rl| ≤ 0.71·2^-53·|x|`; if the
result `y = RN(v)` has `|x| ≤ 2^38·|y|`, both are small relative to `sin X`. -/
theorem qk_gate {k : ℤ} {X r ρ L v y x : ℝ}
    (hv : |v - (Real.sin (k * Real.pi / 128) * Real.cos ρ + Real.cos (k * Real.pi / 128) * Real.sin ρ)| ≤
      1 / 9007199254740992 * (563 / 100 * (|Real.sin (k * Real.pi / 128)| * (ρ * ρ)) +
        221 / 100 * (|ρ| * (ρ * ρ)) + 41 / 10 * |L|) +
        1 / 2 ^ 97 * (|Real.sin (k * Real.pi / 128)| + |ρ|) + 1 / 2 ^ 170)
    (hX : Real.sin X = Real.sin (k * Real.pi / 128 + r))
    (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)) (hρ1 : |ρ| ≤ 1 / 81)
    (hred : |ρ - r| ≤ 14 / 10 * (1 / 2 ^ 106) * |x|) (hL : |L| ≤ 71 / 100 * (1 / 2 ^ 53) * |x|)
    (hlo : 1 / 2 ^ 27 ≤ |x|) (hy : |y - v| ≤ 1 / 9007199254740992 * |v| + 1 / 2 ^ 200)
    (hg : |x| ≤ 2 ^ 38 * |y|) :
    |ρ - r| ≤ 8 / 2 ^ 69 * |Real.sin X| ∧ |L| ≤ 1 / 2 ^ 15 * |Real.sin X| ∧
      1 / 2 ^ 70 ≤ |Real.sin X| := by
  have hge := qk_sin_ge k hr
  rw [← hX] at hge
  set a := k * Real.pi / 128 with ha
  set s := Real.sin X with hs
  have hs0 := abs_nonneg s
  have hx0 := abs_nonneg x
  have hS : |Real.sin a| ≤ 2011 / 1000 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le a (a + r)
    rw [show a - (a + r) = -r by ring, abs_neg, ← hX] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin a) s
    linarith only [h1, h2, hge, hs0]
  have hρb : |ρ| ≤ 102 / 100 * |s| + 2 / 2 ^ 106 * |x| := by
    have := abs_le_of_sub hred; linarith only [this, hge, hs0, hx0]
  have h1 : ρ * ρ ≤ 1 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hρ1 hρ1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have q1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg (Real.sin a))
  have q2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg ρ)
  have hsr : |Real.sin (a + ρ) - s| ≤ 14 / 10 * (1 / 2 ^ 106) * |x| := by
    have h := Real.abs_sin_sub_sin_le (a + ρ) (a + r)
    rw [← hX, show a + ρ - (a + r) = ρ - r by ring] at h
    exact h.trans hred
  rw [← Real.sin_add] at hv
  have hvs : |v| ≤ (1 + 1 / 2 ^ 40) * |s| + 1 / 2 ^ 100 * |x| := by
    have b1 := abs_le_of_sub hv
    have b2 := abs_le_of_sub hsr
    linarith only [b1, b2, q1, q2, hS, hρb, hL, hlo, hs0, hx0]
  have hyv := abs_le_of_sub hy
  have hxs : |x| ≤ 1001 / 1000 * 2 ^ 38 * |s| := by
    linarith only [hg, hyv, hvs, hlo, hs0, hx0]
  exact ⟨by linarith only [hred, hxs, hs0], by linarith only [hL, hxs, hs0],
    by linarith only [hxs, hlo]⟩

end Mathri.Sin
