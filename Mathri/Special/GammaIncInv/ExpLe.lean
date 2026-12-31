/-
The exponent `a·(x/a - 1 - log (x/a))` for `a ≥ 1`, `x ≤ a/2` (`GammaInc.eAll`) with an error that is small against `a` (`eAll_abs`): the slope of
`log P` is about `a` there, and the exponent up to `760`.
-/
module

public import Mathri.Special.GammaInc.ExpAll
import all Mathri.Special.GammaInc.ExpE
import all Mathri.Special.GammaInc.ExpAll
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc

set_option exponentiation.threshold 2000

variable {a ia x xs kd : Binary64} {i : ℕ} {k : ℤ}

/-- The pair near `expT (x/a)`, absolutely. -/
theorem ePair_le (b : Bool) (H : ERed a ia x xs kd i k) (h : val x ≤ val a / 2) :
    |val (ePair b a ia x xs kd i).1 + val (ePair b a ia x xs kd i).2 - expT (val x / val a)| ≤ 1 / 2 ^ 69 := by
  have a0 : 0 < val a := lt_of_lt_of_le one_pos H.a1
  obtain ⟨-, -, D1, D2, eq, -, -, ex, eT⟩ := parts b H
  have l1 : val x / val a ≤ 1 / 2 := by rw [div_le_iff₀ a0]; linarith only [h]
  have l0 : 0 < val x / val a := div_pos H.x0 a0
  have hk : k ≠ 0 := by
    rintro rfl
    rw [zpow_zero, mul_one] at ex; linarith only [ex, l1, D1]
  obtain ⟨SI, W⟩ := inner_abs b H
  obtain ⟨f1, f2, m1, m2, m3⟩ := f_near b H hk
  obtain ⟨g1, g2, k1, k2, k3, -⟩ := kl_near H.fk H.vk H.hk
  have Q : |(val x - val xs) / val a| ≤ 2 := by
    rw [sub_div, abs_le]; constructor <;> linarith only [D1, D2, eq, l0, l1]
  obtain ⟨-, -, -, r4⟩ := sPair_large b (j := 1) (by norm_num) f1 f2 g1 g2 (m1.trans (by linarith only [Q])) (m2.trans (by linarith only [Q])) (m3.trans (by linarith only [Q])) k1 k2 k3 SI
  change |val (ePair b a ia x xs kd i).1 + val (ePair b a ia x xs kd i).2 - _| ≤ _ at r4
  rw [(ci_near H.i64).2.1] at r4
  refine le_trans (le_of_eq (congrArg _ ?_)) (((abs_add_le _ _).trans (add_le_add r4 W)).trans (by norm_num))
  rw [eT]; ring

/-- **The exponent for `x ≤ a/2`.** -/
theorem eAll_abs (b : Bool) (H : ERed a ia x xs kd i k) (h1 : 1 / 2 ^ 1190 ≤ val x / val a) (h : val x ≤ val a / 2) :
    |val (eAll b a ia x xs kd i).1 + val (eAll b a ia x xs kd i).2 - val a * expT (val x / val a)| ≤
      1 / 2 ^ 69 * val a + 1 / 2 ^ 67 * (val a * expT (val x / val a)) := by
  have a0 : 0 < val a := lt_of_lt_of_le one_pos H.a1
  obtain ⟨f1, f2, -, e2⟩ := ePair_near b H
  have l1 : val x / val a ≤ 1 / 2 := by rw [div_le_iff₀ a0]; linarith only [h]
  have T1 : 4 / 100 ≤ expT (val x / val a) := expT_far (div_pos H.x0 a0) (.inl (by linarith only [l1]))
  have T0 : 0 < expT (val x / val a) := lt_of_lt_of_le (by norm_num) T1
  have t2 : expT (val x / val a) ≤ 2 ^ 498 := T_high h1 (l1.trans (by norm_num))
  have e1 : |val (ePair b a ia x xs kd i).1 + val (ePair b a ia x xs kd i).2 - expT (val x / val a)| ≤ 1 / 2 ^ 69 / expT (val x / val a) * expT (val x / val a) := by
    rw [div_mul_cancel₀ _ T0.ne']; exact ePair_le b H h
  obtain ⟨-, -, g, -⟩ := eMul_rel b (by rw [div_le_iff₀ T0]; linarith only [T1, (by norm_num : (1 : ℝ) / 2 ^ 69 ≤ 1 / 2 ^ 62 * (4 / 100))]) H.fa f1 f2 H.a1 H.a2
    (le_trans (by norm_num) T1) t2 e1 e2
  refine g.trans (le_of_eq ?_)
  rw [add_mul, show 1 / 2 ^ 69 / expT (val x / val a) * (val a * expT (val x / val a)) = 1 / 2 ^ 69 / expT (val x / val a) * expT (val x / val a) * val a by ring,
    div_mul_cancel₀ _ T0.ne']

end Mathri.Special.GammaIncInv
