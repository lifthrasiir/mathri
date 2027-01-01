/-
One step off a binary64 value, in a directed mode, by an FMA: as `Mathri.F64.stepM_isRound`, with
`x + c·x` for `c = ±2^-60` in place of `x ± 2^-1074`. No operand is subnormal (on Zen an addition of the least
subnormal number takes an assist) and none has to take the sign of `x`.
-/
module

public import Mathri.F64.Directed
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F64.ModeDD
import all Mathri.F64.TinyStep

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats Mathri.IR

/-- **`x + c·x` in the mode** is `v` rounded in it, for `v` less than `|x|/2^53` from `x` on the side of `c·x`. -/
theorem fmaStep_isRound_lt {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x c : Binary64}
    (hx : Fin64 x) (hc : Fin64 c) (hlo : 2 ^ (-1020 : ℤ) ≤ |val x|) (hhi : |val x| ≤ 2 ^ (900 : ℤ))
    (hc1 : |val c| ≤ 1 / 2 ^ 54) {v : ℝ} (hside : 0 < (v - val x) * (val x * val c))
    (hclose : |v - val x| < |val x| / 2 ^ 53) : IsRound m v (ExecFloat.Binary.fma x c x m) := by
  have hx0 : 0 < |val x| := (two_zpow_pos (-1020)).trans_le hlo
  have ht : |val x * val c| ≤ |val x| * (1 / 2 ^ 54) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc1 hx0.le
  have big : |val x * val c + val x| ≤ 2 ^ (1023 : ℤ) := by
    have a := abs_add_le (val x * val c) (val x)
    have b : (2 : ℝ) ^ (901 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (901 : ℤ) = 900 + 1 by norm_num, zpow_add_one₀ (by norm_num)] at b
    clear hlo hside hclose
    generalize (2 : ℝ) ^ (900 : ℤ) = T at *
    generalize (2 : ℝ) ^ (1023 : ℤ) = U at *
    linarith only [a, b, ht, hhi, hx0]
  obtain ⟨fy, vy⟩ := fmaM_val m hx hc hx big
  rw [add_comm (val x * val c) (val x)] at vy
  exact step_core hm (onGrid_val hx) hlo hhi (by linarith only [ht, hx0]) hside
    (by linarith only [hclose, hx0]) fy vy

/-- `fmaStep_isRound_lt`, for `v` within `|x|/2^54` of `x`. -/
theorem fmaStep_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x c : Binary64}
    (hx : Fin64 x) (hc : Fin64 c) (hlo : 2 ^ (-1020 : ℤ) ≤ |val x|) (hhi : |val x| ≤ 2 ^ (900 : ℤ))
    (hc1 : |val c| ≤ 1 / 2 ^ 54) {v : ℝ} (hside : 0 < (v - val x) * (val x * val c))
    (hclose : |v - val x| ≤ |val x| / 2 ^ 54) : IsRound m v (ExecFloat.Binary.fma x c x m) := by
  have hx0 : 0 < |val x| := (two_zpow_pos (-1020)).trans_le hlo
  exact fmaStep_isRound_lt hm hx hc hlo hhi hc1 hside (by clear hlo hhi; linarith only [hclose, hx0])

end Mathri.F64
