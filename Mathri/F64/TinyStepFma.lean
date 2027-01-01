/-
One step off a binary64 argument in a directed mode (`Mathri.F64.TinyStep`) by one `fma`:
`fma(x, ±2^-60, x)` is `x(1 ± 2^-60)` rounded in the mode, hence the value `v` of a function at a tiny `x`
where `v` is strictly between `x` and its neighbour on the same side. Nothing subnormal enters the operation
for a normal `x`, which costs 100 cycles and more on x86, where the step by `2^-1074` has one.
-/
module

public import Mathri.F64.TinyStep
import Mathri.F64.Bits
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR

set_option exponentiation.threshold 2000

/-- The word of `2^-60`, or of `-2^-60`. -/
def wFmaStep (out : Bool) : Nat := if out then 0x3c30000000000000 else 0xbc30000000000000

/-- `x(1 + 2^-60)`, away from zero (`out`), or `x(1 - 2^-60)`, rounded in the mode `m`. -/
def fmaStepM (m : Mode) (out : Bool) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma x (ExecFloat.Binary.ofNatBits (wFmaStep out)) x m

/-- `fmaStepM` of `x`. -/
def fmaStepIR {Γ : List Ty} (out : Bool) (x : Var Γ .f64) : Exp Γ .f64 :=
  .note (.rem (if out then "x*(1 + 2^-60): x or its neighbour away from zero, as the mode rounds." else
      "x*(1 - 2^-60): x or its neighbour toward zero, as the mode rounds."))
    (.fma64 (.var x) (.f64 (wFmaStep out)) (.var x))

theorem fmaStepIR_evalM {Γ : List Ty} (m : Mode) (out : Bool) (x : Var Γ .f64) (ρ : Env Γ) :
    (fmaStepIR out x).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = fmaStepM m out (ρ.get x) := by
  simp only [fmaStepIR, Exp.evalM, fmaStepM]

/-- **One step off the argument**, in a directed mode: `v` strictly on the side `out` of `x` (away from zero or
toward it) and within `|x|/2^54` of it rounds to `fmaStepM m out x`. -/
theorem fmaStepSide_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {out : Bool}
    {x : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1020 : ℤ) ≤ |val x|) (hhi : |val x| ≤ 2 ^ (900 : ℤ))
    {v : ℝ} (hside : 0 < (v - val x) * (if out then val x else -val x))
    (hclose : |v - val x| ≤ |val x| / 2 ^ 54) : IsRound m v (fmaStepM m out x) := by
  have hx0 : 0 < |val x| := (two_zpow_pos (-1020)).trans_le hlo
  obtain ⟨fc, vc⟩ : Fin64 (ExecFloat.Binary.ofNatBits (wFmaStep out) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (wFmaStep out) : Binary64) = if out then 1 / 2 ^ 60 else -(1 / 2 ^ 60) := by
    cases out
    · have := of_decodes (w := 0xbc30000000000000) (q := -(1 / 2 ^ 60)) (by decide +kernel)
      push_cast at this; exact this
    · have := of_decodes (w := 0x3c30000000000000) (q := 1 / 2 ^ 60) (by decide +kernel)
      push_cast at this; exact this
  have et : val x * val (ExecFloat.Binary.ofNatBits (wFmaStep out) : Binary64) =
      1 / 2 ^ 60 * (if out then val x else -val x) := by rw [vc]; cases out <;> simp <;> ring
  have ha : |1 / 2 ^ 60 * (if out then val x else -val x)| = 1 / 2 ^ 60 * |val x| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 60)]; cases out <;> simp
  have big : 2 * (2 : ℝ) ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [mul_comm, ← zpow_add_one₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fy, vy⟩ := fmaM_val m hx fc hx (by
    rw [et]
    refine (abs_add_le _ _).trans ?_
    rw [ha]; linarith only [hhi, big, hx0])
  rw [et, add_comm (1 / 2 ^ 60 * _)] at vy
  refine step_core hm (onGrid_val hx) hlo hhi (by rw [ha]; linarith only [hx0]) ?_
    (by linarith only [hclose, hx0]) fy vy
  rw [mul_left_comm]
  exact mul_pos (by norm_num) hside

end Mathri.F64
