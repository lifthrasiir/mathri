/-
The kernel of `tanh` on its table with FMA (`f = true`, `Mathri.Sinh.tqKerIR`) or without
(`Mathri.Sinh.tqKerNIR`), so that the programs around it and their proofs are written once. `Ts + l` is
within `tqC f·2^-53·|l| + tqH4 f` of `tanh x` below 4, and with `tqH20 f` for `tqH4 f` up to 20.
-/
module

public import Mathri.Sinh.F64.NoFma.TanhKer
import Mathri.F64.Err
import Mathri.Sinh.F64.CR.TanhQuick
import Mathri.Sinh.F64.CR.TanhQuickB

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `l`. -/
def tqL (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 := if f then tqLF T x else tqLN T x

/-- The kernel. -/
def tqIR (f : Bool) (T : List (BitVec 64)) {τ : Ty} (k : Exp TqCtx τ) : Exp [.f64] τ :=
  if f then tqKerIR T k else tqKerNIR T k

/-- The errors. -/
noncomputable def tqC (f : Bool) : ℝ := if f then 145 / 100 else 27 / 10
noncomputable def tqH4 (f : Bool) : ℝ := if f then 1 / 2 ^ 101 else 1 / 2 ^ 100
noncomputable def tqH20 (f : Bool) : ℝ := if f then 10 / 2 ^ 64 else 11 / 2 ^ 64

/-- **The kernel** below 4. -/
theorem tqV4 (f : Bool) {T : List (BitVec 64)} (hT : tqTabOK T = true) {x : Binary64} (hx : Fin64 x)
    (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 4) :
    Fin64 (a64Sgn (tqTabF T x 0#64) x) ∧ Fin64 (tqL f T x) ∧
      1 / 20 ≤ |val (a64Sgn (tqTabF T x 0#64) x)| ∧ |val (a64Sgn (tqTabF T x 0#64) x)| ≤ 1 ∧
      |val (tqL f T x)| ≤ 35 / 1000 ∧
      |val (a64Sgn (tqTabF T x 0#64) x) + val (tqL f T x) - Real.tanh (val x)| ≤
        1 / 9007199254740992 * tqC f * |val (tqL f T x)| + tqH4 f ∧
      |val (tqL f T x)| ≤ |val (a64Sgn (tqTabF T x 0#64) x)| / 49 := by
  cases f with
  | true =>
    obtain ⟨a, b, c, d, e, g, h⟩ := tqV hT hx h1 h2
    exact ⟨a, b, c, d, e.trans (by norm_num), g, h.trans (by
      have := abs_nonneg (val (a64Sgn (tqTabF T x 0#64) x)); linarith only [this])⟩
  | false => exact tqVN hT hx h1 h2

/-- **The kernel** from 4 to 20. -/
theorem tqV20 (f : Bool) {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    {x : Binary64} (hx : Fin64 x) (h1 : 4 ≤ |val x|) (h2 : |val x| < 20) :
    Fin64 (a64Sgn (tqTabF T x 0#64) x) ∧ Fin64 (tqL f T x) ∧
      99 / 100 ≤ |val (a64Sgn (tqTabF T x 0#64) x)| ∧ |val (a64Sgn (tqTabF T x 0#64) x)| ≤ 1 ∧
      |val (tqL f T x)| ≤ 13 / 10 ^ 5 ∧
      |val (a64Sgn (tqTabF T x 0#64) x) + val (tqL f T x) - Real.tanh (val x)| ≤
        1 / 9007199254740992 * tqC f * |val (tqL f T x)| + tqH20 f := by
  cases f with
  | true =>
    obtain ⟨a, b, c, d, e, g⟩ := tqVB hT hTB hx h1 h2
    exact ⟨a, b, c, d, e.trans (by norm_num), g⟩
  | false => exact tqVBN hT hTB hx h1 h2

end Mathri.Sinh
