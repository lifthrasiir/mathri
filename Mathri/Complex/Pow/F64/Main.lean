/-
The binary64 complex powers at finite arguments (`core_near`): each part within `32·(1 + κ)` ulp of
the modulus, for an exponent known to `2^-53` in each part, so that an `int64_t` can be one.
-/
module

public import Mathri.Complex.Pow.F64.Core
import Mathri.Complex.Pow.F64.Log
import Mathri.Complex.Pow.Err

@[expose] public section

namespace Mathri.Complex.Pow.F64

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Log (off CLogSpec64 isNegZero64)

theorem core_near {name sp : String} {one powr : Bool} {lg ex : Fn2DI}
    (hl : CLogSpec64 one 1 lg.run 3) (he : Exp.CexpSpec64 ex.run 3) {x y c d : Binary64}
    (hz : Reg one x y) (hc : FinW c d) (h0 : NzW c d) {w : ℂ}
    (h1 : |val c - w.re| ≤ 1 / 2 ^ 53 * |w.re|) (h2 : |val d - w.im| ≤ 1 / 2 ^ 53 * |w.im|)
    (hw : one = true → ‖w‖ ≤ 2 ^ 64)
    (hκ : powK one (val x) (val y) (isNegZero64 y) w ≤ 2 ^ 40) :
    NClose64 ((coreFn name one powr sp lg ex).run x y c d)
      (powV one (val x) (val y) (isNegZero64 y) w)
      (2 ^ (5 : ℤ) * (1 + powK one (val x) (val y) (isNegZero64 y) w)) := by
  have hκ0 := powK_nonneg one (val x) (val y) (isNegZero64 y) w
  obtain ⟨η, hη, a1, f1, f2, a2, a3⟩ := logF_near hl hz (norm_nonneg w) hw hκ
  obtain ⟨g1, g2, b1, b2⟩ := dot_near hc.1 hc.2 f1 f2 hη h1 h2 a2 a3 hκ a1
  rw [core_main hc h0 hz, show (2 : ℝ) ^ (5 : ℤ) = 32 by norm_num]
  exact exp_nclose (T := c64 (_, _)) hκ0 hκ b1 b2 (he.1 _ _ g1 g2)

end Mathri.Complex.Pow.F64
