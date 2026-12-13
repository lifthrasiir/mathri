/-
The accurate path of the correctly rounded binary64 `cosh`, as a model on natural numbers.

On the word `W` of `a = |x|`, the reduction of the binary64 `exp` (`Mathri.Exp.ae64Red`) gives
`Y⁺ ≈ (X + 2048)·2^128` and, on the word of `-a`, `Y⁻ ≈ (-X + 2048)·2^128`, both from below, with
`X = a/log 2`. The kernel of the binary64 `exp2` (`Mathri.Exp2.a64KerY`) runs on both:

    N± = 2^128 + R±                     ≈ 2^(±X - ie±)·2^128, from below, ie± = ⌊Y±/2^128⌋ - 2048
    d  = ie⁺ - ie⁻,  s = 160 - d        (`0` below zero)
    T  = R⁺ + ⌊N⁻·2^s/2^160⌋            N⁺ + ⌊N⁻/2^d⌋ = 2^128 + T ≈ (e^a + e^-a)·2^(128 - ie⁺)

`2^128 + T` lies in `[2^128, 2^129)` or `[2^129, 2^130)`. In the first case `cosh a` is
`(2^128 + T)·2^(ie⁺ - 1 - 128)`, rounded by the output of `exp2` with `R = T` and the exponent
`ie⁺ - 1`; in the second the output takes `R = ⌊(T mod 2^128)/2⌋`, `2^128 + R = ⌊(2^128 + T)/2⌋`,
and the exponent `ie⁺`. The case is the limb `⌊T/2^128⌋`.
-/
module

public import Mathri.Exp2.F64.CR.Acc

@[expose] public section

namespace Mathri.Sinh

open Mathri.Exp2

/-- `T`, from `Y⁺` and `Y⁻`. -/
def chT (D : A64Data) (Yp Yn : ℕ) : ℕ :=
  (a64KerY D Yp).1 +
    ((a64KerY D Yn).1 + 2 ^ 128) * 2 ^ (160 - (Yp / 2 ^ 128 - Yn / 2 ^ 128)) / 2 ^ 160

/-- `R` of the output from `T`. -/
def chR (T : ℕ) : ℕ := if 0 < T / 2 ^ 128 % 2 ^ 32 then T % 2 ^ 128 / 2 else T

/-- `ie' = ie + 2048` of the output. -/
def chIE (Yp T : ℕ) : ℕ := Yp / 2 ^ 128 - 1 + if 0 < T / 2 ^ 128 % 2 ^ 32 then 1 else 0

/-- **The accurate path**: the word of `RN(cosh a)` (`Mathri.Sinh.chAcc_spec`). -/
def chAccW (D : A64Data) (Yp Yn : ℕ) : ℕ :=
  a64Out (chR (chT D Yp Yn)) (chIE Yp (chT D Yp Yn))

end Mathri.Sinh
