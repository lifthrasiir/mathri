/-
The accurate path of the correctly rounded binary64 `acosh`, as a model on natural numbers: the
accurate path of `asinh` (`Mathri.Asinh.F64.CR.Acc`) with `√(a² - 1)` for `√(1 + a²)`.

On the word `w` of `x`, `a = x = M·2^(E - 1075) > 1` finite, `ea = E - 1023 ≥ 0`, `m = a·2^-ea ∈ [1, 2)`:

    A  = m·2^188 = M·2^136                                        exact, at least 2^188
    P2 = 2^(376 - 2·ea)  (0 for ea > 188)
    W  = A² - P2                                                  exact, at least 2^325
    S  ≈ √W                                                       atan's square root, 2^-145
    V  = 2·A·(A + S) - P2    ≈ u·2^(376 - 2·ea),  u = (a + √(a² - 1))²

so that `acosh a = (1/2)·log u`. With `q = √(a² - 1)`, `u - 1 = 2·q·(a + q)` and `V - Vx = 2·A·(S - s)`
is at most `2^-145·(u - 1)` in units of `2^(376 - 2·ea)`: the relative error stays on `u - 1`, down to
`a = 1 + 2^-52` (`u - 1 ≥ 2^-24.5`, `V ≥ 2^376 + 2^350`). The rest is `asinh`'s: `log2 (V/2^376)`
(`asLogV`) with `K = 2·ea`, `T' ≈ acosh a·2^256`, and `log2`'s output.
-/
module

public import Mathri.Asinh.F64.CR.Acc

@[expose] public section

namespace Mathri.Asinh

open Mathri.Atan Mathri.Log2

/-- `W = A² - P2`. -/
def acCRW (w : ℕ) : ℕ := asA w * asA w - asP2 w

/-- `V ≈ u·2^(376 - 2·ea)`. -/
def acCRV (DA : ArcAccData) (w : ℕ) : ℕ :=
  2 * asA w * (asA w + asSqrt DA (acCRW w)) - asP2 w

/-- `T' ≈ acosh a·2^256`. -/
def acCRTo (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ :=
  let S := asLogV D (2 * asEa w) (acCRV DA w)
  (S.1 - S.2) * Mathri.Real.ln2N256 / 2 ^ 257

/-- **The accurate path**: the word of `RN(acosh x)` from the word `w` of `x > 1`. -/
def acCRAcc (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ := l64OutT (acCRTo DA D w) (arcS w)

end Mathri.Asinh
