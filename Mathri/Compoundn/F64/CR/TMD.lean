/-
The axiom of the overflow test of the directed modes of `mathri_compoundn_cr`
(`compoundn_over`, `Mathri.Compoundn.certifiedOver`): for a finite binary64 `b > 0` and an odd `n`
from `1` to `13113`, `b^n` is farther than `2^-60·2^1024` from the overflow threshold `2^1024`.

It is a search result. For a fixed `n`, `b ↦ b^n` increases, so the closest `b^n` comes from one of
the two numbers of 53 bits around `2^(1024/n)`: `tools/tmd/tmd_over64.c` checks both for every such `n`
with MPFR. The closest case is `n = 161`, `b = 0x1.489d15e9a9cdep+6`, at `2^-55.96·2^1024`.

The test needs it where `1 + x` is a binary64 `b` and `n` is odd and above `2046`: there
`pow_in_tmd` does not reach `2^1024`, as neither `x^n` nor a scaled `b^n` against a power of two
stays in the range of binary64. (An even `n` is a square, `n ≤ 2046` scales `b` by two.) The
program is right with no axiom wherever it does not fail; the axiom only proves that it does not.

Audit:

    cc -O2 -o tmd_over64 tools/tmd/tmd_over64.c -lmpfr -lgmp -lm
    ./tmd_over64                       # prints OK, exits with 0
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000 in
/-- **The axiom of `compoundn_over`**: no odd power up to `13113` of a finite binary64 `b > 0` is
within `2^-60·2^1024` of `2^1024`. -/
axiom compoundn_over_tmd : ∀ b : Binary64, Fin64 b → 0 < val b → ∀ n : ℤ, Odd n → 1 ≤ n →
  n ≤ 13113 → (2 : ℝ) ^ 1024 / 2 ^ 60 < |val b ^ n - 2 ^ 1024|

end Mathri.TMD
