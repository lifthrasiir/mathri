/-
The axiom of `mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in`: the strict table-maker's
dilemma of binary64 `pow`, the axiom `Mathri.TMD.pow_tmd` of the correctly rounded programs with
binary64 numbers in place of the midpoints between them.

On the same domain, the inputs that reach the accurate path (finite `x > 0` and finite `y` with
`2^-70 ≤ |y| < 2^64`, biased exponent `953 ≤ be(y) ≤ 1086`, and `|y·log2 x| ≤ 1100`), no finite
binary64 lies within `2^-248·x^y` of `x^y`, on the subnormal grid included, unless `x^y` is that
binary64. It serves `pown` for `|n| ≤ 2^53` too, whose core is `pow`'s on `n` as a binary64.

`x^y` is often a binary64 (`2^10`, `4^0.5`, `9^1.5`): the program decides that case with the axiom,
as `powf_in` does (`Mathri.TMD.powf_in_tmd`). Where its accurate path finds `x^y` within `2^-248·x^y`
of a binary64, it returns that binary64 at both ends; it has no exact path and never fails on this
domain. `pown_in` with `|n| > 2^53`, outside the domain, fails there instead.

What decides it is what decides `pow_tmd`: the published searches for hard-to-round cases of `pow`
(Lauter and Lefèvre, IEEE Trans. Computers 58(2), 2009, and the searches behind CORE-MATH's `pow`,
Hubrecht, Jeannerod and Zimmermann, ARITH 2023), whose results CORE-MATH lists in
`src/binary64/pow/pow.wc` (https://gitlab.inria.fr/core-math/core-math). These searches look for
`x^y` near the binary64 numbers as well as near the midpoints (all rounding modes).

Audit: `tools/tmd_pow64.c in` recomputes, with MPFR at 1200 bits, the distance from `x^y` to the
nearest binary64 for every listed pair in the domain (`|x|` and both signs of `y`): 761975 inputs,
of which 152307 are exactly binary64 numbers (where the axiom holds trivially). The
closest of the others is `pow(0x1.ffffffffffff8p-1, -0x1.ffffffffffffbp-3)`, at `2^-206.46·x^y`; the
bound `2^-248` (what the accurate path reaches) leaves 41 bits for inputs the searches might have
missed.

    cc -O2 -o tmd_pow64 tools/tmd_pow64.c -lmpfr -lgmp -lm
    ./tmd_pow64 in core-math/src/binary64/pow/pow.wc   # prints OK and exits with 0, in under a minute
-/
module

public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats

/-- **The axiom of `pow_in`**: on the inputs of the accurate path, no finite binary64 lies within
`2^-248·x^y` of `x^y` unless `x^y` is that binary64. -/
axiom pow_in_tmd : ∀ x y : Binary64, Fin64 x → 0 < val x → Fin64 y →
  953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 →
  ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086 →
  |val y * Real.logb 2 (val x)| ≤ 1100 →
  ∀ z : Binary64, Fin64 z → |val x ^ val y - val z| < val x ^ val y / 2 ^ 248 → val x ^ val y = val z

end Mathri.TMD
