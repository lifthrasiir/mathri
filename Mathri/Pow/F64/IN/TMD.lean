/-
The axiom of `mathri_pow_in`, `mathri_powr_in` and `mathri_pown_in`: the strict table-maker's
dilemma of binary64 `pow`, the axiom `Mathri.TMD.pow_tmd` of the correctly rounded programs with
binary64 numbers in place of the midpoints between them, on the same domain: `x^n` for finite
`x > 0` and an integer `n` with `-180 ≤ n ≤ -3` or `4 ≤ n ≤ 13113`, and `|n·log2 x| ≤ 1100`. No
finite binary64 lies within `2^-248·x^n` of `x^n`, on the subnormal grid included, unless `x^n` is
that binary64.

What decides it is what decides `pow_tmd`: Vincent Lefèvre's searches for every such `n` looked for
`x^n` near the binary64 numbers as well as near the midpoints (all rounding modes), and list their
cases in `hrcases-powint` and CORE-MATH's `pow.wc` (`Mathri.TMD.pow_tmd` says where). The exponents
`-3 ≤ n ≤ 4` need no search (`Mathri.Pow.zpow_far54`).

`x^y` is often a binary64 (`2^10`, `4^0.5`, `9^1.5`). Where the accurate path finds `x^y` within
`2^-248·x^y` of a binary64, the program checks with integers that `x^y` is that binary64
(`Mathri.Pow.pxvIR`, `Mathri.Pow.pxv_sound`) and fails (`Mathri.IR.Exp.fail`) if it is not: a run
that does not fail encloses `x^y` with no axiom. The axiom is used only to prove that no run with
`y` an integer from `-180` to `13113` fails (`Mathri.Pow.pcAcIn_nf`); any other `y` may fail, since
nothing excludes a hard case there.

Audit: `tools/tmd_pow64.c in` recomputes, with MPFR at 1200 bits, the distance from `x^n` to the
nearest binary64 for every listed case in the domain (`|x|` and both signs of `n`): 327418 inputs,
of which 18685 are exactly binary64 numbers (where the axiom holds trivially). The closest of the
others is `0x1.290eb7bcc6a0ep+0^3995`, at `2^-116.78·x^n`; the bound `2^-248` (what the accurate
path reaches) leaves 131 bits.

    cc -O2 -o tmd_pow64 tools/tmd_pow64.c -lmpfr -lgmp -lm
    ./tmd_pow64 in core-math/src/binary64/pow/pow.wc hrcases-powint   # prints OK, exits with 0
-/
module

public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats

/-- **The axiom of `pow_in`**: for `x^n` with `n` an integer from `-180` to `-3` or from `4` to
`13113`, no finite binary64 lies within `2^-248·x^n` of `x^n` unless `x^n` is that binary64. -/
axiom pow_in_tmd : ∀ x : Binary64, Fin64 x → 0 < val x → ∀ n : ℤ,
  (-180 ≤ n ∧ n ≤ -3 ∨ 4 ≤ n ∧ n ≤ 13113) → |(n : ℝ) * Real.logb 2 (val x)| ≤ 1100 →
  ∀ z : Binary64, Fin64 z → |val x ^ n - val z| < val x ^ n / 2 ^ 248 → val x ^ n = val z

end Mathri.TMD
