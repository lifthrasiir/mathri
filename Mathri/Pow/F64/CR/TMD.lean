/-
The axioms of the correctly rounded binary64 `pow`, `powr` and `pown`: `pow_tmd`, and `pown_tmd` for
the exponents beyond `±2^53`.

`pow_tmd` is the table-maker's dilemma for `x^n`, finite `x > 0` and an integer `n` with
`-180 ≤ n ≤ -3` or `4 ≤ n ≤ 13113`, and `|n·log2 x| ≤ 1100` (the inputs of the accurate path): no
midpoint of binary64 lies within `2^-248·x^n` of `x^n`, unless `x^n` is that midpoint.

It covers only the exponents that searches of the hardest cases have covered. No search covers every
pair of binary64 (about 2^125 pairs reach the accurate path), and a TMD axiom over all of them would
be a heuristic, not a search result. For a fixed `n`, `x ↦ 2x` multiplies `x^n` by `2^n`, so one
binade of `x` holds every significand of `x^n`, and a search over `x` in `[1, 2)` is that of a
function of one variable. Vincent Lefèvre ran it, with his algorithm, for every such `n`, for
`x^n` near the binary64 numbers and near the midpoints (all rounding modes, on the grid of 54 bits
with an unbounded exponent, so the subnormal range too):

* `x^n` and `x^-n` for `3 ≤ n ≤ 180`: https://www.vinc17.net/research/testlibm/hrcases/
  `hrcases-powint.xz` (entries `pNNN`, `qNNN`; `p03` is not there, `3` is covered below);
* `x^n` for `4 ≤ n ≤ 13113`: his file `readres.out`, which CORE-MATH lists in
  `src/binary64/pow/pow.wc` (https://gitlab.inria.fr/core-math/core-math), section "additions
  worst cases from Vincent Lefèvre for x^n" (Kornerup, Lauter, Louvet, Lefèvre and Muller, ACM
  TOMS 37(1), 2010, describe the method, for `n ≤ 733`).

Every `n` of both lists has its cases, down to the same threshold of about `2^-100·x^n` (which a
partial search would not show), and the hardest is at `2^-118·x^n`. The bound `2^-248` leaves 130
bits. The exponents `-3 ≤ n ≤ 4` need no search (`Mathri.Pow.zpow_far54`).

The exact midpoints are the cases the axiom excludes. The program decides them with no axiom (its
exact path, `Mathri.Pow.pxIR`). Elsewhere, its accurate path fails (`Mathri.IR.Exp.fail`) rather
than return a result for an `x^y` within `2^-248·x^y` of a midpoint that its exact path does not
take: a run that does not fail is correctly rounded with no axiom (`Mathri.Pow.powCR_exact`), and
the axiom is used only to prove that no run with `y` an integer from `-180` to `13113` fails
(`Mathri.Pow.PowNF64`). Any other `y` with `|y| ≤ 2^53` may fail, since nothing excludes a hard case
there.

Audit:

    cc -O2 -o tmd_pow64 tools/tmd/tmd_pow64.c -lmpfr -lgmp -lm
    ./tmd_pow64 core-math/src/binary64/pow/pow.wc hrcases-powint.xz   # prints OK, exits with 0

`pown_tmd`: for `x^n` with a finite `x > 0` other than 1 and a 64-bit `n`, `|n| > 2^53`, such that
`-1077 ≤ n·log2 x ≤ 1025`, no midpoint lies within `2^-248·x^n` of `x^n`. Only `x = 1 + k·2^-52`,
`k ≤ 373`, and `x = 1 - k·2^-53`, `k ≤ 746`, have such an `n`, and for each of them the search over `n`
is that of a function of one variable. https://github.com/lifthrasiir/mathri-tmd ran it (`pown-big/`, a
lattice reduction in each window of `n·log2 x mod 1`) for every such `x` and `n`, near the binary64
numbers and the midpoints, `2^-1075` and the overflow threshold included. Its release
`pown-big-wc` lists every case within `2^-101·x^n` (1,160,838) and some farther ones. The hardest
is `x = 0x1.0000000000007p+0`, `n = -40381421968974318`, at `2^-121.23·x^n` of a midpoint. The bound
`2^-248` leaves 126 bits. The search found no `x^n` that is a midpoint, so the axiom has no exception,
and the program has no exact path there. `x = 1`, and an `x^n` beyond `2^-1077` or `2^1025`, need no
search (`Mathri.Pow.pow_big_mid`). It serves `pow` and `powr` too: a binary64 `y` with `|y| > 2^53` is
an integer, and `x^y` is far out of range for `|y| ≥ 2^63` (`Mathri.Pow.big_int`, `Mathri.Pow.big_lt`).

Audit (it recomputes each distance, and compares the number of cases for each `x` and sign of `n` with
the expected one, which a part of the range left out would lower):

    cc -O2 -o tmd_pown64 tools/tmd/tmd_pown64.c -lmpfr -lgmp -lm
    ./tmd_pown64 pown.wc       # prints OK, exits with 0
-/
module

public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.Pow

open Mathri.F64

/-- `r` is a midpoint of binary64 (between two finite binary64, or the overflow threshold):
`(2P + 1)·2^(eb-1075)` with `P < 2^53`, `eb ≤ 2045`, and `2^52 ≤ P` unless `eb = 0`. -/
def IsMid64 (r : ℝ) : Prop :=
  ∃ P eb : ℕ, P < 2 ^ 53 ∧ eb ≤ 2045 ∧ (2 ^ 52 ≤ P ∨ eb = 0) ∧
    r = (2 * P + 1 : ℕ) * (2 : ℝ) ^ ((eb : ℤ) - 1075)

end Mathri.Pow

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats

/-- **The axiom of `pow`**: for `x^n` with `n` an exponent of the searches, on the inputs of the
accurate path, no midpoint lies within `2^-248·x^n` of `x^n` unless `x^n` is that midpoint. -/
axiom pow_tmd : ∀ x : Binary64, Fin64 x → 0 < val x → ∀ n : ℤ,
  (-180 ≤ n ∧ n ≤ -3 ∨ 4 ≤ n ∧ n ≤ 13113) → |(n : ℝ) * Real.logb 2 (val x)| ≤ 1100 →
  ∀ m, Mathri.Pow.IsMid64 m → |val x ^ n - m| < val x ^ n / 2 ^ 248 → val x ^ n = m

/-- **The axiom of `pown` for `|n| > 2^53`**: for a 64-bit `n` and `x ≠ 1`, where `x^n` lies between
`2^-1077` and `2^1025`, no midpoint lies within `2^-248·x^n` of `x^n`. -/
axiom pown_tmd : ∀ x : Binary64, Fin64 x → 0 < val x → val x ≠ 1 → ∀ n : ℤ,
  2 ^ 53 < |n| → -2 ^ 63 ≤ n → n < 2 ^ 63 →
  -1077 ≤ (n : ℝ) * Real.logb 2 (val x) → (n : ℝ) * Real.logb 2 (val x) ≤ 1025 →
  ∀ m, Mathri.Pow.IsMid64 m → val x ^ n / 2 ^ 248 ≤ |val x ^ n - m|

end Mathri.TMD
