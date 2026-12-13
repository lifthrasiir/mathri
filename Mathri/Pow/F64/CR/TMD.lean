/-
The axiom of the correctly rounded binary64 `pow`: the table-maker's dilemma for finite `x > 0`
and finite `y` with `2^-70 ≤ |y| < 2^64` (biased exponent `953 ≤ be(y) ≤ 1086`) and
`|y·log2 x| ≤ 1100`, the inputs that reach the accurate path (`Mathri.Pow.PcAcOK`): no midpoint of
binary64 lies within `2^-248·x^y` of `x^y`, unless `x^y` is that midpoint. Outside that domain the
program decides with no axiom (`1` for `|y| < 2^-70`, `+∞` or `+0` for `|y| ≥ 2^64` or beyond the
range).

No search covers every pair of binary64, as searches do every binary64 of a one-argument function.
The axiom rests on the published searches for hard-to-round cases of `pow` (Lauter and Lefèvre,
IEEE Trans. Computers 58(2), 2009, and the searches behind CORE-MATH's `pow`, Hubrecht, Jeannerod
and Zimmermann, ARITH 2023), whose results CORE-MATH lists in `src/binary64/pow/pow.wc`
(https://gitlab.inria.fr/core-math/core-math): 1003594 pairs, 806296 inputs in the domain with
`|x|` and both signs of `y`, 10722 of them exact midpoints. Of the others the closest is
`pow(0x1.234687b59d4f7p-782, 0x1.101a6c819d38dp-60)`, at `2^-171.79·x^y` from a midpoint; the bound
leaves 76 bits for inputs the searches might have missed.

The exact midpoints are the cases the axiom excludes. The program decides them with no axiom (its
exact path, `Mathri.Pow.pxIR`), and it does not rely on the axiom for its results: its accurate path
fails (`Mathri.IR.Exp.fail`) rather than return a result for an `x^y` within `2^-248·x^y` of a
midpoint that its exact path does not take, so an input against the axiom would stop the run, never
give a wrong result. The axiom is used only to prove that no run fails (and so `sound`); that a run
that does not fail is correctly rounded needs none (`Mathri.Pow.powCR_exact`).

Audit:

    cc -O2 -o tmd_pow64 tools/tmd_pow64.c -lmpfr -lgmp -lm
    ./tmd_pow64 core-math/src/binary64/pow/pow.wc   # prints OK and exits with 0, in about 20 s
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

/-- **The axiom of `pow`**: on the inputs of the accurate path, no midpoint lies within
`2^-248·x^y` of `x^y` unless `x^y` is that midpoint. -/
axiom pow_tmd : ∀ x y : Binary64, Fin64 x → 0 < val x → Fin64 y →
  953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 →
  ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086 →
  |val y * Real.logb 2 (val x)| ≤ 1100 →
  ∀ m, Mathri.Pow.IsMid64 m → |val x ^ val y - m| < val x ^ val y / 2 ^ 248 → val x ^ val y = m

end Mathri.TMD
