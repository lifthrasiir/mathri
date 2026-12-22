/-
The axiom of `mathri_compoundnf_in`: the strict table-maker's dilemma of the binary32 `compoundn`,
`Mathri.TMD.compoundnf_tmd` with binary32 numbers in place of the midpoints (`compoundnf_in_tmd`).

For a finite binary32 `x` with `-1 < x`, `x ≠ 0`, an integer `-2^63 ≤ n < 2^63` (C's `int64_t`),
`n ≠ 1` and `|n·log(1 + x)| ≥ 2^-26`, with `v = (1 + x)^n` between `2^-151` and `2^128`, every
finite binary32 is `v` itself or lies more than `2^-130·v` from it. `v` is often a binary32
(`x = 2^k - 1`, or `1 + x = a·2^j` with `a^n` of 24 bits): the program does not need to know which.
Two approximations that fall into different cells put a binary32 within `2^-130·v` of `v`, which
the axiom makes `v`.

The same search decides it as for `compoundnf_tmd` (its header has the source, the checksums and the
audit): the list covers the distances to the binary32 numbers and to the midpoints alike. The
exclusions are the same (`n = 1`, `|n·log(1 + x)| < 2^-26`, out of range), and the exact cases are
the `z = v` disjunct.
-/
module

public import Mathri.Compoundn.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- **The axiom of `compoundnf_in`**: in the searched range, every binary32 is `(1 + x)^n` or lies
  more
than `2^-130·(1 + x)^n` from it. -/
axiom compoundnf_in_tmd : ∀ (x : Binary32) (n : ℤ), Fin32 x → -1 < val x → val x ≠ 0 →
  -2 ^ 63 ≤ n → n < 2 ^ 63 → n ≠ 1 → 1 / 2 ^ 26 ≤ |(n : ℝ) * Real.log (1 + val x)| →
  1 / 2 ^ 151 ≤ (1 + val x) ^ n → (1 + val x) ^ n ≤ 2 ^ 128 →
  ∀ z : Binary32, Fin32 z → val z = (1 + val x) ^ n ∨
    (1 + val x) ^ n / 2 ^ 130 < |val z - (1 + val x) ^ n|

end Mathri.TMD
