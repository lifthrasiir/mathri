/-
The axiom of `mathri_rootnf_in`: the strict table-maker's dilemma of the binary32 `rootn`, the axiom
`Mathri.TMD.rootnf_tmd` of the correctly rounded program with binary32 numbers in place of the
midpoints between them (`rootnf_in_tmd`).

For a positive finite binary32 `x` and an integer `0 < |n| < 2^32`, with `v = x^(1/n)` between
`2^-151` and `2^128`, every finite binary32 is `v` itself or lies more than `2^-100·v` from it. `v` is
often a binary32 (`8^(1/3)`, `x^(1/1)`): the program decides that case with the axiom.

What decides it: `v` lies within `d·v` of a binary32 `y` only if `x = v^n` lies within about `|n|·d`
of `y^n`. `tools/tmd/tmd_rootnf.c in` runs over every positive binary32 `y` (the subnormal ones
included) and both signs of `n`, taking `|n| = 1, 2, …` while `y^n` stays in `[2^-150, 2^128]`, as
for `rootnf_tmd`. Left out: `n = 1` (`v = x`, a binary32) and `y = 1` (`v = 1` only for `x = 1`;
for `x ≠ 1`, `|log2 v| ≥ 2^-24/|n|`, so `|v - 1| > 2^-57·v` for `|n| < 2^32`). Below `2^-150` the
binary32 numbers around `v` are `0` and `2^-149`, at least `v/2` away. The power runs in
double-double, restarted from MPFR every `2^16` steps; every pair whose `x` lies within `|n|·2^-63` of
`y^n` (`v` within `2^-64` of `y`) is checked with MPFR at 256 bits. Of 98,548,800,047 pairs,
12,142,435 were checked with MPFR, of which 278,813 are exact (`v` a binary32, confirmed by
`mpfr_rootn_si`); none of the others is within `2^-100`, the closest is `2^-88.59`, at
`x = 0x1.ae6b22p-52`, `n = 595995026` (`y = 0x1.fffffep-1`). The largest `|n|` met is `1744361943`.
The filter's distances agree with MPFR's within `2^-33.46` relatively on all the checked pairs.
901 s on 3 threads (Apple M4).

Audit:

    cc -O2 -o tmd_rootnf tools/tmd/tmd_rootnf.c -lmpfr -lgmp -lpthread
    ./tmd_rootnf in 100 10 64     # 10 threads: about 5 min
-/
module

public import Mathri.Rootn.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- **The axiom of `rootnf_in`**: for `0 < |n| < 2^32`, every binary32 is `x^(1/n)` or lies more than
`2^-100·x^(1/n)` from it. -/
axiom rootnf_in_tmd : ∀ (x : Binary32) (n : ℤ), Fin32 x → 0 < val x → n ≠ 0 → |n| < 2 ^ 32 →
  1 / 2 ^ 151 ≤ val x ^ ((1 : ℝ) / n) → val x ^ ((1 : ℝ) / n) ≤ 2 ^ 128 →
  ∀ z : Binary32, Fin32 z → val z = val x ^ ((1 : ℝ) / n) ∨
    val x ^ ((1 : ℝ) / n) / 2 ^ 100 < |val z - val x ^ ((1 : ℝ) / n)|

end Mathri.TMD
