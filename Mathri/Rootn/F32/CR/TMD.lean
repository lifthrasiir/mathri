/-
The axiom of the correctly rounded `rootnf`: the table-maker's dilemma, decided by
`tools/tmd/tmd_rootnf.c` (`rootnf_tmd`).

For a positive finite binary32 `x` and an integer `0 < |n| < 2^32`, with `v = x^(1/n)` between
`2^-151` and `2^128`, everything within `2^-100·v` of `v` rounds one way. No `v` is a midpoint of
the binary32 grid: a midpoint `m` has an odd significand `M > 2^24`, so `m^n` (= `x`) has the odd
significand `M^n` with more than 24 bits for `n ≥ 2` and is not dyadic for `n ≤ -1`; `n = 1` gives
`v = x`.

For `|n| ≥ 2^32` no axiom is needed: `|log2 v| ≤ 149/2^32`, so `v` lies in `(1 - 2^-25, 1 + 2^-24)`
by more than `2^-27`, and rounds to `1`.

What decides it: `v` lies within `d·v` of a midpoint `m` only if `x = v^n` lies within about
`|n|·d` of `m^n`. `tools/tmd/tmd_rootnf.c` runs over every binary32 midpoint `m` (`2^-150`, the
subnormal ones and `0x1.ffffffp127` included) and both signs of `n`, taking `|n| = 1, 2, …` while
`m^n` stays in `[2^-150, 2^128]`; `m^n` moves away from `1` as `|n|` grows, so the run ends there,
and it meets every `(x, n)` whose `v` is near a midpoint. The largest `|n|` met is `3488723938`
(`m = 1 - 2^-25`), below `2^32`. The power runs in double-double, restarted from MPFR every `2^16`
steps (off by less than `2^-86`); every pair whose `x` lies within `|n|·2^-63` of `m^n` (`v` within
`2^-64` of `m`) is checked with MPFR at 256 bits. Of 107,410,488,974 pairs, 35,595,138 were checked
with MPFR, none within `2^-100`; the closest is `2^-88.06`, at `x = 0x1.737448p+62`,
`n = -1454496471` (`m = 0x1.ffffffp-1`). The filter's distances agree with MPFR's within `2^-32.4`
relatively on all the checked pairs. 838 s on 3 threads (Apple M4).

Audit:

    cc -O2 -o tmd_rootnf tools/tmd/tmd_rootnf.c -lmpfr -lgmp -lpthread
    ./tmd_rootnf 100 10 64     # 10 threads: about 5 min
-/
module

public import Mathri.Rootn.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- **The axiom of `rootnf`**: for `0 < |n| < 2^32`, `x^(1/n)` rounds as everything within
`2^-100·x^(1/n)` of it. -/
axiom rootnf_tmd : ∀ (x : Binary32) (n : ℤ), Fin32 x → 0 < val x → n ≠ 0 → |n| < 2 ^ 32 →
  1 / 2 ^ 151 ≤ val x ^ ((1 : ℝ) / n) → val x ^ ((1 : ℝ) / n) ≤ 2 ^ 128 →
  Model.roundAt fmt (val x ^ ((1 : ℝ) / n) - val x ^ ((1 : ℝ) / n) / 2 ^ 100) =
    Model.roundAt fmt (val x ^ ((1 : ℝ) / n) + val x ^ ((1 : ℝ) / n) / 2 ^ 100)

end Mathri.TMD
