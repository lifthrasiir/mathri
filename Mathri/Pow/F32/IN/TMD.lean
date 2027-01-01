/-
The axioms of `mathri_powf_in`, `mathri_powrf_in` and `mathri_pownf_in`: the strict table-maker's
dilemma of the binary32 powers, the axioms `Mathri.TMD.powf_tmd` and `Mathri.TMD.pownf_tmd` of the
correctly rounded programs with binary32 numbers in place of the midpoints between them.

`powf_in_tmd`: for positive finite binary32 `x` and finite binary32 `y` in the searched ranges of
`powf_tmd` (`Mathri.TMD.powfSearched`), with `x^y` between `2^-151` and `2^128`, every finite binary32
is `x^y` itself or lies more than `2^-100·x^y` from it. `x^y` is often a binary32 (`2^3`, `4^0.5`):
the program decides that case with the axiom, as `powf_cr` decides the exact midpoints with
`powf_tmd`.

What decides it is what decides `powf_tmd`:

* CORE-MATH's search (`src/binary32/pow/worst.c`, logged in `powf.wc`) lists every pair whose `x^y`,
  rounded to `24 + 44` bits, is a 25-bit number, leaving out the `x^y` that are 25-bit numbers. The
  25-bit numbers are the binary32 numbers (round bit 0) and the midpoints (round bit 1), so every
  other `x^y` lies at least `2^-69·x^y` from every binary32. Of the listed pairs the closest to a
  binary32 is `x = 0x1.fffffp-1`, `y = -0x1.fffff6p-3`, at `2^-90.46·x^y`.
* Below `2^-150`, where the search stops, the binary32 numbers around `x^y` are `0` and `2^-149`, at
  least `x^y` away: no run is needed (part 1 of `tools/tmd/tmd_powf_edge.c`, needed for the midpoint
  `2^-150`, has no counterpart here).
* `y = -0x1.715478p-32`, which the runs leave out: `tools/tmd/tmd_powf_edge.c in` checks the `x` that
  bring `x^y` nearest the binary32 numbers around `1`; the closest is `2^-55.47·x^y`, at
  `x = 0x1.fffffep-1`.

`pownf_in_tmd`: for `|n| ≥ 2^24`, `x^n` in `[2^-151, 2^128]` is more than `2^-100·x^n` from every
binary32. `tools/tmd/tmd_pownf.c in` runs through the same 19,116,767,980 pairs as for `pownf_tmd` with
the distance to the binary32 numbers: none within `2^-64` (the filter), the closest `2^-59.43·x^n`
at `x = 0x1.fffffep-1`, `n = 595995026`. None of these `x^n` is a binary32.

Audit:

    tools/tmd/powf_wc.py ~/Works/git/core-math/src/binary32/pow/powf.wc
    cc -O2 -o tmd_powf_edge tools/tmd/tmd_powf_edge.c -lmpfr -lgmp -lpthread
    ./tmd_powf_edge in powf.wc         # prints OK, in a few seconds
    cc -O2 -o tmd_pownf tools/tmd/tmd_pownf.c -lmpfr -lgmp -lpthread
    ./tmd_pownf in 100 10              # 10 threads: about 30 s
-/
module

public import Mathri.Pow.F32.CR.TMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- **The axiom of `powf_in`**: in the searched ranges, every binary32 is `x^y` or lies more than
`2^-100·x^y` from it. -/
axiom powf_in_tmd : ∀ x y : Binary32, Fin32 x → 0 < val x → Fin32 y →
  powfSearched (ExecFloat.Binary.toNatBits y) →
  1 / 2 ^ 151 ≤ Mathri.Pow.powR (val x) (val y) → Mathri.Pow.powR (val x) (val y) ≤ 2 ^ 128 →
  ∀ z : Binary32, Fin32 z → val z = Mathri.Pow.powR (val x) (val y) ∨
    Mathri.Pow.powR (val x) (val y) / 2 ^ 100 < |val z - Mathri.Pow.powR (val x) (val y)|

/-- **The axiom of `pownf_in`**: for `|n| ≥ 2^24`, every binary32 lies more than `2^-100·x^n` from
`x^n`. -/
axiom pownf_in_tmd : ∀ (x : Binary32) (n : ℤ), Fin32 x → 0 < val x → 2 ^ 24 ≤ |n| →
  1 / 2 ^ 151 ≤ val x ^ n → val x ^ n ≤ 2 ^ 128 →
  ∀ z : Binary32, Fin32 z → val x ^ n / 2 ^ 100 < |val z - val x ^ n|

end Mathri.TMD
