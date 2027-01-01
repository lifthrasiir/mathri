/-
The axioms of the correctly rounded binary32 powers: the table-maker's dilemma, decided by
CORE-MATH's search for the hard cases of `powf` and, at the edges of its range, by
`tools/tmd/tmd_powf_edge.c` (`powf_tmd`); for `pownf` with `|n| ≥ 2^24`, by `tools/tmd/tmd_pownf.c`
(`pownf_tmd`).

For positive finite binary32 `x` and finite binary32 `y` in the searched ranges, with `x^y` between
`2^-151` and `2^128`, either everything within `2^-100·x^y` of `x^y` rounds one way, or `x^y` is
exactly the midpoint of the two roundings (an exact midpoint: `x^y` has at most 25 significant bits,
as `(3/2)^3·2^-k` does). The axiom does not say which inputs are exact; the program decides that
case without it.

The searched ranges are the words of `y` in `[0x1.3d46d8p-32, 0x1.9fe366p+30]` and
`[-0x1.62e43p+30, -0x1.715478p-32]`. Outside them `x^y` lies far from every midpoint, which
`Mathri.Pow.F32.CR.Far` proves: below, `|y·log x| < 2^-25`, so `x^y` rounds to 1; above, `x^y` is
past the overflow threshold or below `2^-150` by far, for every `x ≠ 1`.

What decides it:

* `src/binary32/pow/worst.c` of CORE-MATH (a97226e), whose runs are logged in `powf.wc`: for each
  `y` from `ymin` up to `ymax` excluded, every `x` with `2^-150 ≤ x^y ≤ 2^128`, listing each pair
  whose `x^y` is not exact on 25 bits but has 44 or more identical bits after the round bit. The
  deepest listed has 66 (`0x1.fffffp-1, -0x1.fffff6p-3`), so every inexact `x^y` there is at least
  `2^-92·x^y` from every 25-bit number, the midpoints included. `tools/tmd/powf_wc.py powf.wc` prints
  the union of the runs' ranges, `[-0x1.62e43p+30, -0x1.715478p-32)`, `[0x1.3d46d8p-32, 2^-17)` and
  `[2^-16, 0x1.9fe368p+30)`, and the deepest case. The run for `[2^-17, 2^-16)` has its 2065
  cases and its statistics in the log but not its command line.
* `tools/tmd/tmd_powf_edge.c`, part 1: below `2^-150` the search stops, but `2^-150` is the midpoint
  between `+0` and the least subnormal. For each `y` of the ranges, the `x^y` closest to it from
  below comes from one `x` next to `2^(-150/y)`; none is within `2^-90` of it relatively (the
  closest, `2^-47.58`, at `x = 0x1.2122f6p+78`, `y = -0x1.eb33aap+0`; 1276461778 pairs).
* `tools/tmd/tmd_powf_edge.c`, part 2: `y = -0x1.715478p-32`, which neither the runs nor CORE-MATH's
  claim for small `|y|` cover, against every positive finite `x`: no `x^y` within `2^-90` of a
  midpoint (the closest, `2^-59.62`, at `x = 0x1.ffff5ep+127`).

`pownf_tmd`: for `|n| < 2^24`, `n` is a binary32 and `powf_tmd` covers `x^n`. For `|n| ≥ 2^24`,
`x^n` lies in `[2^-151, 2^128]` only for `x` next to `1` (`x = 1 + k·2^-23` with `k ≤ 52` or
`x = 1 - k·2^-24` with `k ≤ 105`, beyond which `x^(±2^24)` is out of range and `x^n` farther still)
and `|n|` below about `2^30/k`. `tools/tmd/tmd_pownf.c` runs through all 19116767980 such pairs, with
`x^n` in double-double, filters at `2^-64` and checks what passes with MPFR: none is within `2^-64`
of a midpoint (the closest, `2^-61.40`, at `x = 0x1.00001p+0`, `n = 19339151`). No `x^n` with
`x ≠ 1` and `|n| ≥ 2^24` is exact on 25 bits, so the axiom states only the first case. Widened to
`2^-40` (`./tmd_pownf 100 10 40`), the filter's distances agree with MPFR's within `2^-40.9`
relatively on all 375581 pairs that pass.

Audit:

    tools/tmd/powf_wc.py ~/Works/git/core-math/src/binary32/pow/powf.wc
    cc -O2 -o tmd_powf_edge tools/tmd/tmd_powf_edge.c -lmpfr -lgmp -lpthread
    ./tmd_powf_edge 90 10     # 10 threads: about 55 min
    cc -O2 -o tmd_pownf tools/tmd/tmd_pownf.c -lmpfr -lgmp -lpthread
    ./tmd_pownf 100 10        # 10 threads: about 30 s

-/
module

public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- The words of the `y` the search covers. -/
def powfSearched (w : ℕ) : Prop :=
  (0x2f9ea36c ≤ w ∧ w ≤ 0x4ecff1b3) ∨ (0xafb8aa3c ≤ w ∧ w ≤ 0xceb17218)

instance (w : ℕ) : Decidable (powfSearched w) := by unfold powfSearched; infer_instance

/-- **The axiom of `powf`**: in the searched ranges, `x^y` rounds as everything within
`2^-100·x^y` of it, or is the midpoint of the two roundings. -/
axiom powf_tmd : ∀ x y : Binary32, Fin32 x → 0 < val x → Fin32 y →
  powfSearched (ExecFloat.Binary.toNatBits y) →
  1 / 2 ^ 151 ≤ Mathri.Pow.powR (val x) (val y) → Mathri.Pow.powR (val x) (val y) ≤ 2 ^ 128 →
  Model.roundAt fmt (Mathri.Pow.powR (val x) (val y) - Mathri.Pow.powR (val x) (val y) / 2 ^ 100) =
      Model.roundAt fmt (Mathri.Pow.powR (val x) (val y) + Mathri.Pow.powR (val x) (val y) / 2 ^ 100) ∨
    2 * Mathri.Pow.powR (val x) (val y) =
      Model.roundAt fmt (Mathri.Pow.powR (val x) (val y) - Mathri.Pow.powR (val x) (val y) / 2 ^ 100) +
      Model.roundAt fmt (Mathri.Pow.powR (val x) (val y) + Mathri.Pow.powR (val x) (val y) / 2 ^ 100)

/-- **The axiom of `pownf`**: for `|n| ≥ 2^24`, `x^n` rounds as everything within `2^-100·x^n` of
it. -/
axiom pownf_tmd : ∀ (x : Binary32) (n : ℤ), Fin32 x → 0 < val x → 2 ^ 24 ≤ |n| →
  1 / 2 ^ 151 ≤ val x ^ n → val x ^ n ≤ 2 ^ 128 →
  Model.roundAt fmt (val x ^ n - val x ^ n / 2 ^ 100) = Model.roundAt fmt (val x ^ n + val x ^ n / 2 ^ 100)

end Mathri.TMD
