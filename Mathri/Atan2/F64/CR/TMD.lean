/-
The axiom of the correctly rounded binary64 `atan2`: the table-maker's dilemma for the finite
nonzero `y`, `x` with `min(|y|, |x|)/max(|y|, |x|) ≥ 2^-55`, the inputs that reach the tail of the
general case (`Mathri.Atan2.a2Gen`): every real within `2^-224·|atan2(y, x)|` of `atan2(y, x)`
rounds to nearest as `atan2(y, x)`. Below that ratio the program decides with no axiom (the tiny
branch, `Mathri.Atan2.tiny_cases`, and the clamps to `RN(π/2)` and `RN(π)`).

No search covers every pair of binary64, as searches do every binary64 of a one-argument function.
The axiom rests on the published searches for hard-to-round cases, whose results CORE-MATH lists in
`src/binary64/atan2/atan2.wc` (https://gitlab.inria.fr/core-math/core-math), and on a search of the
family that gives the closest of them: `x` near a power of two and `y` near `2^-e` or `1.5·2^-e`,
where the terms of `y/x - (y/x)³/3` can cancel up to `(y/x)·2^-208`. The closest is
`atan2(0x1.8000000000003p-51, 0x1.0000000000003p+0)`, at `2^-205.15·|atan2(y, x)|`; the bound leaves
19 bits for inputs the searches might have missed.

The program does not rely on the axiom for its results: its accurate path fails
(`Mathri.IR.Exp.fail`) rather than return a result for an `atan2(y, x)` within about
`2^-227·|atan2(y, x)|` of a midpoint, so an input against the axiom would stop the run, never give a
wrong result. The axiom is used only to prove that no run fails (`Mathri.Atan2.CertifiedAtan2CR`'s
`noFail`, and so `sound`); that a run that does not fail is correctly rounded needs none (`exact`).

Audit:

    cc -O2 -o tmd_atan2_64 tools/tmd/tmd_atan2_64.c -lmpfr -lgmp
    ./tmd_atan2_64 core-math/src/binary64/atan2/atan2.wc   # prints OK and exits with 0

checks the 29202 listed pairs (both signs of each, both orders: 222488 inputs in the domain) and
61062440 inputs of the family, in about 8 minutes.
-/
module

public import Mathri.F64.Ops
public import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange Mathri.Real

/-- **The axiom of `atan2`**: on the inputs of the tail, `atan2(y, x)` rounds as everything within
`2^-224·|atan2(y, x)|` of it. -/
axiom atan2_tmd : ∀ y x : Binary64, Fin64 y → Fin64 x → val y ≠ 0 → val x ≠ 0 →
  1 / 2 ^ 55 ≤ min |val y| |val x| / max |val y| |val x| →
  Model.roundAt fmt (atan2R (val y) (val x) - |atan2R (val y) (val x)| / 2 ^ 224) =
    Model.roundAt fmt (atan2R (val y) (val x) + |atan2R (val y) (val x)| / 2 ^ 224)

end Mathri.TMD
