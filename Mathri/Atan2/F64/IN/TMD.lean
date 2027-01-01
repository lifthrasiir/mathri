/-
The axiom of `mathri_atan2_in`: the strict table-maker's dilemma of binary64 `atan2`. For finite
nonzero `y`, `x` with `min(|y|, |x|)/max(|y|, |x|) ≥ 2^-55`, the inputs of the tail of the general
case (`Mathri.Atan2.a2Gen`), no finite binary64 lies within `2^-224·|atan2(y, x)|` of
`atan2(y, x)`. This is the axiom `Mathri.TMD.atan2_tmd` of `mathri_atan2_cr` with binary64 numbers
in place of the midpoints between them. Below that ratio the program decides with no axiom (the
tiny branch and the clamps to `RN(π/2)` and `RN(π)`).

As `atan2_tmd`, it rests on the published searches for hard-to-round cases, whose results
CORE-MATH lists in `src/binary64/atan2/atan2.wc` (https://gitlab.inria.fr/core-math/core-math), and
on searches of structured families. `atan2(y, x)` is never a binary64 here: it is `±arctan(y/x)`,
`±(π/2 ± arctan(y/x))` or `±(π - arctan(y/x))` with `y/x` a nonzero rational, and these are
transcendental (Lindemann–Weierstrass).

Audit: `tools/tmd/tmd_atan2_64.c in` recomputes, with MPFR at 600 bits, the distance to the nearest
binary64 of `atan2(y, x)` for every listed pair (both signs of each, both orders: 222504 inputs in
the domain) and 105533384 inputs of the families: the family of `atan2_tmd`'s audit, which holds the
pairs whose quotient is a binary64 (`atan2` is then `atan q`), and a second one where the cubic term
of `atan` is a short binary fraction. None comes within `2^-224·|atan2(y, x)|`; the closest is
`atan2(0x1.8000000000006p-51, 0x1.0000000000006p-1)`, at `2^-201.15·|atan2(y, x)|`. The bound
`2^-224` is what the accurate path reaches (its value `N` within `2^24` of `atan2·2^(254+e)`,
`N ≥ 2^252`) and leaves 22 bits for inputs the searches might have missed.

    cc -O2 -o tmd_atan2_64 tools/tmd/tmd_atan2_64.c -lmpfr -lgmp
    ./tmd_atan2_64 in core-math/src/binary64/atan2/atan2.wc     # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops
public import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange Mathri.Real

/-- **The axiom of `atan2_in`**: on the inputs of the tail, every finite binary64 lies more than
`2^-224·|atan2(y, x)|` from `atan2(y, x)`. -/
axiom atan2_in_tmd : ∀ y x : Binary64, Fin64 y → Fin64 x → val y ≠ 0 → val x ≠ 0 →
  1 / 2 ^ 55 ≤ min |val y| |val x| / max |val y| |val x| →
  ∀ z : Binary64, Fin64 z → |atan2R (val y) (val x)| / 2 ^ 224 < |val z - atan2R (val y) (val x)|

end Mathri.TMD
