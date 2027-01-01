/-
The axioms of `mathri_acos_in`, `mathri_atan_in` and `mathri_asin_in`: the strict table-maker's
dilemma of binary64 `acos`, `atan` and `asin`.

## `acos`

For a finite binary64 `x` with `|x| ≤ 1` other than `1`, no finite binary64 lies within
`2^-119·|acos x|` of `acos x`. This is the axiom `Mathri.TMD.acos_tmd` of `mathri_acos_cr` with
binary64 numbers in place of the midpoints between them. It leaves out `x = 1`, where `acos x = 0`.

As `acos_tmd`, it is not decided here. It rests on the same published searches for hard-to-round
cases of binary64 `acos`, whose results CORE-MATH lists in `src/binary64/acos/acos.wc`
(https://gitlab.inria.fr/core-math/core-math). These searches look for inputs near binary64 numbers
as well as midpoints, for all rounding modes (BaCSeL's `-rnd_mode all`, `doc/bacsel.txt`).

Audit: `tools/tmd/tmd_atan64.c in acos` recomputes every listed input, both signs, with MPFR, and the
`2^21` inputs around each end of the program's branches. The closest is `0x1.fd737be914578p-11`, at
`2^-115.88·|acos x|`. Below `2^-26`, where the list stops, it bounds each binade at once: there
`acos x = π/2 ∓ |x| ∓ s(|x|)` with `s(t) = asin t - t` below an ulp of `x`, and `x` lies on the grid
of the binary64 near `π/2`, so the distance to them is that of `π/2 ∓ s` to the grid of `x`. The
bound `2^-119` is what the accurate path reaches (`2^-130`) through the truncating output of
`mathri_log2_in` (`Mathri.Log2.l64OutTZ_encl`), and leaves three bits for inputs the searches might
have missed.

    cc -O2 -o tmd_atan64 tools/tmd/tmd_atan64.c -lmpfr -lgmp
    ./tmd_atan64 in acos core-math/src/binary64/acos/acos.wc      # prints OK and exits with 0

## `atan` and `asin`

For a finite binary64 `x` with `2^-27 ≤ |x| < 2^54`, no finite binary64 lies within
`2^-132·|atan x|` of `atan x`; for `2^-26 ≤ |x| < 1`, none within `2^-132·|asin x|` of `asin x`.
These are the inputs of the programs' main paths. CORE-MATH's lists `atan/atan.wc` and
`asin/asin.wc` start at these bounds, with about a thousand inputs in every binade above them; below
them the programs need no axiom (`atan x` lies strictly between `x` and the binary64 before it
toward zero, `asin x` between `x` and the one after it).

Audit: `tools/tmd/tmd_atan64.c in atan` and `in asin` recompute every listed input in these domains,
both signs, and the `2^21` inputs around each end of the branches. The closest are
`0x1.e000000000546p-21` for `atan`, at `2^-126.42·|atan x|`, and `0x1.dfffffffff02ep-20` for `asin`,
at `2^-126.01·|asin x|`. They belong to families near `1.875·2^-k`, where `x - x³/3` (`x + x³/6`)
is nearly a binary64: for `atan`, `k = 19, 20, 21` come within `2^-114.42`, `2^-120.42`,
`2^-126.42`, and the family ends there, as `x³/3` leaves the grid of `x` (likewise for `asin` at
`k = 18, 19, 20`). The accurate paths are within `2^-133·|f|` (`θ` within `2^-139`), and the bound
leaves five bits for inputs the searches might have missed.

    ./tmd_atan64 in atan core-math/src/binary64/atan/atan.wc
    ./tmd_atan64 in asin core-math/src/binary64/asin/asin.wc
-/
module

public import Mathri.Atan.F64.CR.TMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The statement of the axiom. -/
def AcosInTMD : Prop :=
  ∀ x : Binary64, Fin64 x → |val x| ≤ 1 → val x ≠ 1 →
    ∀ y : Binary64, Fin64 y → |Real.arccos (val x)| / 2 ^ 119 < |val y - Real.arccos (val x)|

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_atan64.c in`. -/
axiom acos_in_tmd : AcosInTMD

/-- The statement of the axiom of `atan_in`. -/
def AtanInTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 2 ^ 54 →
    ∀ y : Binary64, Fin64 y → |Real.arctan (val x)| / 2 ^ 132 < |val y - Real.arctan (val x)|

/-- **The axiom of `atan_in`**, checked by `tools/tmd/tmd_atan64.c in atan`. -/
axiom atan_in_tmd : AtanInTMD

/-- The statement of the axiom of `asin_in`. -/
def AsinInTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → |val x| < 1 →
    ∀ y : Binary64, Fin64 y → |Real.arcsin (val x)| / 2 ^ 132 < |val y - Real.arcsin (val x)|

/-- **The axiom of `asin_in`**, checked by `tools/tmd/tmd_atan64.c in asin`. -/
axiom asin_in_tmd : AsinInTMD

end Mathri.TMD
