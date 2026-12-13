/-
The one axiom of `mathri_acos_in`: the strict table-maker's dilemma of binary64 `acos`.

For a finite binary64 `x` with `|x| ≤ 1` other than `1`, no finite binary64 lies within
`2^-119·|acos x|` of `acos x`. This is the axiom `Mathri.TMD.acos_tmd` of `mathri_acos_cr` with
binary64 numbers in place of the midpoints between them. It leaves out `x = 1`, where `acos x = 0`.

As `acos_tmd`, it is not decided here. It rests on the same published searches for hard-to-round
cases of binary64 `acos`, whose results CORE-MATH lists in `src/binary64/acos/acos.wc`
(https://gitlab.inria.fr/core-math/core-math). These searches look for inputs near binary64 numbers
as well as midpoints, for all rounding modes (BaCSeL's `-rnd_mode all`, `doc/bacsel.txt`).

Audit: `tools/tmd_atan64.c in acos` recomputes every listed input, both signs, with MPFR, and the
`2^21` inputs around each end of the program's branches. The closest is `0x1.fd737be914578p-11`, at
`2^-115.88·|acos x|`. Below `2^-26`, where the list stops, it bounds each binade at once: there
`acos x = π/2 ∓ |x| ∓ s(|x|)` with `s(t) = asin t - t` below an ulp of `x`, and `x` lies on the grid
of the binary64 near `π/2`, so the distance to them is that of `π/2 ∓ s` to the grid of `x`. The
bound `2^-119` is what the accurate path reaches (`2^-130`) through the truncating output of
`mathri_log2_in` (`Mathri.Log2.l64OutTZ_encl`), and leaves three bits for inputs the searches might
have missed.

    cc -O2 -o tmd_atan64 tools/tmd_atan64.c -lmpfr -lgmp
    ./tmd_atan64 in acos core-math/src/binary64/acos/acos.wc      # prints OK and exits with 0
-/
import Mathri.Atan.F64.CR.TMD

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The statement of the axiom. -/
def AcosInTMD : Prop :=
  ∀ x : Binary64, Fin64 x → |val x| ≤ 1 → val x ≠ 1 →
    ∀ y : Binary64, Fin64 y → |Real.arccos (val x)| / 2 ^ 119 < |val y - Real.arccos (val x)|

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd_atan64.c in`. -/
axiom acos_in_tmd : AcosInTMD

end Mathri.TMD
