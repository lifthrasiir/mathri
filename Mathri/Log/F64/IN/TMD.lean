/-
The one axiom of `mathri_log_in`: the strict table-maker's dilemma of binary64 `log`.

For a finite binary64 `x > 0` other than `1`, no finite binary64 lies within `2^-119·|log x|` of
`log x`. This is the axiom `Mathri.TMD.log_tmd` of `mathri_log_cr` with binary64 numbers in place of
the midpoints between them, and the same bound `logB`. It leaves out `x = 1`, where `log x = 0`.

As `log_tmd`, it is not decided here. It rests on the same published searches for hard-to-round
cases of binary64 `log`, whose results CORE-MATH lists in `src/binary64/log/log.wc`
(https://gitlab.inria.fr/core-math/core-math). These searches look for inputs near binary64 numbers
as well as midpoints, for all rounding modes (BaCSeL's `-rnd_mode all`, `doc/bacsel.txt`).

Audit: `tools/tmd/tmd_log.c in` recomputes every listed input with MPFR, and the `2^21` inputs around
`1` and around `2^-1022`. The closest is `0x1.62a88613629b6p+678`, at `2^-118.03·|log x|`. The bound
`2^-119` leaves one bit for inputs the searches might have missed: it is what the accurate path of
`mathri_log_cr` reaches (`2^-120 + 2^-180`, `Mathri.Log.lnT_err`).

    cc -O2 -o tmd_log tools/tmd/tmd_log.c -lmpfr -lgmp
    ./tmd_log in core-math/src/binary64/log/log.wc      # prints OK and exits with 0
-/
module

public import Mathri.Log.F64.CR.TMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The statement of the axiom. -/
def LogInTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x → val x ≠ 1 →
    ∀ y : Binary64, Fin64 y → logB (val x) < |val y - Real.log (val x)|

/-- **The axiom**, checked against the published hard-to-round cases by `tools/tmd/tmd_log.c in`. -/
axiom log_in_tmd : LogInTMD

end Mathri.TMD
