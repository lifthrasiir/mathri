/-
The axioms of `mathri_atanpi_in`, `mathri_asinpi_in`, `mathri_acospi_in` and `mathri_atan2pi_in`:
the strict table-maker's dilemma of binary64 `atanpi`, `asinpi`, `acospi` and `atan2pi`, the axioms
of `Mathri/Atanpi/F64/CR/TMD.lean` with binary64 numbers in place of the midpoints between them.

## `atanpi`, `asinpi`, `acospi`

No finite binary64 lies within `2^-k·|f x|` of `f x`, with `k = 118` for `atanpi` on
`x ≠ 0, ±1`, `|x| < 2^60`; `117` for `asinpi` on `|x| ≤ 1`, `x ≠ 0, ±1`; and `119` for `acospi` on
`2^-60 ≤ |x| < 1`. These leave out the exact values (`atanpi(±1) = ±1/4`, `asinpi(±1) = ±1/2`,
`acospi(±1) = 0, 1`, and `f 0`) and the inputs where `f x` lies within less than `2^-60`
(relatively) of `1/2` (`atanpi` of large `|x|`, `acospi` of small `|x|`), which the programs decide
by the side of `1/2` they lie on. No other exact case exists: by Niven's theorem `arctan q / π`
and `arcsin q / π` are rational, for rational `q`, only at `q = 0, ±1` (and `±1/2` for `arcsin`, at
`±1/6`, not a binary64).

As the axioms of `cr`, they rest on CORE-MATH's lists, which BaCSeL computed for binary64 numbers
as well as midpoints, and the scaled inputs of the binades the lists skip. Between the lists and
the domains' bounds no computation is needed: for `0x1.45f306dc9c883p+53 ≤ |x| < 2^60`,
`1/2 - atanpi|x|` lies in `(2^-61.7, 2^-55)`, so the binary64 nearest `atanpi|x|` are `1/2 - 2^-54`
and `1/2`; for `2^-60 ≤ |x| < π·2^-55`, `acospi x` lies at least `2^-61.7` from `1/2` and strictly
between `1/2 - 2^-55` and `1/2 + 2^-54`.

Audit: `tools/tmd/tmd_atanpi64.c in` recomputes the inputs of `tools/tmd/tmd_atanpi64.c` in these
domains. The closest are `0x1.e1a235bab7461p+42` for `atanpi`, at `2^-112.97·|f x|`,
`0x1.5cba89af1f855p-52` for `asinpi`, at `2^-111.74·|f x|`, and `0x1.6c6cbc45dc8dep-48` for
`acospi`, at `2^-114.14·|f x|`. The bounds leave about five bits for inputs the searches might have missed.

    ./tmd_atanpi64 in atanpi core-math/src/binary64/atanpi/atanpi.wc  # prints OK and exits with 0
    ./tmd_atanpi64 in asinpi core-math/src/binary64/asinpi/asinpi.wc
    ./tmd_atanpi64 in acospi core-math/src/binary64/acospi/acospi.wc

## `atan2pi`

On finite nonzero `y`, `x` with `|y| ≠ |x|` (where `atan2pi` is `±1/4` or `±3/4`), outside the clamp
(`min/max ≥ 2^-55`, or `x > 0` and `|y| < |x|`), no finite binary64 lies within
`2^-224·|atan2pi(y, x)|` of `atan2pi(y, x)`. On the clamp `atan2pi(y, x)` lies within `2^-56.6` of
`±1/2` or `±1`, and the programs decide by its side. As `atan2pi_tmd`, the axiom is used only to
prove that no run of the accurate path fails. `tools/tmd/tmd_atanpi64.c in atan2pi` checks it on the
same pairs; the closest is
`atan2pi(0x1.250cc8718b14dp+34, -0x1.ed53d39d579f3p+52)`, at `2^-149.86·|atan2pi(y, x)|`.

    ./tmd_atanpi64 in atan2pi core-math/src/binary64/atan2pi/atan2pi.wc 65536 \
      core-math/src/binary64/atanpi/atanpi.wc                      # prints OK and exits with 0
-/
module

public import Mathri.F64.Ops
public import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange Mathri.Real

/-- **The axiom of `atanpi_in`**, checked by `tools/tmd/tmd_atanpi64.c in atanpi`. -/
axiom atanpi_in_tmd : ∀ x : Binary64, Fin64 x → val x ≠ 0 → |val x| ≠ 1 → |val x| < 2 ^ 60 →
  ∀ y : Binary64, Fin64 y →
    |Real.arctan (val x) / Real.pi| / 2 ^ 118 < |val y - Real.arctan (val x) / Real.pi|

/-- **The axiom of `asinpi_in`**, checked by `tools/tmd/tmd_atanpi64.c in asinpi`. -/
axiom asinpi_in_tmd : ∀ x : Binary64, Fin64 x → val x ≠ 0 → |val x| < 1 →
  ∀ y : Binary64, Fin64 y →
    |Real.arcsin (val x) / Real.pi| / 2 ^ 117 < |val y - Real.arcsin (val x) / Real.pi|

/-- **The axiom of `acospi_in`**, checked by `tools/tmd/tmd_atanpi64.c in acospi`. -/
axiom acospi_in_tmd : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 60 ≤ |val x| → |val x| < 1 →
  ∀ y : Binary64, Fin64 y →
    |Real.arccos (val x) / Real.pi| / 2 ^ 119 < |val y - Real.arccos (val x) / Real.pi|

/-- **The axiom of `atan2pi_in`**, checked by `tools/tmd/tmd_atanpi64.c in atan2pi`. -/
axiom atan2pi_in_tmd : ∀ y x : Binary64, Fin64 y → Fin64 x → val y ≠ 0 → val x ≠ 0 →
  |val y| ≠ |val x| →
  (1 / 2 ^ 55 ≤ min |val y| |val x| / max |val y| |val x| ∨ (0 < val x ∧ |val y| < |val x|)) →
  ∀ z : Binary64, Fin64 z →
    |atan2R (val y) (val x) / Real.pi| / 2 ^ 224 < |val z - atan2R (val y) (val x) / Real.pi|

end Mathri.TMD
