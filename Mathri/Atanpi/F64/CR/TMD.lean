/-
The axioms of the correctly rounded binary64 `atanpi`, `asinpi`, `acospi` and `atan2pi`: the
table-maker's dilemma.

## `atanpi`, `asinpi`, `acospi`

For a finite binary64 `x` of the function's domain (every `x` for `atanpi`, `|x| ≤ 1` for `asinpi`
and `acospi`), every real within `2^-k·|f x|` of `f x` rounds to nearest the same way as `f x`,
with `k = 119` for `atanpi`, `118` for `asinpi` and `120` for `acospi` (`f x = arctan x / π`,
`arcsin x / π`, `arccos x / π`). Where `f x = 0` the statement holds trivially.

As those of `atan`, `asin` and `acos`, these axioms are not decided here. They rest on the
published searches for hard-to-round cases, whose results CORE-MATH lists in
`src/binary64/atanpi/atanpi.wc`, `asinpi/asinpi.wc` and `acospi/acospi.wc`
(https://gitlab.inria.fr/core-math/core-math): BaCSeL's inputs with at least 43 identical bits after
the round bit, which hold every input within about `2^-95·|f x|` of a midpoint or of a binary64.
The lists of `atanpi` and `asinpi` skip the binades `2^-1019 ≤ |x| < 2^-54` (`2^-53`), where `f x`
is `x/π` up to a relative `x²/3` (`x²/6`), and the hard cases of `x/π` are those of
`[2^-1020, 2^-1019)` scaled; the audit evaluates these scaled in every skipped binade.

Audit: `tools/tmd/tmd_atanpi64.c` recomputes with MPFR at 640 bits every listed input, both signs, the
scaled inputs of the skipped binades, the 16 least subnormals and the `2^21` inputs around each end
of the programs' branches. The closest are `0x1.e1a235bab7461p+43` for `atanpi`, at
`2^-113.97·|f x|`, `0x1.7718543a5606ap-29` for `asinpi`, at `2^-112.40·|f x|`, and
`0x1.6c6cbc45dc8dep-49` for `acospi`, at `2^-115.14·|f x|`. The bounds leave about five bits for
inputs the searches might have missed.

    cc -O2 -o tmd_atanpi64 tools/tmd/tmd_atanpi64.c -lmpfr -lgmp
    ./tmd_atanpi64 atanpi core-math/src/binary64/atanpi/atanpi.wc     # prints OK and exits with 0
    ./tmd_atanpi64 asinpi core-math/src/binary64/asinpi/asinpi.wc
    ./tmd_atanpi64 acospi core-math/src/binary64/acospi/acospi.wc

## `atan2pi`

For finite nonzero binary64 `y`, `x`, every real within `2^-224·|atan2pi(y, x)|` of
`atan2pi(y, x) = atan2(y, x)/π` rounds to nearest as `atan2pi(y, x)`. Unlike `atan2_tmd`, the
domain holds the tiny range `min(|y|, |x|)/max(|y|, |x|) < 2^-55` too: there `atan2pi(y, x)` is
`y/(πx)` up to a relative `(y/x)²/3`, which a program cannot decide near a midpoint without an
axiom (only the irrationality measure of π bounds how close `y/(πx)` comes). On the clamp
(`x < 0` or `|y| > |x|` in the tiny range) the statement holds with a wide margin: there
`atan2pi(y, x)` lies within `2^-56.6` of `±1/2` or `±1`, far from every midpoint.

No search covers every pair of binary64. The axiom rests on CORE-MATH's list
`src/binary64/atan2pi/atan2pi.wc` (pairs within `2^-128`) and on families aimed at the boundaries:
the continued-fraction convergents of `tan(πm)` for random midpoints `m` (the tail) and of `π·m` for
random midpoints `m` below `2^-55`, normal and subnormal (the tiny range), and the pairs
`(q·2^s, 2^s)` for the inputs `q` of `atanpi.wc`. The closest is
`atan2pi(0x1.a46f0a6f5117ep+46, -0x1.cf4d4ab0da10fp+52)`, at `2^-145.67·|atan2pi(y, x)|`; the
bound leaves 78 bits for pairs the searches might have missed.

A program does not rely on the axiom for its results: its accurate path fails
(`Mathri.IR.Exp.fail`) rather than return a result within about `2^-227·|atan2pi(y, x)|` of a
midpoint, so an input against the axiom would stop the run, never give a wrong result. The axiom
is used only to prove that no run fails.

    ./tmd_atanpi64 atan2pi core-math/src/binary64/atan2pi/atan2pi.wc 65536 \
      core-math/src/binary64/atanpi/atanpi.wc                      # prints OK and exits with 0
-/
module

public import Mathri.Atan.F64.CR.TMD
public import Mathri.Real.Atan2

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange Mathri.Real

/-- **The axiom of `atanpi`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_atanpi64.c`. -/
axiom atanpi_tmd : Arc64TMD (fun x => Real.arctan x / Real.pi) (fun _ => True) 119

/-- **The axiom of `asinpi`**, checked by `tools/tmd/tmd_atanpi64.c`. -/
axiom asinpi_tmd : Arc64TMD (fun x => Real.arcsin x / Real.pi) (fun x => |x| ≤ 1) 118

/-- **The axiom of `acospi`**, checked by `tools/tmd/tmd_atanpi64.c`. -/
axiom acospi_tmd : Arc64TMD (fun x => Real.arccos x / Real.pi) (fun x => |x| ≤ 1) 120

/-- **The axiom of `atan2pi`**: on every pair of finite nonzero binary64, `atan2pi(y, x)` rounds
as everything within `2^-224·|atan2pi(y, x)|` of it. -/
axiom atan2pi_tmd : ∀ y x : Binary64, Fin64 y → Fin64 x → val y ≠ 0 → val x ≠ 0 →
  Model.roundAt fmt (atan2R (val y) (val x) / Real.pi -
      |atan2R (val y) (val x) / Real.pi| / 2 ^ 224) =
    Model.roundAt fmt (atan2R (val y) (val x) / Real.pi +
      |atan2R (val y) (val x) / Real.pi| / 2 ^ 224)

end Mathri.TMD
