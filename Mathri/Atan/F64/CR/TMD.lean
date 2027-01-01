/-
The axioms of the correctly rounded binary64 `atan`, `asin` and `acos`: the table-maker's dilemma.
For a finite binary64 `x` of the function's domain (every `x` for `atan`, `|x| ≤ 1` for `asin` and
`acos`), every real within `2^-k·|f x|` of `f x` rounds to nearest the same way as `f x`, with
`k = 122` for `atan` and `117` for `asin` and `acos`. Where `f x = 0` (`atan 0`, `asin 0`,
`acos 1`) the statement holds trivially.

As the axioms of `sin` and `log2`, they are not decided here. They rest on the published searches
for hard-to-round cases, whose results CORE-MATH lists in `src/binary64/atan/atan.wc`,
`asin/asin.wc` and `acos/acos.wc` (https://gitlab.inria.fr/core-math/core-math).

Audit: `tools/tmd/tmd_atan64.c` recomputes every listed input, both signs, with MPFR, and the `2^21`
inputs around each end of the programs' branches. The closest are `0x1.6298b5896ed3cp+1` for
`atan`, at `2^-116.53·|atan x|`, `0x1.c373ff4aad79bp-14` for `asin`, at `2^-111.42·|asin x|`, and
`0x1.53ea6c7255e88p-4` for `acos`, at `2^-111.24·|acos x|`. The bounds leave five bits or more for
inputs the searches might have missed.

    cc -O2 -o tmd_atan64 tools/tmd/tmd_atan64.c -lmpfr -lgmp
    ./tmd_atan64 atan core-math/src/binary64/atan/atan.wc      # prints OK and exits with 0
    ./tmd_atan64 asin core-math/src/binary64/asin/asin.wc
    ./tmd_atan64 acos core-math/src/binary64/acos/acos.wc
-/
module

public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The statement of an axiom: on the finite `x` with `dom x`, every real within `|g x|/2^k` of
`g x` rounds as `g x`. -/
def Arc64TMD (g : ℝ → ℝ) (dom : ℝ → Prop) (k : ℕ) : Prop :=
  ∀ x : Binary64, Fin64 x → dom (val x) →
    Model.roundAt fmt (g (val x) - |g (val x)| / 2 ^ k) =
      Model.roundAt fmt (g (val x) + |g (val x)| / 2 ^ k)

/-- **The axiom of `atan`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_atan64.c`. -/
axiom atan_tmd : Arc64TMD Real.arctan (fun _ => True) 122

/-- **The axiom of `asin`**, checked by `tools/tmd/tmd_atan64.c`. -/
axiom asin_tmd : Arc64TMD Real.arcsin (fun x => |x| ≤ 1) 117

/-- **The axiom of `acos`**, checked by `tools/tmd/tmd_atan64.c`. -/
axiom acos_tmd : Arc64TMD Real.arccos (fun x => |x| ≤ 1) 117

end Mathri.TMD
