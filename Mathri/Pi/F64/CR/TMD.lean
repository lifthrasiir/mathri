/-
The axioms of the correctly rounded binary64 `sinpi`, `cospi` and `tanpi`: the table-maker's
dilemma.

* For a finite binary64 `a` with `2^-60 ≤ a < 2^52` where the function is finite and nonzero (`a`
  not an integer for `sinpi`, not a half-integer for `cospi`, neither for `tanpi`), every real
  within `2^-120·|f(a)|` of `f(a)` rounds to nearest the same way as `f(a)`.
* For a finite binary64 `a` with `0 < a < 2^-60`, every real within `2^-110·πa` of `πa` rounds
  the same way as `πa`. There `sin(πa)` and `tan(πa)` are within `2^-118·πa` of `πa`.

Negative inputs follow by symmetry, and the other inputs are exact.

As the axioms of `sin` and `cos` (`Mathri.TMD.sin_tmd`), they are not decided here. They rest on
the published search for hard-to-round cases, which CORE-MATH lists in
`src/binary64/{sinpi,cospi,tanpi}/*.wc` (https://gitlab.inria.fr/core-math/core-math). The files
claim to hold every input whose value has at least 43 identical bits after the round bit, i.e.
every input closer than about `2^-97·|f(a)|` to a rounding boundary, over the whole range; for
`πa` (`sinpi.wc`, sets (a) and (b)) the binade `[2^-1022, 2^-1021)` and the subnormals stand for
every binade below.

Audit: `tools/tmd/tmd_pi64.c` recomputes every listed input with MPFR, expanding the lists as their
comments say. The closest to a midpoint:

* `sinpi`: `0x1.f339ab57731d3p-50`, at `2^-109.85·|f(a)|`;
* `cospi`: `0x1.8242846e3d0afp-24`, at `2^-111.58·|f(a)|`;
* `tanpi`: `0x1.f725a49735be2p-32`, at `2^-109.87·|f(a)|`;
* `πa`: `0x1.45435c15060dcp-1023`, at `2^-105.92·πa`.

The bounds leave ten and four bits for inputs the search might have missed.

    cc -O2 -o tmd_pi64 tools/tmd/tmd_pi64.c -lmpfr -lgmp
    ./tmd_pi64 sinpi core-math/src/binary64/sinpi/sinpi.wc   # prints OK and exits with 0
    ./tmd_pi64 cospi core-math/src/binary64/cospi/cospi.wc
    ./tmd_pi64 tanpi core-math/src/binary64/tanpi/tanpi.wc
    ./tmd_pi64 pix core-math/src/binary64/sinpi/sinpi.wc
-/
module

public import Mathri.F64.Ops
public import Mathri.Pi.F32.CR.TMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 Mathri.Pi FloatLib.Floats Formats.BinaryInterchange Formats.Flocq

/-- The half-width of the interval that the axiom says rounds one way. -/
noncomputable def pi64B (fn : PiFn) (A : ℝ) : ℝ := |pifR fn A| / 2 ^ 120

/-- The statement of the axioms of `sinpi`, `cospi` and `tanpi`. -/
def Pi64TMD (fn : PiFn) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 60 ≤ val x → val x < 2 ^ 52 → ¬ pifSpecial fn (val x) →
    Model.roundAt fmt (pifR fn (val x) - pi64B fn (val x)) =
      Model.roundAt fmt (pifR fn (val x) + pi64B fn (val x))

/-- **The axiom of `sinpi`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_pi64.c`. -/
axiom sinpi_tmd : Pi64TMD .sin

/-- **The axiom of `cospi`**, checked as `sinpi_tmd`. -/
axiom cospi_tmd : Pi64TMD .cos

/-- **The axiom of `tanpi`**, checked as `sinpi_tmd`. -/
axiom tanpi_tmd : Pi64TMD .tan

/-- The statement of the axiom of `πa` on the tiny inputs. -/
def PiXTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x → val x < 1 / 2 ^ 60 →
    Model.roundAt fmt (Real.pi * val x - Real.pi * val x / 2 ^ 110) =
      Model.roundAt fmt (Real.pi * val x + Real.pi * val x / 2 ^ 110)

/-- **The axiom of `πa` on the tiny inputs**, checked as `sinpi_tmd`. -/
axiom pix_tmd : PiXTMD

end Mathri.TMD
