/-
The axioms of `mathri_sinpi_in`, `mathri_cospi_in` and `mathri_tanpi_in`: the strict
table-maker's dilemma of binary64 `sinpi`, `cospi` and `tanpi`.

* For a finite binary64 `a` with `2^-60 ≤ a < 2^52` off the exact points (`2a` an integer, and for
  `tanpi` `4a` one: `Mathri.TMD.pifExactPt`), no finite binary64 lies within `2^-124·|f(a)|`
  (`sinpi`, `cospi`) or `2^-122·|f(a)|` (`tanpi`) of `f(a)`.
* For a finite binary64 `a` with `0 < a < 2^-60`, no finite binary64 lies within `2^-118·πa` of
  `πa`. There `sin(πa)` and `tan(πa)` are within `2^-118·πa` of `πa`, so that no binary64 lies
  between them either.

Negative inputs follow by symmetry. At the exact points `f(a)` is `0`, `±1` or a pole (Niven's
theorem: `sin(πa)` is rational only at `2a ∈ ℤ`, `tan(πa)` only at `4a ∈ ℤ`), which the programs
return apart. Below `2^-60`, `cos(πa)` lies strictly between `1 - 2^-53` and `1` and needs no axiom.

As the axioms of `mathri_sinpi_cr` (`Mathri.TMD.sinpi_tmd`), they are not decided here. They rest
on the same published searches for hard-to-round cases, which CORE-MATH lists in
`src/binary64/{sinpi,cospi,tanpi}/*.wc` (https://gitlab.inria.fr/core-math/core-math). These
searches look for inputs near binary64 numbers as well as midpoints, for all rounding modes, and
the lists hold about as many of each kind: within `2^-104·|f(a)|`, 185 inputs of `sinpi.wc` come
near a binary64 and 311 near a midpoint, 122 and 424 of `cospi.wc`, 201 and 192 of `tanpi.wc`,
3851 and 1925 of `πa`.

Audit: `tools/tmd/tmd_pi64.c in` recomputes every listed input with MPFR, expanding the lists as for
the axioms of `cr`, and checks that no exact result lies off the exact points. No input needs an
exception. The closest to a binary64:

* `sinpi`: `0x1.bc03df34e902cp-54`, at `2^-111.74·|f(a)|`;
* `cospi`: `0x1.b17c08c8ab938p-13`, at `2^-109.13·|f(a)|` (and `2^-60`, where `1 - cos(πa)` is
  least, at `2^-117.70`);
* `tanpi`: `0x1.05d3aa746e163p-38`, at `2^-110.37·|f(a)|`;
* `πa`: `0x1.b44453e2404e7p-1022`, at `2^-107.10·πa`.

The bounds leave about twelve bits for inputs the searches might have missed, and ten for `πa`.
The accurate paths meet them: they are within `2^-126` (`sinpi`, `cospi`, and `πa`) and `2^-122`
(`tanpi`) of the exact value.

    cc -O2 -o tmd_pi64 tools/tmd/tmd_pi64.c -lmpfr -lgmp
    ./tmd_pi64 in sinpi core-math/src/binary64/sinpi/sinpi.wc   # prints OK and exits with 0
    ./tmd_pi64 in cospi core-math/src/binary64/cospi/cospi.wc
    ./tmd_pi64 in tanpi core-math/src/binary64/tanpi/tanpi.wc
    ./tmd_pi64 in pix core-math/src/binary64/sinpi/sinpi.wc
-/
module

public import Mathri.F64.Ops
public import Mathri.Pi.F32.IN.TMD

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 Mathri.Pi FloatLib.Floats Formats.BinaryInterchange

/-- The half-width of the interval that the axiom says holds no binary64. -/
noncomputable def pi64InB : PiFn → ℝ → ℝ
  | .tan, A => |pifR .tan A| / 2 ^ 122
  | fn, A => |pifR fn A| / 2 ^ 124

/-- The statement of the axioms of `sinpi_in`, `cospi_in` and `tanpi_in`. -/
def Pi64InTMD (fn : PiFn) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 60 ≤ val x → val x < 2 ^ 52 → ¬ pifExactPt fn (val x) →
    ∀ y : Binary64, Fin64 y → pi64InB fn (val x) < |val y - pifR fn (val x)|

/-- **The axiom of `sinpi_in`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_pi64.c in`. -/
axiom sinpi_in_tmd : Pi64InTMD .sin

/-- **The axiom of `cospi_in`**, checked as `sinpi_in_tmd`. -/
axiom cospi_in_tmd : Pi64InTMD .cos

/-- **The axiom of `tanpi_in`**, checked as `sinpi_in_tmd`. -/
axiom tanpi_in_tmd : Pi64InTMD .tan

/-- The statement of the axiom of `πa` on the tiny inputs. -/
def PiXInTMD : Prop :=
  ∀ x : Binary64, Fin64 x → 0 < val x → val x < 1 / 2 ^ 60 →
    ∀ y : Binary64, Fin64 y → Real.pi * val x / 2 ^ 118 < |val y - Real.pi * val x|

/-- **The axiom of `πa` on the tiny inputs**, checked as `sinpi_in_tmd`. -/
axiom pix_in_tmd : PiXInTMD

end Mathri.TMD
