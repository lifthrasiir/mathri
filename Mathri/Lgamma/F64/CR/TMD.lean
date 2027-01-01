/-
The axiom of the correctly rounded binary64 `lgamma`: the table-maker's dilemma.

For a finite binary64 `x` that is no pole of `Γ` (`0` and the negative integers), other than `1`
and `2`, with `x ≤ 0x1.754d9278b51a7p+1014`, no point of the grid of binary64 values and midpoints
(`Mathri.F64.g54`) lies within `2^-122·|log |Γ(x)||` of `|log |Γ(x)||`. Every real that close to
`log |Γ(x)|` then rounds as it does in every mode: the accurate path of `lgamma_cr` and `lgamma_in`
computes `|log |Γ(x)||` closer than that and takes the cell of the grid holding its approximation,
which by the axiom is the cell of `|log |Γ(x)||`. The programs have no `fail` node: their soundness
rests on the axiom, and an input against it could get a wrong result.

`log |Γ(x)|` is `0` at `1` and `2`; past `0x1.754d9278b51a7p+1014` it exceeds `2^1024`. The bound
is relative, also near the other zeros of `log |Γ|` (two between any two negative integers down to
about `-16`; below, the zeros lie within an ulp of the poles), where the program's error is
relative too (its zero cells).

The axiom is not decided here. It rests on the published searches for hard-to-round cases, whose
results CORE-MATH lists in `src/binary64/lgamma/lgamma.wc`
(https://gitlab.inria.fr/core-math/core-math):
every binade up to the overflow threshold, and for `x < 0` down to `-2^52` (below, every binary64
is an integer), subnormals included. The list is complete to about `2^-97·|log |Γ(x)||`: its count
per binade matches an exhaustive search, and halves per bit of distance.

Audit: `tools/tmd/tmd_gamma64.c` recomputes with MPFR at 640 bits each of the 1,618,151 listed inputs
of the domain. The closest are `0x1.129b17eed6bebp+579`, at `2^-118.05·|log |Γ(x)||` from a
midpoint, and `0x1.3cda01348f736p+857`, at `2^-115.54·|log |Γ(x)||` from a binary64. The bound
leaves 3.9 bits for inputs the searches might have missed.

    cc -O2 -o tmd_gamma64 tools/tmd/tmd_gamma64.c -lmpfr -lgmp -lpthread
    ./tmd_gamma64 lgamma core-math/src/binary64/lgamma/lgamma.wc 122   # prints OK, exits with 0
-/
module

public import Mathri.F64.Cell
public import Mathri.F64.Ops
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats

/-- The overflow threshold `0x1.754d9278b51a7p+1014` of `lgamma`: the largest binary64 with
`log Γ(x)` below the largest finite binary64; from the next one on, `log Γ(x) > 2^1024`. -/
noncomputable def lgammaTop : ℝ := 6567216112423335 * 2 ^ 962

/-- The statement of the axiom. -/
def LgammaTMD : Prop :=
  ∀ x : Binary64, Fin64 x → (∀ k : ℕ, val x ≠ -(k : ℝ)) → val x ≠ 1 → val x ≠ 2 →
    val x ≤ lgammaTop →
    ∀ n : ℕ, abs (Real.log |Real.Gamma (val x)|) / 2 ^ 122 <
      abs (g54 n - abs (Real.log |Real.Gamma (val x)|))

/-- **The axiom of `lgamma`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_gamma64.c`. -/
axiom lgamma_tmd : LgammaTMD

end Mathri.TMD
