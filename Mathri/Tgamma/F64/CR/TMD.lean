/-
The axiom of the correctly rounded binary64 `tgamma`: the table-maker's dilemma.

For a finite binary64 `x` with `2^-106 ≤ |x|`, `-184 < x < 0x1.573fae561f648p+7` and `x` not an
integer, no point of the grid of binary64 values and midpoints (`Mathri.F64.g54`) lies within
`2^-121·|Γ(x)|` of `|Γ(x)|`. Every real that close to `Γ(x)` then rounds as `Γ(x)` in every mode:
the accurate path of `tgamma_cr` and `tgamma_in` computes `|Γ(x)|` closer than that and takes the
cell of the grid holding its approximation, which by the axiom is the cell of `|Γ(x)|`. The programs
have no `fail` node: their soundness rests on the axiom, and an input against it could get a wrong
result.

Outside its domain the program decides without it: `|x| < 2^-106`, where `Γ(x) = 1/x - γ + O(x)`
and `1/x` is at least `2^-106·|1/x|` from the grid unless `x = ±2^k` (then `Γ(x)` lies just below
or above `2^-k` by the sign of `x`); the positive integers, by a table of `(n - 1)!` that the kernel
checks; from `0x1.573fae561f648p+7` on, where `Γ(x) > 2^1024`; and below `-184`, where
`|Γ(x)| < 2^-1075`.

The axiom is not decided here. It rests on the published searches for hard-to-round cases, whose
results CORE-MATH lists in `src/binary64/tgamma/tgamma.wc`
(https://gitlab.inria.fr/core-math/core-math).
The list is complete to about `2^-95·|Γ(x)|`: its count per binade of `x` matches an exhaustive
search, and halves per bit of distance.

Audit: `tools/tmd/tmd_gamma64.c` recomputes with MPFR at 640 bits each of the 539,762 listed inputs of
the domain. The closest are `0x1.50b2beafe185fp-53`, at `2^-113.04·|Γ(x)|` from a midpoint, and
`-0x1.86624b284baf5p-16`, at `2^-117.19·|Γ(x)|` from a binary64. The bound leaves 3.8 bits for
inputs the searches might have missed.

    cc -O2 -o tmd_gamma64 tools/tmd/tmd_gamma64.c -lmpfr -lgmp -lpthread
    ./tmd_gamma64 tgamma core-math/src/binary64/tgamma/tgamma.wc 121   # prints OK, exits with 0
-/
module

public import Mathri.F64.Cell
public import Mathri.F64.Ops
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace Mathri.TMD

open Mathri.F64 FloatLib.Floats

/-- The overflow threshold `0x1.573fae561f648p+7` of `tgamma`: the least binary64 with
`Γ(x) > 2^1024`. -/
noncomputable def tgammaTop : ℝ := 6038495938344520 / 2 ^ 45

/-- The statement of the axiom. -/
def TgammaTMD : Prop :=
  ∀ x : Binary64, Fin64 x → (2 : ℝ) ^ (-106 : ℤ) ≤ |val x| → -184 < val x → val x < tgammaTop →
    (∀ k : ℤ, val x ≠ k) →
    ∀ n : ℕ, |Real.Gamma (val x)| / 2 ^ 121 < abs (g54 n - |Real.Gamma (val x)|)

/-- **The axiom of `tgamma`**, checked against the published hard-to-round cases by
`tools/tmd/tmd_gamma64.c`. -/
axiom tgamma_tmd : TgammaTMD

end Mathri.TMD
