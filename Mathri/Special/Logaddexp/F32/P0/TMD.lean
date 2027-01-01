/-
The axiom of `mathri_logaddexpf_p0`: how near 0 `log(e^x + e^y)` comes for binary32 `y ≤ x < 0`
(`logaddexpf_zero`). There the sum of `x` and `log(1 + e^(y - x))` cancels, and the axiom says how
many digits the program needs.

`tools/tmd/tmd_logaddexpf_zero.c` decides it for every pair. For each of the 1,060,205,079 binary32
`x` in `(-log 2, 0)`, `log(e^x + e^y)` increases with `y` through 0 at `y* = log(1 - e^x)`, so only the
binary32 neighbours of `y*` matter: the tool visits them for every `x`, and evaluates with MPFR at 300
bits every pair with `|y - y*| < 2^-42` (353 pairs; the others are beyond `2^-43·|x|`). Below
`-log 2`, `|log(e^x + e^y)| ≥ |x| - log 2`, at least `2^-28.44·|x|`. The least `|log(e^x + e^y)|/|x|`:

* `x ≤ -1/2`: `2^-56.22`, at `x = -0x1.44e756p-1`, `y = -0x1.82beccp-1`;
* `x > -1/2`: `2^-51.33`, at `x = -0x1.039ccap-8`, `y = -0x1.621f0cp+2`.
-/
module

public import Mathri.Special.Logaddexp.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.Special

open Mathri.F32 FloatLib.Floats

/-- **The axiom of `logaddexpf`**: for binary32 `y ≤ x < 0`, `|log(e^x + e^y)|` is at least
`2^-57·|x|`, and at least `2^-52·|x|` for `x > -1/2`. -/
axiom logaddexpf_zero : ∀ x y : Binary32, Fin32 x → Fin32 y → val y ≤ val x → val x < 0 →
  |val x| / 2 ^ 57 ≤ |Logaddexp.value (val x) (val y)| ∧
  (-(1 / 2) < val x → |val x| / 2 ^ 52 ≤ |Logaddexp.value (val x) (val y)|)

end Mathri.TMD
