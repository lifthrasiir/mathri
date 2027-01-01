/-
The axiom of the correctly rounded `compoundnf`: the table-maker's dilemma, decided by the search of
`lifthrasiir/mathri-tmd` (`compoundnf-colab`), release `compoundnf-wc-68` (`compoundnf_tmd`).

For a finite binary32 `x` with `-1 < x`, `x ≠ 0`, an integer `-2^63 ≤ n < 2^63` (C's `int64_t`),
`n ≠ 1` and `|n·log(1 + x)| ≥ 2^-26`, with `v = (1 + x)^n` between `2^-151` and `2^128`, everything
within `2^-130·v` of `v` rounds one way, or `v` is exactly the midpoint of the two roundings
(`2^-130` leaves three bits below the closest case of the list, `2^-127`). The axiom does not say
which inputs are midpoints; the program decides that case without it (the two approximations of the
accurate path straddle the midpoint, which the axiom makes `v`).

What is left out, and why no axiom is needed there:
* `n = 1`: `v = 1 + x` is a binary32 sum, rounded by the add itself.
* `|n·log(1 + x)| < 2^-26` (every `|x| < 2^-89`): `v` lies in `(1 - 2^-26, 1 + 2^-26)`, strictly
  between the midpoints `1 - 2^-25` and `1 + 2^-24`, and `v ≠ 1`: the sign of `n·x` decides.
* `v` out of `[2^-151, 2^128]`: closed form, as for `powf_tmd`.

What decides it: `compoundnf.wc.xz` of the release (SHA-256
`2df8a8a980f49c03b8b0c6dce5ffe4619965d22528a036bed53fe669b56696ba`; uncompressed `compoundnf.wc`:
`975c9cef3cfa3f0242dba1449cbb67eaa6f0ee7b6d40b23a7f8218f7dda88281`).
It lists every `(x, n)`, `x` any
binary32 and `n` any int64, other than the exclusions above and the exact cases, whose `(1 + x)^n`
has `m ≥ 68` identical bits after the round bit: it lies within `2^-m` ulp of a binary32 or of a
midpoint. Every other pair is at least `2^-68` ulp, so `2^-93·v`, from both. The audit prints:

    cases 66764862
    family x = 0x1p+k, n = -1: 35 lines, max m = 104.0 (k = 127), relative 2^-127
    others: max m = 98.1 (-0x1.555556p-75 1688849860263938 # 98.10), relative distance >= 2^-123.1
    unlisted (m < 68): distance >= 2^-68 ulp >= 2^-93 relative

* the family `x = 2^k`, `n = -1`: `v = 1/(1 + 2^k)` lies `2^-k` relatively below `2^-k`, so at
  least `2^-127`;
* every other line has `m ≤ 98.10`, so is at least `2^-(98.10 + 25)` relatively from a boundary.

The exact cases (118,067 with an odd part above 1, and `x = 2^k - 1`) are not in the list: an exact
`v` is harmless here (`v ± v/2^130` rounds to `v`), and an exact midpoint is the second disjunct.

Audit (about 4 minutes):

    gh release download compoundnf-wc-68 -R lifthrasiir/mathri-tmd -p compoundnf.wc.xz -O - \
      | xzcat | python3 tools/tmd/wc_compoundnf.py
-/
module

public import Mathri.Compoundn.Spec

@[expose] public section

namespace Mathri.TMD

open Mathri.F32 FloatLib.Floats Formats.BinaryInterchange

/-- **The axiom of `compoundnf`**: in the searched range, `(1 + x)^n` rounds as everything within
`2^-130·(1 + x)^n` of it, or is the midpoint of the two roundings. -/
axiom compoundnf_tmd : ∀ (x : Binary32) (n : ℤ), Fin32 x → -1 < val x → val x ≠ 0 →
  -2 ^ 63 ≤ n → n < 2 ^ 63 → n ≠ 1 → 1 / 2 ^ 26 ≤ |(n : ℝ) * Real.log (1 + val x)| →
  1 / 2 ^ 151 ≤ (1 + val x) ^ n → (1 + val x) ^ n ≤ 2 ^ 128 →
  Model.roundAt fmt ((1 + val x) ^ n - (1 + val x) ^ n / 2 ^ 130) =
      Model.roundAt fmt ((1 + val x) ^ n + (1 + val x) ^ n / 2 ^ 130) ∨
    2 * (1 + val x) ^ n =
      Model.roundAt fmt ((1 + val x) ^ n - (1 + val x) ^ n / 2 ^ 130) +
      Model.roundAt fmt ((1 + val x) ^ n + (1 + val x) ^ n / 2 ^ 130)

end Mathri.TMD
