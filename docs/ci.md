# `mathri_cif_*` and `mathri_ci_*`: `ci`

`ci x = Ci(x) = γ + ln x + ∫₀ˣ (cos(t) - 1)/t dt` for `x > 0`, the cosine integral (`Mathri.Special.SinInt.ciR`), also
`-∫ₓ^∞ cos(t)/t dt`. It goes to `-∞` at `0`, and is about `sin(x)/x` for large `x`, with a zero near every multiple of `π`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cif.ryzen-9700x.svg" alt="cif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cif.apple-m4.svg" alt="cif on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ci"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ci.ryzen-9700x.svg" alt="ci on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ci"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ci.apple-m4.svg" alt="ci on Apple M4" width="49%"></a>
</p>

## What they promise

For every finite `x > 0` (`Mathri.Special.Ci.F64.P0A.Gen.p0`, `Mathri.Special.Ci.F32.P0A.Gen.p0`):

| `x` | `mathri_ci_p0a` | `mathri_cif_p0a` |
| --- | --- | --- |
| `x < 8`, with the first three zeros, `0.61650…`, `3.38418…` and `6.42704…` | an ulp of `Ci(x)` | an ulp |
| `8 ≤ x < 2^120` | the larger of an ulp of `Ci(x)` and `2^-53/x` | the larger of an ulp and `2^-24/x` |
| `2^120 ≤ x` | an ulp | an ulp |

This is the accuracy `_pNa` ([special.md](special.md#the-accuracy-_pna)): `1/x` is about the amplitude of `Ci`, what `|Ci|` reaches between
two zeros. The programs do better: `2^-55/x` in binary64 and `2^-52/x` in binary32 (`Mathri.Special.Ci.F64.P0A.Gen.sound`,
`Mathri.Special.Ci.F32.cifFn_spec`), larger than an ulp only where `|Ci(x)|` is below about `2^-2/x` or `2^-28/x`, that is close to a
zero. There the result has a small absolute error, but not always a small relative one. A bound in ulps for all `x` would need to
know how close a floating-point number comes to one of the zeros of `Ci`, a search like those of the hardest cases, which
has not been made. From `2^120` on, `Ci(x)` is `sin(x)/x` to more than the precision of either format, and `sin` has a proved
bound of that kind.

`±0` give `-∞`, `+∞` gives `+0`, NaN gives NaN. `x < 0` gives NaN: `Ci` has a branch cut there, `Ci(-x) = Ci(x) ± iπ`. Libraries
differ: Cephes, and SciPy with it, give the real part `Ci(|x|)`; GSL reports a domain error.

`mathri_ci_pNa` promises `2^N` times these bounds, and runs `_p0a`. The proofs are for round-to-nearest, and use no axiom but
Lean's three. There is no `_cr` or `_in` version.

## The binary64 program

`Mathri/Special/Ci/F64/Fn.lean`:

    2^-1022 ≤ x < 1/4    γ + log x + x²·(-1/4 + x²/96 - …)      the logarithm as a pair of doubles
    1/4 ≤ x < 8          the row of x: Ci(c + z), z = x - c exact, 16 centers c to a binade
    8 ≤ x < 2^59         (F·sin x - G·cos x)/x                   F = x·f(x), G = x·g(x)
    2^59 ≤ x             sin(x)/x, the kernel of mathri_sinc_p0
    otherwise            out of line: subnormal x, 0, x < 0, infinities, NaN

* The rows of the three zeros below 8 have the double next to the zero as their center, as for `expint`
  ([expint.md](expint.md)).
* `F` and `G` come from the same rows as in `mathri_si_p0` ([si.md](si.md)); the table of `ci` has a copy of them. Near a zero the two products cancel, so that all is
  done in pairs of doubles: the reduction of `x` modulo `π/128` (Cody–Waite below `2^30` with FMA, else Payne–Hanek), sine and
  cosine, `F`, `G`, and the two products. The residual of `u = RN(1/x)` is corrected to first order. The value that the last
  addition rounds is within `2^-57/x` of `Ci(x)` (`Mathri.Special.Ci.F64.cfar_spec`).

The tables are written by [`tools/gen/expint/gen_sici64.py`](../tools/gen/expint/gen_sici64.py).

The SPMD versions run the scalar program on each lane (`Mathri.Emit.Vec.lanePrograms`), as the lanes seldom agree on the range; those on 8 lanes
are a vector program outside the M4. The binary32 ones do the same on every number of lanes.

## The binary32 program

`mathri_cif_p0a` calls the binary64 program and rounds its result once (`Mathri/Special/Ci/F32/P0A/Spec.lean`).

## The proof

As for `si` ([si.md](si.md)), with `ln x` added to the series below 8. `Mathri.Special.Ci.F64.far_real` adds up the errors of the
pairs. From `2^59` on, `|Ci(x) - sin(x)/x| ≤ 2/x²` (`Mathri.Special.SinInt.ci_huge`), and `sin x` cannot be tiny for a binary64 `x`
(`Mathri.Special.Ci.F64.huge_spec`). The result is `Mathri.Special.Ci.F64.ciF_spec`.

## Tests

`tests/ext_ci.c` compares both functions and their SPMD versions with MPFR (`tests/ref_sici.h`, as for `si`) on random inputs,
around the first 24 zeros and three later ones, and at the ends of the program's ranges (`tools/check_ext.py`).
