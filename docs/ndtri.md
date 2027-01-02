# `mathri_ndtri_*` and `mathri_ndtrif_*`: the quantile function of the normal law

`ndtri(x) = Φ⁻¹(x)` for `0 < x < 1`, with `Φ` the distribution function of the standard normal law (`Mathri/Special/Ndtri/Spec.lean`; Mathlib's `cdf (gaussianReal 0 1)`): `±0` give `-∞` and `1` gives `+∞` (division by zero), `1/2` gives `+0`, `x < 0`, `x > 1`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: the result at the least binary32 is about -14.1, at the least binary64 about -38.5.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_ndtrif_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Ndtri.F32.CR.Gen.cr`, `certifiedIn` | `Mathri.TMD.ndtrif_cell` |
| `mathri_ndtrif_in` | strict enclosure | `Mathri.Special.Ndtri.F32.CR.Gen.certifiedIn` | `Mathri.TMD.ndtrif_cell` |
| `mathri_ndtrif_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | as `_cr`, whose program they run | as `_cr` |
| the work version `mathri_ndtrif_p0` | within one ulp | `Mathri.Special.Ndtri.F32.P0.Gen.p0` | none |
| `mathri_ndtri_pN`, `N ≥ 3` | within 2<sup>N</sup> ulp | `Mathri.Special.Ndtri.F64.P3.Inst.p3` | none |

The binary64 family has no `_cr` and no `_in`: no search has decided its hard cases. Not timed yet.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ndtri"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ndtri.ryzen-9700x.svg" alt="ndtri on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ndtri"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ndtri.apple-m4.svg" alt="ndtri on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ndtrif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ndtrif.ryzen-9700x.svg" alt="ndtrif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ndtrif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ndtrif.apple-m4.svg" alt="ndtrif on Apple M4" width="49%"></a>
</p>

## The program

`Φ⁻¹(x) = -√2·erfc⁻¹(2x)`: `√2` times the kernel of `erfinv` on rows of a table ([erfinv.md](erfinv.md#the-program)), with FMA or without, for `z = 2x - 1` and the tail `min(2x, 2 - 2x)`, from the least normal `x` on. The smaller `x` and the ends take, out of line, the older program:

    0 < x < 1/4:         -√2·tail(2x)
    1/4 ≤ x ≤ 3/4:       √2·center(2x - 1)
    3/4 < x < 1:         √2·tail(2 - 2x)

The arguments are exact. The kernels are within 3.95 · 2<sup>-53</sup> relatively (3.25 on the table), `√2` and the product add one rounding each: more than the 4 ulp of `erfinv` at worst, so the promise is 8 ulp.

`mathri_ndtrif_cr` and `_in` are `-√2·erfc⁻¹(2x)` on the [binary32 kernel](erfinv.md#the-binary32-kernel), `2x` exact, with the binary64 program without FMA of the directed modes (below) and the exceptions of the axiom behind it; the work version is that program between two conversions.

Outside round-to-nearest, `_p3` with FMA runs the same table in the caller's mode ([`AnyMode/Row/Fn.lean`](../Mathri/Special/Ndtri/F64/AnyMode/Row/Fn.lean), [`Spec.lean`](../Mathri/Special/Ndtri/F64/AnyMode/Row/Spec.lean)), within 8 ulp with no axiom. An FMA rounds once in every mode, so the certified checks of the rows hold there but for the last rounding, and three steps of the program have to be right in every mode:
* the row of `z²` comes from the bits of `z² + 1 + 1/256`, as adding a large constant does not round to the nearest multiple of 1/128 in the directed modes; the error of `z²` is larger, which the slack of those rows' checks covers;
* the subtraction of the middle of a tail's row is exact;
* `z` is set to `+0` at `x = 1/2`, where `1 - 1` is `-0` when rounding down.

Without FMA, and for the subnormals, it runs the older program on the kernels of `erfc⁻¹` of every mode ([erfcinv.md](erfcinv.md)), also within 8 ulp with no axiom ([`AnyMode/NoFma.lean`](../Mathri/Special/Ndtri/F64/AnyMode/NoFma.lean)).

## Tests

`tests/ext_ndtri.c`, as for `erfinv`.
