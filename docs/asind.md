# `mathri_asind_*`, `mathri_acosd_*`, `mathri_atand_*`: binary64 arc sine, arc cosine and arc tangent in degrees

`arcsin x`, `arccos x` and `arctan x` times `180/π`. `asind` and `acosd` give NaN outside `[-1, 1]`; `asind(±0)` and
`atand(±0)` are `±0`; `atand(±∞)` is exactly `±90`; NaN gives NaN. The binary32 functions are in [asindf.md](asindf.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#asind"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asind.ryzen-9700x.svg" alt="asind on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#asind"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asind.apple-m4.svg" alt="asind on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#acosd"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acosd.ryzen-9700x.svg" alt="acosd on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#acosd"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acosd.apple-m4.svg" alt="acosd on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#atand"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atand.ryzen-9700x.svg" alt="atand on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#atand"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atand.apple-m4.svg" alt="atand on Apple M4" width="49%"></a>
</p>

## `asind` and `acosd`

`mathri_asind_p0` and `mathri_acosd_p0` are within an ulp on `[-1, 1]`, with no axiom
(`Mathri.Special.ArcDeg.F64.asindF_spec`, `acosdF_spec`), with FMA and without. They reduce as
[`asinpi` and `acospi`](asinpi.md) do, with selects and no branch:

    result/180 = C + M·S(w),  S(w) = arcsin(√w)/(π·√w),  w ≤ 1/4

    asind    a = |x| < 1/2    C = 0      M = a               w = a²
             a ≥ 1/2          C = 1/2    M = -sqrt(2(1 - a))  w = (1 - a)/2
    acosd    a < 1/2          C = 1/2    M = -x              w = a²
             x ≥ 1/2          C = 0      M = sqrt(2(1 - a))   w = (1 - a)/2
             x ≤ -1/2         C = 1      M = -sqrt(2(1 - a))

The square root is `m + ml`, the rounded one and its correction. Multiplying the result of `asinpi` by 180 would round
twice; the kernel (`Mathri.Special.ArcDeg.F64.akD`) computes in degrees instead:

    h = 180·C                               exact
    p = mh·K                                exact: mh has the 26 leading bits of m, K has 27
    s = h + p
    s + (((h - s) + p + ((m - mh) + ml)·K) + m·g(w))

with `g(w)` near `180·S(w) - K`, a polynomial of degree 14. `K` is in the middle of the range of `180·S`, `[57.3, 60]`, so
that `|g| ≤ 1.36` and its roundings are small against the result. The tightest results are those of `asind` in `[30, 32)`,
where an ulp is the smallest against the size of `M`; there the sum before its last rounding is within `0.69·2^-56` of
`result/180`, and `0.71·2^-56` would do. The bounds are in
[`Mathri/Special/ArcDeg/F64/AsinKer.lean`](../Mathri/Special/ArcDeg/F64/AsinKer.lean), the arms in
[`AsinArc.lean`](../Mathri/Special/ArcDeg/F64/AsinArc.lean). The polynomial
([`AsinPoly.lean`](../Mathri/Special/ArcDeg/F64/AsinPoly.lean)) is written by `tools/gen/atrig/gen_asind64.py`.

Outside the range of the core, `asind` is `x·RN(180/π)` below `2^-26`, and `acosd` is `90` below `2^-55`; `±1` give `±90`,
and `0` or `180`, exactly.

## `atand`

`mathri_atand_p0` is within an ulp on every finite input, with no axiom (`Mathri.Special.ArcDeg.F64.atandF_spec`), with
FMA and without:

    |x| < 2^-60            x·RN(180/π)
    2^-60 ≤ |x| < 2^54     the core
    otherwise              ±90; NaN for NaN

The core (`Mathri.Special.ArcDeg.F64.atanD`) has the reduction and the table of [`atanpi`](atanpi.md), `arctan(t)/π` in two
parts, and one path with selects:

    t = a rounded to 7 bits, 254 from 255 on, 0 below the table (a < 0.0039)
    z = (a - t)/(1 + a·t),  |z| < 1/127
    uh·c + (((u - uh) + e)·c + z·(k + z²·Q(z²)))

On the table `u + e` is its entry, `c = 180` and `k = RN(180/π)`; below it `u = a`, `e = 0`, `c` holds the 27 leading bits of
`180/π` and `k` the rest. `uh` has the 26 leading bits of `u`, so that `uh·c` is exact. The sum is within `2^-55` relatively
before its last rounding ([`AtanKer.lean`](../Mathri/Special/ArcDeg/F64/AtanKer.lean)): `z` is at most a hundredth of the
arc, and below the table `k` is below `2^-21`.

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made. At the other rational
values (`asind(0.5)`, `atand(1)`) the theorems promise an ulp.

## Tests

`tests/ext_arcdeg64.c` compares with MPFR's `asin`, `acos` and `atan` times `180/π` in the four rounding modes, scalar
and SPMD, on random inputs of every magnitude and around the limits of the paths (`tools/check_ext.py`).
