# `mathri_cotpif_*` and `mathri_cotpi_*`: `cotpi(x) = cot(πx) = 1/tan(πx)`

The poles are the integers and the zeros the halves of odd integers, all of them floating-point numbers. IEEE 754 does
not have this function; the signs are those of the reciprocal of its `tanPi`:

* at an integer `n ≥ 0`, `cotpi(+n)` is `+∞` for an even `n` and `-∞` for an odd one, and `cotpi(-n) = -cotpi(+n)`;
  so `cotpi(±0) = ±∞`;
* at `n + 1/2`, for any integer `n`, `+0` for an even `n` and `-0` for an odd one;
* infinities and NaN give NaN.

From `2^52` on (`2^23` in binary32) every number is an integer, from the next power of two on an even one. Near `0`
`cotpi x` is `1/(πx)`, which is beyond the largest finite number for the smallest `x` (`|x|` below about `2^-1025.7`,
`2^-129.7` in binary32): the result there is `±∞`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cotpif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cotpif.ryzen-9700x.svg" alt="cotpif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cotpif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cotpif.apple-m4.svg" alt="cotpif on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cotpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cotpi.ryzen-9700x.svg" alt="cotpi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cotpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cotpi.apple-m4.svg" alt="cotpi on Apple M4" width="49%"></a>
</p>

## The binary32 program

`mathri_cotpif_p0` is within an ulp off the poles and the zeros in every rounding mode, with no axiom. With FMA it has
no rounding-mode guard, and runs the rows of `mathri_tanpif_p0` ([the row kernels](pif.md#the-row-kernels)) in scalar
code, and on lanes in the directed modes ([`Row.lean`](../Mathri/Special/Cotpi/F32/P0/Row.lean), `rowFn_spec` and
`laneFn_spec`), as `cot(πx) = -tan(π(x + 1/2))`:

    2^-24 ≤ |x| < 2^15        x = K/128 + r exactly; minus the quotient of two linear forms, from row K + 64
    |x| < 2^-24               (1/π)/x
    0, |x| ≥ 2^24             (1/π)/±0 = ±∞ of the sign of x

In the directed modes the reduction rounds to nearest by an instruction that does so in every mode, and the value is
rounded to 24 bits to nearest before the conversion. `r = 0` (the poles and the zeros among them), `2^15 ≤ |x| < 2^24`,
subnormal `x`, infinities and NaN go to `mathri_cotpif_p0_any`, below.

In round-to-nearest the SPMD versions with FMA, and every version without, run the program of
`Mathri/Special/Cotpi/F32/Fn.lean` (`Mathri.Special.Cotpi.F32.cFn_spec`), in binary64 with one division and no table:

    |x| < 2^24    t = x - round(x)                        exact
                  round(((1/4 - z)·Q(z))/t)               z = t², Q of degree 7; ±∞ selected where t = 0
    otherwise     ±∞ of the sign of x; NaN for infinities and NaN

`(1/4 - t²)·Q(t²)` is near `t·cot(πt)`. The factor with the zeros `±1/2` is exact near them, so the value before the last
rounding is within `2^-26` relatively everywhere (`kV_err` in
[`Mathri/Special/Cotpi/F32/Ker.lean`](../Mathri/Special/Cotpi/F32/Ker.lean)), and at `±1/2` it is a zero of the sign
of `t`.

Outside round-to-nearest `mathri_cotpif_p0` without FMA runs `mathri_cotpif_p0_any` (`Mathri/Special/Cotpi/F32/Any.lean`, its value in `AnyVal.lean`), without a change of the mode: within an ulp off the poles and the zeros in every mode, the same special values, no axiom (`Mathri.Special.Cotpi.F32.Any.anyFn_spec`).

## The binary64 program

`mathri_cotpi_p0` (`Mathri/Special/Cotpi/F64/Fn.lean`) is within an ulp off the poles and the zeros, with no axiom
(`Mathri.Special.Cotpi.F64.cFn_spec`):

    2^-60 ≤ |x| < 2^43      -tan(πx + π/2)          the kernel of tanpi, half a period on
    2^43 ≤ |x| < 2^52       the same at x - 2·rint(x/2), which is exact and has the parity of x
    2^-1026 < |x| < 2^-60   1/(πx)
    |x| ≤ 2^-1026           ±∞                      the pole at ±0, or an overflow
    2^52 ≤ |x|              ±∞, NaN                 integers; NaN for infinities and NaN

* `tanpi` ([pi.md](pi.md)) writes `x = K/128 + t` and combines the row `K` of a table of sines and cosines with
  polynomials in `t`. Here the same kernel runs at the row `K + 64`, a quarter turn on, so that the zeros and the poles
  change places and the relative accuracy near them is that of `tanpi`. It shares the tables of `sin` and `sinpi`.
* The tiny `x` divide `1/π`, in two parts, by `x·2^542` and correct the quotient by its exact remainder; the scaling
  by `2^542` afterwards is exact or overflows ([`Mathri/Special/Cotpi/F64/Small.lean`](../Mathri/Special/Cotpi/F64/Small.lean)).

All but the first row are in a cold function. Nearly every binary64 exponent is there, so the SPMD versions with FMA run it as a vector function out of line (`Mathri.Emit.Vec.vecRest`), not lane by lane.

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_cotpi.c` compares with MPFR (`cot(πr)` after the exact reduction of `x` modulo 2) in the four rounding
modes, scalar and SPMD, on random inputs of every magnitude, on the integers and half-integers up to 2000 with their
neighbours, signs included, around every power of two, and on the subnormal inputs, where `1/(πx)` overflows
(`tools/check_ext.py`).
