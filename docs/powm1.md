# `mathri_powm1f_*` and `mathri_powm1_*`: `powm1(x, y) = x^y - 1`

Accurate relatively also where `x^y` is near 1, for `y·log x` near 0, where `pow(x, y) - 1` loses its bits. The
domain is `pow`'s: finite `x > 0`, or finite `x < 0` with `y` an integer. Every other input gives what C's `pow`
gives there, less 1:

* `powm1(x, ±0) = 0` and `powm1(1, y) = 0` for every `x`, `y`, NaN included;
* `powm1(±0, y) = -1` for `y > 0`, an infinity for `y < 0`;
* `powm1(x, y)` is NaN for `x < 0` and a finite `y` not an integer.

An overflow gives an infinity. The sign of a zero result is not specified: `powm1f` may return `-0`.

Boost.Math, SciPy (`scipy.special.powm1`) and pxfm have it by the same name.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#powm1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/powm1f.ryzen-9700x.svg" alt="powm1f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#powm1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/powm1f.apple-m4.svg" alt="powm1f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#powm1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/powm1.ryzen-9700x.svg" alt="powm1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#powm1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/powm1.apple-m4.svg" alt="powm1 on Apple M4" width="49%"></a>
</p>

## `mathri_powm1f_p0`

Within an ulp (`Mathri.Special.Powm1.F32.powm1Fn_spec`), with FMA and without, with no axiom, in binary64:

    x > 0                     RN32(expm1(y·log x))
    x < 0, y even             RN32(expm1(y·log|x|))
    x < 0, y odd              RN32(-2 - expm1(y·log|x|))

* `log` and `expm1` are the bodies of `mathri_log_p3` and `mathri_expm1_p9`. An error `δ` of the exponent `t`,
  relatively, moves `e^t - 1` by about `(1 + |t|)·δ` (`expm1_arg`); in binary32's range that is below `2^17` ulp of
  binary64 in all, against the `2^29` of a binary32 ulp.
* `x ≤ 0`, `y = 0`, the infinities and NaNs are out of line.

Outside round-to-nearest, `mathri_powm1f_p0` runs `mathri_powm1f_p0_any`: `e^T - 1`, `T = y·log|x|`, from `exp`'s table of every mode, in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Powm1/F32/P0/Any.lean)).

## `mathri_powm1_p0`

Within an ulp (`Mathri.Special.Powm1.F64.powm1Fn_spec`), with FMA and without, with no axiom
(`Mathri/Special/Powm1/F64/Fn.lean`). As in `pow`,

    hn + ln ≈ log2|x|                                       `log2`'s kernel
    th + tl ≈ y·(hn + ln)

and the size of `th` decides, for `D = -1`, or `D = +1` where `x < 0` and `y` is odd (the result is then negated):

    1/8 ≤ |th| < 64           2^ie·((k + D·2^-ie) + fl),    2^(th + tl) ≈ 2^ie·(k + fl) by `exp2`'s kernel
    2^-30 ≤ |th| < 1/8        p + (q + p·(p/2 + …))
    |th| < 2^-30              y·(g + (d + g·(y·g/2)))
    |th| ≥ 64, |y| ≥ 2^64     the core of `pow`, plus D

* **The middle** (`F64/Mid.lean`): `k + D·2^-ie` is a 2Sum, exact. From `|th| = 1/8` on the sum cancels at most four
  bits, which the kernel has to spare. `D = +1` takes this path for every `|th| < 64`.
* **Near 0** (`F64/Near.lean`): `p + q ≈ (th + tl)·log 2` within `2^-59·|p|`, then the Taylor series of
  `e^t - 1`, its coefficients rounded to binary64 (`tools/gen/pow/gen_powm1.py`). Everything after `p` is below `p/16`, and
  the sum rounds a value within half an ulp of the result (`near_spec`, with the rounding-error checker
  `Mathri.IR.SL`).
* **Tiny exponents** (`F64/Tiny.lean`), out of line: `g + d ≈ log|x|` within `2^-63`. `e^(y·log|x|) - 1` is `y` times
  the bracket within `2^-61`, also where the result is subnormal: the product is formed with `y` scaled.
* **Far from 0** (`F64/Far.lean`), out of line: above `2^63` the 1 moves the logarithm by less than `2^-60`, so `pow`'s
  core is as close to `x^y ± 1` as to `x^y` (`mag_add`); below `2^-63` the sum rounds within an ulp.

It uses the tables of `mathri_log2_p0` (3 KB) and of `exp2` (2 KB).

With FMA, `powm1EFn` ([`EndsFn.lean`](../Mathri/Special/Powm1/F64/EndsFn.lean), `powm1EFn_spec`, no axiom) runs in front of that program,
which then takes `64 ≤ |th| < 1100`, `|y| ≥ 2^1012`, and `x < 0` with `|y| < 2^53`. The middle and the values near 0 are as above;
the two ends, which nearly all pairs of any magnitudes take, are one path without a branch:

    |th| < 2^-30              y·(g + (d + G·(y·G/2)))    for g + d = (h + l)·log 2, `h + l` the kernel's pair before its sum `hn`
                              is taken, and `G = hn·log 2` rounded; `y` scaled by 2^600, and the product back
    |th| ≥ 1100               +∞ or -1, by the signs of `y` and `h`

Outside round-to-nearest, with FMA, it first tries `mathri_powm1_p0_any` in the caller's mode, which returns a result within an ulp or
NaN (`Mathri.Special.Powm1.F64.Any.anyFn_spec`, no axiom; [`AnyFn.lean`](../Mathri/Special/Powm1/F64/AnyFn.lean)), from the logarithm
and the exponential of every mode of `pow`. With `th + tl ≈ y·log2|x|`:

    1/16 ≤ |th| < 896         (h + l) - 1,    h + l ≈ 2^(th + tl)
    2^-57 ≤ |th| < 1/16       e^(yh + yl) - 1 by the polynomial of `expm1` of every mode,    yh + yl ≈ (th + tl)·log 2
    2^-1020 ≤ |th| < 2^-57    y·log|x| as a double-double, `y` scaled by 2^600
    |th| ≥ 1100               +∞ or -1

each rounded by `fixDD`. The last two are one path without a branch, as which of them a pair of any magnitudes takes cannot be
predicted. NaN, for the program above to take over, where the result is or can be subnormal or near the overflow, for `|x| = 1`, a
subnormal `x` or `y`, `|y| ≥ 2^1012`, and `x < 0` with `|y| < 2^53`.

There is no `_cr`: the hardest cases of the `2^64` and `2^128` pairs are not known.

## Tests

`tests/ext_powm1.c` compares with MPFR (`expm1(y·log|x|)`, or `-(exp(y·log|x|) + 1)`) in the four rounding modes:
random pairs of every magnitude; exponents `y·log2 x` drawn at will, among them the borders of the paths, tiny ones
and those near overflow; `x` next to 1 with `y` up to the largest and down to the least; negative `x` with odd, even
and fractional `y`; and the special values against C's `pow` less 1 (`tools/check_ext.py`).
