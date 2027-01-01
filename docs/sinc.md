# `mathri_sincf_*` and `mathri_sinc_*`: `sinc(x) = sin(x)/x`

The unnormalized `sinc` (Mathlib's `Real.sinc`), which is also the spherical Bessel function `j0`. `±0` give `1`,
`±∞` the limit `+0`, NaN gives NaN. It has a zero at every nonzero multiple of `π`, none of which is a
value of either format, so that no finite input gives an exact zero; for a large `|x|` the result may be subnormal or
round to `±0`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sinc"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sinc.ryzen-9700x.svg" alt="sinc on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sinc"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sinc.apple-m4.svg" alt="sinc on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sincf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincf.ryzen-9700x.svg" alt="sincf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sincf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincf.apple-m4.svg" alt="sincf on Apple M4" width="49%"></a>
</p>

## The binary32 program

`mathri_sincf_p0` (`Mathri/Special/Sinc/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sinc.F32.sfFn_spec`):

    |x| < 2^-14     1
    otherwise       round(sin(X)/X), X = x in binary64

* Below `2^-14`, `|sinc x - 1| ≤ x²/5 < 2^-30` (`Mathri.Special.Sinc.sinc_small`).
* `sin(X)` is the body of `mathri_sin_p9` (with FMA, or its FMA-free variant), called as a C function of its
  own: within `2^9` binary64 ulp on every finite input, however large. The quotient is then within `2^-41`
  of `sinc x` relatively, and the one rounding to binary32 gives one of the two neighbours
  (`Mathri.F64.rnd_p0`), subnormal results included.

Outside round-to-nearest, `mathri_sincf_p0` runs `mathri_sincf_p0_any`: `sin x / x` in binary64 in the caller's mode, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Sinc/F32/P0/Any.lean)). With FMA its sine is the row kernel of `sinf` in the caller's mode below `2^20` ([`SinAny.lean`](../Mathri/Special/F32/SinAny.lean)). The value is rounded to 24 bits on its word (`mathri_snapd`) and converted, which is faithful in every mode (`Mathri.F64.snap_faithful`); from `2^20` on, where the result can be subnormal, all of the rounding is made on the words.

## The binary64 program

`mathri_sinc_p0` (`Mathri/Special/Sinc/F64/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sinc.F64.sdFn_spec`). With FMA and without it, the program is the same but for the sine as a pair and
the quotient's residual (`Mathri.F64.FmaChoice`). With `a = |x|`:

    a < 2^-26       1
    a < 2^400       (h + l)/a                               h + l ≈ sin a
    otherwise       ((h + l)/(a·2^-640))·2^-640

* **`sin a` as a pair** (`Mathri.Special.Sin.sinAPC`, `Mathri/Special/Sin/F64/AbsPair.lean`), within `41·2^-64`
  relatively. With FMA: the reductions of `mathri_sin_cr` (Cody–Waite below `2^30`, Payne–Hanek from there on) and
  the kernel of its first stage. Without (`Mathri/Special/Sin/F64/NoFma/AbsPair.lean`, written by
  `tools/gen/trig/gen_sinabspair.py`): the reductions of the FMA-free `mathri_sin_p0` (Cody–Waite below 64, Payne–Hanek
  from there on) and the pair kernel of the FMA-free `mathri_sin_cr`.
* **The quotient** (`Mathri.Special.Sinc.dqPair`): `q = h/d`, the exact residual of `q·d` by an FMA or by Dekker's product, and
  `q + ((h - q·d) + l)/d`. Before its last addition rounds, it is within `2^-55` relatively, half of what a result
  within an ulp allows.
* **The scaling** keeps `q` and the residual in range for a large `a`. The last product by `2^-640` is exact where
  the result is normal; a subnormal result is rounded twice, and still within an ulp
  (`Mathri.Special.Sinc.scale_spec`).

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

Outside round-to-nearest, for `|x| < 2^900`, `_p0` runs the double-double of `sin` in the caller's mode divided by `x`, within an ulp with no axiom ([`Mathri/Special/Sinc/F64/AnyMode/`](../Mathri/Special/Sinc/F64/AnyMode/)). With FMA `1/x` is computed beside the double-double ([`QuotExactM.lean`](../Mathri/Special/F64/QuotExactM.lean)), which takes the reduction of [`tan`](tan.md#directed-rounding-modes).

## Tests

`tests/ext_sinc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude and, in binary64, at the values nearest to random multiples of `π` (`tools/check_ext.py`).
