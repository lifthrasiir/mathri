# `mathri_cosm1f_*` and `mathri_cosm1_*`: `cosm1(x) = cos(x) - 1`

`cos x - 1 = -2·sin²(x/2)`, in `[-2, 0]`, accurate relatively however small `x` is (`-x²/2` near `0`), where the
subtraction of a computed `cos x` would lose every bit. `±0` give `+0`, as `cos x - 1` does; `±∞` and NaN give NaN. A
nonzero `x` whose `x²/2` is below the least subnormal may give a zero.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cosm1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cosm1.ryzen-9700x.svg" alt="cosm1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cosm1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cosm1.apple-m4.svg" alt="cosm1 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cosm1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cosm1f.ryzen-9700x.svg" alt="cosm1f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cosm1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cosm1f.apple-m4.svg" alt="cosm1f on Apple M4" width="49%"></a>
</p>

## The binary32 program

`mathri_cosm1f_p0` (`Mathri/Special/Cosm1/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Cosm1.F32.cfFn_spec`):

    |x| < 2^-75     +0                                      x²/2 is below 2^-151
    otherwise       S = sin(X/2), X = x in binary64         X/2 is exact
                    round((-2·S)·S)

`sin` is the body of `mathri_sin_p9` (with FMA, or its FMA-free variant), called as a C function of its own: within
`2^9` binary64 ulp on every finite input, however large. The product is then within `2^-38` relatively, and the
one rounding to binary32 gives one of the two neighbours (`Mathri.F64.rnd_p0`), subnormal results included.

Outside round-to-nearest, `mathri_cosm1f_p0` runs `mathri_cosm1f_p0_any`: `-2 sin²(x/2)` in binary64 in the caller's mode (`-x²/2` for tiny `x`), within an ulp in every mode with no axiom ([`Mathri/Special/Cosm1/F32/P0/Any.lean`](../Mathri/Special/Cosm1/F32/P0/Any.lean)). With FMA its sine is the row kernel of `sinf` in the caller's mode below `2^20` ([`SinAny.lean`](../Mathri/Special/F32/SinAny.lean)). The value is rounded to 24 bits on its word (`mathri_snapd`) and converted, which is faithful in every mode (`Mathri.F64.snap_faithful`); for tiny `x`, where the result can be subnormal, all of the rounding is made on the words.

## The binary64 program

`mathri_cosm1_p0` (`Mathri/Special/Cosm1/F64/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Cosm1.F64.cdFn_spec`). With FMA and without it, the program is the same but for the sine as a pair and
the exact product (`Mathri.F64.FmaChoice`):

    x = ±0          +0
    |x| < 2^-26     (-x/2)·x                                -x/2 is exact, or everything underflows
    otherwise       h + l ≈ sin(|x|/2)
                    w = -2h, p = w·h, e = w·h - p           the product by an FMA or Dekker's, exact
                    p + (e + 2l·(w - l))

* Below `2^-26`, `cos x - 1` is within `2^-55` relatively of `-x²/2` (`Mathri.Special.Cosm1.cosm1_small`).
* The pair `h + l` is `Mathri.Special.Sin.sinAPC`, within `41·2^-64` relatively, as for `sinc` ([sinc.md](sinc.md)).
* `-2(h + l)² = w·h + 2l·(w - l)`, so that the last sum is within `2^-55` relatively before it rounds, half of what a
  result within an ulp allows (`Mathri.Special.Cosm1.sqPair_spec`).

With FMA the SPMD versions are a program of their own, `mathri_cosm1_p0_spmd`
(`Mathri.Special.Cosm1.F64.P0.GenSpmd.certified`, [`Wide.lean`](../Mathri/Special/Cosm1/F64/Wide.lean)): the same, with the
pair of `sin` in the directed modes (`Mathri.Sin.anWHL`, within `336·2^-69`) for `sin(|x|/2)`, whose
[Payne–Hanek reduction is in binary64](sin.md#paynehanek-in-binary64).

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_cosm1.c` compares with MPFR (`cos x - 1` with the cancelled bits added to the precision) in the four
rounding modes, scalar and SPMD, on random inputs of every magnitude (`tools/check_ext.py`).
