# `mathri_sincosf_*` and `mathri_sincos_*`: `sin(x)` and `cos(x)` at once

    mathri_f64_sincos r = mathri_sincos_p0(x);      /* r.sin, r.cos */

The result is a struct, `mathri_f32_sincos` or `mathri_f64_sincos` with the members `sin` and `cos`, returned in registers;
the SPMD versions return one of two vectors (`mathri_f64x4_sincos`). Each member keeps the promise of the function alone:
[`sin`](sin.md), [`cos`](cos.md), [`sinf`](sinf.md), [`cosf`](cosf.md). `±0` give `(±0, 1)`; `±∞` and NaN give NaN in both.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sincosf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincosf.ryzen-9700x.svg" alt="sincosf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sincosf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincosf.apple-m4.svg" alt="sincosf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sincos"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincos.ryzen-9700x.svg" alt="sincos on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sincos"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincos.apple-m4.svg" alt="sincos on Apple M4" width="49%"></a>
</p>

## The binary64 program

`mathri_sincos_p0` (`Mathri/Sin/F64/P0/SinCos`, registered in `Mathri/Special/Sincos`) is within an ulp in both results on every finite input, with no axiom. For
`2^-26 ≤ |x| < 2^20` (`2^11` without FMA) it is `mathri_sin_p0` up to its last sum: one reduction `x = kπ/128 + r`, one row
`(s, c) = (sin, cos)(kπ/128)` of the table in double-double, one polynomial for `sin r - r` and one for `cos r - 1`. Then

    sin x = s + (c·r + small terms)
    cos x = c + (-s·r + small terms)

The second is the first a quarter turn on, where `(s, c)` becomes `(c, -s)`, and so is its proof
(`Mathri.Special.Sincos.row_turn`): the theorem on a row says nothing of which row it is. With FMA any other input goes to one
program of both results (`Mathri.Sin.ahSinCosFn` in `Mathri/Sin/F64/AnyMode/SinCos`), with one reduction, Cody–Waite below
`2^29` and Payne–Hanek above, and one pair of polynomials. Without FMA it goes to the whole programs behind
`mathri_sin_p0` and `mathri_cos_p0`, one after the other.

In the directed modes, with FMA, it runs another program in the caller's mode, without a change of it
(`Mathri/Sin/F64/AnyMode/SinCos`, registered as `Entries.altIns`): on every finite `x` the reduction and the polynomials that
[`sin`](sin.md#directed-rounding-modes) has there, and its last sums twice, on the row `(s, c)` and on `(c, -s)`, each made
faithful by `fixDD`. Without FMA the directed modes change the mode.

## The binary32 program

`mathri_sincosf_p0` (`Mathri/Special/Sincos/F32`) is within an ulp in both, with no axiom. For `2^-12 ≤ |x| < 2^20` it makes
the reduction of `mathri_sinf_p0` once, in binary64, and sums its cubic on two rows of the table: `j` for the sine and
`j + 32` modulo 128, a quarter turn on, for the cosine. Any other input goes to one program for both results
([`Far.lean`](../Mathri/Special/Sincos/F32/Far.lean)), with one Payne–Hanek reduction and the kernel of
`mathri_sinf_p0_any` at the two indices: its results are those of `mathri_sinf_p0_any` and `mathri_cosf_p0_any`
(`Mathri.Special.Sincos.farFn_runM`), so there is no proof of its error. Without FMA the two programs that
`mathri_sinf_p0` and `mathri_cosf_p0` run there are called one after the other.

With FMA `mathri_sincosf_p0` and its SPMD versions change no rounding mode. In the directed modes, for
`2^-12 ≤ |x| < 2^20`, they run the [row kernel of `sinf` in the caller's mode](sinf.md#the-row-kernel-in-the-directed-modes)
on the two rows, and round by `mathri_snapd` and the conversion, which is faithful in every mode
(`Mathri.F64.snap_faithful`). Other inputs go to the same program for both results, with its last rounding on the words. The theorem is
`Mathri.Special.Sincos.F32.P0.Gen.spec` ([`Any.lean`](../Mathri/Special/Sincos/F32/Any.lean)), with no axiom. Without FMA
a call in a directed mode changes the mode.

There is no `_cr` and no `_in`: call the functions one by one.

## Tests

`tests/ext_sincos.c` compares both results with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`).
