# `mathri_sincosf_*` and `mathri_sincos_*`: `sin(x)` and `cos(x)` at once

    mathri_f64_sincos r = mathri_sincos_p0(x);      /* r.sin, r.cos */

The result is a struct, `mathri_f32_sincos` or `mathri_f64_sincos` with the members `sin` and `cos`, returned in registers;
the SPMD versions return one of two vectors (`mathri_f64x4_sincos`). Each member keeps the promise of the function alone:
[`sin`](sin.md), [`cos`](cos.md), [`sinf`](sinf.md), [`cosf`](cosf.md). `mathri_sincos_cr` and `mathri_sincosf_cr` round both
correctly in the caller's rounding mode. `±0` give `(±0, 1)`; `±∞` and NaN give NaN in both.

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

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)) is what the functions of one
result assume; there is no axiom of its own:

* `sincosf`: [`sinf_tmd`, `sinf_cell`](sinf.md#axioms), [`cosf_tmd`, `cosf_cell`](cosf.md#axioms);
* `sincos`: [`sin_tmd`](sin.md#axioms), [`cos_tmd`](cos.md#axioms) and, for the directed modes, `sin_in_tmd` and `cos_in_tmd`.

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

## Correct rounding

Neither program changes the rounding mode: each is proved in every mode (`Mathri.CRModeIn`, listed in
`Mathri.Registry.crModesIn`). So are the FMA-free ones. The printer refuses a `_cr` of two results without such a proof,
since a guard that changes the mode would round to nearest.

**`mathri_sincos_cr`** ([`Mathri/Special/Sincos/F64/CR`](../Mathri/Special/Sincos/F64/CR)). In round-to-nearest, for
`2^-26 ≤ |x| < 2^30`, it runs the first stages of `mathri_sin_cr` and `mathri_cos_cr` on one reduction, each with its own
rounding test and its own second stage, called cold: the results are theirs (`quickIR_eval` in
[`Quick.lean`](../Mathri/Special/Sincos/F64/CR/Quick.lean)), so there is no proof of its error. Any other input, and every
other mode, takes a program of all modes ([`Fn.lean`](../Mathri/Special/Sincos/F64/CR/Fn.lean)): the reduction and the two
double-double kernels of the directed `mathri_sincos_p0`, and for each result the test that `h + l` moved down and up by
more than its error rounds to one double. That test holds whatever the mode is (`bnd_spec`). Where it fails,
on one input in 100 for each function, a second kernel of every mode takes over, on the same table
([`Mid.lean`](../Mathri/Sin/F64/AnyMode/Mid.lean)): it also keeps `-s·r²/2` as an exact sum of two doubles, which brings the
error from 2<sup>-60.5</sup> to 2<sup>-62.9</sup> of the value (`midRow_near`), and has the same test. Only where that
fails too does the program ask for the mode: to nearest it calls the second stage of the function, else the interval
version, of whose two ends it takes the one of the mode ([`Slow.lean`](../Mathri/Special/Sincos/F64/CR/Slow.lean)). Without FMA the program
of all modes, on the FMA-free reduction and kernel ([`NoFma.lean`](../Mathri/Special/Sincos/F64/CR/NoFma.lean)), is the whole.

**`mathri_sincosf_cr`** ([`Mathri/Special/Sincos/F32/CR`](../Mathri/Special/Sincos/F32/CR)). For `2^-12 ≤ |x| < 2^20` it runs
the [row kernel of `mathri_sinf_cr`](sinf.md#the-row-kernel-in-the-directed-modes), eight coefficients a row, on rows `j` and
`j + 32` after one reduction. To nearest that is the reduction of `mathri_sinf_p0`
([`RowRn.lean`](../Mathri/Special/Sincos/F32/CR/RowRn.lean)): the value is within 2<sup>-48</sup> of the function, so it
rounds correctly wherever `sinf_cell` or `cosf_cell` does not list the input, and where they do evaluation shows that it does
([`RowCert.lean`](../Mathri/Special/Sincos/F32/CR/RowCert.lean)); no input is an exception. In the other modes it is that of
`mathri_sinf_cr` and `mathri_cosf_cr`, with their exceptions behind perfect hashes. Other inputs, and every input without
FMA, go to [`Full.lean`](../Mathri/Special/Sincos/F32/CR/Full.lean): one Cody–Waite or Payne–Hanek reduction, and after it
to nearest the kernel of the FMA-free `mathri_sinf_cr` at two indices, in the other modes the CellPoly tails of the two
functions, each with its exceptions. The SPMD versions with FMA (`laneFn` in
[`Fn.lean`](../Mathri/Special/Sincos/F32/CR/Fn.lean)) have one path for every input. To nearest it is that one, as a row is
eight words for each lane and result to fetch, the entry of the other table two. In the other modes it is the
row kernel at two rows, after the Cody–Waite reduction below `2^20` and a Payne–Hanek one above
([`Lane.lean`](../Mathri/Special/Sincos/F32/CR/Lane.lean)). Where a listed cell leaves the rounding open, evaluation shows
that it is right ([`LaneCert`](../Mathri/Special/Sincos/F32/CR/LaneCert)).

There is no `_in`: call the functions one by one.

## Tests

`tests/ext_sincos.c` compares both results with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`).
Both `_cr` were also compared with the functions of one result in those modes, with and without FMA: `sincosf` on all
2<sup>32</sup> inputs, `sincos` on random ones.
