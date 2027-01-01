# `mathri_cot_*`, `mathri_csc_*`, `mathri_sec_*`: binary64 `cot`, `csc`, `sec`

`mathri_cot_p0`, `mathri_csc_p0` and `mathri_sec_p0` are within one ulp of `cos(x)/sin(x)`, `1/sin(x)` and `1/cos(x)` at every finite binary64, with no axiom. `cot` and `csc` give ±∞ at ±0 (division by zero) and where the result overflows, `0 < |x| ≤ 2^-1024`; `sec(±0) = 1`; NaN and ±∞ give NaN. The hardest cases of these functions in binary64 are not known, so there is no `_cr` and no `_in`. The binary32 functions are in [cotf.md](cotf.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cot"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cot.ryzen-9700x.svg" alt="cot on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cot"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cot.apple-m4.svg" alt="cot on Apple M4" width="49%"></a>
</p>

## The program

The three share one program (`Mathri/Special/Cot/F64/P0`), with FMA and without:

    |x| ≤ 2^-1024      ±∞                                       (cot, csc)
    |x| < 2^-27        1/x (cot, csc), 1 (sec)
    |x| < B            Cody–Waite, then the kernel
    otherwise          Payne–Hanek on |x|, then the kernel, negated for x < 0 where the function is odd

With FMA, `B = 2^30`: the reductions are those of [`mathri_sin_p0`](sin.md), and the kernel takes `sin x` and `cos x` as double-doubles from the first stage of `mathri_sin_cr` (`trig64_quick`). Without FMA, `B = 64`: the reductions and the pair kernel are those of the FMA-free [`mathri_tan_p0`](tan.md). Both pair kernels are within `41·2^-64` relatively. The numerator (`cos x`, or 1) and the denominator are divided as double-doubles, the remainders by FMA (`Mathri.Special.Cot.quotF`) or by split products (`Mathri.Tan.nfTanQ`), which is within `2^-56` of the function, and the last addition rounds once.

Below `2^-27`, `|1/x - f(x)| ≤ 2^-55·|1/x|` for `cot` and `csc`: less than half an ulp, so `RN(1/x)` is within one.

With FMA the SPMD versions of `cot` are a program of their own, `mathri_cot_p0_spmd` (theorem `Mathri.Special.Cot.F64.P0.GenSpmd.certified`, [`Wide.lean`](../Mathri/Special/Cot/F64/P0/Wide.lean)): `cot x = -tan(x + π/2)`, so from `2^-27` up it is the reduction and the kernel of [`tan` in the directed modes](tan.md#directed-rounding-modes), 64 rows on, with one rounding at the end and [Payne–Hanek in binary64](sin.md#paynehanek-in-binary64). The largest error in 1.28 million results against MPFR is 0.583 ulp. Any other input goes to the program above.

## Tests

`tests/ext_cot.c`, `tests/ext_csc.c` and `tests/ext_sec.c` compare the public names with MPFR (`tools/check_ext.py`).
