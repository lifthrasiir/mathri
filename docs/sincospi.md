# `mathri_sincospif_*` and `mathri_sincospi_*`: `sin(πx)` and `cos(πx)` at once

The result is a struct with the members `sin` and `cos`, as for [`sincos`](sincos.md). Each keeps the promise of the function
alone ([`sinpi`, `cospi`](pi.md), [`sinpif`, `cospif`](pif.md)): at an integer `sin` is a zero with the sign of `x`, at
`n + 1/2` `cos` is `+0`; `±∞` and NaN give NaN in both.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sincospif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincospif.ryzen-9700x.svg" alt="sincospif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sincospif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincospif.apple-m4.svg" alt="sincospif on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sincospi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincospi.ryzen-9700x.svg" alt="sincospi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sincospi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincospi.apple-m4.svg" alt="sincospi on Apple M4" width="49%"></a>
</p>

## The binary64 program

`mathri_sincospi_p0` (`Mathri/Special/Sincospi/F64/P0/Gen.lean`) makes the exact reduction `x = K/128 + t` of
`mathri_sinpi_p0` once and runs its kernel on the rows `K` and `K + 64`. Its results are, bit for bit, those of
`mathri_sinpi_p0` and `mathri_cospi_p0` (`Mathri.Special.Sincospi.scpFn_run`), so that it has their theorems: within an ulp on
every finite input, with no axiom.

## The binary32 program

`mathri_sincospif_p0` (`Mathri/Special/Sincospi/F32/AnyFn.lean`), within an ulp in both with no axiom, in every rounding mode
and without a rounding-mode guard, reduces `x = K/64 + r` exactly for `2^-29 ≤ |x| < 2^16` and sums the cubic of
`mathri_sinpif_p0` on the rows `K` and `K + 32` modulo 128 ([the row kernels](pif.md#the-row-kernels)). In round-to-nearest
`K` comes from the sum `x + 1.5·2^17`; in the other modes from an instruction that rounds to nearest in every mode, and each
value is rounded to 24 bits to nearest before the conversion. Smaller `|x|` (`π·x` and 1) and `|x| ≥ 2^24` (even integers) share
one arm with a select: on inputs of every magnitude a branch between them would be mispredicted. Where `r = 0`, for
`2^16 ≤ |x| < 2^24`, subnormal `x`, infinities and NaN it runs `sinpif` and `cospif` on the whole range; without FMA always
(`Fn.lean`), there with the guard.

There is no `_cr` and no `_in`: call the functions one by one.

## Tests

`tests/ext_sincospi.c` compares both results with MPFR in the four rounding modes, scalar and SPMD, and the exact results at
integers and half-integers bit for bit (`tools/check_ext.py`).
