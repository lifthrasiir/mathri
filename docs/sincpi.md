# `mathri_sincpif_*` and `mathri_sincpi_*`: `sincpi(x) = sin(πx)/(πx)`

The normalized `sinc`. `±0` give `1`, every other integer a zero, `±∞` the limit `+0`, NaN gives NaN. The programs return
`+0` at the nonzero integers, but their theorems promise a zero of either sign.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sincpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincpi.ryzen-9700x.svg" alt="sincpi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sincpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincpi.apple-m4.svg" alt="sincpi on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sincpif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincpif.ryzen-9700x.svg" alt="sincpif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sincpif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sincpif.apple-m4.svg" alt="sincpif on Apple M4" width="49%"></a>
</p>

## The binary32 program

With FMA, `mathri_sincpif_p0` ([`Row.lean`](../Mathri/Special/Sincpi/F32/P0/Row.lean)) is within an ulp on every finite
input in every rounding mode, with no axiom and no rounding-mode guard (`Mathri.Special.Sincpi.F32.P0.Row.rowFn_spec`):

    |x| < 2^-16               1
    2^-16 ≤ |x| < 2^16        round(s(r)/(x·π)), x = K/64 + r exactly, s the row kernel of mathri_sinpif_cr
    |x| ≥ 2^24, infinities    0

* The sine is within `10·2^-53` in any mode ([the row kernels](pif.md#the-row-kernels)) and the quotient within `2^-40`,
  relatively. In round-to-nearest `K` comes from the sum `x + 1.5·2^17` and the conversion rounds; in the other modes `K` comes
  from an instruction that rounds to nearest in every mode, and the quotient is rounded to 24 bits to nearest before
  the conversion.
* The tiny and the large inputs share one arm with a select, as a branch between them would be mispredicted.
* `r = 0` (the integers among them), `2^16 ≤ |x| < 2^24` and NaN go to `mathri_sincpif_p0_any`, below.

Without FMA (`Mathri/Special/Sincpi/F32/Fn.lean`) it is, with no axiom either (`Mathri.Special.Sincpi.F32.spfFn_spec`):

    |x| < 2^-16     1
    otherwise       round(sinpi(X)/(X·π)), X = x in binary64

* Below `2^-16`, `|sincpi x - 1| ≤ (πx)²/5 < 2^-30`.
* `sinpi(X)` is the body of `mathri_sinpi_p0` ([pi.md](pi.md)), called as a C function of its own,
  exact at the integers. The denominator is within `2^-43` relatively, the quotient within `2^-40`, and the one
  rounding to binary32 gives one of the two neighbours (`Mathri.F64.rnd_p0`), subnormal results included.

Outside round-to-nearest, this one runs `mathri_sincpif_p0_any`: the sine in binary64 in the caller's mode, from the FMA-free kernel of `mathri_sinpif_p0`, divided by `πx` and rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Sincpi/F32/P0/Any.lean)).

## `mathri_sincpif_cr` and `mathri_sincpif_in`

With FMA they evaluate the sine by the row kernel of `mathri_sinpif_p0` and `_cr` ([pif.md](pif.md)) on `a = |x|`
(`Mathri/Special/Sincpi/F32/CR/Row.lean`, `Mathri/Special/Sincpi/F32/IN/Row.lean`):

    0 < a < 2^16      kf = a + 1.5·2^17, r = a - (kf - 1.5·2^17), j = bits(kf) mod 128    (binary32)
                      round(ksin(j, r)/(a·π))                                             (binary64)
    2^23 ≤ a ≤ ∞      +0: an integer, or the limit
    otherwise         a cold call of the FMA-free program below

The kernel is within `25·2^-54` of `sin(πa)` relatively, so the quotient is within `2^-49` of `sin(πx)/(πx)`
(`Mathri.Special.Sincpi.F32.CR.quot_close`). `tools/tmd/tmd_sinhcf.c` has decided with MPFR, for each of the
310,378,496 binary32 `x` from `2^-14` up to below `2^23`, whether every value that close rounds as
`sin(πx)/(πx)` does. The axioms `Mathri.TMD.sincpif_tmd` and `sincpif_in_tmd`
(`Mathri/Special/Sincpi/F32/CR/TMD.lean`) state the outcome, with the exceptions listed. Below `2^-14` the
quotient of `_cr` rounds to 1, and at a nonzero integer it is `+0`; `_in` takes the cold call below `2^-14`.

Without FMA both run the binary64 `mathri_sincpi_p0` below on the exact binary64 `x` and round once
(`Mathri/Special/Sincpi/F32/CR/Fn.lean`, `Mathri/Special/Sincpi/F32/IN/Fn.lean`), as for `sinhcf`
([sinhc.md](sinhc.md)): its result is within `2^-52` relatively, inside the margin of the same axioms.

* `_cr`: the listed inputs have been run in the kernel. The FMA-free program subtracts `2^-59` from the binary64 value
  on the word `0x40419d08` alone, without a branch: there the value is exactly between two binary32 numbers, just
  above the function.
* `_in`: the listed inputs are kept as exceptions; `[1⁻, 1]` below `2^-14`, two zeros at the nonzero integers. The
  directed modes of `_cr` take their results from its ends.
* In the directed modes `_in` first tries the quotient in the caller's mode, [without a change of mode](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan)
  (`Mathri/Special/Sincpi/F32/IN/AnyMode.lean`), with no axiom: the sine of the rows with FMA, that of `_p0_any` without.

## The binary64 program

`mathri_sincpi_p0` is within an ulp on every finite input, with no axiom.

With FMA (`Mathri/Special/Sincpi/F64/RowFn.lean`, `Mathri.Special.Sincpi.F64.rowSincFn_spec`), for `a = |x|`:

    a < 2^-27           1
    2^-27 ≤ a < 2^43    x = K/128 + t, exact, |t| ≤ 1/256
                        t = 0 and 128 | K: +0, an integer
                        h + l ≈ sin(Kπ/128 + πt) = sin(πx)
                        d = RN(πx),  d + d' ≈ πx
                        R = RN(1/d), R' = R·((1 - R·d) - R·d')
                        h·R + (h·R' + l·R), two FMAs and a product
    2^43 ≤ a < 2^52     a cold call of the program below, with FMA
    a ≥ 2^52            +0, an integer

* The reduction and the kernel are those of `mathri_sinpi_p0` ([pi.md](pi.md)): `h + l` is within `168·2^-69` relatively.
* `R + R'` is within `2^-90` of `1/(πx)` relatively (`recPi_spec`). It needs `x` alone, so the division runs beside the
  kernel, and only two FMAs follow both.
* The sum is within `2^-58` relatively before its one rounding (`recMul_spec`), which makes the result faithful.

Without FMA (`Mathri/Special/Sincpi/F64/Fn.lean`, `pdFn_spec`), and for the cold call, which differs in the reduced
argument, the pair kernel and the exact products (`Mathri.F64.FmaChoice`):

    a < 2^-27       1
    a ≥ 2^52        +0, an integer
    otherwise       a = 2m + (K + t)/128, exact, |t| ≤ 1/2
                    t = 0 and 128 | K: +0, an integer
                    rh + rl ≈ t·π/128
                    h + l ≈ sin(Kπ/128 + rh + rl) = sin(πa)
                    ((h + l)·(1/π))/a, rounded once

* The reduction is `Mathri.Pi.ppRed`. With FMA, `t·π/128` as a pair is `Mathri.Pi.ppRH`, `ppRL` and the pair kernel
  that of the first stage of `mathri_sin_cr` (`Mathri.Sin.qkKer`); without, they are those of the FMA-free programs
  (`Mathri.Pi.ppnDD`, `Mathri.NoFma.nfCRKP`). The pair is within `41·2^-64` relatively off the integers.
* The product by `1/π`, itself a pair of binary64, keeps the pair within `2^-57` (`Mathri.Special.Sincpi.ipPair_spec`).
* The quotient by `a` is that of `sinc` ([sinc.md](sinc.md), `Mathri.Special.Sinc.dqPair`): within `2^-55` relatively
  before its last addition rounds, half of what a result within an ulp allows.

There is no binary64 `_cr` or `_in`: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_sincpi.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude and at integers (`tools/check_ext.py`).
