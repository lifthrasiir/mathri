# `mathri_cos_*`: binary64 cosine

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cos"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cos.ryzen-9700x.svg" alt="cos on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cos"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cos.apple-m4.svg" alt="cos on Apple M4" width="49%"></a>
</p>

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `cos`: [`cos_tmd`](../Mathri/Cos/F64/CR/TMD.lean#L43)

## Programs

`mathri_cos_*` run the reduction and the kernel of the `mathri_sin_*` of the same accuracy, with the kernel at the table entry `k + 64` (`cos x = sin(x + π/2)`). With FMA the `pN` run the short program of [`mathri_sin_pN`](sin.md#the-pn-programs) for `2^-27 ≤ |x| < 2^20`, and their former programs (`mathri_cos_p0_full` and so on) elsewhere. They return 1 below 2<sup>-27</sup>. The C calls the same kernel function for both.

`mathri_cos_cr` does the same with both stages of `mathri_sin_cr` ([sin.md](sin.md#the-first-stage-of-cr)): the first on `2^-27 ≤ |x| < 2^30`, the second in the work version `mathri_cos_cr_dd`. Its accurate path is that of `mathri_sin_cr` at the entry `j + 64`.

On the M4 their timings are within 10% of those of `mathri_sin_*`. On a Zen 5 all are within a few percent.

Against MPFR, on 1.12 million inputs in each of nine classes, the largest errors of the `pN` with FMA are 0.771, 1.72, 64.1 and 1.2·10<sup>7</sup> ulps. The times of the new programs of `pN` and `in` with FMA are on a cloud virtual machine with an Intel Xeon at 2.3 GHz (AVX-512; clang 18, `-O3 -march=native`), in ticks of the time stamp counter, latency / throughput per element, before and now, the two alternating in one process, the minimum of their runs (the M4 timings above are those of the former programs). For `|x| ≤ π/2`:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_cos_p0` | 30.6 / 9.23 → 29.0 / 6.86 | 38.5 / 8.17 → 33.0 / 6.51 | 46.5 / 4.56 → 40.7 / 3.65 | 59.4 / 3.26 → 49.4 / 2.61 |
| `mathri_cos_p2` | 34.2 / 8.08 → 27.0 / 6.15 | 37.3 / 7.67 → 27.1 / 5.18 | 41.0 / 4.26 → 33.1 / 2.98 | 49.7 / 3.01 → 39.9 / 2.18 |
| `mathri_cos_p9` | 30.5 / 6.91 → 24.2 / 5.83 | 31.8 / 5.91 → 24.5 / 4.32 | 37.0 / 3.35 → 29.9 / 2.59 | 46.5 / 2.33 → 36.2 / 1.87 |
| `mathri_cos_p26` | 30.2 / 5.71 → 20.4 / 4.83 | 30.9 / 4.98 → 21.8 / 4.00 | 32.9 / 2.85 → 29.8 / 2.37 | 40.8 / 2.08 → 37.5 / 1.71 |
| `mathri_cos_in` | 59.2 / 30.65 → 36.8 / 13.92 | 66.1 / 20.74 → 43.5 / 11.10 | 77.0 / 12.45 → 52.4 / 6.34 | 107.6 / 9.31 → 73.7 / 4.82 |

Up to `|x| = 2^20` the times are the same.

The proofs (`Mathri/Cos/`) reuse those of the kernels. The new part is the bound `|cos x| ≥ 2^-61` for every finite double: no double is within 17·2<sup>-65</sup> (≈ 2<sup>-60.9</sup>) of an odd multiple of π/2 (`Mathri/F64/PiDistHCert.lean`).

## Correct rounding

`mathri_cos_cr` rests on `Mathri.TMD.cos_tmd` in [`Mathri/Cos/F64/CR/TMD.lean`](../Mathri/Cos/F64/CR/TMD.lean). It states that no `cos x`, for finite `|x| ≥ 2^-27`, is within `2^-120·|cos x|` of a rounding boundary. The statement is taken from CORE-MATH's list for `cos`, audited by [`tools/tmd/tmd_cos.c`](../tools/tmd/tmd_cos.c), with about 4 bits of margin.

## Interval version

`mathri_cos_in` (`Mathri/Cos/F64/IN/`, theorem `Mathri.Cos.F64.IN.Gen.certified`) is `mathri_sin_in`'s program for `cos` ([sin.md](sin.md#interval-version), `CosSpec64In`): the kernel of `sin_in` at the table entry `k + 64`, and the accurate path of `mathri_cos_cr` truncated, behind [the same first stage](sin.md#the-first-stage-of-in) with FMA ([`Quick.lean`](../Mathri/Cos/F64/IN/Quick.lean)). Below 2<sup>-27</sup>, `cos x` lies strictly between `1 - 2^-53` and `1`, which are the ends; `±0` gives `[1, 1]`.

Its axiom `Mathri.TMD.cos_in_tmd` ([`Mathri/Cos/F64/IN/TMD.lean`](../Mathri/Cos/F64/IN/TMD.lean), `tools/tmd/tmd_cos.c in`) holds for `|x| ≥ 2^-27` with the bound 2<sup>-124</sup>·|cos x| except at 9 inputs, which the cold accurate path (`c64_cos_in_accurate`) checks first. Off them the closest is `0x1.6ac5b262ca1ffp+851`, at 2<sup>-118.78</sup>·|cos x|.

## Directed rounding modes

As for `sin` ([sin.md](sin.md#directed-rounding-modes)), with the table row `k + 64`: with FMA a program of the caller's mode on every finite `x` ([`Mathri/Cos/F64/AnyMode/`](../Mathri/Cos/F64/AnyMode/)), faithful for `p0`, within 4 ulps for the other `pN`, with a rounding test for `cr`, and with its own test and a second kernel for `_in`. Below 2<sup>-27</sup> the `pN` return 1, and `cr` steps down from it as the mode rounds. What the test of `cr` does not decide takes the end of `mathri_cos_in` that the mode selects (`Mathri.Dir64.isRound`).

Without FMA, as for `sin` too: the `pN`, `cr`'s first test and `_in` run in the caller's mode on every finite `x` ([`Mathri/Cos/F64/AnyMode/`](../Mathri/Cos/F64/AnyMode/), kernels in [`Mathri/Sin/F64/AnyMode/NoFma/`](../Mathri/Sin/F64/AnyMode/NoFma/)), with the same bound 336·2<sup>-69</sup>.

## Without FMA

`mathri_cos_in` has the stages of [`mathri_sin_in` without FMA](sin.md#without-fma) at the entry `k + 64`, from 2<sup>-27</sup> up ([`Mathri/Cos/F64/IN/NoFma/Fn.lean`](../Mathri/Cos/F64/IN/NoFma/Fn.lean)). In its setting, before and now (the M4 timings above are those of the former program):

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_cos_in` | 116.7 / 83.16 → 46.0 / 24.48 | 162.3 / 68.32 → 57.1 / 19.05 | 248.0 / 54.64 → 79.6 / 13.73 | 449.7 / 52.04 → 139.1 / 13.73 |


The FMA-free programs of [`mathri_sin_*`](sin.md) run at the entry `k + 64`. For `mathri_cos_cr` the accurate path takes over below 2<sup>-26</sup>. The graphs of [Timings](#timings) link to their timings.

`mathri_cos_p0`, `p2`, `p9` and `p26` run the programs of [`mathri_sin_pN` without FMA](sin.md#pn-without-fma) ([`Mathri/Cos/F64/NoFma/Short.lean`](../Mathri/Cos/F64/NoFma/Short.lean), theorems `Mathri.Cos.F64.P0.NoFma.certified` and so on), the short ones from 2<sup>-27</sup> up, with `1` below; `mathri_cos_cr` the reductions of the whole programs (`nfCosFastC`), and is correctly rounded on 3.2 million inputs per class against MPFR. The largest errors of the `pN`, tested as there, are 0.679, 2.18, 64.4 and 1.2·10<sup>7</sup> ulps. In the setting of that section, before and now, for `|x| ≤ π/2`:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_cos_p0` | 32.5 / 13.34 → 29.5 / 11.10 | 36.3 / 10.11 → 34.3 / 8.91 | 43.2 / 5.43 → 42.1 / 4.78 | 67.7 / 4.00 → 63.2 / 3.50 |
| `mathri_cos_p2` | 33.8 / 10.09 → 28.7 / 7.90 | 36.0 / 8.76 → 30.3 / 6.56 | 39.1 / 4.70 → 33.7 / 3.51 | 61.7 / 3.43 → 48.8 / 2.51 |
| `mathri_cos_p9` | 28.7 / 7.48 → 26.7 / 7.03 | 30.4 / 6.20 → 26.9 / 5.40 | 35.8 / 3.32 → 30.6 / 3.00 | 46.5 / 2.36 → 40.5 / 2.11 |
| `mathri_cos_p26` | 25.9 / 6.14 → 24.5 / 5.96 | 28.0 / 5.56 → 24.9 / 4.84 | 32.7 / 3.09 → 30.3 / 2.74 | 43.2 / 2.18 → 38.7 / 1.95 |

`cr` without FMA, before and now, measured as in [sin.md](sin.md#pn-without-fma), in ns (with FMA in that session: 16.1 / 9.82):

| Function | without FMA, before | without FMA, now |
|---|---|---|
| `mathri_cos_cr` | 45.2 / 35.2* | 31.3 / 25.7 |
| `mathri_cos_cr_x8` | 211.3 / 26.0 | 186.6 / 22.6 |

