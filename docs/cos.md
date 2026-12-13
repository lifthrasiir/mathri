# `mathri_cos_*`: binary64 cosine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `cos` | 15.9 / 4.5 |
| `mathri_cos_cr` | 16.6 / 5.4 |
| `mathri_cos_cr_x2` | 20.6 / 4.7 |
| `mathri_cos_cr_x4` | 30.5 / 4.4 |
| `mathri_cos_cr_x8` | 42.6 / 4.5 |
| `mathri_cos_p0` | 10.8 / 2.9 |
| `mathri_cos_p0_x2` | 15.2 / 2.3 |
| `mathri_cos_p0_x4` | 21.5 / 2.3 |
| `mathri_cos_p0_x8` | 27.6 / 2.3 |
| `mathri_cos_p2` | 10.4 / 2.4 |
| `mathri_cos_p2_x2` | 13.0 / 2.0 |
| `mathri_cos_p2_x4` | 20.0 / 2.1 |
| `mathri_cos_p2_x8` | 25.4 / 2.1 |
| `mathri_cos_p9` | 9.5 / 2.2 |
| `mathri_cos_p9_x2` | 12.2 / 1.6 |
| `mathri_cos_p9_x4` | 18.1 / 1.6 |
| `mathri_cos_p9_x8` | 23.0 / 1.7 |
| `mathri_cos_p26` | 9.0 / 2.0 |
| `mathri_cos_p26_x2` | 11.2 / 1.4 |
| `mathri_cos_p26_x4` | 16.9 / 1.4 |
| `mathri_cos_p26_x8` | 20.0 / 1.5 |

## Programs

`mathri_cos_*` run the reduction and the kernel of the `mathri_sin_*` of the same accuracy, with the kernel at the table entry `k + 64` (`cos x = sin(x + π/2)`). They return 1 below 2<sup>-27</sup>. The C calls the same kernel function for both.

`mathri_cos_cr` does the same with the kernel of `mathri_sin_cr`. Its accurate path is that of `mathri_sin_cr` at the entry `j + 64`.

On the M4 their timings are within 10% of those of `mathri_sin_*`, except the scalar throughput of `p0`, about 30% slower. On a Zen 5 all are within a few percent.

The proofs (`Mathri/Cos/`) reuse those of the kernels. The new part is the bound `|cos x| ≥ 2^-61` for every finite double: no double is within 17·2<sup>-65</sup> (≈ 2<sup>-60.9</sup>) of an odd multiple of π/2 (`Mathri/F64/PiDistHCert.lean`).

## Correct rounding

`mathri_cos_cr` rests on `Mathri.TMD.cos_tmd` in [`Mathri/Cos/F64/CR/TMD.lean`](../Mathri/Cos/F64/CR/TMD.lean). It states that no `cos x`, for finite `|x| ≥ 2^-27`, is within `2^-120·|cos x|` of a rounding boundary. The statement is taken from CORE-MATH's list for `cos`, audited by [`tools/tmd_cos.c`](../tools/tmd_cos.c), with about 4 bits of margin.

## Interval version

`mathri_cos_in` (`Mathri/Cos/F64/IN/`, theorem `Mathri.Cos.F64.IN.Gen.certified`) is `mathri_sin_in`'s program for `cos` ([sin.md](sin.md#interval-version), `CosSpec64In`): the kernel of `sin_in` at the table entry `k + 64`, and the accurate path of `mathri_cos_cr` truncated. Below 2<sup>-27</sup>, `cos x` lies strictly between `1 - 2^-53` and `1`, which are the ends; `±0` gives `[1, 1]`.

Its axiom `Mathri.TMD.cos_in_tmd` ([`Mathri/Cos/F64/IN/TMD.lean`](../Mathri/Cos/F64/IN/TMD.lean), `tools/tmd_cos.c in`) holds for `|x| ≥ 2^-27` with the bound 2<sup>-124</sup>·|cos x| except at 9 inputs, which the cold accurate path (`c64_cos_in_accurate`) checks first. Off them the closest is `0x1.6ac5b262ca1ffp+851`, at 2<sup>-118.78</sup>·|cos x|.

## Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_cos_cr` and its SPMD versions return the end of `mathri_cos_in` that the mode selects (`Mathri.Dir64.isRound`), as `mathri_sin_cr` does ([sin.md](sin.md#directed-rounding-modes)).

On an AMD Zen 5 (x86-64, AVX-512), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD | RZ |
|---|---|---|---|
| `mathri_cos_cr` | 13.2 / 6.9 | 28.0 / 28.0 | 28.2 / 27.8 |
| `mathri_cos_cr_x8` | 33.5 / 3.0 | 76.8 / 8.1 | 79.8 / 8.1 |
| `mathri_cos_in` | 19.5 / 7.8 | 22.8 / 19.8 | 22.8 / 19.8 |
| `mathri_cos_in_x8` | 39.6 / 3.6 | 50.0 / 4.9 | 50.5 / 5.0 |

As for `sin`, most of the cost is the mode switch; the round-to-nearest path is unchanged.

## Without FMA

The FMA-free programs of [`mathri_sin_*`](sin.md) run at the entry `k + 64`. For `mathri_cos_cr` the accurate path takes over below 2<sup>-26</sup>. Their timings, with `mathri_cos_p0` for every faithful accuracy:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_cos_cr` | 36.9 / 16.6 |
| `mathri_cos_cr_x2` | 52.6 / 17.9 |
| `mathri_cos_cr_x4` | 78.8 / 16.3 |
| `mathri_cos_cr_x8` | 129.9 / 15.3 |
| `mathri_cos_p0` | 26.0 / 7.1 |
| `mathri_cos_p0_x2` | 33.8 / 9.2 |
| `mathri_cos_p0_x4` | 46.3 / 8.0 |
| `mathri_cos_p0_x8` | 68.7 / 7.1 |
