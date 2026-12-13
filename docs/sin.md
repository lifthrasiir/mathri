# `mathri_sin_*`: binary64 sine

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `sin` | 15.9 / 4.2 |
| `mathri_sin_cr` | 16.6 / 5.4 |
| `mathri_sin_cr_x2` | 21.0 / 4.6 |
| `mathri_sin_cr_x4` | 29.9 / 4.4 |
| `mathri_sin_cr_x8` | 42.8 / 4.4 |
| `mathri_sin_p0` | 10.0 / 2.5 |
| `mathri_sin_p0_x2` | 15.6 / 2.3 |
| `mathri_sin_p0_x4` | 22.2 / 2.3 |
| `mathri_sin_p0_x8` | 28.2 / 2.3 |
| `mathri_sin_p2` | 10.1 / 2.5 |
| `mathri_sin_p2_x2` | 12.4 / 2.0 |
| `mathri_sin_p2_x4` | 21.1 / 2.1 |
| `mathri_sin_p2_x8` | 25.6 / 2.1 |
| `mathri_sin_p9` | 9.7 / 2.2 |
| `mathri_sin_p9_x2` | 11.4 / 1.6 |
| `mathri_sin_p9_x4` | 18.3 / 1.7 |
| `mathri_sin_p9_x8` | 22.9 / 1.7 |
| `mathri_sin_p26` | 8.9 / 1.7 |
| `mathri_sin_p26_x2` | 10.9 / 1.3 |
| `mathri_sin_p26_x4` | 18.0 / 1.5 |
| `mathri_sin_p26_x8` | 20.5 / 1.5 |

## Programs

The faithful `p0`, `p2`, `p9` and `p26`, and the fast path of `cr`, share:

* the table;
* a three-part Cody–Waite reduction below 2<sup>30</sup>;
* a 1152-bit Payne–Hanek reduction above it.

`mathri_sin_cr` takes its accurate path, an integer reduction and kernel, only on rare inputs. Its vector versions take it lane by lane.

## Correct rounding

`mathri_sin_cr` rests on `Mathri.TMD.sin_tmd` in [`Mathri/Sin/F64/CR/TMD.lean`](../Mathri/Sin/F64/CR/TMD.lean). It states that no `sin x`, for finite `|x| ≥ 2^-26`, is within `2^-120·|sin x|` of a rounding boundary. The statement is taken from CORE-MATH's list of hard-to-round inputs, with about 5 bits of margin.

## Interval version

`mathri_sin_in` (`Mathri/Sin/F64/IN/`, theorem `Mathri.Sin.F64.IN.Gen.certified`) returns a strict enclosure `[lo, hi]` of `sin x` (`SinSpec64In`, `Mathri.F64.EnclX`: `lo = hi` exactly when `sin x` is a binary64, only at `±0`), so that `lo` and `hi` are its directed roundings. Every path yields `z = RZ(sin x)`, a binary64 strictly closer to zero than `sin x` with none between them (`Mathri.F64.TruncOK`), and the ends are `z` and its neighbour away from zero (`endsSF(z, bits z)`, `Mathri/F64/EndsZ.lean`):

    |x| < 2^-26        → [x, the neighbour of x toward zero]     RN(sin x) = x; [x, x] at ±0
    otherwise:
      (h, l) = the kernel of mathri_sin_cr before its test
      y = h + l;  d = (h - y) + l                    h - y exact (Sterbenz), d = RN(h + l - y)
      |d| > |h·2^-62|, on magnitude words  →  z = y, or its neighbour toward zero when d and y differ in sign
    else z = the accurate path of mathri_sin_cr, truncated where it rounds

The fast test needs no axiom: past it, `sin x` is nearer to `h + l` than `y` is (`Mathri.Sin.z_near`, `Mathri/Sin/F64/IN/Near.lean`), so `d` gives the side of `sin x` from `y`. The accurate path computes the same `±N/2^224` as `cr`'s and keeps its top 53 bits (`c64BitsZ`, `Mathri/Sin/F64/IN/AccOut.lean`), which is `RZ(sin x)` when no binary64 lies within 2<sup>-124</sup>·|sin x| of `sin x`.

That is `Mathri.TMD.sin_in_tmd` in [`Mathri/Sin/F64/IN/TMD.lean`](../Mathri/Sin/F64/IN/TMD.lean): `sin_tmd` with binary64 numbers in place of midpoints, for `|x| ≥ 2^-26`, except at 6 inputs listed with the binary64 numbers on either side of `sin x`. The cold accurate path (`c64_sin_in_accurate`) checks them first, keyed by the word of `|x|`. CORE-MATH's list holds the cases of every rounding mode; off the exceptions the closest is `0x1.504cac51f1eafp+131`, at 2<sup>-118.86</sup>·|sin x|, and `tools/tmd_sin.c in` re-checks the list.

## Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_sin_cr` and its SPMD versions return the end of `mathri_sin_in` that the mode selects (`Mathri.Dir64.isRound`, see the [README](../README.md#building)). They first run `mathri_sin_cr`'s own program in round-to-nearest, for its exception flags. Without FMA, `mathri_sin_in` runs its accurate path alone (`inNoFma`), which has no FMA: correct as well, and slower only in the directed modes. `tools/check_c64.py` tests them in each mode against MPFR on random inputs and on CORE-MATH's hard cases with their neighbours (`-DMATHRI_TEST_DIR` in `tests/random_sin64.c` and `tests/hard_sin64.c`), the SPMD versions against the scalar function (`tests/rmode.c`), and the flags on sampled inputs (`tests/flags_sample.c`).

On an AMD Zen 5 (x86-64, AVX-512), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD | RZ |
|---|---|---|---|
| `mathri_sin_cr` | 13.2 / 6.8 | 28.1 / 27.9 | 32.5 / 30.7 |
| `mathri_sin_cr_x8` | 32.8 / 2.9 | 77.0 / 7.9 | 77.6 / 7.9 |
| `mathri_sin_in` | 19.4 / 8.0 | 22.9 / 19.8 | 22.9 / 19.8 |
| `mathri_sin_in_x8` | 42.3 / 3.9 | 51.1 / 4.9 | 51.7 / 4.9 |
| libm `sin` (MinGW) | 39.8 / 23.8 | 40.9 / 24.5 | – |

Most of the cost is the mode switch, as in binary32 ([expf.md](expf.md#directed-rounding-modes)): `mathri_sin_in` alone pays about 12 ns of throughput for it. `mathri_sin_cr` runs its own program and then the interval version, both in round-to-nearest. The round-to-nearest path is unchanged.

## Without FMA

* Every faithful accuracy uses one FMA-free program: a Payne–Hanek reduction on every `|x| ≥ 2^-26` and a kernel whose products are split by clearing bits.
* `mathri_sin_cr` uses the same reduction and kernel with a wider Ziv test (`3·2^-60`), before the same integer accurate path. It is correctly rounded under the same axiom.

The code is in [`Mathri/Sin/F64/NoFma/`](../Mathri/Sin/F64/NoFma/) and [`Mathri/Sin/F64/CR/NoFma/`](../Mathri/Sin/F64/CR/NoFma/). Their timings, with `mathri_sin_p0` for every faithful accuracy:

| Function | Latency / throughput (ns) |
|---|---|
| `mathri_sin_cr` | 38.3 / 16.8 |
| `mathri_sin_cr_x2` | 51.1 / 17.9 |
| `mathri_sin_cr_x4` | 77.2 / 16.1 |
| `mathri_sin_cr_x8` | 129.1 / 15.1 |
| `mathri_sin_p0` | 27.2 / 7.3 |
| `mathri_sin_p0_x2` | 33.6 / 9.2 |
| `mathri_sin_p0_x4` | 46.1 / 8.1 |
| `mathri_sin_p0_x8` | 68.2 / 7.2 |
