# `mathri_sinpi_*`, `mathri_cospi_*`, `mathri_tanpi_*`: binary64 sin(πx), cos(πx), tan(πx)

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `__sinpi` | 11.4 / 3.9 |
| libm `__cospi` | 11.6 / 3.9 |
| libm `__tanpi` | 13.1 / 3.8 |
| `mathri_sinpi_cr` | 20.0 / 6.1 |
| `mathri_sinpi_cr_x2` | 25.5 / 5.9 |
| `mathri_sinpi_cr_x4` | 35.1 / 5.5 |
| `mathri_sinpi_cr_x8` | 50.7 / 5.4 |
| `mathri_sinpi_p0` | 16.0 / 2.9 |
| `mathri_sinpi_p0_x2` | 20.1 / 3.3 |
| `mathri_sinpi_p0_x4` | 29.9 / 3.5 |
| `mathri_sinpi_p0_x8` | 35.5 / 3.2 |
| `mathri_sinpi_p2` | 16.2 / 2.5 |
| `mathri_sinpi_p2_x2` | 18.5 / 3.0 |
| `mathri_sinpi_p2_x4` | 28.9 / 3.2 |
| `mathri_sinpi_p2_x8` | 33.5 / 3.1 |
| `mathri_sinpi_p9` | 15.5 / 2.2 |
| `mathri_sinpi_p9_x2` | 16.8 / 2.4 |
| `mathri_sinpi_p9_x4` | 23.9 / 2.7 |
| `mathri_sinpi_p9_x8` | 30.3 / 2.6 |
| `mathri_sinpi_p26` | 15.3 / 1.9 |
| `mathri_sinpi_p26_x2` | 16.7 / 2.3 |
| `mathri_sinpi_p26_x4` | 23.1 / 2.5 |
| `mathri_sinpi_p26_x8` | 29.5 / 2.5 |
| `mathri_cospi_cr` | 20.0 / 6.4 |
| `mathri_cospi_cr_x2` | 24.5 / 5.7 |
| `mathri_cospi_cr_x4` | 34.3 / 5.4 |
| `mathri_cospi_cr_x8` | 47.9 / 5.1 |
| `mathri_cospi_p0` | 14.4 / 2.8 |
| `mathri_cospi_p0_x2` | 20.1 / 3.2 |
| `mathri_cospi_p0_x4` | 29.3 / 3.3 |
| `mathri_cospi_p0_x8` | 34.0 / 3.0 |
| `mathri_cospi_p2` | 13.8 / 2.5 |
| `mathri_cospi_p2_x2` | 17.3 / 2.9 |
| `mathri_cospi_p2_x4` | 26.4 / 2.9 |
| `mathri_cospi_p2_x8` | 32.6 / 2.9 |
| `mathri_cospi_p9` | 12.9 / 2.1 |
| `mathri_cospi_p9_x2` | 16.3 / 2.4 |
| `mathri_cospi_p9_x4` | 23.8 / 2.5 |
| `mathri_cospi_p9_x8` | 29.3 / 2.4 |
| `mathri_cospi_p26` | 13.0 / 2.0 |
| `mathri_cospi_p26_x2` | 16.0 / 2.2 |
| `mathri_cospi_p26_x4` | 22.5 / 2.4 |
| `mathri_cospi_p26_x8` | 28.7 / 2.3 |
| `mathri_tanpi_cr` | 34.5 / 19.6 |
| `mathri_tanpi_cr_x2` | 52.0 / 19.2 |
| `mathri_tanpi_cr_x4` | 87.5 / 18.5 |
| `mathri_tanpi_cr_x8` | 153.6 / 18.3 |
| `mathri_tanpi_p0` | 23.4 / 8.1 |
| `mathri_tanpi_p0_x2` | 29.3 / 7.1 |
| `mathri_tanpi_p0_x4` | 42.8 / 6.8 |
| `mathri_tanpi_p0_x8` | 61.2 / 6.5 |
| `mathri_tanpi_p2` | 21.0 / 3.6 |
| `mathri_tanpi_p2_x2` | 23.4 / 4.5 |
| `mathri_tanpi_p2_x4` | 34.0 / 4.5 |
| `mathri_tanpi_p2_x8` | 43.7 / 4.1 |
| `mathri_tanpi_p10` | 18.0 / 2.7 |
| `mathri_tanpi_p10_x2` | 19.5 / 3.0 |
| `mathri_tanpi_p10_x4` | 28.7 / 3.1 |
| `mathri_tanpi_p10_x8` | 35.0 / 3.0 |
| `mathri_tanpi_p27` | 17.9 / 2.3 |
| `mathri_tanpi_p27_x2` | 18.8 / 2.8 |
| `mathri_tanpi_p27_x4` | 26.3 / 2.8 |
| `mathri_tanpi_p27_x8` | 33.2 / 2.7 |

## What is promised

Off the zeros and poles, `p0` is faithful, `pN` is within 2<sup>N</sup> ulps, and `cr` is correctly rounded to nearest-even. At the zeros and poles the result is the word IEEE 754-2019 (9.2.1) gives, as for the [binary32 functions](pif.md):

* `sinpi(n)` is a zero with the sign of `x`;
* `cospi(n + ½)` is `+0`;
* `tanpi(+n)` is `+0` for even `n` and `-0` for odd `n`, and `tanpi(-n) = -tanpi(n)`;
* `tanpi(n + ½)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Pi.SinPiSpec64`, `CosPiSpec64` and `TanPiSpec64` in [`Mathri/Pi/Spec.lean`](../Mathri/Pi/Spec.lean). `p0` and the `pN` use no axiom.

`cr` rests on the axioms in [`Mathri/Pi/F64/CR/TMD.lean`](../Mathri/Pi/F64/CR/TMD.lean): `sinpi_tmd`, `cospi_tmd` and `tanpi_tmd` say that `sin(πa)`, `cos(πa)` and `tan(πa)`, for `2^-60 ≤ a < 2^52`, are never within `2^-120` relative of a rounding boundary, and `pix_tmd` says the same of `πa` below `2^-60` with `2^-110`. `sinpi` and `cospi` use `sinpi_tmd`, `cospi_tmd` and `pix_tmd`, since they share the accurate path; `tanpi` uses `tanpi_tmd` and `pix_tmd`. They are taken from CORE-MATH's lists of hard-to-round inputs (`sinpi.wc`, `cospi.wc`, `tanpi.wc`) with about ten and four bits of margin; [`tools/tmd_pi64.c`](../tools/tmd_pi64.c) checks the lists against the bounds with MPFR.

## Programs

The functions run on `a = |x|` and, for `sinpi` and `tanpi`, put the sign bit of `x` back at the end.

* At `a ≥ 2^52`, `x` is an integer. Below `2^53` its parity is the last bit of its word; above, it is even. `sinpi` and `tanpi` return the signed zero above, and `cospi` returns ±1.
* At `a < 2^-60`, `sinpi` and `tanpi` return `RN(x·RN(π))`, and `cospi` returns 1. The first is faithful down to the subnormals: `RN(π)` is within 2<sup>-54.5</sup> relative of π.
* Otherwise the reduction is exact: `a' = a - 2·round(a/2)` in [-1, 1], `y = 128·a'`, `K = round(y)`, `t = y - K`. So `t·π/128` is the reduced argument, and `|t| ≤ ½`.
* `rh + rl = t·(π/128)` as a double-double, with `π/128` as two doubles and one FMA for the error of `t·P1`. It is within 2<sup>-102</sup> relative (`Mathri.Pi.ppDD_spec`).
* At `t = 0` and `K ≡ 0 (mod 64)`, i.e. `2a` an integer, the result is a word of a four-entry table, indexed by `K mod 256 / 64`.
* Elsewhere the faithful kernel of [`mathri_sin_p0`](sin.md) runs at the table entry `K` (`sinpi`) or `K + 64` (`cospi`). `tanpi` divides the double-doubles of the fast kernel of `mathri_sin_cr` at the two entries, as [`mathri_tan_p0`](tan.md) does.

### `pN`

The `pN` functions are `p0` with another kernel of the binary64 [`sin`](sin.md) and [`tan`](tan.md) families, printed as the same C function: `sinpi` and `cospi` run the kernel of `mathri_sin_p2`, `p9` or `p26` at `K` or `K + 64`, and `tanpi` the quotient kernel of `mathri_tan_p2`, `p10` or `p27`. The reduction is exact and `rh + rl` is within 2<sup>-102</sup> relative, inside what each kernel asks, so each keeps the bound it has in `sin` or `tan`:

| | Kernel | Bound |
|---|---|---|
| `mathri_sinpi_p2`, `mathri_cospi_p2` | `mathri_sin_p2`'s | 3.3 ulps |
| `mathri_sinpi_p9`, `mathri_cospi_p9` | `mathri_sin_p9`'s | 450 ulps |
| `mathri_sinpi_p26`, `mathri_cospi_p26` | `mathri_sin_p26`'s | 15·2<sup>22</sup> ulps |
| `mathri_tanpi_p2` | `RN(s/c)`, `mathri_sin_p0`'s kernel | 3.9 ulps |
| `mathri_tanpi_p10` | `RN(s/c)`, `mathri_sin_p9`'s kernel | 901 ulps |
| `mathri_tanpi_p27` | `RN(s/c)`, `mathri_sin_p26`'s kernel | 1.9·2<sup>26</sup> ulps |

The program and its proof take the kernel as a parameter with its promise, `PPKerOK` (`Mathri.Pi.ppFnK_spec`). On random inputs the largest errors are 0.85, 63 and 1.4·2<sup>23</sup> ulps for `sinpi` and `cospi`, and 1.9, 30 and 1.3·2<sup>22</sup> ulps for `tanpi`. The double-double reduction now costs about as much as the kernel, so `sinpi` and `cospi` gain less than `sin` does.

### Kernel lower bounds

The kernels ask for `|sin(πa)|` and `|cos(πa)|` of at least 2<sup>-61</sup> when `2a` is not an integer. Near 0, `|sin(πa)| ≥ 2a ≥ 2^-59`. At `a ≥ ¼` a binary64 is a multiple of 2<sup>-54</sup>, so `a` is at least that far from the nearest multiple of ½, and both are at least 2<sup>-53</sup> (`Mathri.Pi.sin_pi_lower64`, `cos_pi_lower64`). The proofs are in `Mathri/Pi/F64*.lean`.

### `cr`

`cr` shares the reduction, the table of exact points, the large inputs and the special values of `p0`. It differs in two places:

* Elsewhere on `[2^-60, 2^52)` the kernel is that of [`mathri_sin_cr`](sin.md), with its Ziv test, at `K` or `K + 64`. If the test fails, the result is infinite and the accurate path (`c64_sinpi_accurate` or `c64_cospi_accurate`) runs on the word of `x`. That path is the integer reduction and the kernel of the accurate path of `mathri_sin_cr`, with `2^1258` in place of `⌊2^1258/π⌋`. The reduction is then exact: `128a = K + φ` with `φ` a multiple of `2^-224`. The kernel is within `2^-126` relative, under the `2^-120` of the axiom ([`Mathri/Pi/F64/CR/Acc.lean`](../Mathri/Pi/F64/CR/Acc.lean)).

  `tanpi` runs the kernel of [`mathri_tan_cr`](tan.md) instead: the quotient of the double-doubles at `K` and `K + 64`, with its Ziv test (`tan_cr_kernel`). Its accurate path (`c64_tanpi_accurate`) is that of `mathri_tan_cr` on the exact reduction above: both integer kernels, each within `2^-126` of `sin(πa)` and `cos(πa)`, and their quotient by restoring division, rounded once. The result is within `2^-122` relative of `tan(πa)`, under the `2^-120` of `tanpi_tmd`, so unlike `tan` it needs no exception ([`Mathri/Pi/F64/CR/AccTan.lean`](../Mathri/Pi/F64/CR/AccTan.lean)). It costs what `mathri_tan_cr` does on the same inputs: the test of the quotient kernel fails on about 1.1% of the inputs of the timing (`sinpi`: 0.16%), and the accurate path then dominates, in the SPMD versions too.
* Below `2^-60`, `cospi` returns 1, since `cos(πa)` is within `2^-116` of 1 and never reaches the midpoint `1 - 2^-54`. `sinpi` and `tanpi` compute `RN(πx)` in integers (`c64_pix_tiny`): `P = m·⌊π·2^126⌋` for the significand `m`, and the odd `2P + 1` scaled to the exponent of `x` is within `2^-126` relative of `πm` and never a tie. Shifting it with its round bit and sticky bit gives `RN(πx)`, subnormals included ([`Mathri/Pi/F64/CR/LinTiny*.lean`](../Mathri/Pi/F64/CR/LinTiny.lean)). `sin(πa)` and `tan(πa)` are within `2^-118` relative of `πa`, so `pix_tmd` makes `RN(sin(πa)) = RN(tan(πa)) = RN(πa)`.

The proofs are `Mathri.Pi.ppCRFn_spec` and `ppTanCRFn_spec` in [`Mathri/Pi/F64/CR/Spec.lean`](../Mathri/Pi/F64/CR/Spec.lean).

### Without FMA

The programs need FMA in `rl` and in the kernels. Without FMA they run the same shell, reduction, table of exact points, large inputs and path below 2<sup>-60</sup>, with two changes:

* The double-double is computed without FMA (`Mathri.Pi.ppnDD`, [`Mathri/Pi/F64/NoFma/Red.lean`](../Mathri/Pi/F64/NoFma/Red.lean)). `p = hi(P1, 27)·hi(t, 26)` is exact, where `hi(a, k)` clears the low `k` bits of the word of `a`. `l = (hi(P1, 27)·(t - hi(t, 26)) + (P1 - hi(P1, 27))·t) + t·P2` carries the rest, and the Fast2Sum `rh = p + l`, `rl = (p - rh) + l` is exact. `rh + rl` is within 2<sup>-71</sup> relative of `t·π/128` (`ppnDD_spec`).
* The kernels are those of `sin` and `tan` without FMA ([sin.md](sin.md), [tan.md](tan.md)), which ask the reduction for 2<sup>-62</sup> (`sin` `p0`) and 2<sup>-69</sup> (`tan` `p0`, `sin` `cr`):
  * `p0` runs the faithful kernel of `sin` at `K` or `K + 64`, and for `tanpi` the quotient kernel of `tan` (`ppnSinFn_spec`, `ppnCosFn_spec`, `ppnTanFn_spec` in [`Mathri/Pi/F64/NoFma.lean`](../Mathri/Pi/F64/NoFma.lean)). It also serves the `pN` names.
  * `cr` of `sinpi` and `cospi` runs the correctly rounded kernel of `sin` without FMA, with its Ziv test, and the same accurate path when the test fails (`ppnCRFn_spec` in [`Mathri/Pi/F64/CR/NoFma.lean`](../Mathri/Pi/F64/CR/NoFma.lean)), under the same axioms.
  * `cr` of `tanpi` runs the accurate path alone off the exact points (`ppTanAccCRFn_spec`), as `mathri_tan_cr` does without FMA.

The proofs take the double-double as a parameter with its promise (`PPDDOK dd ε δ`), and each kernel with its promise at that error (`PPKerOKe`, `SinCRKerOKe`), so the FMA programs and the FMA-free ones share them.

| Without FMA (with FMA) | `sinpi` | `cospi` | `tanpi` |
|---|---|---|---|
| `p0` | 21.1 / 4.6 ns (15.8 / 2.9) | 18.6 / 4.6 ns (13.7 / 2.8) | 27.4 / 7.4 ns (22.8 / 8.2) |
| `cr` | 30.1 / 13.4 ns (19.6 / 6.1) | 30.1 / 13.7 ns (19.4 / 6.4) | 905 / 892 ns (34.9 / 19.6) |

The largest errors measured for `p0` are those with FMA: 0.85 ulp, at the product `x·RN(π)` below 2<sup>-60</sup>.

## Interval versions

`mathri_sinpi_in`, `mathri_cospi_in` and `mathri_tanpi_in` (`Mathri/Pi/F64/IN/`, theorems `Mathri.Pi.F64.IN.Inst.sinpi_in`, `cospi_in`, `tanpi_in`) return a strict enclosure `[lo, hi]` of `f(x)` (`PiSpec64In`, `Mathri.F64.EnclX`), so that `lo` and `hi` are its directed roundings. At the zeros and poles both ends are the IEEE word of `cr` above. They run the program of `cr` with three changes:

* At the exact points of the table (`2a ∈ ℤ`, and for `tanpi` also `4a ∈ ℤ`, where `tan(πa) = ±1`) both ends are the table's value. `tanpi` tests `4a` (mask 31) with an 8-entry table instead of 4.
* Elsewhere on `[2^-60, 2^52)` the kernel is that of [`mathri_sin_in`](sin.md#interval-version) (`sin_in_kernel`) or [`mathri_tan_in`](tan.md) (`tan_in_kernel`): the double-double of `cr` and a test that needs no axiom, which gives `z = RZ(f(x))`. The ends are `z` and its neighbour away from zero (`endsSF(z, bits z)`). If the test fails, the accurate path of `cr` runs truncating instead of rounding (`c64_sinpi_in_accurate`, `c64_cospi_in_accurate`, `c64_tanpi_in_accurate`): `RZ(f(x))` when no binary64 lies within 2<sup>-124</sup>·|f(x)| (`tanpi`: 2<sup>-122</sup>) of `f(x)`.
* Below `2^-60`, `cospi` gives `[1⁻, 1]` (`[1, 1]` at `±0`), and `sinpi` and `tanpi` compute `RZ(πx)` in integers (`c64_pix_in_tiny`, `Mathri/Pi/F64/IN/LinTiny.lean`): the same `2P + 1` as `cr`, shifted without its round bit.

The axioms are `Mathri.TMD.sinpi_in_tmd`, `cospi_in_tmd` and `tanpi_in_tmd` (the accurate paths, `|f(x)|/2^124`, tan `/2^122`, off the exact points of each table) and `pix_in_tmd` (`|πx|/2^118` for `0 < x < 2^-60`), in [`Mathri/Pi/F64/IN/TMD.lean`](../Mathri/Pi/F64/IN/TMD.lean), with no exception. `tools/tmd_pi64.c in` re-checks CORE-MATH's lists against them. Without FMA (`…NoFma`) each runs its accurate path alone off the exact points and below `2^-60`, as `mathri_sin_in` does. The proofs are `Mathri.Pi.inFn_spec`, `inTanFn_spec`, `inNfFn_spec` and `inTanNfFn_spec` in [`Mathri/Pi/F64/IN/Spec.lean`](../Mathri/Pi/F64/IN/Spec.lean). `tests/random_pi64.c` and `tests/hard_sin64.c` check them with `-DMATHRI_TEST_IN`.

## Tests

[`tests/random_pi64.c`](../tests/random_pi64.c) checks random and targeted inputs against MPFR's `sinpi`, `cospi` and `tanpi`. The targeted inputs are near multiples of `1/2^j`, tiny, huge, and exact multiples of 1/128. It checks the zeros and poles against the rules above, computed apart from MPFR. For `cr`, [`tests/hard_sin64.c`](../tests/hard_sin64.c) also runs CORE-MATH's hard-to-round inputs of `sinpi`, `cospi` and `tanpi` (both signs) against MPFR. `tools/check_c64.py` runs both, the latter with `SINPI_WC`, `COSPI_WC` and `TANPI_WC` naming `sinpi.wc`, `cospi.wc` and `tanpi.wc`.
