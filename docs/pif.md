# `mathri_sinpif_*`, `mathri_cospif_*`, `mathri_tanpif_*`: binary32 sin(πx), cos(πx), tan(πx)

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `__sinpif` | 10.5 / 3.8 |
| libm `__cospif` | 10.4 / 3.9 |
| libm `__tanpif` | 11.8 / 3.8 |
| `mathri_sinpif_cr` | 13.8 / 1.7 |
| `mathri_sinpif_cr_x4` | 16.6 / 1.4 |
| `mathri_sinpif_cr_x8` | 21.7 / 1.3 |
| `mathri_sinpif_cr_x16` | 29.3 / 1.3 |
| `mathri_sinpif_p0` | 13.9 / 2.5 |
| `mathri_sinpif_p0_x4` | 21.5 / 2.3 |
| `mathri_sinpif_p0_x8` | 28.0 / 2.0 |
| `mathri_sinpif_p0_x16` | 40.3 / 2.0 |
| `mathri_sinpif_p1` | 13.9 / 1.7 |
| `mathri_sinpif_p1_x4` | 13.4 / 0.87 |
| `mathri_sinpif_p1_x8` | 18.5 / 0.90 |
| `mathri_sinpif_p1_x16` | 22.6 / 0.91 |
| `mathri_sinpif_in` | 18.1 / 2.9 |
| `mathri_sinpif_in_x4` | 21.2 / 2.5 |
| `mathri_sinpif_in_x8` | 29.1 / 2.4 |
| `mathri_sinpif_in_x16` | 43.1 / 2.4 |
| `mathri_cospif_cr` | 11.7 / 1.7 |
| `mathri_cospif_cr_x4` | 15.5 / 1.3 |
| `mathri_cospif_cr_x8` | 23.1 / 1.3 |
| `mathri_cospif_cr_x16` | 28.8 / 1.3 |
| `mathri_cospif_p0` | 13.8 / 3.1 |
| `mathri_cospif_p0_x4` | 21.8 / 2.3 |
| `mathri_cospif_p0_x8` | 28.2 / 2.1 |
| `mathri_cospif_p0_x16` | 40.9 / 2.0 |
| `mathri_cospif_p1` | 11.4 / 1.6 |
| `mathri_cospif_p1_x4` | 11.4 / 0.72 |
| `mathri_cospif_p1_x8` | 18.2 / 0.75 |
| `mathri_cospif_p1_x16` | 19.4 / 0.75 |
| `mathri_cospif_in` | 17.3 / 2.9 |
| `mathri_cospif_in_x4` | 21.4 / 2.6 |
| `mathri_cospif_in_x8` | 31.7 / 2.6 |
| `mathri_cospif_in_x16` | 44.7 / 2.5 |
| `mathri_tanpif_cr` | 16.9 / 2.1 |
| `mathri_tanpif_cr_x4` | 20.1 / 2.0 |
| `mathri_tanpif_cr_x8` | 27.2 / 1.9 |
| `mathri_tanpif_cr_x16` | 38.2 / 1.9 |
| `mathri_tanpif_p0` | 18.5 / 3.2 |
| `mathri_tanpif_p0_x4` | 24.9 / 3.2 |
| `mathri_tanpif_p0_x8` | 35.6 / 3.0 |
| `mathri_tanpif_p0_x16` | 54.3 / 2.9 |
| `mathri_tanpif_p3` | 15.9 / 2.1 |
| `mathri_tanpif_p3_x4` | 14.7 / 0.98 |
| `mathri_tanpif_p3_x8` | 20.4 / 1.0 |
| `mathri_tanpif_p3_x16` | 24.1 / 0.98 |
| `mathri_tanpif_in` | 20.5 / 3.4 |
| `mathri_tanpif_in_x4` | 24.6 / 3.1 |
| `mathri_tanpif_in_x8` | 35.0 / 3.0 |
| `mathri_tanpif_in_x16` | 51.3 / 3.0 |

## What is promised

Off the zeros and poles, `p0` is faithful and `cr` is correctly rounded to nearest-even. At the zeros and poles the result is the word IEEE 754-2019 (9.2.1) gives:

* `sinpi(n)` is a zero with the sign of `x`;
* `cospi(n + ½)` is `+0`;
* `tanpi(+n)` is `+0` for even `n` and `-0` for odd `n`, and `tanpi(-n) = -tanpi(n)`;
* `tanpi(n + ½)` is `+∞` for even `n` and `-∞` for odd `n`.

NaN and infinities give NaN. The statements are `Mathri.Pi.SinPiSpec32`, `CosPiSpec32` and `TanPiSpec32` in [`Mathri/Pi/Spec.lean`](../Mathri/Pi/Spec.lean).

## Programs

The functions run on `a = |x|` and, for `sinpi` and `tanpi`, put the sign bit of `x` back at the end.

* At `a ≥ 2^24`, every binary32 is an even integer: `sinpi` and `tanpi` return a zero with the sign of `x`, and `cospi` returns 1.
* Below, the reduction is exact: `y = 128·a` in binary64, `K = round(y)`, `t = y - K`. So `t·π/128` is exactly the reduced argument.
* The kernel of [`mathri_sinf_cr`](sinf.md) takes `t` and the table entry `K mod 256` for `sinpi`, or `K + 64` for `cospi`. `tanpi` divides the two in binary64, as [`mathri_tanf_*`](tanf.md) does. The result is rounded to binary32.

As the reduction makes no error, the value before the last rounding is within `25·2^-54` relative plus `2^-190` for `sinpi` and `cospi` (`Mathri/Pi/F32/Err.lean`). For `tanpi`, the bound is `2^-48` relative plus a term over `|cos(πa)|`. A binary32 input is a multiple of `2^-149`, so off the zeros and poles `|sin(πa)·cos(πa)| ≥ 2^-148` and `|cos(πa)| ≥ 2^-24` (`Mathri/Pi/F32/Red.lean`). That keeps the error of `tanpi` within `2^-25` relative.

At the zeros and poles `t` is `±0` and the entry is one of 0, 64, 128 or 192. The kernel then gives `+0` or `±1`, and the quotient `±0` or `±∞`, with the signs above. `pfZeroOK` checks the nine cases by evaluation.

The kernel has no FMA, so each program is its own FMA-free program.

## `pN` in binary32

`mathri_sinpif_p1`, `mathri_cospif_p1` and `mathri_tanpif_p3` compute in binary32 with FMA (`Mathri/Pi/F32/PolyFn.lean`), on the same `a = |x|` and with the same branches at `a ≥ 2^24`, NaN and the sign of `x`.

* At `2^23 ≤ a < 2^24`, `a` is an integer of parity `bits(a) & 1`: `sinpi` gives `+0`, `cospi` `±1` and `tanpi` `±0`.
* Below `2^-16`, `sinpi` and `tanpi` return `a·PI` (`PI = RN(π)`), within 2 ulp of `sin(πa)` and 4 of `tan(πa)`.
* Otherwise the reduction is exact in binary32 (`Mathri/Pi/F32/PolyRed.lean`):

      a1 = a                          -- below 2^21
      a1 = a - ((a + 2^25) - 2^25)    -- from 2^21: a - 4M, M = round(a/4), |a1| ≤ 2
      t = fma(a1, 2, 1.5·2^23)        -- 1.5·2^23 + N, N = round(2·a1)
      r = fma(t - 1.5·2^23, -0.5, a1) -- r = a1 - N/2, |r| ≤ 1/4
      q = bits(t)                     -- 2(a - r) = 8M + N ≡ N (mod 4): the two low bits

  The two cases of `a1` are two arms of the program's branches, each followed by the same code, so that the common case is a chain of three operations.

  Two kernels give `s ≈ sin(πr)` and `c ≈ cos(πr)` (`Mathri/Pi/F32/Poly.lean`), with `s² = r·r`:

      s = fma(r, PH, fma(r, PL, (r·s²)·Qs(s²)))    -- Qs of degree 2, PH + PL ≈ π
      c = fma(s², Qc(s²), 1)                       -- Qc of degree 3

  Then `sp = ±(q even ? s : c) + 0` and `cp = ±(q even ? c : s) + 0`, with the signs of the quadrant. `sinpi` returns `sp`, `cospi` `cp` and `tanpi` `sp/cp`.

At the zeros and poles `r = +0`, so `s = 0` and `c = 1` exactly, and the `+ 0` turns `-0` into `+0`. `sp` and `cp` are then `+0` and `±1` with the signs above, and `sp/cp` is the right zero or infinity.

The kernel bounds come from the proof's own error terms: the rounding of each operation, and the distance of `Qs` and `Qc` to the Taylor series of `sin(π√S)/√S` and `cos(π√S)` through `S^5`. `interval` checks them for `S = r² ∈ [0, 1/16]` (`Mathri/Pi/F32/PolyCert.lean`, written by [`tools/synth_pif32.py`](../tools/synth_pif32.py)):

| Kernel | Bound |
|---|---|
| `sin(πr)`, `|r| ≥ 2^-39` | 1.84·2^-24 relative |
| `cos(πr)` | 2.14·2^-24 relative, 1.48·2^-24 absolute |

Every nonzero `r` from `a ≥ 2^-16` is a multiple of `2^-39`. The ulp of `cos(πr) ≥ 1/2` is at least `2^-24`, so `sinpi` and `cospi` are within 1.84 ulp: `p1`. For `tanpi` the two relative errors add, and the division adds one rounding: 5.98 ulp, `p3`. The exhaustive test finds at most 0.996, 1.009 and 2.48 ulp.

Scalar, they have a lower latency than `p0` and a slightly higher throughput time, as both polynomials always run where `p0` evaluates one binary64 kernel on a table. They pay off most in the SPMD versions, which have twice the lanes of the binary64 `p0`.

The kernels use FMA, and there is no FMA-free variant yet: without `MATHRI_FMA` these three functions are not compiled.

## Correct rounding

`mathri_{sin,cos,tan}pif_cr` are the `p0` programs with the hard cases of their TMD axioms as exceptions. The axioms, `Mathri.TMD.{sin,cos,tan}pif_tmd` in [`Mathri/Pi/F32/CR/TMD.lean`](../Mathri/Pi/F32/CR/TMD.lean), were decided for all binary32 inputs with MPFR by [`tools/tmd_pif.c`](../tools/tmd_pif.c). Their hard cases number 8, 9 and 18.

The axioms of `sinpif` and `cospif` are also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.sinpif_tmd_proved` and `cospif_tmd_proved` in [`Mathri/Pi/F32/CR/TMDPi.lean`](../Mathri/Pi/F32/CR/TMDPi.lean) have the axioms' statements and rest on Lean's standard axioms alone, and `MathriTMD.sinpif_cr` and `cospif_cr` restate the programs with them. Every input reduces exactly to `±sin(πr)`, `0 < r ≤ 1/2`, or to `cos(πa)`, `a < 1/4`: `r = a` or `1 - a` for `sinpi` below 1, `r = 1/2 - a` or `a - 1/2` for `cospi` from `1/4` to 1, and from 1 on, where inputs are multiples of `2^-23`, `cos(πa) = sin(π(a + 1/2))` and `r` follows from `a mod 2`. The values `sin(πr)` of one binade of `r`, and `cos(πa) = sin(π/2 - πa)` of one binade of `a`, are a rotation by `π·2^-s` from a point whose `cos` and `sin` the kernel checks against Taylor sums of `e^(iθ)` at `π` bounded to `2^-230` (`Mathri.Pi.F32.CR.trigPiOK`). [`tools/gen_pif_cert.py`](../tools/gen_pif_cert.py) writes a region per binade, `2^-26 ≤ r < 1/2` and `2^-14 ≤ a < 1/4` (`Mathri.Pi.F32.CR.PiCert`), whose lanes the kernel checks against the midpoints of the output (`Mathri.F32.RegionR.good`). Below `2^-26`, a normal `sin(πr)` scales by a power of two to a lane of the region at `2^-26` (rounding commutes with that scaling, `Mathri.F32.roundAt_mul_two_zpow`), and a subnormal one to the point checks of 22 more regions (`Mathri.F32.RegionR.far`), which keep every binary32 number from the scaled midpoints; within `b` of `2^-126` both ends round to `2^-126`. `cos(πa)` rounds to 1 below `a = 2^-14`. The flagged lanes are the hard cases, each checked directly against enclosures at the ends of its rounding cell (`Mathri.Pi.F32.CR.PiCells`); an input outside the hard cases has a reduced argument outside them, since the inputs with those arguments are all listed. The default build keeps the axioms, because the proof costs minutes of kernel time.

The axiom of `tanpif` is proved the same way: `Mathri.TMD.tanpif_tmd_proved` in [`Mathri/Pi/F32/CR/TMDTan.lean`](../Mathri/Pi/F32/CR/TMDTan.lean), restated as `MathriTMD.tanpif_cr`. Every input reduces exactly to `±tan(πr)`, `0 < r < 1/2`, with the same `|cos|`: `r = a` below `1/2`, `r = 1 - a` below 1, and from 1 on `r` follows from `a mod 1`. [`tools/gen_tanpif_cert.py`](../tools/gen_tanpif_cert.py) writes the regions (`Mathri.Pi.F32.CR.TanCert`). Their lanes run along `x = π·(n0 + J)·2^-s`, and each block of `2^L` lanes evaluates the Taylor series of `tan` at its first lane (`Mathri.LaneGeo.checkTn`). That series has natural coefficients, the polynomials `Q_n(tan)` of `tan^(n) = Q_n(tan)` (`Mathri.Real.tan_taylor`), so an enclosure of `tan` at the block's start encloses each coefficient, and the remainder is bounded through `tan` at the block's end (`Mathri.Real.tan_add_le`). Each region starts from an enclosure of `sin` and `cos` at its first input (`trigPiOK`):

* one region per binade of `r` from `2^-26` to `1/4`;
* `r = 1/2 - m·2^-25` from `m = 64` up, one region per binade of `m`, with `tan` divided by a power of two so that the lanes stay below `2^(P+2)` near the pole;
* below `m = 64`, each input a region of one lane (`TanC`);
* `r = 1/4`, where `tan(πr)` rounds to 1.

Below `2^-26`, a normal `tan(πr)` scales by a power of two `τ ≤ 1/2` to a lane `x` of one more region, `tan(τx)/τ ∈ [x, x + x³/4]` (`Mathri.Pi.F32.CR.tgood_scaled`), and a subnormal one to the point checks of 22 more regions (`tgood_sub`); within `b` of `2^-126` both ends round to `2^-126`. The 18 hard cases are lanes the regions except; each is also a region of one lane of its own (`TanH`), whose enclosure decides its rounding. An input outside the hard cases has a reduced argument outside them: the inputs with those arguments are all listed, and none is a multiple of `2^-24`.

The `p0` programs give the correctly rounded result on all 2^32 inputs too, as the exhaustive test shows. Only the bound of the proof cannot tell this at the hard cases.

## Interval versions

`mathri_{sin,cos,tan}pif_in` return a strict enclosure `[lo, hi]` of `f(x)` off the zeros and poles (`Mathri.Pi.PiSpec32In`, theorem `Mathri.Pi.pfInFn_spec`, [`Mathri/Pi/F32/IN/Spec.lean`](../Mathri/Pi/F32/IN/Spec.lean); `Mathri.F32.EnclX`: `lo = hi` exactly when `f(x)` is a binary32, so `lo` and `hi` are its directed roundings), and `[r, r]` at the zeros and poles, with `r` the IEEE word above. The program (`pfInF`, [`Mathri/Pi/F32/IN/Fn.lean`](../Mathri/Pi/F32/IN/Fn.lean)) runs the kernel of `mathri_{sin,cos,tan}pif_cr`:

* where the reduction is exact on a table entry of a multiple of `1/2` (of `1/4` for `tanpi`), and from 2<sup>24</sup> on, both ends are the result of the `p0` program: the zeros and poles, or `±1`, which is `f(x)` itself (`pfF_exact_val`). The kernel's value is not exact there: `1 - 2^-53` for `sinpi(1/2)` and `cospi(0)`, `±∞` at the poles of `tanpi`;
* `cospi` below 2<sup>-14</sup> gives `[1⁻, 1]` (`[1, 1]` at `±0`), as `mathri_cosf_in`;
* elsewhere the ends come from the kernel's binary64 value, negated for a negative `x` when the function is odd, as in every binary32 interval version (`trigTailF`; the proof is `Mathri.Sin.trigTail_enclX`, shared with `mathri_sinf_in`).

Their strict axioms `Mathri.TMD.{sin,cos,tan}pif_in_tmd` ([`Mathri/Pi/F32/IN/TMD.lean`](../Mathri/Pi/F32/IN/TMD.lean), `tools/tmd_pif.c FN in`) say that no binary32 lies within the kernel's bound `pifB` of `f(a)`, for `0 < a < 2^24` off those exact points (and `a ≥ 2^-14` for `cospi`), except at 4, 5 and 22 inputs, listed with their ends and taken as exceptions keyed by the word of `|x|`. There `|f(a)| ≥ 2^-148` and the bound is at most `|f(a)|/2` (`pifB_half`), so the kernel's value never rounds to zero: unlike `sinf`, the axioms need no margin of 2<sup>-150</sup>, which `sinpi` and `tanpi` could not afford, since their values reach the subnormals.

## Directed rounding modes

`mathri_{sin,cos,tan}pif_p0` and their SPMD versions have no rounding-mode guard: they are faithful in every rounding mode (theorems `Mathri.Pi.F32.Inst.{sin,cos,tan}pif_p0_any`, listed in `Mathri.Registry.anyModes32`; proofs in `Mathri/Pi/F32/AnyMode/`). Three changes come from the directed modes:
- **The reduction picks the nearest `K` in every mode.** After `y = a·128`, `kf = y + C` and `d = y - (kf - C)`, the program moves `kf` by ±1 when `|d| > 1/2`. Then `t = y - (kf - C)`, with `|t| ≤ 1/2`, exact.
- **Exact zeros come out `+0`.** Each kernel's result has its `-0` turned into `+0` before the sign of `x` is applied, since round-down gives `-0` at the exact points.
- **The last rounding, to binary32, is on the words** (`Mathri.F32.rndWF`, see [expf.md](expf.md#directed-rounding-modes)). An infinite `tanpi` quotient at a pole becomes the binary32 infinity of the same sign.

The kernel is within `2^-39·|f| + 2^-189` of `sin(πa)` (and of `cos(πa)` through entry `K + 64`). The `tanpi` quotient is within `2^-34·|tan|`, with the division bounded by `Mathri.F64.divM_err` ([`Mathri/F64/ModeDiv.lean`](../Mathri/F64/ModeDiv.lean)). Round-to-nearest results are those of before.

This costs more than the other `_p0` programs. On the M4, in round-to-nearest:
- `sinpif`: 12.8 / 1.8 with the guard, 13.9 / 2.5 without.
- `cospif`: 10.8 / 1.8 with the guard, 13.8 / 3.1 without.
- `tanpif`: 15.3 / 2.3 with the guard, 18.5 / 3.2 without.
- The x16 versions go from 0.97 to 2.0 ns per element (`sinpif`, `cospif`) and from 1.7 to 2.9 (`tanpif`): every lane runs both selects of the correction.

In round-down the scalar functions are 19.9 / 7.2, 19.4 / 7.2 and 23.9 / 7.5, where the guard's mode switch cost 31.3 / 30.9, 29.3 / 30.0 and 33.5 / 33.7. The correction branch, taken on many inputs there, likely mispredicts.

`mathri_{sin,cos}pif_p1` and `mathri_tanpif_p3` compute in binary32 arithmetic. Outside round-to-nearest they return the `_p0` program of their function instead, with no mode switch (theorems `Mathri.Registry.{sin,cos}pif_p1_any` and `tanpif_p3_any`, listed in `Mathri.Registry.altModes32`). In round-down the scalar functions are 19.5 / 7.1, 19.7 / 7.6 and 24.0 / 7.5, where the guard's mode switch cost 32.3 / 32.2, 30.7 / 31.1 and 34.4 / 34.4. Round-to-nearest is unchanged.

In round-down, round-up and round-toward-zero, `mathri_{sin,cos,tan}pif_cr` and their SPMD versions return the end of `mathri_{sin,cos,tan}pif_in` that the mode selects (`Mathri.Dir32.isRound` off the zeros and poles, see the [README](../README.md#building)); at the zeros and poles both ends are the IEEE word. They run their own program first in round-to-nearest, for its exception flags.

On an Apple M4, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` and `-frounding-math`, latency / throughput in ns (round-up and round-toward-zero within 7% of round-down):

| Function | RN | RD |
|---|---|---|
| `mathri_sinpif_cr` | 14.2 / 2.1 | 43.1 / 43.3 |
| `mathri_sinpif_cr_x16` | 28.7 / 1.3 | 100.6 / 6.1 |
| `mathri_cospif_cr` | 11.8 / 2.1 | 41.9 / 42.1 |
| `mathri_cospif_cr_x16` | 28.4 / 1.3 | 99.2 / 6.0 |
| `mathri_tanpif_cr` | 17.0 / 2.6 | 46.8 / 46.8 |
| `mathri_tanpif_cr_x16` | 36.4 / 1.9 | 118.7 / 7.3 |

## Tests

[`tests/exhaustive_pif.c`](../tests/exhaustive_pif.c) checks all 2^32 words against MPFR's `sinpi`, `cospi` and `tanpi`, through the reference table of each function (`tests/reftab.h`). It checks the zeros and poles against the rules above, computed apart from MPFR ([`tests/pif_ieee.h`](../tests/pif_ieee.h)). `tools/check_c.py` checks `mathri_{sin,cos,tan}pif_in` with [`tests/exhaustive_in.c`](../tests/exhaustive_in.c) and the `cr` functions in the directed modes with [`tests/exhaustive_dir.c`](../tests/exhaustive_dir.c), both against the same tables and those IEEE words.
