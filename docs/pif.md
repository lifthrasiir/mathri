# `mathri_sinpif_*`, `mathri_cospif_*`, `mathri_tanpif_*`: binary32 sin(πx), cos(πx), tan(πx)

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `__sinpif` | 10.4 / 3.9 |
| libm `__cospif` | 10.5 / 3.9 |
| libm `__tanpif` | 11.6 / 3.8 |
| `mathri_sinpif_cr` | 14.9 / 2.7 |
| `mathri_sinpif_cr_x4` | 19.7 / 1.9 |
| `mathri_sinpif_cr_x8` | 27.5 / 1.9 |
| `mathri_sinpif_cr_x16` | 37.9 / 2.0 |
| `mathri_sinpif_p0` | 14.3 / 1.5 |
| `mathri_sinpif_p0_x4` | 14.2 / 1.0 |
| `mathri_sinpif_p0_x8` | 21.3 / 1.1 |
| `mathri_sinpif_p0_x16` | 24.6 / 0.99 |
| `mathri_sinpif_p1` | 13.8 / 1.7 |
| `mathri_sinpif_p1_x4` | 12.9 / 0.81 |
| `mathri_sinpif_p1_x8` | 17.7 / 0.84 |
| `mathri_sinpif_p1_x16` | 24.7 / 0.94 |
| `mathri_cospif_cr` | 13.5 / 2.8 |
| `mathri_cospif_cr_x4` | 19.9 / 2.1 |
| `mathri_cospif_cr_x8` | 28.4 / 2.0 |
| `mathri_cospif_cr_x16` | 39.8 / 2.0 |
| `mathri_cospif_p0` | 12.1 / 1.5 |
| `mathri_cospif_p0_x4` | 15.5 / 1.0 |
| `mathri_cospif_p0_x8` | 20.2 / 1.1 |
| `mathri_cospif_p0_x16` | 24.3 / 0.98 |
| `mathri_cospif_p1` | 11.7 / 1.7 |
| `mathri_cospif_p1_x4` | 12.0 / 0.69 |
| `mathri_cospif_p1_x8` | 17.7 / 0.70 |
| `mathri_cospif_p1_x16` | 18.8 / 0.72 |
| `mathri_tanpif_cr` | 17.9 / 2.7 |
| `mathri_tanpif_cr_x4` | 40.7 / 5.0 |
| `mathri_tanpif_cr_x8` | 50.8 / 4.9 |
| `mathri_tanpif_cr_x16` | 68.3 / 3.9 |
| `mathri_tanpif_p0` | 17.6 / 2.0 |
| `mathri_tanpif_p0_x4` | 18.6 / 1.6 |
| `mathri_tanpif_p0_x8` | 26.7 / 1.6 |
| `mathri_tanpif_p0_x16` | 35.7 / 1.7 |
| `mathri_tanpif_p3` | 16.0 / 2.1 |
| `mathri_tanpif_p3_x4` | 14.8 / 0.94 |
| `mathri_tanpif_p3_x8` | 20.8 / 0.98 |
| `mathri_tanpif_p3_x16` | 23.3 / 0.92 |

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

The axioms of `sinpif` and `cospif` are also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.sinpif_tmd_proved` and `cospif_tmd_proved` in [`Mathri/Pi/F32/CR/TMDPi.lean`](../Mathri/Pi/F32/CR/TMDPi.lean) have the axioms' statements and rest on Lean's standard axioms alone, and `MathriTMD.sinpif_cr` and `cospif_cr` restate the programs with them. Every input reduces exactly to `±sin(πr)`, `0 < r ≤ 1/2`, or to `cos(πa)`, `a < 1/4`: `r = a` or `1 - a` for `sinpi` below 1, `r = 1/2 - a` or `a - 1/2` for `cospi` from `1/4` to 1, and from 1 on, where inputs are multiples of `2^-23`, `cos(πa) = sin(π(a + 1/2))` and `r` follows from `a mod 2`. The values `sin(πr)` of one binade of `r`, and `cos(πa) = sin(π/2 - πa)` of one binade of `a`, are a rotation by `π·2^-s` from a point whose `cos` and `sin` the kernel checks against Taylor sums of `e^(iθ)` at `π` bounded to `2^-230` (`Mathri.Pi.F32.CR.trigPiOK`). [`tools/gen_pif_cert.py`](../tools/gen_pif_cert.py) writes a region per binade, `2^-26 ≤ r < 1/2` and `2^-14 ≤ a < 1/4` (`Mathri.Pi.F32.CR.PiCert`), whose lanes the kernel checks against the midpoints of the output (`Mathri.F32.RegionR.good`). Below `2^-26`, a normal `sin(πr)` scales by a power of two to a lane of the region at `2^-26` (rounding commutes with that scaling, `Mathri.F32.roundAt_mul_two_zpow`), and a subnormal one to the point checks of 22 more regions (`Mathri.F32.RegionR.far`), which keep every binary32 number from the scaled midpoints; within `b` of `2^-126` both ends round to `2^-126`. `cos(πa)` rounds to 1 below `a = 2^-14`. The flagged lanes are the hard cases, each checked directly against enclosures at the ends of its rounding cell (`Mathri.Pi.F32.CR.PiCells`); an input outside the hard cases has a reduced argument outside them, since the inputs with those arguments are all listed. The default build keeps the axioms, because the proof costs minutes of kernel time. `tanpif` keeps its axiom.

The `p0` programs give the correctly rounded result on all 2^32 inputs too, as the exhaustive test shows. Only the bound of the proof cannot tell this at the hard cases.

## Tests

[`tests/exhaustive_pif.c`](../tests/exhaustive_pif.c) checks all 2^32 words against `sinpi`, `cospi` and `tanpi`, computed in double after an exact reduction to `sin(πr)`, `|r| ≤ 1/2`. For `cr`, the inputs where that value is too close to a rounding boundary to settle the result (a few thousand) go to MPFR. It checks the zeros and poles against the rules above, computed apart from both.
