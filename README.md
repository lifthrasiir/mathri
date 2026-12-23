# 🏮 Mathri: Festive Mathematical Library 🎆

**Mathri** is a mathematical library (libm) designed for the verifiable correctness and maximal applicability. In the current iteration, Mathri aims to provide [Lean](https://lean-lang.org/)-verified implementations of elementary functions with different speed-precision trade-offs.

The name "mathri" is named after _[matsuri](https://en.wikipedia.org/wiki/Japanese_festivals)_ and is a parody of [inari](https://github.com/unageek/inari), a Rust **in**terval **ari**thmetic library named after _[Inari](https://en.wikipedia.org/wiki/Inari\_%C5%8Ckami)_. What a terrible pun---sorry.

## Usage

```c
#include "mathri.h"

        float mathri_sinf_p3(float x);
//                   ---- --
//                    |    |
//                    |    +------ Logarithmic precision, ±2^3 ulps
//    Function name --+
//                    |    +------ Correctly rounded
//                    |    |  +--- Lane count, if vectorized
//                   _|__ _| _|_
mathri_f32x16 mathri_sinf_cr_x16(mathri_f32x16 x);
```

Naming rules:

* Every function starts with `mathri_` to avoid conflicts.
* The following function name is currently always an ISO C name. For example, `sin` is a sine function for binary64 and `sinf` is one for binary32.
* The precision suffix follows: `_cr` (correctly rounded), `_in` (interval variant) or `_pN` (maximum error ±2<sup>N</sup> ulps).
* A final `_xN` is the SPMD version on vectors of N lanes (see below): `_x4`, `_x8`, `_x16` for binary32 and `_x2`, `_x4`, `_x8` for binary64, i.e. 128-, 256- and 512-bit vectors.

Each function can be described with a long ladder with increasingly inaccurate programs in-between. The correctly rounded `_cr` is at the bottom, `_p0` is one step higher (conventionally reserved for faithful rounding), and `_p1`, `_p2` and so on are placed increasingly higher, up to 22 (binary32) or 51 (binary64) because no bits would be correct beyond that. Each step pointed by `_pN` is dense and runs the most inaccurate program at that step or lower; if there are only `_p0`, `_p7` and `_p20` programs, `_p1` through `_p6` would be same as `_p0` and `_p8` through `_p19` would be same as `_p7` and so on. This allows for the ABI stability because any update to programs and ladder is completely hidden from the public interface. `abi/exports.txt` lists every public name; `mathri-emit` fails if one would disappear.

Interval variants, `_in`, are out of ladders and compute useful bounds `[lo, hi]` of the exact result: `lo ≤ f(x) ≤ hi`. Bounds are represented by the structure `mathri_<valuetype>_in` with two fields `lo` and `hi` of that value type. Any resulting bounds are guaranteed to be at most 1 ulp wide if finite, and are either [max finite, +∞], [+∞, +∞], [-∞, min finite], [-∞, -∞] or [NaN, NaN] if non-finite. For finite results, it can be thought that they essentially compute the two directed roundings of the exact result at once. Exact values `v` give tight bounds `[v, v]`.

All functions keep their contracts in any standard IEEE 754 rounding mode: round-to-nearest-even (RN), round-down (RD), round-up (RU) and round-to-zero (RZ). In particular `_cr` always returns *the* exact result rounded accordingly. The scalar correctly rounded functions (`_cr`) raise the exceptions ISO C Annex F requires, but may also raise inexact or underflow when not required; the flags of `_pN`, `_in` and the vectorized functions are unspecified. In absolutely no circumstances `errno` is set. There is also absolutely no guarantee about the choice of implementations---for example, vectorized implementations sometimes differ from their scalar counterparts (typically for performance). FMA (fused multiply-add) is recommended but not required; any function requiring FMA has an FMA-free alternative path.

When `MATHRI_IMPLS` is set to 1 (typically for tests), `mathri.h` also declares every internal implementation function as `mathri_impl_<func>_<prec>` and also two tables `mathri_impls` and `mathri_exports`. They can be used to enumerate all available implementations for given function.

## Functions

| Function | Best libm | `_cr` | `_p0` | `_in` | Assumptions for `_cr` |
|----------|-------------|-------|-------|-------|-----------------------|
| **[`acos`](docs/atan.md)** | 72.4ᵍ / 22.4ᶜ | 75.0 / 33.0 | 57.4 / 14.1 | 96.7 / 36.8 | [`acos_tmd`](Mathri/Atan/F64/CR/TMD.lean#L48) |
| **[`acosf`](docs/atanf.md)** | 42.6ᶜ / 16.9ᶜ | 46.7 / 9.0 | 50.4 / 9.2 | 118 / 27.7 | ([`acosf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L169)) |
| **[`acosh`](docs/asinh.md)** | 84.0ᶜ / 17.6ᵃ | 92.3 / 27.2 | 81.1 / 18.0 | 129 / 30.7 | [`acosh_tmd`](Mathri/Asinh/F64/CR/AcoshTMD.lean#L39) |
| **[`acoshf`](docs/asinhf.md)** | 45.0ᵃ / 6.0ᵃ | 78.7 / 9.7 | 61.6 / 6.3 | 98.7 / 14.1 | ([`acoshf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L384)) |
| **[`acospi`](docs/acospi.md)** | 79.3ᶜ / 30.3ᶜ | 92.6 / 38.6 | 78.1 / 30.7 | 111 / 39.6 | [`acospi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L78), [`acospi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L68) |
| **[`acospif`](docs/acospif.md)** | 41.5ᶜ / 7.9ᶜ | 105 / 11.0 | 105 / 11.0 | 121 / 12.9 | ([`acospif_cell`](Mathri/Atanpi/F32/CR/AcosTMD.lean#L127)) |
| **[`asin`](docs/atan.md)** | 74.3ᵍ / 22.2ᶜ | 83.5 / 31.0 | 64.4 / 12.6 | 105 / 35.3 | [`asin_tmd`](Mathri/Atan/F64/CR/TMD.lean#L45) |
| **[`asinf`](docs/atanf.md)** | 42.6ᶜ / 16.5ᶜ | 45.7 / 9.4 | 52.1 / 7.0 | 121 / 19.6 | ([`asinf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L111)) |
| **[`asinh`](docs/asinh.md)** | 97.0ᶜ / 26.1ᶜ | 104 / 26.7 | 93.2 / 18.7 | 129 / 29.8 | [`asinh_tmd`](Mathri/Asinh/F64/CR/TMD.lean#L40) |
| **[`asinhf`](docs/asinhf.md)** | 50.4ᵃ / 11.0ᵃ | 96.1 / 11.4 | 63.6 / 7.0 | 115 / 15.8 | ([`asinhf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L222)) |
| **[`asinpi`](docs/asinpi.md)** | 93.4ᶜ / 35.9ᶜ | 101 / 36.5 | 86.3 / 28.9 | 120 / 39.4 | [`asinpi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L75), [`asinpi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L63) |
| **[`asinpif`](docs/asinpif.md)** | 41.6ᶜ / 7.9ᶜ | 105 / 9.8 | 105 / 9.8 | 121 / 11.7 | ([`asinpif_cell`](Mathri/Atanpi/F32/CR/AsinTMD.lean#L282)) |
| **[`atan`](docs/atan.md)** | 85.5ᵍ / 24.7ᶜ | 87.4 / 13.3 | 71.1 / 9.1 | 140 / 33.9 | [`atan_tmd`](Mathri/Atan/F64/CR/TMD.lean#L42) |
| **[`atan2`](docs/atan2.md)** | 74.3ᶜ / 19.8ᶜ | 134 / 41.5 | 106 / 16.1 | 167 / 57.5 | [`atan2_tmd`](Mathri/Atan2/F64/CR/TMD.lean#L43) |
| **[`atan2f`](docs/atan2f.md)** | 69.7ᶜ / 14.0ᶜ | 104 / 35.0 | 82.4 / 11.5 | 118 / 37.8 | [`atan2f_tmd`](Mathri/Atan2/F32/CR/TMD.lean#L40) |
| **[`atan2pi`](docs/atan2pi.md)** | 123ᶜ / 41.5ᶜ | 153 / 47.5 | 133 / 36.6 | 173 / 52.4 | [`atan2pi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L82), [`atan2pi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L73) |
| **[`atan2pif`](docs/atan2pif.md)** | 70.8ᶜ / 16.1ᶜ | 106 / 33.3 | 103 / 30.1 | 116 / 43.2 | ([`atan2pif_tmd`](Mathri/Atanpi/F32/CR/Atan2TMD.lean#L47)) |
| **[`atanf`](docs/atanf.md)** | 49.9ᵃ / 16.5ᵃ | 70.6 / 7.0 | 72.4 / 15.2 | 85.6 / 8.2 | ([`atanf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L76)) |
| **[`atanh`](docs/asinh.md)** | 77.8ᵃ / 21.3ᵃ | 92.6 / 23.0 | 82.6 / 15.2 | 118 / 26.5 | [`atanh_tmd`](Mathri/Asinh/F64/CR/AtanhTMD.lean#L44) |
| **[`atanhf`](docs/asinhf.md)** | 48.0ᶜ / 10.2ᶜ | 77.5 / 9.8 | 60.4 / 7.0 | 97.4 / 13.6 | ([`atanhf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L415)) |
| **[`atanpi`](docs/atanpi.md)** | 121ᶜ / 38.7ᶜ | 132 / 32.5 | 105 / 19.0 | 153 / 36.9 | [`atanpi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L72), [`atanpi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L58) |
| **[`atanpif`](docs/atanpif.md)** | 60.3ᶜ / 20.3ᶜ | 73.8 / 7.1 | 73.8 / 7.1 | 88.6 / 8.7 | ([`atanpif_cell`](Mathri/Atanpi/F32/CR/TMD.lean#L193)) |
| **[`cbrt`](docs/cbrt.md)** | 50.1ᵃ / 7.0ᵃ | 89.7 / 18.6 | 89.7 / 18.6 | 84.0 / 18.3 | — |
| **[`cbrtf`](docs/cbrtf.md)** | 41.3ᶜ / 8.1ᵃ | 46.6 / 7.0 | 46.6 / 7.0 | 62.1 / 8.1 | — |
| **[`compoundn`](docs/compoundn.md)** | — | — | 104 / 31.9 | — | — |
| **[`compoundnf`](docs/compoundn.md)** | — | 84.3 / 27.5 | 69.4 / 16.1 | 115 / 80.0 | — |
| **[`cos`](docs/cos.md)** | 61.9ᶜ / 13.0ᶜ | 71.2 / 21.8 | 46.2 / 8.7 | 91.7 / 23.8 | [`cos_tmd`](Mathri/Cos/F64/CR/TMD.lean#L43) |
| **[`cosf`](docs/cosf.md)** | 43.5ᶜ / 10.0ᶜ | 45.3 / 8.0 | 51.6 / 9.1 | 67.2 / 11.1 | ([`cosf_tmd`](Mathri/Cos/F32/CR/TMD.lean#L98), [`cosf_cell`](Mathri/Cos/F32/CR/CellPoly/TMD.lean#L343)) |
| **[`cosh`](docs/sinh.md)** | 58.2ᵃ / 15.2ᵃ | 54.0 / 16.9 | 49.6 / 13.1 | 84.3 / 18.8 | [`cosh_tmd`](Mathri/Sinh/F64/CR/TMD.lean#L40) |
| **[`coshf`](docs/sinhf.md)** | 38.6ᵃ / 8.1ᵃ | 63.9 / 13.4 | 53.1 / 10.5 | 84.9 / 16.8 | ([`coshf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L96), [`coshf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L115)) |
| **[`cospi`](docs/pi.md)** | 48.1ᵃ / 18.2ᶜ | 70.0 / 20.9 | 45.0 / 8.0 | 91.9 / 23.7 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`cospif`](docs/pif.md)** | 42.1ᶜ / 6.0ᶜ | 46.9 / 8.0 | 55.6 / 8.0 | 69.2 / 11.2 | ([`cospif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L120), [`cospif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L596)) |
| **[`erf`](docs/erf.md)** | 70.5ᵍ / 18.3ᶜ | 78.1 / 20.9 | 68.3 / 12.7 | 95.3 / 24.6 | [`erf_tmd`](Mathri/Erf/F64/CR/TMD.lean#L47) |
| **[`erfc`](docs/erfc.md)** | 72.7ᵍ / 32.5ᵃ | 95.9 / 28.9 | 94.1 / 29.9 | 126 / 39.0 | [`erfc_tmd`](Mathri/Erfc/F64/CR/TMD.lean#L52) |
| **[`erfcf`](docs/erfcf.md)** | 67.0ᶜ / 12.9ᶜ | 70.3 / 26.7 | 70.3 / 26.7 | 85.4 / 28.3 | ([`erfcf_cell`](Mathri/Erfc/F32/CR/TMD.lean#L85)) |
| **[`erff`](docs/erff.md)** | 49.6ᶜ / 10.3ᵃ | 61.0 / 14.7 | 76.8 / 16.0 | 76.1 / 15.7 | ([`erff_cell`](Mathri/Erf/F32/CR/TMD.lean#L52)) |
| **[`exp`](docs/exp.md)** | 35.6ᵍ / 5.7ᵍ | 57.4 / 11.6 | 53.0 / 10.0 | 64.1 / 12.1 | [`exp_tmd`](Mathri/Exp/F64/CR/TMD.lean#L42) |
| **[`exp10`](docs/exp10.md)** | 36.5ᵍ / 6.0ᵍ | 57.1 / 12.6 | 52.4 / 10.0 | 65.3 / 13.1 | [`exp10_tmd`](Mathri/Exp10/F64/CR/TMD.lean#L46) |
| **[`exp10f`](docs/exp10f.md)** | 38.8ᵍ / 5.0ᵃᵍ | 41.3 / 6.0 | 41.3 / 6.0 | 56.7 / 7.0 | [`exp10f_cell`](Mathri/Exp10/F32/CR/TMD.lean#L103) |
| **[`exp10m1`](docs/exp10m1.md)** | 77.5ᶜ / 30.1ᶜ | 69.1 / 13.8 | 56.6 / 10.8 | 91.7 / 26.9 | [`exp10m1_tmd`](Mathri/Exp10m1/F64/CR/TMD.lean#L45) |
| **[`exp10m1f`](docs/exp10m1f.md)** | 47.3ᶜ / 12.5ᶜ | 61.5 / 8.4 | 61.5 / 8.4 | 77.4 / 10.0 | [`exp10m1f_cell`](Mathri/Exp10m1/F32/CR/TMD.lean#L78) |
| **[`exp2`](docs/exp2.md)** | 32.8ᵍ / 5.6ᵍ | 43.3 / 7.0 | 28.7 / 5.0 | 57.4 / 9.1 | [`exp2_tmd`](Mathri/Exp2/F64/CR/TMD.lean#L42) |
| **[`exp2f`](docs/exp2f.md)** | 31.4ᶜ / 4.5ᵃᵍ | 38.0 / 6.0 | 38.1 / 7.0 | 69.9 / 9.1 | ([`exp2f_cell`](Mathri/Exp2/F32/CR/TMD.lean#L87)) |
| **[`exp2m1`](docs/exp2m1.md)** | 78.1ᶜ / 30.4ᶜ | 62.9 / 16.5 | 50.2 / 9.6 | 92.4 / 31.4 | [`exp2m1_tmd`](Mathri/Exp2m1/F64/CR/TMD.lean#L46) |
| **[`exp2m1f`](docs/exp2m1f.md)** | 49.0ᶜ / 10.8ᶜ | 60.8 / 8.3 | 60.8 / 8.3 | 77.0 / 10.3 | [`exp2m1f_cell`](Mathri/Exp2m1/F32/CR/TMD.lean#L223) |
| **[`expf`](docs/expf.md)** | 35.7ᵃ / 4.5ᵃ | 41.0 / 5.0 | 43.4 / 8.0 | 75.2 / 9.4 | ([`expf_cell`](Mathri/Exp/F32/CR/TMD.lean#L127)) |
| **[`expm1`](docs/expm1.md)** | 53.3ᵃ / 14.9ᶜ | 61.4 / 14.1 | 55.8 / 10.0 | 95.8 / 28.3 | [`expm1_tmd`](Mathri/Expm1/F64/CR/TMD.lean#L45) |
| **[`expm1f`](docs/expm1f.md)** | 44.1ᶜ / 8.7ᶜ | 71.9 / 10.2 | 45.2 / 7.0 | 85.5 / 12.0 | [`expm1f_cell`](Mathri/Expm1/F32/CR/TMD.lean#L145) |
| **[`hypot`](docs/hypot.md)** | 43.8ᵃ / 5.0ᵃ | 44.9 / 8.4 | 40.4 / 5.0 | 67.4 / 13.0 | — |
| **[`hypotf`](docs/hypotf.md)** | 29.1ᵍ / 4.0ᵃ | 33.0 / 5.0 | 33.0 / 5.0 | 59.4 / 7.0 | — |
| **[`lgamma`](docs/lgamma.md)** | 126ᵍ / 52.4ᶜ | — | 170 / 75.4 | — | — |
| **[`lgammaf`](docs/lgamma.md)** | 88.6ᶜ / 53.0ᶜ | 218 / 66.9 | 189 / 59.3 | 234 / 69.2 | ([`lgammaf_cell`](Mathri/Lgamma/F32/CR/TMD.lean#L1057)) |
| **[`log`](docs/log.md)** | 47.3ᵍ / 9.4ᵍ | 63.6 / 15.2 | 53.4 / 9.1 | 83.7 / 17.5 | [`log_tmd`](Mathri/Log/F64/CR/TMD.lean#L39) |
| **[`log10`](docs/log10.md)** | 50.2ᵃ / 13.6ᶜ | 63.5 / 15.1 | 53.3 / 9.1 | 84.4 / 18.0 | [`log10_tmd`](Mathri/Log10/F64/CR/TMD.lean#L51) |
| **[`log10f`](docs/log10f.md)** | 37.0ᶜ / 5.5ᵃ | 51.6 / 7.5 | 47.4 / 8.0 | 72.3 / 10.2 | [`log10f_cell`](Mathri/Log10/F32/CR/TMD.lean#L146) |
| **[`log10p1`](docs/log10p1.md)** | 102ᶜ / 27.4ᶜ | 86.0 / 21.9 | 72.3 / 13.5 | 118 / 26.9 | [`log10p1_tmd`](Mathri/Log10p1/F64/CR/TMD.lean#L55) |
| **[`log10p1f`](docs/log10p1f.md)** | 41.6ᶜ / 7.4ᶜ | 69.3 / 11.1 | 69.1 / 11.1 | 84.9 / 13.2 | [`log10p1f_cell`](Mathri/Log10p1/F32/CR/TMD.lean#L461) |
| **[`log1p`/`logp1`](docs/log1p.md)** | 55.6ᵃ / 13.3ᶜ | 82.4 / 20.6 | 71.8 / 13.0 | 118 / 25.2 | [`log1p_tmd`](Mathri/Log1p/F64/CR/TMD.lean#L46), [`log1p_tmd_small`](Mathri/Log1p/F64/CR/TMD.lean#L59) |
| **[`log1pf`/`logp1f`](docs/log1pf.md)** | 42.3ᵃ / 7.0ᵃ | 57.6 / 9.0 | 47.7 / 7.0 | 72.7 / 10.3 | [`log1pf_cell`](Mathri/Log1p/F32/CR/TMD.lean#L253) |
| **[`log2`](docs/log2.md)** | 44.7ᵍ / 9.2ᵍ | 62.4 / 13.5 | 49.6 / 9.0 | 80.4 / 16.2 | [`log2_tmd`](Mathri/Log2/F64/CR/TMD.lean#L40) |
| **[`log2f`](docs/log2f.md)** | 35.8ᶜ / 5.5ᵃ | 48.4 / 6.5 | 43.6 / 7.0 | 87.3 / 11.0 | ([`log2f_cell`](Mathri/Log2/F32/CR/CellPoly/TMD.lean#L255)) |
| **[`log2p1`](docs/log2p1.md)** | 110ᶜ / 34.4ᶜ | 83.7 / 20.2 | 70.0 / 12.5 | 101 / 21.9 | [`log2p1_tmd`](Mathri/Log2p1/F64/CR/TMD.lean#L44) |
| **[`log2p1f`](docs/log2p1f.md)** | 41.5ᶜ / 8.1ᶜ | 67.1 / 9.5 | 62.2 / 9.0 | 88.2 / 12.8 | [`log2p1f_cell`](Mathri/Log2p1/F32/CR/TMD.lean#L687) |
| **[`logf`](docs/logf.md)** | 35.9ᵃ / 5.7ᵍ | 51.6 / 7.5 | 47.6 / 7.0 | 84.3 / 10.1 | ([`logf_cell`](Mathri/Log/F32/CR/CellPoly/TMD.lean#L144)) |
| **[`pow`](docs/pow.md)** | 80.0ᵍ / 15.8ᵍ | 95.2 / 32.3 | 75.6 / 17.6 | 131 / 41.0 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L62) (integer `y` from -180 to 13113) |
| **[`powf`](docs/powf.md)** | 65.8ᵍ / 9.3ᵃ | 83.1 / 13.5 | 73.7 / 10.5 | 112 / 22.7 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73) |
| **[`pown`](docs/pow.md)** | — | 68.6 / 30.1 | 50.6 / 17.6 | 86.6 / 38.4 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L62) (`n` from -180 to 13113) |
| **[`powr`](docs/pow.md)** | — | 95.2 / 32.4 | 75.6 / 17.6 | 131 / 40.7 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L62) (integer `y` from -180 to 13113) |
| **[`pownf`](docs/powf.md)** | — | 49.1 / 13.3 | 40.2 / 11.2 | 67.8 / 22.4 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73), [`pownf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L84) |
| **[`powrf`](docs/powf.md)** | — | 83.1 / 13.4 | 73.6 / 10.4 | 112 / 22.7 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73) |
| **[`rootn`](docs/rootn.md)** | — | — | 120 / 31.4 | — | — |
| **[`rootnf`](docs/rootn.md)** | — | 95.0 / 17.2 | 73.9 / 10.0 | 108 / 68.7 | [`rootnf_tmd`](Mathri/Rootn/F32/CR/TMD.lean#L43), [`rootnf_in_tmd`](Mathri/Rootn/F32/IN/TMD.lean#L41) |
| **[`rsqrt`](docs/rsqrt.md)** | 38.8ᶜ / 5.1ᶜ | 79.5 / 13.6 | 79.5 / 13.6 | 73.8 / 12.8 | — |
| **[`rsqrtf`](docs/rsqrtf.md)** | 37.2ᶜ / 4.3ᶜ | 30.1 / 4.0 | 30.1 / 4.0 | 45.1 / 4.5 | — |
| **[`sin`](docs/sin.md)** | 61.6ᶜ / 12.8ᶜ | 71.4 / 21.8 | 43.4 / 8.4 | 93.3 / 24.2 | [`sin_tmd`](Mathri/Sin/F64/CR/TMD.lean#L43) |
| **[`sinf`](docs/sinf.md)** | 43.2ᶜ / 7.3ᶜ | 44.2 / 8.0 | 51.3 / 9.4 | 65.7 / 10.9 | ([`sinf_tmd`](Mathri/Sin/F32/CR/TMD.lean#L95), [`sinf_cell`](Mathri/Sin/F32/CR/CellPoly/TMD.lean#L320)) |
| **[`sinh`](docs/sinh.md)** | 59.7ᵃ / 15.5ᵃ | 63.1 / 21.7 | 55.5 / 14.3 | 90.9 / 25.0 | [`sinh_tmd`](Mathri/Sinh/F64/CR/SinhTMD.lean#L40) |
| **[`sinhf`](docs/sinhf.md)** | 42.1ᵃ / 10.2ᶜ | 73.6 / 10.5 | 61.6 / 9.0 | 89.8 / 18.9 | ([`sinhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L91), [`sinhf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L78)) |
| **[`sinpi`](docs/pi.md)** | 47.6ᵃ / 17.4ᶜ | 69.7 / 21.1 | 44.1 / 8.0 | 91.7 / 23.8 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`sinpif`](docs/pif.md)** | 43.2ᵃ / 8.1ᶜ | 56.4 / 8.1 | 65.0 / 8.0 | 71.7 / 11.2 | ([`sinpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L115), [`sinpif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L592)) |
| **[`tan`](docs/tan.md)** | 78.6ᵃ / 22.3ᵃ | 106 / 39.0 | 70.6 / 18.5 | 129 / 41.5 | [`tan_tmd`](Mathri/Tan/F64/CR/TMD.lean#L55) |
| **[`tanf`](docs/tanf.md)** | 53.4ᶜ / 10.0ᶜ | 56.0 / 10.9 | 64.9 / 9.4 | 78.0 / 13.9 | ([`tanf_tmd`](Mathri/Tan/F32/CR/TMD.lean#L128), [`tanf_cell`](Mathri/Tan/F32/CR/CellPoly/TMD.lean#L473)) |
| **[`tanh`](docs/sinh.md)** | 56.9ᵃ / 13.0ᵃ | 91.0 / 19.6 | 81.8 / 13.5 | 113 / 24.1 | [`tanh_tmd`](Mathri/Sinh/F64/CR/TanhTMD.lean#L44) |
| **[`tanhf`](docs/sinhf.md)** | 41.8ᶜ / 8.1ᶜ | 70.0 / 9.8 | 72.4 / 10.8 | 97.3 / 12.7 | ([`tanhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L101), [`tanhf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L148)) |
| **[`tanpi`](docs/pi.md)** | 56.0ᵃ / 17.7ᶜ | 106 / 39.2 | 74.6 / 27.6 | 135 / 45.7 | [`tanpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L65), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`tanpif`](docs/pif.md)** | 43.7ᶜ / 8.3ᶜ | 68.6 / 10.4 | 76.8 / 10.7 | 83.8 / 14.1 | ([`tanpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L125), [`tanpif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L600)) |
| **[`tgamma`](docs/tgamma.md)** | 130ᶜ / 61.6ᵃ | — | 171 / 54.3 | — | — |
| **[`tgammaf`](docs/tgamma.md)** | 63.6ᶜ / 36.0ᶜ | 118 / 46.6 | 91.8 / 45.3 | 135 / 47.2 | ([`tgammaf_cell`](Mathri/Tgamma/F32/CR/TMD.lean#L191)) |

Here each timing reads **latency / (reciprocal) throughput** in core cycles of an Apple M4: latency per call with each input depending on the previous result, throughput per element. The inputs are typical ones (e.g. `|y| ≤ 4` for the powers); [docs/timings.md](docs/timings.md) says how and on what they were measured, with the versions of the libraries. **Best libm** is the best of three libraries, for latency and for throughput separately, each marked by the library it comes from: ᵃ Apple's libm (macOS), ᶜ [CORE-MATH](https://core-math.gitlabpages.inria.fr/) and ᵍ glibc, several marks when they tie to the digits shown. Every library's own timings, in every rounding mode, and more timings and detailed notes are on the page linked from the function's name.

Each program comes with a Lean theorem (named in `mathri.h`) stating its error bound in ulps of the exact result. Normally Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) are enough, but `_cr` functions are prone to the [table-maker's dilemma](https://en.wikipedia.org/wiki/Rounding#Table-maker's_dilemma) (TMD) so they require additional TMD axioms, mostly adopted from CORE-MATH's lists of hard-to-round inputs. In order to save the checking time, binary32 functions also require TMD "axioms" which are separately proven from the optional target `MathriTMD` ([`MathriTMD.lean`](MathriTMD.lean)); they are denoted in parentheses. Where no search of hard-to-round inputs exists, there is no axiom either: a `_cr` function may then find that it cannot round its result, and reports the call on stderr and exits instead of returning (no input is known to do so). The theorem says that a run that returns is correctly rounded, and that no run fails where the axiom applies, which the table gives after its name.

## Building

The C sources in [`c/`](c/) are generated from the proofs and committed, so Lean is not needed to use them:

```sh
make -C c -j                         # c/build/libmathri.a, with -O3 -march=native by default
make -C c -j CFLAGS='-O2 -mfma'      # or your own flags; the required ones below are always added
```

Link `c/build/libmathri.a` and include `c/mathri.h`; the build prints `MATHRI_FMA` (below). Any other build system can do the same: compile every `.c` file under `c/`, preferably into a static library so that only the functions in use get linked. The C is C99 with GNU C vector extensions (GCC or Clang) and no dependencies, not even libm. `mathri.h` can be read from C++ as well, and by other compilers (MSVC) for the scalar functions alone. The proofs rely on IEEE 754 binary32 and binary64 semantics, so it has to be compiled with:

* `-ffp-contract=off`, and no `-ffast-math`,
* `FLT_EVAL_METHOD == 0`.

The C refuses to compile when it can detect a violation.

**Enable FMA whenever possible, e.g. `-mfma` on x86-64.** It is essential for the performance and alternative implementations are significantly slower. `c/Makefile` already does so with its default flags; this only matters for your own flags or build system. FMA is used when the target has one (`__FMA__` or `__ARM_FEATURE_FMA`, e.g. `-mfma` on x86-64) and `MATHRI_NO_FMA` is not defined; `MATHRI_FMA` tells which way it went. Each function checks the rounding mode on entry, which costs about one cycle; `-DMATHRI_RM_GUARD=0` drops the check for callers that never leave round-to-nearest. A few correctly rounded functions (`mathri_atan2_cr`, and `mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` unless the exponent is an integer from -180 to 13113) are not covered by their axioms for every input, and abort with a message on an input harder to round than their proofs allow. For the three powers this holds in every rounding mode, as for their interval versions (`_in`): a call that returns is correct.

To check the proofs and generate the C again, you need Lean (the version in `lean-toolchain`) with Lake:

```sh
tools/buildpar.py                    # checks every proof within a memory budget (a plain `lake build` may run out)
tools/buildpar.py --root MathriTMD   # optional: proves the axioms in parentheses above (~10 minutes each)
lake build mathri-emit               # the C printer
.lake/build/bin/mathri-emit c        # writes c/
tools/reftab.py                      # downloads the reference tables for the exhaustive tests
tools/check_c.py                     # tests binary32 against MPFR (exhaustively for one argument)
tools/check_c64.py                   # tests binary64 on random and hard-to-round inputs against MPFR
```

The tests compile the C into their own archives under `build/` (with test-only code and `-O2`); link `c/build/libmathri.a` instead.

`mathri-emit` only prints functions whose proofs have been checked, and does not compile if any of them rests on an axiom beyond Lean's three and the TMD axioms. See [`DEVELOPING.md`](DEVELOPING.md) for more.

## Bibliography

- Alexei Sibidanov, Paul Zimmermann and Stéphane Glondu. **The CORE-MATH Project.** 29th IEEE Symposium on Computer Arithmetic (ARITH 2022). <https://core-math.gitlabpages.inria.fr/>. The source of the hard-to-round inputs behind the binary64 TMD axioms, and the reference for the correctly rounded functions.
- Robert Joseph George, Will Adkisson and Anima Anandkumar. **FloatLib: Verified Floating-Point Arithmetic in Lean.** arXiv:2609.19352, 2026. <https://arxiv.org/abs/2609.19352>, <https://github.com/lean-dojo/FloatLib>. The floating-point model that every proof here is stated in.
- Vincent Lefèvre, Tue Ly and Paul Zimmermann. **Computing Hard-to-Round Cases of sin, cos, tan in Double Precision.** 33rd IEEE International Symposium on Computer Arithmetic (ARITH 2026). <https://www.arith2026.org/papers/Computing%20hard-to-round%20cases%20of%20sin_2C%20cos_2C%20tan%20in%20double%20precisio.pdf>. The search for the binary64 hard-to-round cases of `sin`, `cos` and `tan` that the TMD axioms' margin is taken from.

## License

Mathri is a Public Domain ([equivalent](./LICENSE.txt)) software. This software was mostly written by Gemini 4 Neon and Claude Opus 5.5, after multiple false starts (either by hand or by agents).

