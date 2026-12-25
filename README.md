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
* The following function name is the ISO C name where there is one, and otherwise the usual one (of C++17, SciPy or Cephes). For example, `sin` is a sine function for binary64 and `sinf` is one for binary32.
* The precision suffix follows: `_cr` (correctly rounded), `_in` (interval variant) or `_pN` (maximum error ±2<sup>N</sup> ulps).
* A final `_xN` is the SPMD version on vectors of N lanes (see below): `_x4`, `_x8`, `_x16` for binary32 and `_x2`, `_x4`, `_x8` for binary64, i.e. 128-, 256- and 512-bit vectors.

Each function can be described with a long ladder with increasingly inaccurate programs in-between. The correctly rounded `_cr` is at the bottom, `_p0` is one step higher (conventionally reserved for faithful rounding), and `_p1`, `_p2` and so on are placed increasingly higher, up to 22 (binary32) or 51 (binary64) because no bits would be correct beyond that. Each step pointed by `_pN` is dense and runs the most inaccurate program at that step or lower; if there are only `_p0`, `_p7` and `_p20` programs, `_p1` through `_p6` would be same as `_p0` and `_p8` through `_p19` would be same as `_p7` and so on. This allows for the ABI stability because any update to programs and ladder is completely hidden from the public interface. `abi/exports.txt` and, for the special functions, `abi/exports_special.txt` list every public name; the printers fail if one would disappear.

Interval variants, `_in`, are out of ladders and compute useful bounds `[lo, hi]` of the exact result: `lo ≤ f(x) ≤ hi`. Bounds are represented by the structure `mathri_<valuetype>_in` with two fields `lo` and `hi` of that value type. Any resulting bounds are guaranteed to be at most 1 ulp wide if finite, and are either [max finite, +∞], [+∞, +∞], [-∞, min finite], [-∞, -∞] or [NaN, NaN] if non-finite. For finite results, it can be thought that they essentially compute the two directed roundings of the exact result at once. Exact values `v` give tight bounds `[v, v]`.

All functions keep their contracts in any standard IEEE 754 rounding mode: round-to-nearest-even (RN), round-down (RD), round-up (RU) and round-to-zero (RZ). In particular `_cr` always returns *the* exact result rounded accordingly. The scalar correctly rounded functions (`_cr`) raise the exceptions ISO C Annex F requires, but may also raise inexact or underflow when not required; the flags of `_pN`, `_in` and the vectorized functions are unspecified. In absolutely no circumstances `errno` is set. There is also absolutely no guarantee about the choice of implementations---for example, vectorized implementations sometimes differ from their scalar counterparts (typically for performance). FMA (fused multiply-add) is recommended but not required; any function requiring FMA has an FMA-free alternative path.

When `MATHRI_IMPLS` is set to 1 (typically for tests), `mathri.h` also declares every internal implementation function as `mathri_impl_<func>_<prec>` and also two tables `mathri_impls` and `mathri_exports`. They can be used to enumerate all available implementations for given function.

## Functions

The functions without a timing below are the special functions: `mathri_special.h`, which includes `mathri.h`, declares them, by the same rules. The others are in `mathri.h`.

| Function | Best libm | `_cr` | `_p0` | `_in` | Assumptions for `_cr` |
|----------|-------------|-------|-------|-------|-----------------------|
| **[`acos`](docs/atan.md)** | 72.4ᵍ / 22.4ᶜ | 56.4 / 21.0 | 56.6 / 14.1 | 93.4 / 35.8 | [`acos_tmd`](Mathri/Atan/F64/CR/TMD.lean#L48) |
| **[`acosf`](docs/atanf.md)** | 42.6ᶜ / 16.9ᶜ | 45.8 / 8.5 | 45.8 / 8.5 | 118 / 27.6 | ([`acosf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L169)) |
| **[`acosh`](docs/asinh.md)** | 84.0ᶜ / 17.6ᵃ | 63.4 / 14.8 | 63.4 / 14.8 | 127 / 30.0 | [`acosh_tmd`](Mathri/Asinh/F64/CR/AcoshTMD.lean#L39) |
| **[`acoshf`](docs/asinhf.md)** | 45.0ᵃ / 6.0ᵃ | 37.7 / 5.0 | 37.7 / 5.0 | 103 / 14.7 | ([`acoshf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L384)) |
| **[`acospi`](docs/acospi.md)** | 79.3ᶜ / 30.3ᶜ | 57.8 / 23.6 | 57.8 / 23.6 | 107 / 38.6 | [`acospi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L78), [`acospi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L68) |
| **[`acospif`](docs/acospif.md)** | 41.5ᶜ / 7.9ᶜ | 45.5 / 8.5 | 45.5 / 8.5 | 121 / 13.4 | ([`acospif_cell`](Mathri/Atanpi/F32/CR/AcosTMD.lean#L127)) |
| **[`asin`](docs/atan.md)** | 74.3ᵍ / 22.2ᶜ | 73.0 / 19.0 | 63.3 / 12.5 | 103 / 34.5 | [`asin_tmd`](Mathri/Atan/F64/CR/TMD.lean#L45) |
| **[`asinf`](docs/atanf.md)** | 42.6ᶜ / 16.5ᶜ | 47.1 / 7.5 | 51.1 / 7.0 | 121 / 19.7 | ([`asinf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L111)) |
| **[`asinh`](docs/asinh.md)** | 97.0ᶜ / 26.1ᶜ | 77.3 / 15.6 | 77.3 / 15.6 | 139 / 31.1 | [`asinh_tmd`](Mathri/Asinh/F64/CR/TMD.lean#L40) |
| **[`asinhf`](docs/asinhf.md)** | 50.4ᵃ / 11.0ᵃ | 49.3 / 7.3 | 63.6 / 7.0 | 115 / 16.1 | ([`asinhf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L222)) |
| **[`asinpi`](docs/asinpi.md)** | 93.4ᶜ / 35.9ᶜ | 75.3 / 20.6 | 75.3 / 20.6 | 117 / 37.4 | [`asinpi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L75), [`asinpi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L63) |
| **[`asinpif`](docs/asinpif.md)** | 41.6ᶜ / 7.9ᶜ | 46.8 / 7.5 | 46.8 / 7.5 | 121 / 12.4 | ([`asinpif_cell`](Mathri/Atanpi/F32/CR/AsinTMD.lean#L282)) |
| **[`atan`](docs/atan.md)** | 85.5ᵍ / 24.7ᶜ | 71.8 / 8.8 | 71.1 / 9.1 | 139 / 33.3 | [`atan_tmd`](Mathri/Atan/F64/CR/TMD.lean#L42) |
| **[`atan2`](docs/atan2.md)** | 74.3ᶜ / 19.8ᶜ | 69.8 / 19.0 | 107 / 16.2 | 167 / 52.5 | [`atan2_tmd`](Mathri/Atan2/F64/CR/TMD.lean#L43) |
| **[`atan2f`](docs/atan2f.md)** | 69.7ᶜ / 14.0ᶜ | 54.8 / 8.2 | 54.8 / 8.2 | 117 / 34.5 | [`atan2f_tmd`](Mathri/Atan2/F32/CR/TMD.lean#L40) |
| **[`atan2pi`](docs/atan2pi.md)** | 123ᶜ / 41.5ᶜ | 72.5 / 20.1 | 72.5 / 20.1 | 172 / 49.3 | [`atan2pi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L82), [`atan2pi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L73) |
| **[`atan2pif`](docs/atan2pif.md)** | 70.8ᶜ / 16.1ᶜ | 55.2 / 8.2 | 55.2 / 8.2 | 116 / 34.2 | ([`atan2pif_tmd`](Mathri/Atanpi/F32/CR/Atan2TMD.lean#L47)) |
| **[`atanf`](docs/atanf.md)** | 49.9ᵃ / 16.5ᵃ | 51.5 / 7.7 | 51.5 / 7.7 | 85.8 / 8.5 | ([`atanf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L76)) |
| **[`atanh`](docs/asinh.md)** | 77.8ᵃ / 21.3ᵃ | 54.8 / 13.3 | 54.8 / 13.3 | 128 / 28.5 | [`atanh_tmd`](Mathri/Asinh/F64/CR/AtanhTMD.lean#L44) |
| **[`atanhf`](docs/asinhf.md)** | 48.0ᶜ / 10.2ᶜ | 51.7 / 7.0 | 51.7 / 7.0 | 96.9 / 13.9 | ([`atanhf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L415)) |
| **[`atanpi`](docs/atanpi.md)** | 121ᶜ / 38.7ᶜ | 72.4 / 10.0 | 72.4 / 10.0 | 152 / 36.3 | [`atanpi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L72), [`atanpi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L58) |
| **[`atanpif`](docs/atanpif.md)** | 60.3ᶜ / 20.3ᶜ | 51.4 / 7.7 | 51.4 / 7.7 | 88.7 / 9.1 | ([`atanpif_cell`](Mathri/Atanpi/F32/CR/TMD.lean#L193)) |
| **[`cbrt`](docs/cbrt.md)** | 50.1ᵃ / 7.0ᵃ | 43.2 / 8.9 | 43.2 / 8.9 | 84.2 / 18.3 | — |
| **[`cbrtf`](docs/cbrtf.md)** | 41.3ᶜ / 8.1ᵃ | 41.7 / 6.0 | 41.7 / 6.0 | 62.4 / 8.1 | — |
| **[`compoundn`](docs/compoundn.md)** | — | 93.9 / 33.8 | 103 / 32.5 | 104 / 37.0 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L62), [`pow_in_tmd`](Mathri/Pow/F64/IN/TMD.lean#L42),<br>[`compoundn_over_tmd`](Mathri/Compoundn/F64/CR/TMD.lean#L33)<br>(`1 + x` exact, `n` in [-180,13113]) |
| **[`compoundnf`](docs/compoundn.md)** | — | 84.4 / 27.6 | 69.5 / 16.1 | 114 / 79.5 | — |
| **[`cos`](docs/cos.md)** | 61.9ᶜ / 13.0ᶜ | 46.8 / 9.9 | 45.9 / 9.1 | 90.9 / 23.2 | [`cos_tmd`](Mathri/Cos/F64/CR/TMD.lean#L43) |
| **[`cosf`](docs/cosf.md)** | 43.5ᶜ / 10.0ᶜ | 39.5 / 9.0 | 39.5 / 9.0 | 67.2 / 10.9 | ([`cosf_tmd`](Mathri/Cos/F32/CR/TMD.lean#L98), [`cosf_cell`](Mathri/Cos/F32/CR/CellPoly/TMD.lean#L343)) |
| **[`cosh`](docs/sinh.md)** | 58.2ᵃ / 15.2ᵃ | 41.1 / 8.8 | 41.1 / 8.8 | 84.3 / 18.4 | [`cosh_tmd`](Mathri/Sinh/F64/CR/TMD.lean#L40) |
| **[`coshf`](docs/sinhf.md)** | 38.6ᵃ / 8.1ᵃ | 34.5 / 5.2 | 34.5 / 5.2 | 85.2 / 16.8 | ([`coshf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L96), [`coshf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L115)) |
| **[`cospi`](docs/pi.md)** | 48.1ᵃ / 18.2ᶜ | 45.8 / 10.1 | 44.9 / 8.0 | 91.5 / 23.3 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`cospif`](docs/pif.md)** | 42.1ᶜ / 6.0ᶜ | 38.0 / 8.8 | 38.0 / 8.8 | 69.3 / 11.2 | ([`cospif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L120), [`cospif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L596)) |
| **[`erf`](docs/erf.md)** | 70.5ᵍ / 18.3ᶜ | 66.9 / 17.6 | 68.4 / 11.8 | 99.4 / 24.6 | [`erf_tmd`](Mathri/Erf/F64/CR/TMD.lean#L47) |
| **[`erfc`](docs/erfc.md)** | 72.7ᵍ / 32.5ᵃ | 50.9 / 16.6 | 50.9 / 16.6 | 135 / 39.6 | [`erfc_tmd`](Mathri/Erfc/F64/CR/TMD.lean#L52) |
| **[`erfcf`](docs/erfcf.md)** | 67.0ᶜ / 12.9ᶜ | 39.0 / 8.8 | 39.0 / 8.8 | 85.0 / 28.3 | ([`erfcf_cell`](Mathri/Erfc/F32/CR/TMD.lean#L85)) |
| **[`erff`](docs/erff.md)** | 49.6ᶜ / 10.3ᵃ | 39.0 / 8.8 | 39.0 / 8.8 | 75.6 / 16.0 | ([`erff_cell`](Mathri/Erf/F32/CR/TMD.lean#L52)) |
| **[`exp`](docs/exp.md)** | 35.6ᵍ / 5.7ᵍ | 32.4 / 6.6 | 32.4 / 6.6 | 63.9 / 11.9 | [`exp_tmd`](Mathri/Exp/F64/CR/TMD.lean#L42) |
| **[`exp10`](docs/exp10.md)** | 36.5ᵍ / 6.0ᵍ | 33.5 / 7.2 | 33.5 / 7.2 | 65.5 / 12.9 | [`exp10_tmd`](Mathri/Exp10/F64/CR/TMD.lean#L46) |
| **[`exp10f`](docs/exp10f.md)** | 38.8ᵍ / 5.0ᵃᵍ | 35.3 / 5.1 | 35.3 / 5.1 | 56.1 / 7.2 | [`exp10f_cell`](Mathri/Exp10/F32/CR/TMD.lean#L103) |
| **[`exp10m1`](docs/exp10m1.md)** | 77.5ᶜ / 30.1ᶜ | 67.6 / 13.5 | 48.2 / 11.1 | 98.0 / 26.8 | [`exp10m1_tmd`](Mathri/Exp10m1/F64/CR/TMD.lean#L45) |
| **[`exp10m1f`](docs/exp10m1f.md)** | 47.3ᶜ / 12.5ᶜ | 36.3 / 5.8 | 36.3 / 5.8 | 76.8 / 10.1 | [`exp10m1f_cell`](Mathri/Exp10m1/F32/CR/TMD.lean#L78) |
| **[`exp2`](docs/exp2.md)** | 32.8ᵍ / 5.6ᵍ | 29.9 / 6.1 | 28.7 / 5.0 | 57.2 / 8.8 | [`exp2_tmd`](Mathri/Exp2/F64/CR/TMD.lean#L42) |
| **[`exp2f`](docs/exp2f.md)** | 31.4ᶜ / 4.5ᵃᵍ | 34.6 / 5.1 | 34.6 / 5.1 | 70.0 / 10.0 | ([`exp2f_cell`](Mathri/Exp2/F32/CR/TMD.lean#L87)) |
| **[`exp2m1`](docs/exp2m1.md)** | 78.1ᶜ / 30.4ᶜ | 62.6 / 15.8 | 42.7 / 9.1 | 90.6 / 31.3 | [`exp2m1_tmd`](Mathri/Exp2m1/F64/CR/TMD.lean#L46) |
| **[`exp2m1f`](docs/exp2m1f.md)** | 49.0ᶜ / 10.8ᶜ | 35.0 / 5.2 | 35.0 / 5.2 | 76.6 / 10.3 | [`exp2m1f_cell`](Mathri/Exp2m1/F32/CR/TMD.lean#L223) |
| **[`expf`](docs/expf.md)** | 35.7ᵃ / 4.5ᵃ | 35.6 / 5.0 | 35.6 / 5.0 | 75.2 / 9.4 | ([`expf_cell`](Mathri/Exp/F32/CR/TMD.lean#L127)) |
| **[`expm1`](docs/expm1.md)** | 53.3ᵃ / 14.9ᶜ | 35.9 / 8.4 | 35.9 / 8.4 | 81.5 / 18.6 | [`expm1_tmd`](Mathri/Expm1/F64/CR/TMD.lean#L45) |
| **[`expm1f`](docs/expm1f.md)** | 44.1ᶜ / 8.7ᶜ | 36.2 / 5.1 | 36.2 / 5.1 | 84.6 / 13.0 | [`expm1f_cell`](Mathri/Expm1/F32/CR/TMD.lean#L145) |
| **[`hypot`](docs/hypot.md)** | 43.8ᵃ / 5.0ᵃ | 36.8 / 7.1 | 40.2 / 5.3 | 65.7 / 12.8 | — |
| **[`hypotf`](docs/hypotf.md)** | 29.1ᵍ / 4.0ᵃ | 29.0 / 4.0 | 29.0 / 4.0 | 59.4 / 7.0 | — |
| **[`lgamma`](docs/lgamma.md)** | 126ᵍ / 52.4ᶜ | 142 / 66.2 | 142 / 66.2 | 160 / 69.0 | [`lgamma_tmd`](Mathri/Lgamma/F64/CR/TMD.lean#L57) |
| **[`lgammaf`](docs/lgamma.md)** | 88.6ᶜ / 53.0ᶜ | 56.6 / 14.4 | 56.6 / 14.4 | 234 / 70.0 | ([`lgammaf_cell`](Mathri/Lgamma/F32/CR/TMD.lean#L1057)) |
| **[`log`](docs/log.md)** | 47.3ᵍ / 9.4ᵍ | 40.3 / 8.2 | 40.3 / 8.2 | 83.7 / 17.4 | [`log_tmd`](Mathri/Log/F64/CR/TMD.lean#L39) |
| **[`log10`](docs/log10.md)** | 50.2ᵃ / 13.6ᶜ | 43.5 / 8.6 | 43.5 / 8.6 | 84.5 / 17.8 | [`log10_tmd`](Mathri/Log10/F64/CR/TMD.lean#L51) |
| **[`log10f`](docs/log10f.md)** | 37.0ᶜ / 5.5ᵃ | 37.6 / 5.1 | 37.6 / 5.1 | 72.3 / 10.2 | [`log10f_cell`](Mathri/Log10/F32/CR/TMD.lean#L146) |
| **[`log10p1`](docs/log10p1.md)** | 102ᶜ / 27.4ᶜ | 83.7 / 21.7 | 70.8 / 13.5 | 117 / 26.1 | [`log10p1_tmd`](Mathri/Log10p1/F64/CR/TMD.lean#L55) |
| **[`log10p1f`](docs/log10p1f.md)** | 41.6ᶜ / 7.4ᶜ | 41.4 / 5.6 | 41.4 / 5.6 | 84.4 / 13.2 | [`log10p1f_cell`](Mathri/Log10p1/F32/CR/TMD.lean#L461) |
| **[`log1p`/`logp1`](docs/log1p.md)** | 55.6ᵃ / 13.3ᶜ | 44.5 / 10.1 | 44.5 / 10.1 | 116 / 24.8 | [`log1p_tmd`](Mathri/Log1p/F64/CR/TMD.lean#L46), [`log1p_tmd_small`](Mathri/Log1p/F64/CR/TMD.lean#L59) |
| **[`log1pf`/`logp1f`](docs/log1pf.md)** | 42.3ᵃ / 7.0ᵃ | 41.4 / 5.5 | 41.4 / 5.5 | 72.4 / 10.3 | [`log1pf_cell`](Mathri/Log1p/F32/CR/TMD.lean#L253) |
| **[`log2`](docs/log2.md)** | 44.7ᵍ / 9.2ᵍ | 43.4 / 8.7 | 49.6 / 9.0 | 80.6 / 16.5 | [`log2_tmd`](Mathri/Log2/F64/CR/TMD.lean#L40) |
| **[`log2f`](docs/log2f.md)** | 35.8ᶜ / 5.5ᵃ | 37.6 / 5.0 | 37.6 / 5.0 | 87.3 / 10.9 | ([`log2f_cell`](Mathri/Log2/F32/CR/CellPoly/TMD.lean#L255)) |
| **[`log2p1`](docs/log2p1.md)** | 110ᶜ / 34.4ᶜ | 82.5 / 20.1 | 69.5 / 12.6 | 99.3 / 21.7 | [`log2p1_tmd`](Mathri/Log2p1/F64/CR/TMD.lean#L44) |
| **[`log2p1f`](docs/log2p1f.md)** | 41.5ᶜ / 8.1ᶜ | 40.8 / 5.4 | 40.8 / 5.4 | 88.2 / 12.8 | [`log2p1f_cell`](Mathri/Log2p1/F32/CR/TMD.lean#L687) |
| **[`logf`](docs/logf.md)** | 35.9ᵃ / 5.7ᵍ | 37.6 / 5.1 | 37.6 / 5.1 | 83.9 / 10.3 | ([`logf_cell`](Mathri/Log/F32/CR/CellPoly/TMD.lean#L144)) |
| **[`pow`](docs/pow.md)** | 80.0ᵍ / 15.8ᵍ | 64.6 / 15.2 | 64.6 / 15.2 | 120 / 27.8 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L62) (`y` in [-180,13113] ∩ ℤ) |
| **[`powf`](docs/powf.md)** | 65.8ᵍ / 9.3ᵃ | 65.9 / 10.4 | 65.9 / 10.4 | 113 / 22.8 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73) |
| **[`pown`](docs/pow.md)** | — | 43.1 / 16.7 | 43.1 / 16.7 | 75.9 / 26.7 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L62) (`n` in [-180,13113]) |
| **[`powr`](docs/pow.md)** | — | 64.5 / 15.1 | 64.5 / 15.1 | 120 / 27.8 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L62) (`y` in [-180,13113] ∩ ℤ) |
| **[`pownf`](docs/powf.md)** | — | 65.9 / 10.3 | 40.2 / 11.1 | 67.8 / 22.4 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73), [`pownf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L84) |
| **[`powrf`](docs/powf.md)** | — | 65.9 / 10.4 | 73.5 / 10.3 | 113 / 22.7 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73) |
| **[`rootn`](docs/rootn.md)** | — | 105 / 36.2 | 119 / 32.8 | 115 / 40.7 | — (`n` in [-4,4]) |
| **[`rootnf`](docs/rootn.md)** | — | 94.9 / 17.1 | 73.9 / 10.0 | 110 / 69.0 | [`rootnf_tmd`](Mathri/Rootn/F32/CR/TMD.lean#L43), [`rootnf_in_tmd`](Mathri/Rootn/F32/IN/TMD.lean#L41) |
| **[`rsqrt`](docs/rsqrt.md)** | 38.8ᶜ / 5.1ᶜ | 33.1 / 5.4 | 33.1 / 5.4 | 73.9 / 12.9 | — |
| **[`rsqrtf`](docs/rsqrtf.md)** | 37.2ᶜ / 4.3ᶜ | 30.0 / 4.0 | 30.0 / 4.0 | 45.0 / 4.8 | — |
| **[`sin`](docs/sin.md)** | 61.6ᶜ / 12.8ᶜ | 45.5 / 10.0 | 43.3 / 8.4 | 93.1 / 23.9 | [`sin_tmd`](Mathri/Sin/F64/CR/TMD.lean#L43) |
| **[`sinf`](docs/sinf.md)** | 43.2ᶜ / 7.3ᶜ | 39.6 / 9.0 | 39.6 / 9.0 | 65.8 / 10.9 | ([`sinf_tmd`](Mathri/Sin/F32/CR/TMD.lean#L95), [`sinf_cell`](Mathri/Sin/F32/CR/CellPoly/TMD.lean#L320)) |
| **[`sinh`](docs/sinh.md)** | 59.7ᵃ / 15.5ᵃ | 44.4 / 11.1 | 44.4 / 11.1 | 92.0 / 23.2 | [`sinh_tmd`](Mathri/Sinh/F64/CR/SinhTMD.lean#L40) |
| **[`sinhf`](docs/sinhf.md)** | 42.1ᵃ / 10.2ᶜ | 34.5 / 5.2 | 34.5 / 5.2 | 89.7 / 18.6 | ([`sinhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L91), [`sinhf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L78)) |
| **[`sinpi`](docs/pi.md)** | 47.6ᵃ / 17.4ᶜ | 44.4 / 10.1 | 44.2 / 8.1 | 91.3 / 23.4 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`sinpif`](docs/pif.md)** | 43.2ᵃ / 8.1ᶜ | 38.4 / 8.9 | 38.4 / 8.9 | 72.0 / 11.2 | ([`sinpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L115), [`sinpif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L592)) |
| **[`tan`](docs/tan.md)** | 78.6ᵃ / 22.3ᵃ | 55.4 / 17.7 | 55.4 / 17.7 | 130 / 42.7 | [`tan_tmd`](Mathri/Tan/F64/CR/TMD.lean#L55) |
| **[`tanf`](docs/tanf.md)** | 53.4ᶜ / 10.0ᶜ | 44.7 / 7.0 | 44.7 / 7.0 | 78.1 / 13.9 | ([`tanf_tmd`](Mathri/Tan/F32/CR/TMD.lean#L128), [`tanf_cell`](Mathri/Tan/F32/CR/CellPoly/TMD.lean#L473)) |
| **[`tanh`](docs/sinh.md)** | 56.9ᵃ / 13.0ᵃ | 61.0 / 11.8 | 61.0 / 11.8 | 115 / 23.5 | [`tanh_tmd`](Mathri/Sinh/F64/CR/TanhTMD.lean#L44) |
| **[`tanhf`](docs/sinhf.md)** | 41.8ᶜ / 8.1ᶜ | 49.7 / 6.7 | 49.7 / 6.7 | 96.7 / 13.4 | ([`tanhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L101), [`tanhf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L148)) |
| **[`tanpi`](docs/pi.md)** | 56.0ᵃ / 17.7ᶜ | 54.4 / 17.9 | 54.4 / 17.9 | 146 / 48.5 | [`tanpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L65), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`tanpif`](docs/pif.md)** | 43.7ᶜ / 8.3ᶜ | 42.1 / 6.5 | 42.1 / 6.5 | 83.7 / 14.1 | ([`tanpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L125), [`tanpif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L600)) |
| **[`tgamma`](docs/tgamma.md)** | 130ᶜ / 61.6ᵃ | 155 / 58.1 | 155 / 58.1 | 169 / 59.6 | [`tgamma_tmd`](Mathri/Tgamma/F64/CR/TMD.lean#L56) |
| **[`tgammaf`](docs/tgamma.md)** | 63.6ᶜ / 36.0ᶜ | 51.6 / 14.8 | 51.6 / 14.8 | 135 / 48.6 | ([`tgammaf_cell`](Mathri/Tgamma/F32/CR/TMD.lean#L191)) |

Here each timing reads **latency / (reciprocal) throughput** in core cycles of an Apple M4: latency per call with each input depending on the previous result, throughput per element. The inputs are typical ones (e.g. `|y| ≤ 4` for the powers); [docs/timings.md](docs/timings.md) says how and on what they were measured, with the versions of the libraries. **Best libm** is the best of three libraries, for latency and for throughput separately, each marked by the library it comes from: ᵃ Apple's libm (macOS), ᶜ [CORE-MATH](https://core-math.gitlabpages.inria.fr/) and ᵍ glibc, several marks when they tie to the digits shown. Every library's own timings, in every rounding mode, and more timings and detailed notes are on the page linked from the function's name.

These functions, most of them not in ISO C, have no timings yet. The fourth column has the most accurate `_pN`; `Φ` is the distribution function of the standard normal law. Their axioms are not from CORE-MATH but state the outcome of our own searches through every binary32 input of a range, with MPFR (for `erfinvf`, `erfcinvf` and `ndtrif`, where the proved binary64 program leaves a doubt); the function's page describes the search, and `MathriTMD` does not prove them. `acotf` rests on those of `atan2f`. `logaddexpf` rests on an axiom of another kind, on how near 0 its result can come.

| Function | | `_cr` | `_pN` from | `_in` | Assumptions |
|----------|-|-------|------------|-------|-------------|
| **[`acosdf`](docs/asindf.md)** | acos(x)·180/π | — | `_p0` | — |  |
| **[`acot`](docs/acot.md)** | atan(1/x) | — | `_p0` | — |  |
| **[`acotf`](docs/acot.md)** | atan(1/x) | ✓ | `_p0` | ✓ | [`atan2f_tmd`](Mathri/Atan2/F32/CR/TMD.lean#L40), [`atan2f_in_tmd`](Mathri/Atan2/F32/IN/TMD.lean#L40) |
| **[`acoth`](docs/acoth.md)** | atanh(1/x) | — | `_p0` | — |  |
| **[`acothf`](docs/acoth.md)** | atanh(1/x) | — | `_p0` | — |  |
| **[`acsc`](docs/acsc.md)** | asin(1/x) | — | `_p0` | — |  |
| **[`acscf`](docs/acsc.md)** | asin(1/x) | — | `_p0` | — |  |
| **[`acsch`](docs/acsch.md)** | asinh(1/x) | — | `_p0` | — |  |
| **[`acschf`](docs/acsch.md)** | asinh(1/x) | — | `_p0` | — |  |
| **[`agm`](docs/agm.md)** | the arithmetic–geometric mean of x and y | — | `_p6` | — |  |
| **[`agmf`](docs/agm.md)** | the arithmetic–geometric mean of x and y | — | `_p0` | — |  |
| **[`asec`](docs/asec.md)** | acos(1/x) | — | `_p0` | — |  |
| **[`asecf`](docs/asec.md)** | acos(1/x) | ✓ | `_p0` | ✓ | [`asecf_cell`](Mathri/Special/Asec/F32/CR/TMD.lean#L66) |
| **[`asech`](docs/asech.md)** | acosh(1/x) | — | `_p0` | — |  |
| **[`asechf`](docs/asech.md)** | acosh(1/x) | — | `_p0` | — |  |
| **[`asindf`](docs/asindf.md)** | asin(x)·180/π | — | `_p0` | — |  |
| **[`atandf`](docs/asindf.md)** | atan(x)·180/π | — | `_p0` | — |  |
| **[`betaf`](docs/beta.md)** | Γ(a)Γ(b)/Γ(a+b) | — | `_p0` | — |  |
| **[`comp_ellint_1`](docs/comp_ellint_1.md)** | K(k), modulus k | — | `_p5` | — |  |
| **[`comp_ellint_1f`](docs/comp_ellint_1.md)** | K(k), modulus k | — | `_p0` | — |  |
| **[`comp_ellint_2`](docs/comp_ellint_2.md)** | E(k), modulus k | — | `_p16` | — |  |
| **[`comp_ellint_2f`](docs/comp_ellint_2.md)** | E(k), modulus k | — | `_p0` | — |  |
| **[`cosd`](docs/sind.md)** | cos(πx/180) | — | `_p0` | — |  |
| **[`cosdf`](docs/sindf.md)** | cos(πx/180) | ✓ | `_p0` | ✓ | [`cosdf_tmd`](Mathri/Special/Deg/F32/CR/TMD.lean#L352), [`cosdf_in_tmd`](Mathri/Special/Deg/F32/IN/TMD.lean#L94) |
| **[`cosm1`](docs/cosm1.md)** | cos(x)-1 | — | `_p0` | — |  |
| **[`cosm1f`](docs/cosm1.md)** | cos(x)-1 | — | `_p0` | — |  |
| **[`cot`](docs/cot.md)** | 1/tan(x) | — | `_p0` | — |  |
| **[`cotf`](docs/cotf.md)** | 1/tan(x) | ✓ | `_p0` | ✓ | [`cotf_cell`](Mathri/Special/Cot/F32/CR/TMD.lean#L259) |
| **[`coth`](docs/sech.md)** | 1/tanh(x) | — | `_p0` | — |  |
| **[`cothf`](docs/sech.md)** | 1/tanh(x) | ✓ | `_p0` | ✓ | [`cothf_cell`](Mathri/Special/Sech/F32/CR/TMD.lean#L97) |
| **[`csc`](docs/csc.md)** | 1/sin(x) | — | `_p0` | — |  |
| **[`cscf`](docs/cscf.md)** | 1/sin(x) | ✓ | `_p0` | ✓ | [`cscf_cell`](Mathri/Special/Csc/F32/CR/TMD.lean#L302) |
| **[`csch`](docs/sech.md)** | 1/sinh(x) | — | `_p0` | — |  |
| **[`cschf`](docs/sech.md)** | 1/sinh(x) | ✓ | `_p0` | ✓ | [`cschf_cell`](Mathri/Special/Sech/F32/CR/TMD.lean#L94) |
| **[`dawson`](docs/dawson.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | — | `_p4` | — |  |
| **[`dawsonf`](docs/dawsonf.md)** | e<sup>-x²</sup>·∫₀ˣ e<sup>t²</sup> dt | ✓ | `_p0` | ✓ | [`dawsonf_cell`](Mathri/Special/Dawson/F32/CR/TMD.lean#L74) |
| **[`dilogf`](docs/dilogf.md)** | Re Li₂(x) | — | `_p0` | — |  |
| **[`entr`](docs/entr.md)** | -x·log(x) | — | `_p0` | — |  |
| **[`entrf`](docs/entrf.md)** | -x·log(x) | — | `_p0` | — |  |
| **[`erfcinv`](docs/erfcinv.md)** | the inverse of erfc | — | `_p2` | — |  |
| **[`erfcinvf`](docs/erfcinv.md)** | the inverse of erfc | ✓ | `_p0` | ✓ | [`erfcinvf_cell`](Mathri/Special/Erfcinv/F32/CR/TMD.lean#L78) |
| **[`erfcx`](docs/erfcx.md)** | e<sup>x²</sup>·erfc(x) | — | `_p3` | — |  |
| **[`erfcxf`](docs/erfcxf.md)** | e<sup>x²</sup>·erfc(x) | ✓ | `_p0` | ✓ | [`erfcxf_cell`](Mathri/Special/Erfcx/F32/CR/TMD.lean#L112) |
| **[`erfi`](docs/erfi.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | — | `_p5` | — |  |
| **[`erfif`](docs/erfif.md)** | 2/√π·∫₀ˣ e<sup>t²</sup> dt | ✓ | `_p0` | ✓ | [`erfif_cell`](Mathri/Special/Erfi/F32/CR/TMD.lean#L165) |
| **[`erfinv`](docs/erfinv.md)** | the inverse of erf | — | `_p2` | — |  |
| **[`erfinvf`](docs/erfinv.md)** | the inverse of erf | ✓ | `_p0` | ✓ | [`erfinvf_cell`](Mathri/Special/Erfinv/F32/CR/TMD.lean#L42) |
| **[`expintf`](docs/expintf.md)** | Ei(x) | — | `_p0` | — |  |
| **[`expint_e1f`](docs/expint_e1f.md)** | E₁(x) | — | `_p0` | — |  |
| **[`expmx2`](docs/expmx2.md)** | e<sup>-x²</sup> | — | `_p0` | — |  |
| **[`expmx2f`](docs/expmx2.md)** | e<sup>-x²</sup> | ✓ | `_p0` | ✓ | [`expmx2f_cell`](Mathri/Special/Expmx2/F32/CR/TMD.lean#L49) |
| **[`exprel`](docs/exprel.md)** | (e<sup>x</sup>-1)/x | — | `_p3` | — |  |
| **[`exprelf`](docs/exprel.md)** | (e<sup>x</sup>-1)/x | — | `_p0` | — |  |
| **[`expx2`](docs/expx2.md)** | e<sup>x²</sup> | — | `_p0` | — |  |
| **[`expx2f`](docs/expx2.md)** | e<sup>x²</sup> | ✓ | `_p0` | ✓ | [`expx2f_cell`](Mathri/Special/Expx2/F32/CR/TMD.lean#L43) |
| **[`fresnel_cf`](docs/fresnelf.md)** | ∫₀ˣ cos(πt²/2) dt | — | `_p0` | — |  |
| **[`fresnel_sf`](docs/fresnelf.md)** | ∫₀ˣ sin(πt²/2) dt | — | `_p0` | — |  |
| **[`gdf`](docs/gd.md)** | atan(sinh(x)), the Gudermannian | — | `_p0` | — |  |
| **[`gelu`](docs/gelu.md)** | x·Φ(x) | — | `_p5` | — |  |
| **[`geluf`](docs/geluf.md)** | x·Φ(x) | ✓ | `_p0` | ✓ | [`geluf_cell`](Mathri/Special/Gelu/F32/CR/TMD.lean#L128) |
| **[`i0f`](docs/besseli.md)** | I₀(x) | ✓ | `_p0` | ✓ | [`i0f_cell`](Mathri/Special/BesselI/F32/CR/TMD.lean#L213) |
| **[`i1f`](docs/besseli.md)** | I₁(x) | ✓ | `_p0` | ✓ | [`i1f_cell`](Mathri/Special/BesselI/F32/CR/TMD.lean#L216) |
| **[`invgdf`](docs/invgd.md)** | asinh(tan(x)), its inverse | — | `_p0` | — |  |
| **[`lambertw0f`](docs/lambertw0f.md)** | W₀(x) | — | `_p0` | — |  |
| **[`lambertwm1f`](docs/lambertwm1f.md)** | W<sub>-1</sub>(x) | — | `_p0` | — |  |
| **[`log1mexp`](docs/exprel.md)** | log(1-e<sup>x</sup>) | — | `_p3` | — |  |
| **[`log1mexpf`](docs/exprel.md)** | log(1-e<sup>x</sup>) | ✓ | `_p0` | ✓ | [`log1mexpf_cell`](Mathri/Special/Exprel/F32/CR/TMD.lean#L152) |
| **[`log1pexp`](docs/logistic.md)** | log(1+e<sup>x</sup>) | — | `_p2` | — |  |
| **[`log1pexpf`](docs/logistic.md)** | log(1+e<sup>x</sup>) | ✓ | `_p0` | ✓ | [`log1pexpf_cell`](Mathri/Special/Logistic/F32/CR/TMD.lean#L168) |
| **[`log1pmxf`](docs/exprel.md)** | log(1+x)-x | — | `_p0` | — |  |
| **[`log_ndtr`](docs/log_ndtr.md)** | log Φ(x) | — | `_p5` | — |  |
| **[`log_ndtrf`](docs/log_ndtrf.md)** | log Φ(x) | — | `_p0` | — |  |
| **[`logaddexpf`](docs/logaddexpf.md)** | log(e<sup>x</sup>+e<sup>y</sup>) | — | `_p0` | — | [`logaddexpf_zero`](Mathri/Special/Logaddexp/F32/P0/TMD.lean#L27) (for `_p0`) |
| **[`logcoshf`](docs/logcosh.md)** | log(cosh(x)) | — | `_p0` | — |  |
| **[`logistic`](docs/logistic.md)** | 1/(1+e<sup>-x</sup>) | — | `_p2` | — |  |
| **[`logisticf`](docs/logistic.md)** | 1/(1+e<sup>-x</sup>) | ✓ | `_p0` | ✓ | [`logisticf_cell`](Mathri/Special/Logistic/F32/CR/TMD.lean#L165) |
| **[`logit`](docs/logistic.md)** | log(x/(1-x)) | — | `_p2` | — |  |
| **[`logitf`](docs/logistic.md)** | log(x/(1-x)) | ✓ | `_p0` | ✓ | [`logitf_cell`](Mathri/Special/Logistic/F32/CR/TMD.lean#L171) |
| **[`ndtr`](docs/ndtr.md)** | Φ(x), the normal distribution function | — | `_p5` | — |  |
| **[`ndtrf`](docs/ndtr.md)** | Φ(x), the normal distribution function | ✓ | `_p0` | ✓ | [`ndtrf_cell`](Mathri/Special/Ndtr/F32/CR/TMD.lean#L123) |
| **[`ndtri`](docs/ndtri.md)** | the inverse of Φ | — | `_p3` | — |  |
| **[`ndtrif`](docs/ndtri.md)** | the inverse of Φ | ✓ | `_p0` | ✓ | [`ndtrif_cell`](Mathri/Special/Ndtri/F32/CR/TMD.lean#L77) |
| **[`npdf`](docs/npdf.md)** | e<sup>-x²/2</sup>/√(2π) | — | `_p0` | — |  |
| **[`npdff`](docs/npdf.md)** | e<sup>-x²/2</sup>/√(2π) | ✓ | `_p0` | ✓ | [`npdff_cell`](Mathri/Special/Npdf/F32/CR/TMD.lean#L47) |
| **[`rgamma`](docs/rgamma.md)** | 1/Γ(x) | — | `_p2` | — |  |
| **[`rgammaf`](docs/rgamma.md)** | 1/Γ(x) | — | `_p0` | — |  |
| **[`sec`](docs/sec.md)** | 1/cos(x) | — | `_p0` | — |  |
| **[`secf`](docs/secf.md)** | 1/cos(x) | ✓ | `_p0` | ✓ | [`secf_cell`](Mathri/Special/Sec/F32/CR/TMD.lean#L286) |
| **[`sech`](docs/sech.md)** | 1/cosh(x) | — | `_p0` | — |  |
| **[`sechf`](docs/sech.md)** | 1/cosh(x) | ✓ | `_p0` | ✓ | [`sechf_cell`](Mathri/Special/Sech/F32/CR/TMD.lean#L91) |
| **[`shif`](docs/shif.md)** | ∫₀ˣ sinh(t)/t dt | — | `_p0` | — |  |
| **[`silu`](docs/silu.md)** | x/(1+e<sup>-x</sup>) | — | `_p3` | — |  |
| **[`siluf`](docs/siluf.md)** | x/(1+e<sup>-x</sup>) | ✓ | `_p0` | ✓ | [`siluf_cell`](Mathri/Special/Silu/F32/CR/TMD.lean#L207) |
| **[`sinc`](docs/sinc.md)** | sin(x)/x | — | `_p0` | — |  |
| **[`sincf`](docs/sinc.md)** | sin(x)/x | — | `_p0` | — |  |
| **[`sincpi`](docs/sincpi.md)** | sin(πx)/(πx) | — | `_p0` | — |  |
| **[`sincpif`](docs/sincpi.md)** | sin(πx)/(πx) | ✓ | `_p0` | ✓ | [`sincpif_tmd`](Mathri/Special/Sincpi/F32/CR/TMD.lean#L45), [`sincpif_in_tmd`](Mathri/Special/Sincpi/F32/CR/TMD.lean#L49) |
| **[`sind`](docs/sind.md)** | sin(πx/180) | — | `_p0` | — |  |
| **[`sindf`](docs/sindf.md)** | sin(πx/180) | ✓ | `_p0` | ✓ | [`sindf_tmd`](Mathri/Special/Deg/F32/CR/TMD.lean#L349), [`sindf_in_tmd`](Mathri/Special/Deg/F32/IN/TMD.lean#L91) |
| **[`sinhc`](docs/sinhc.md)** | sinh(x)/x | — | `_p0` | — |  |
| **[`sinhcf`](docs/sinhc.md)** | sinh(x)/x | ✓ | `_p0` | ✓ | [`sinhcf_tmd`](Mathri/Special/Sinhc/F32/CR/TMD.lean#L39), [`sinhcf_in_tmd`](Mathri/Special/Sinhc/F32/CR/TMD.lean#L43) |
| **[`softmax2`](docs/softmax2.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | `_p0` | — |  |
| **[`softmax2f`](docs/softmax2f.md)** | e<sup>x</sup>/(e<sup>x</sup>+e<sup>y</sup>) | — | `_p0` | — |  |
| **[`sqrt1pm1`](docs/exprel.md)** | √(1+x)-1 | — | `_p2` | — |  |
| **[`sqrt1pm1f`](docs/exprel.md)** | √(1+x)-1 | — | `_p0` | — |  |
| **[`tand`](docs/sind.md)** | tan(πx/180) | — | `_p0` | — |  |
| **[`tandf`](docs/sindf.md)** | tan(πx/180) | ✓ | `_p0` | ✓ | [`tandf_tmd`](Mathri/Special/Deg/F32/CR/TMD.lean#L355), [`tandf_in_tmd`](Mathri/Special/Deg/F32/IN/TMD.lean#L97) |
| **[`trigammaf`](docs/trigammaf.md)** | the derivative of digamma | — | `_p0` | — |  |
| **[`xlog1py`](docs/xlog1py.md)** | x·log(1+y) | — | `_p0` | — |  |
| **[`xlog1pyf`](docs/xlog1pyf.md)** | x·log(1+y) | — | `_p0` | — |  |
| **[`xlogy`](docs/xlogy.md)** | x·log(y) | — | `_p0` | — |  |
| **[`xlogyf`](docs/xlogyf.md)** | x·log(y) | — | `_p0` | — |  |

Each program comes with a Lean theorem (named in `mathri.h`) stating its error bound in ulps of the exact result. Normally Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) are enough, but `_cr` functions are prone to the [table-maker's dilemma](https://en.wikipedia.org/wiki/Rounding#Table-maker's_dilemma) (TMD) so they require additional TMD axioms, mostly adopted from CORE-MATH's lists of hard-to-round inputs. In order to save the checking time, binary32 functions also require TMD "axioms" which are separately proven from the optional target `MathriTMD` ([`MathriTMD.lean`](MathriTMD.lean)); they are denoted in parentheses. Where no search of hard-to-round inputs exists, there is no axiom either: a `_cr` function may then find that it cannot round its result, and reports the call on stderr and exits instead of returning (no input is known to do so). The theorem says that a run that returns is correctly rounded, and that no run fails where the axiom applies, which the table gives after its name.

### Complex functions

`mathri_complex.h` declares the complex versions of these functions by their ISO C names (`mathri_cexpf_pe0`, `mathri_csqrt_pe2`, …), those C23 only reserves (`cexp2`, `clog1p`, `csinpi`, …) included. Their suffixes say how the error is measured: with `_peN` the real and the imaginary part are each within 2<sup>N</sup> ulp of the part of the exact value *v*, in ulps of that part, as in GNU MPC; with `_pnN` each is within 2<sup>N</sup> ulp(|*v*|), and with `_pnNk` that bound grows with the condition of the function. Each function has one kind. The complex functions have no `_cr`, `_in` or vector versions. [docs/complex.md](docs/complex.md) lists the functions, their accuracy and the ones that are missing. `abi/exports.txt` does not cover their names yet.

## Building

The C sources in [`c/`](c/) are generated from the proofs and committed, so Lean is not needed to use them:

```sh
make -C c -j                         # c/build/libmathri.a, with -O3 -march=native by default
make -C c -j CFLAGS='-O2 -mfma'      # or your own flags; the required ones below are always added
```

Link `c/build/libmathri.a` and include `c/mathri.h` (or `c/mathri_special.h`, `c/mathri_complex.h`); the build prints `MATHRI_FMA` (below). Any other build system can do the same: compile every `.c` file under `c/`, preferably into a static library so that only the functions in use get linked. The C is C99 with GNU C vector extensions (GCC or Clang) and no dependencies, not even libm. `mathri.h` can be read from C++ as well, and by other compilers (MSVC) for the scalar functions alone. The proofs rely on IEEE 754 binary32 and binary64 semantics, so it has to be compiled with:

* `-ffp-contract=off`, and no `-ffast-math`,
* `FLT_EVAL_METHOD == 0`.

The C refuses to compile when it can detect a violation.

**Enable FMA whenever possible, e.g. `-mfma` on x86-64.** It is essential for the performance and alternative implementations are significantly slower. `c/Makefile` already does so with its default flags; this only matters for your own flags or build system. FMA is used when the target has one (`__FMA__` or `__ARM_FEATURE_FMA`, e.g. `-mfma` on x86-64) and `MATHRI_NO_FMA` is not defined; `MATHRI_FMA` tells which way it went. Each function checks the rounding mode on entry, which costs about one cycle; `-DMATHRI_RM_GUARD=0` drops the check for callers that never leave round-to-nearest. A few correctly rounded functions are not proved for every input, and abort with a message on an input harder to round than their proofs allow: `mathri_atan2_cr`, `mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` unless the exponent is an integer from -180 to 13113, `mathri_rootn_cr` unless `n` is from -4 to 4, and `mathri_compoundn_cr` outside a few ranges ([docs/compoundn.md](docs/compoundn.md#binary64-_cr-and-_in)). For the powers, `rootn` and `compoundn` this holds in every rounding mode, as for their interval versions (`_in`): a call that returns is correct.

To check the proofs and generate the C again, you need Lean (the version in `lean-toolchain`) with Lake:

```sh
tools/buildpar.py                    # checks every proof within a memory budget (a plain `lake build` may run out)
tools/buildpar.py --root MathriTMD   # optional: proves the axioms in parentheses above (~10 minutes each)
lake build mathri-emit               # the C printer
.lake/build/bin/mathri-emit c        # writes c/
lake env lean --run MathriEmitSpecial.lean c   # then the special functions
lake build Mathri.Complex.Inst Mathri.Complex.Registry
lake env lean --run MathriEmitComplex.lean c   # the same for the complex functions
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

