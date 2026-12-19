# 🏮 Mathri: Festive Mathematical Library 🎆

**Mathri** is a mathematical library (libm) designed for the verifiable correctness and maximal applicability. In the current iteration, Mathri aims to provide [Lean](https://lean-lang.org/)-verified implementations of elementary functions with different speed-precision trade-offs.

The name "mathri" is named after _[matsuri](https://en.wikipedia.org/wiki/Japanese_festivals)_ and is a parody of [inari](https://github.com/unageek/inari), a Rust **in**terval **ari**thmetic library named after _[Inari](https://en.wikipedia.org/wiki/Inari\_%C5%8Ckami)_. What a terrible pun---sorry.

## Usage

```c
#include "mathri.h"

        float mathri_sinf_p3(float x);
//                   ---- --
//                    |    |
//    Function name --+    +------ Logarithmic precision, ±2^3 ulps & correctly rounded here
//                    |    |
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

| Function | System libm | `_cr` | `_p0` | `_in` | Assumptions for `_cr` |
|----------|-------------|-------|-------|-------|-----------------------|
| **[`acos`](docs/atan.md)** | 82.9 / 29.8 | 75.0 / 33.0 | 57.1 / 16.6 | 96.6 / 36.7 | [`acos_tmd`](Mathri/Atan/F64/CR/TMD.lean#L48) |
| **[`acosf`](docs/atanf.md)** | 47.8 / 25.5 | 102 / 11.3 | 50.5 / 9.4 | 119 / 28.6 | ([`acosf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L169)) |
| **[`acosh`](docs/asinh.md)** | 84.3 / 17.6 | 113 / 30.2 | 110 / 26.0 |  | [`acosh_tmd`](Mathri/Asinh/F64/CR/AcoshTMD.lean#L39) |
| **[`acoshf`](docs/asinhf.md)** | 45.0 / 6.0 | 84.1 / 13.6 | 70.1 / 6.6 | 121 / 28.2 | ([`acoshf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L384)) |
| **[`asin`](docs/atan.md)** | 82.6 / 22.9 | 83.5 / 31.0 | 64.3 / 14.2 | 105 / 35.5 | [`asin_tmd`](Mathri/Atan/F64/CR/TMD.lean#L45) |
| **[`asinf`](docs/atanf.md)** | 48.6 / 19.2 | 102 / 10.2 | 52.7 / 9.0 | 121 / 20.5 | ([`asinf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L111)) |
| **[`asinh`](docs/asinh.md)** | 109 / 37.1 | 124 / 30.3 | 121 / 26.4 |  | [`asinh_tmd`](Mathri/Asinh/F64/CR/TMD.lean#L40) |
| **[`asinhf`](docs/asinhf.md)** | 50.4 / 11.1 | 100 / 15.5 | 73.9 / 7.0 | 138 / 30.9 | ([`asinhf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L222)) |
| **[`atan`](docs/atan.md)** | 87.0 / 45.1 | 120 / 29.2 | 97.0 / 19.0 | 140 / 34.7 | [`atan_tmd`](Mathri/Atan/F64/CR/TMD.lean#L42) |
| **[`atan2`](docs/atan2.md)** | 119 / 79.0 | 135 / 42.0 | 110 / 36.3 |  | [`atan2_tmd`](Mathri/Atan2/F64/CR/TMD.lean#L43) |
| **[`atan2f`](docs/atan2f.md)** | 72.9 / 33.5 | 104 / 35.0 | 89.2 / 33.0 | 118 / 37.6 | [`atan2f_tmd`](Mathri/Atan2/F32/CR/TMD.lean#L40) |
| **[`atanf`](docs/atanf.md)** | 50.0 / 16.4 | 70.4 / 8.0 | 83.8 / 18.0 | 106 / 21.5 | ([`atanf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L76)) |
| **[`atanh`](docs/asinh.md)** | 77.8 / 21.3 | 113 / 26.7 | 110 / 23.7 |  | [`atanh_tmd`](Mathri/Asinh/F64/CR/AtanhTMD.lean#L44) |
| **[`atanhf`](docs/asinhf.md)** | 58.7 / 16.4 | 82.3 / 13.5 | 70.2 / 7.4 | 120 / 28.0 | ([`atanhf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L415)) |
| **[`cos`](docs/cos.md)** | 69.9 / 21.3 | 72.4 / 22.1 | 46.3 / 12.0 | 91.6 / 25.5 | [`cos_tmd`](Mathri/Cos/F64/CR/TMD.lean#L43) |
| **[`cosf`](docs/cosf.md)** | 46.5 / 18.9 | 45.1 / 10.1 | 51.6 / 9.1 | 67.1 / 12.1 | ([`cosf_tmd`](Mathri/Cos/F32/CR/TMD.lean#L98), [`cosf_cell`](Mathri/Cos/F32/CR/CellPoly/TMD.lean#L343)) |
| **[`cosh`](docs/sinh.md)** | 58.3 / 15.3 | 61.5 / 19.3 | 57.3 / 15.3 |  | [`cosh_tmd`](Mathri/Sinh/F64/CR/TMD.lean#L40) |
| **[`coshf`](docs/sinhf.md)** | 38.6 / 8.1 | 64.0 / 14.4 | 53.7 / 12.0 | 85.5 / 17.4 | ([`coshf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L96), [`coshf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L115)) |
| **[`cospi`](docs/pi.md)** | 48.1 / 20.6 | 70.0 / 20.9 | 44.9 / 8.0 | 91.8 / 23.7 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`cospif`](docs/pif.md)** | 43.6 / 20.4 | 47.4 / 9.3 | 56.1 / 10.0 | 69.0 / 12.0 | ([`cospif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L120), [`cospif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L596)) |
| **[`exp`](docs/exp.md)** | 64.8 / 19.1 | 57.5 / 12.6 | 52.2 / 10.1 | 64.2 / 12.2 | [`exp_tmd`](Mathri/Exp/F64/CR/TMD.lean#L42) |
| **[`exp10`](docs/exp10.md)** | 64.8 / 18.8 | 75.0 / 23.9 | 68.4 / 21.1 | 83.6 / 25.7 | [`exp10_tmd`](Mathri/Exp10/F64/CR/TMD.lean#L46) |
| **[`exp10f`](docs/exp10f.md)** | 41.9 / 5.0 | 53.8 / 8.1 | 43.4 / 8.1 |  | [`exp10f_cell`](Mathri/Exp10/F32/CR/TMD.lean#L103) |
| **[`exp10m1`](docs/exp10m1.md)** | — | 76.8 / 23.6 | 56.7 / 11.1 | 91.7 / 27.1 | [`exp10m1_tmd`](Mathri/Exp10m1/F64/CR/TMD.lean#L45) |
| **[`exp10m1f`](docs/exp10m1f.md)** | — | 62.2 / 8.4 | 61.8 / 9.1 |  | [`exp10m1f_cell`](Mathri/Exp10m1/F32/CR/TMD.lean#L78) |
| **[`exp2`](docs/exp2.md)** | 44.1 / 6.0 | 43.3 / 7.0 | 28.7 / 5.0 | 57.4 / 9.1 | [`exp2_tmd`](Mathri/Exp2/F64/CR/TMD.lean#L42) |
| **[`exp2f`](docs/exp2f.md)** | 34.8 / 4.6 | 49.3 / 9.1 | 38.7 / 9.0 | 71.7 / 12.1 | ([`exp2f_cell`](Mathri/Exp2/F32/CR/TMD.lean#L87)) |
| **[`exp2m1`](docs/exp2m1.md)** | — | 73.8 / 28.5 | 50.6 / 9.6 | 91.6 / 31.5 | [`exp2m1_tmd`](Mathri/Exp2m1/F64/CR/TMD.lean#L46) |
| **[`exp2m1f`](docs/exp2m1f.md)** | — | 61.2 / 8.3 | 73.2 / 8.9 |  | [`exp2m1f_cell`](Mathri/Exp2m1/F32/CR/TMD.lean#L223) |
| **[`expf`](docs/expf.md)** | 35.6 / 4.5 | 55.5 / 11.0 | 44.3 / 11.0 | 76.5 / 13.0 | ([`expf_cell`](Mathri/Exp/F32/CR/TMD.lean#L127)) |
| **[`expm1`](docs/expm1.md)** | 53.4 / 16.4 | 81.9 / 25.1 | 77.7 / 21.1 | 102 / 29.1 | [`expm1_tmd`](Mathri/Expm1/F64/CR/TMD.lean#L45) |
| **[`expm1f`](docs/expm1f.md)** | 53.2 / 17.5 | 84.5 / 11.4 | 45.2 / 7.1 |  | [`expm1f_cell`](Mathri/Expm1/F32/CR/TMD.lean#L145) |
| **[`hypot`](docs/hypot.md)** | 43.7 / 5.0 | 44.9 / 8.5 | 40.3 / 4.5 | 67.4 / 13.0 | — |
| **[`hypotf`](docs/hypotf.md)** | 31.0 / 4.0 | 33.0 / 4.0 | 33.0 / 4.0 | 59.4 / 6.5 | — |
| **[`log`](docs/log.md)** | 49.6 / 18.4 | 83.5 / 19.6 | 53.9 / 13.0 | 104 / 24.7 | [`log_tmd`](Mathri/Log/F64/CR/TMD.lean#L39) |
| **[`log10`](docs/log10.md)** | 50.0 / 19.0 | 83.0 / 18.0 | 53.4 / 9.1 | 103 / 21.4 | [`log10_tmd`](Mathri/Log10/F64/CR/TMD.lean#L51) |
| **[`log10f`](docs/log10f.md)** | 41.3 / 5.5 | 68.9 / 8.5 | 47.5 / 7.0 |  | [`log10f_cell`](Mathri/Log10/F32/CR/TMD.lean#L146) |
| **[`log10p1`](docs/log10p1.md)** | — | 105 / 25.1 | 100 / 20.6 | 137 / 30.4 | [`log10p1_tmd`](Mathri/Log10p1/F64/CR/TMD.lean#L55) |
| **[`log10p1f`](docs/log10p1f.md)** | — | 78.9 / 12.0 | 79.2 / 12.3 |  | [`log10p1f_cell`](Mathri/Log10p1/F32/CR/TMD.lean#L461) |
| **[`log1p`/`logp1`](docs/log1p.md)** | 55.6 / 17.6 | 101 / 23.2 | 100 / 19.8 | 138 / 29.4 | [`log1p_tmd`](Mathri/Log1p/F64/CR/TMD.lean#L46), [`log1p_tmd_small`](Mathri/Log1p/F64/CR/TMD.lean#L59) |
| **[`log1pf`/`logp1f`](docs/log1pf.md)** | 42.3 / 7.0 | 57.6 / 9.1 | 47.8 / 7.0 |  | [`log1pf_cell`](Mathri/Log1p/F32/CR/TMD.lean#L253) |
| **[`log2`](docs/log2.md)** | 50.2 / 18.8 | 68.3 / 16.1 | 50.6 / 12.0 | 86.9 / 18.6 | [`log2_tmd`](Mathri/Log2/F64/CR/TMD.lean#L40) |
| **[`log2f`](docs/log2f.md)** | 43.3 / 5.5 | 66.0 / 9.4 | 44.0 / 9.0 | 92.3 / 13.5 | ([`log2f_cell`](Mathri/Log2/F32/CR/CellPoly/TMD.lean#L255)) |
| **[`log2p1`](docs/log2p1.md)** | — | 103 / 23.1 | 70.0 / 12.6 | 121 / 25.6 | [`log2p1_tmd`](Mathri/Log2p1/F64/CR/TMD.lean#L44) |
| **[`log2p1f`](docs/log2p1f.md)** | — | 83.6 / 10.8 | 62.1 / 9.0 |  | [`log2p1f_cell`](Mathri/Log2p1/F32/CR/TMD.lean#L687) |
| **[`logf`](docs/logf.md)** | 36.0 / 6.0 | 69.0 / 11.0 | 47.3 / 9.0 | 97.1 / 15.1 | ([`logf_cell`](Mathri/Log/F32/CR/CellPoly/TMD.lean#L144)) |
| **[`pow`](docs/pow.md)** | 91.0 / 32.1 | 134 / 42.5 | 117 / 25.4 |  | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L54) |
| **[`powf`](docs/powf.md)** | 72.3 / 9.3 | 95.6 / 17.6 | 73.6 / 10.5 | 112 / 22.5 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73) |
| **[`pown`](docs/pow.md)** | — | 99.9 / 40.0 | 87.4 / 25.9 |  | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L54) (`\|n\| ≤ 2^53`) |
| **[`powr`](docs/pow.md)** | — | 134 / 42.4 | 117 / 25.3 |  | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L54) |
| **[`pownf`](docs/powf.md)** | — | 60.6 / 16.1 | 40.1 / 11.1 | 67.9 / 22.5 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73), [`pownf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L84) |
| **[`powrf`](docs/powf.md)** | — | 95.6 / 17.6 | 73.6 / 10.5 | 113 / 22.7 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73) |
| **[`sin`](docs/sin.md)** | 69.2 / 21.2 | 72.2 / 21.8 | 44.8 / 10.5 | 93.4 / 26.1 | [`sin_tmd`](Mathri/Sin/F64/CR/TMD.lean#L43) |
| **[`sinf`](docs/sinf.md)** | 46.1 / 17.7 | 44.1 / 10.0 | 51.3 / 9.5 | 65.9 / 12.1 | ([`sinf_tmd`](Mathri/Sin/F32/CR/TMD.lean#L95), [`sinf_cell`](Mathri/Sin/F32/CR/CellPoly/TMD.lean#L320)) |
| **[`sinh`](docs/sinh.md)** | 59.6 / 15.5 | 70.4 / 24.2 | 61.8 / 16.7 |  | [`sinh_tmd`](Mathri/Sinh/F64/CR/SinhTMD.lean#L40) |
| **[`sinhf`](docs/sinhf.md)** | 42.1 / 11.8 | 75.5 / 16.9 | 65.1 / 14.9 | 90.0 / 19.3 | ([`sinhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L91), [`sinhf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L78)) |
| **[`sinpi`](docs/pi.md)** | 47.6 / 19.9 | 69.7 / 21.1 | 44.1 / 8.0 | 91.7 / 23.8 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`sinpif`](docs/pif.md)** | 43.2 / 20.0 | 56.4 / 9.5 | 65.5 / 10.0 | 71.8 / 11.5 | ([`sinpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L115), [`sinpif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L592)) |
| **[`tan`](docs/tan.md)** | 78.7 / 22.3 | 107 / 38.7 | 76.9 / 28.5 | 128 / 41.6 | [`tan_tmd`](Mathri/Tan/F64/CR/TMD.lean#L55) |
| **[`tanf`](docs/tanf.md)** | 58.5 / 19.0 | 55.8 / 11.5 | 65.2 / 13.0 | 77.8 / 14.5 | ([`tanf_tmd`](Mathri/Tan/F32/CR/TMD.lean#L128), [`tanf_cell`](Mathri/Tan/F32/CR/CellPoly/TMD.lean#L473)) |
| **[`tanh`](docs/sinh.md)** | 56.9 / 13.0 | 98.9 / 20.8 | 91.0 / 15.6 | 121 / 25.2 | [`tanh_tmd`](Mathri/Sinh/F64/CR/TanhTMD.lean#L44) |
| **[`tanhf`](docs/sinhf.md)** | 70.2 / 20.9 | 85.7 / 17.7 | 75.4 / 16.1 | 100 / 21.0 | ([`tanhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L101), [`tanhf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L148)) |
| **[`tanpi`](docs/pi.md)** | 56.0 / 20.0 | 125 / 45.9 | 104 / 33.8 | 133 / 45.4 | [`tanpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L65), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`tanpif`](docs/pif.md)** | 50.0 / 19.9 | 68.3 / 11.3 | 77.0 / 13.0 | 83.0 / 14.0 | ([`tanpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L125), [`tanpif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L600)) |

Here each timing reads **latency / (reciprocal) throughput** on an Apple M4 in cycles; latency is calculated from cycles per call each input depending on the previous result, throughput is from cycles per element. All figures are measured from the M4's performance cores (~4.4 GHz) and every set of inputs are randomized to avoid the branch predictor from learning their order. The minimums of three repetitions over 2<sup>18</sup> inputs, then of two alternating runs, are shown here. The testing domain is limited to typical inputs (e.g. `|y| ≤ 4` for power functions). More timings and detailed notes are linked from its name.

Each program comes with a Lean theorem (named in `mathri.h`) stating its error bound in ulps of the exact result. Normally Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) are enough, but `_cr` functions are prone to the [table-maker's dilemma](https://en.wikipedia.org/wiki/Rounding#Table-maker's_dilemma) (TMD) so they require additional TMD axioms, mostly adopted from CORE-MATH's lists of hard-to-round inputs. In order to save the checking time, binary32 functions also require TMD "axioms" which are separately proven from the optional target `MathriTMD` ([`MathriTMD.lean`](MathriTMD.lean)); they are denoted in parentheses.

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

**Enable FMA whenever possible, e.g. `-mfma` on x86-64.** It is essential for the performance and alternative implementations are significantly slower. `c/Makefile` already does so with its default flags; this only matters for your own flags or build system. FMA is used when the target has one (`__FMA__` or `__ARM_FEATURE_FMA`, e.g. `-mfma` on x86-64) and `MATHRI_NO_FMA` is not defined; `MATHRI_FMA` tells which way it went. Each function checks the rounding mode on entry, which costs about one cycle; `-DMATHRI_RM_GUARD=0` drops the check for callers that never leave round-to-nearest. A few correctly rounded functions (`mathri_atan2_cr`, `mathri_pow_cr`, `mathri_powr_cr`, and `mathri_pown_cr` for `|n| > 2^53`) are not covered by their axioms for every input, and abort with a message on an input harder to round than their proofs allow. For `mathri_pown_cr` with `|n| > 2^53`, in every rounding mode, a call that returns is correctly rounded; it may abort there.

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

