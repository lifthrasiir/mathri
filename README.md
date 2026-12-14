# 🏮 Mathri: Festive Mathematical Library 🎆

**Mathri** is a mathematical library (libm) designed for the verifiable correctness and maximal applicability. In the current iteration, Mathri aims to provide [Lean](https://lean-lang.org/)-verified implementations of elementary functions with different speed-precision trade-offs.

The name "mathri" is named after _[matsuri](https://en.wikipedia.org/wiki/Japanese_festivals)_ and is a parody of [inari](https://github.com/unageek/inari), a Rust **in**terval **ari**thmetic library named after _[Inari](https://en.wikipedia.org/wiki/Inari\_%C5%8Ckami)_. Sorry.

## Naming rules

```c
        float mathri_sinf_p3(float x);
//                   ---- --
//                    |    |
//    Function name --+    +------ Logarithmic precision, ±2^3 ulps & correctly rounded here
//                    |    |
//                    |    |  +--- Lane count, if vectorized
//                   _|__ _| _|_
mathri_f32x16 mathri_sinf_cr_x16(mathri_f32x16 x);
```

`sinf` is the binary32 function and `sin` the binary64 one, as in ISO C.

* Every function starts with `mathri_` to avoid conflicts.
* The following function name is currently always an ISO C name.
* The precision suffix follows: `_cr` (correctly rounded) or `_pN` (maximum error ±2<sup>N</sup> ulps).
* Or `_in`, the interval version (see below), where a family has one.
* A final `_xN` is the SPMD version on vectors of N lanes (see below): `_x4`, `_x8`, `_x16` for binary32 and `_x2`, `_x4`, `_x8` for binary64, i.e. 128-, 256- and 512-bit vectors.

Every function family exports the same names, whatever programs it has: `_cr` and `_pN` for every N from 0 to 22 (binary32) or 51 (binary64), the range where at least one bit is correct, each with its SPMD versions. Each name runs the first program, in an order of preference given in [`Mathri/Registry.lean`](Mathri/Registry.lean), whose proved promise implies the name's: `mathri_sin_p7` runs the program proved within 2<sup>2</sup> ulps today, and will run a faster one proved within 2<sup>7</sup> ulps when there is one, under the same name. The choice is made in Lean with its proof ([`Mathri/Promise.lean`](Mathri/Promise.lean)), and the C name is one jump to the program. `mathri.h` says, for each family, which program each name runs and its theorem. `abi/exports.txt` lists every public name: `mathri-emit` fails if one would disappear.

The programs keep their own names, `mathri_<func>_<prec>` with `<prec>` the proved bound, `N` = ⌈log<sub>2</sub> B⌉ for the bound B in ulps. In C they are `mathri_impl_<func>_<prec>`, static unless `MATHRI_IMPLS` is 1, for the tests: then `mathri.h` also declares them and two tables, `mathri_impls` (every program and SPMD version compiled, with its accuracy and theorem) and `mathri_exports` (every public name and the program it runs).

### Interval versions

```c
mathri_f32_in mathri_expf_in(float x);              /* typedef struct { float lo, hi; } mathri_f32_in; */
mathri_f32_in mathri_exp2f_in(float x);
mathri_f32_in mathri_hypotf_in(float x, float y);
mathri_f32_in mathri_atan2f_in(float y, float x);
mathri_f64_in mathri_hypot_in(double x, double y);  /* typedef struct { double lo, hi; } mathri_f64_in; */
```

An `_in` name returns an enclosure `[lo, hi]` of the exact result: `lo ≤ f(x) ≤ hi`, with no finite value of the format strictly between `lo` and `hi`, so `lo` and `hi` are the two faithful roundings (`hi = +∞` above the largest finite value, `lo = -∞` below the smallest). Where `f(x)` is exactly representable, the binary32 interval versions of one argument, `hypotf_in` and `atan2f_in`, and the binary64 ones that `Mathri.Registry.dirs64` lists, return `lo = hi`, so that `lo` and `hi` are the two directed roundings of `f(x)` (`F32.EnclX` in [`Mathri/F32/Directed.lean`](Mathri/F32/Directed.lean), `F64.EnclX` in [`Mathri/F64/Directed.lean`](Mathri/F64/Directed.lean)); for the others `lo = hi` there is best effort, and the promise allows the one-ulp interval. A NaN result is `[NaN, NaN]`; the other IEEE 754 special cases give `[v, v]` for the special value `v`. The SPMD versions `_in_xN` return a struct of two vectors, `{lo, hi}` (`mathri_f32x4_in` and so on). Interval arithmetic gets both directed roundings from one call, in round-to-nearest, without changing the rounding mode. The promise is neither stronger nor weaker than `_cr`, so an `_in` name runs a program of its own (`Mathri.InFamily` in [`Mathri/Promise.lean`](Mathri/Promise.lean)); `F32.Encl` in [`Mathri/F32/Interval.lean`](Mathri/F32/Interval.lean) and `F64.Encl` in [`Mathri/F64/Interval.lean`](Mathri/F64/Interval.lean) state it.

## Functions

| Function | System libm | `_cr` | `_p0` | `_in` | Assumptions for `_cr` |
|----------|-------------|-------|-------|-------|-----------------------|
| **[`acos`](docs/atan.md)** | 82.9 / 29.8 | 146 / 42.8 | 57.1 / 16.6 | 168 / 48.6 | [`acos_tmd`](Mathri/Atan/F64/CR/TMD.lean#L44) |
| **[`acosf`](docs/atanf.md)** | 47.8 / 25.5 | 97.1 / 25.3 | 110 / 26.2 | 119 / 28.6 | ([`acosf_tmd`](Mathri/Atan/F32/CR/TMD.lean#L108)) |
| **[`acosh`](docs/asinh.md)** | 84.3 / 17.6 | 113 / 30.2 | 110 / 26.0 |  | [`acosh_tmd`](Mathri/Asinh/F64/CR/AcoshTMD.lean#L35) |
| **[`acoshf`](docs/asinhf.md)** | 45.0 / 6.0 | 99.5 / 22.7 | 111 / 23.7 | 121 / 28.2 | ([`acoshf_tmd`](Mathri/Asinh/F32/CR/TMD.lean#L152)) |
| **[`asin`](docs/atan.md)** | 82.6 / 22.9 | 154 / 38.5 | 64.3 / 14.2 | 175 / 44.6 | [`asin_tmd`](Mathri/Atan/F64/CR/TMD.lean#L41) |
| **[`asinf`](docs/atanf.md)** | 48.6 / 19.2 | 122 / 26.2 | 110 / 16.8 | 121 / 20.5 | ([`asinf_tmd`](Mathri/Atan/F32/CR/TMD.lean#L103)) |
| **[`asinh`](docs/asinh.md)** | 109 / 37.1 | 124 / 30.3 | 121 / 26.4 |  | [`asinh_tmd`](Mathri/Asinh/F64/CR/TMD.lean#L36) |
| **[`asinhf`](docs/asinhf.md)** | 50.4 / 11.1 | 122 / 25.6 | 126 / 25.9 | 138 / 30.9 | ([`asinhf_tmd`](Mathri/Asinh/F32/CR/TMD.lean#L90)) |
| **[`atan`](docs/atan.md)** | 87.0 / 45.1 | 120 / 29.2 | 97.0 / 19.0 | 140 / 34.7 | [`atan_tmd`](Mathri/Atan/F64/CR/TMD.lean#L38) |
| **[`atan2`](docs/atan2.md)** | 119 / 79.0 | 135 / 42.0 | 110 / 36.3 |  | [`atan2_tmd`](Mathri/Atan2/F64/CR/TMD.lean#L39) |
| **[`atan2f`](docs/atan2f.md)** | 72.9 / 33.5 | 104 / 35.0 | 104 / 33.2 | 118 / 37.6 | [`atan2f_tmd`](Mathri/Atan2/F32/CR/TMD.lean#L36) |
| **[`atanf`](docs/atanf.md)** | 50.0 / 16.4 | 92.5 / 17.4 | 95.0 / 18.0 | 106 / 21.5 | ([`atanf_tmd`](Mathri/Atan/F32/CR/TMD.lean#L98)) |
| **[`atanh`](docs/asinh.md)** | 77.8 / 21.3 | 113 / 26.7 | 110 / 23.7 |  | [`atanh_tmd`](Mathri/Asinh/F64/CR/AtanhTMD.lean#L40) |
| **[`atanhf`](docs/asinhf.md)** | 58.7 / 16.4 | 104 / 23.0 | 107 / 22.9 | 120 / 28.0 | ([`atanhf_tmd`](Mathri/Asinh/F32/CR/TMD.lean#L169)) |
| **[`cos`](docs/cos.md)** | 69.9 / 21.3 | 72.4 / 22.1 | 46.3 / 12.0 | 91.6 / 25.5 | [`cos_tmd`](Mathri/Cos/F64/CR/TMD.lean#L39) |
| **[`cosf`](docs/cosf.md)** | 46.5 / 18.9 | 45.1 / 10.1 | 51.5 / 9.1 | 67.1 / 12.1 | ([`cosf_tmd`](Mathri/Cos/F32/CR/TMD.lean#L94)) |
| **[`cosh`](docs/sinh.md)** | 58.3 / 15.3 | 61.5 / 19.3 | 57.3 / 15.3 |  | [`cosh_tmd`](Mathri/Sinh/F64/CR/TMD.lean#L36) |
| **[`coshf`](docs/sinhf.md)** | 38.6 / 8.1 | 63.7 / 13.4 | 76.1 / 13.8 | 85.5 / 17.4 | ([`coshf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L92)) |
| **[`cospi`](docs/pi.md)** | 48.1 / 20.6 | 87.5 / 25.8 | 62.5 / 11.1 | 109 / 29.5 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L55), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L58), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L70) |
| **[`cospif`](docs/pif.md)** | 43.6 / 20.4 | 47.1 / 9.0 | 61.1 / 14.0 | 69.0 / 12.0 | ([`cospif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L116)) |
| **[`exp`](docs/exp.md)** | 64.8 / 19.1 | 79.2 / 25.0 | 73.3 / 23.5 | 83.8 / 27.1 | [`exp_tmd`](Mathri/Exp/F64/CR/TMD.lean#L38) |
| **[`exp2`](docs/exp2.md)** | 44.1 / 6.0 | 70.2 / 25.7 | 63.5 / 22.9 | 76.5 / 25.5 | [`exp2_tmd`](Mathri/Exp2/F64/CR/TMD.lean#L38) |
| **[`exp2f`](docs/exp2f.md)** | 34.8 / 4.6 | 50.0 / 10.3 | 38.7 / 9.0 | 71.7 / 12.1 | ([`exp2f_tmd`](Mathri/Exp2/F32/CR/TMD.lean#L47)) |
| **[`expf`](docs/expf.md)** | 35.6 / 4.5 | 55.4 / 11.0 | 44.3 / 11.0 | 76.5 / 13.0 | ([`expf_tmd`](Mathri/Exp/F32/CR/TMD.lean#L43)) |
| **[`hypot`](docs/hypot.md)** | 43.7 / 5.0 | 59.9 / 8.1 | 59.9 / 8.1 | 78.6 / 12.1 | — |
| **[`hypotf`](docs/hypotf.md)** | 31.0 / 4.0 | 33.0 / 4.0 | 33.0 / 4.0 | 59.4 / 6.5 | — |
| **[`log`](docs/log.md)** | 49.6 / 18.4 | 83.5 / 19.6 | 53.9 / 13.0 | 536 / 446 | [`log_tmd`](Mathri/Log/F64/CR/TMD.lean#L35) |
| **[`log2`](docs/log2.md)** | 50.2 / 18.8 | 82.4 / 17.6 | 50.6 / 12.0 | 466 / 375 | [`log2_tmd`](Mathri/Log2/F64/CR/TMD.lean#L36) |
| **[`log2f`](docs/log2f.md)** | 43.3 / 5.5 | 68.9 / 10.0 | 55.6 / 9.0 | 92.3 / 13.5 | ([`log2f_tmd`](Mathri/Log2/F32/CR/TMD.lean#L44)) |
| **[`logf`](docs/logf.md)** | 36.0 / 6.0 | 75.5 / 11.4 | 59.1 / 9.0 | 97.1 / 15.1 | ([`logf_tmd`](Mathri/Log/F32/CR/TMD.lean#L70)) |
| **[`pow`](docs/pow.md)** | 91.0 / 32.1 | 149 / 59.7 | 132 / 40.4 |  | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L50) |
| **[`powf`](docs/powf.md)** | 72.3 / 9.3 | 128 / 34.0 | 124 / 30.4 |  | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L69) |
| **[`pown`](docs/pow.md)** | — | 114 / 49.5 | 98.9 / 33.0 |  | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L50) (`\|n\| ≤ 2^53`) |
| **[`powr`](docs/pow.md)** | — | 148 / 51.7 | 131 / 34.0 |  | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L50) |
| **[`pownf`](docs/powf.md)** | — | 84.3 / 24.3 | 79.6 / 21.5 |  | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L69), [`pownf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L80) |
| **[`powrf`](docs/powf.md)** | — | 118 / 24.3 | 113 / 21.9 |  | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L69) |
| **[`sin`](docs/sin.md)** | 69.2 / 21.2 | 72.2 / 21.8 | 44.8 / 10.5 | 93.4 / 26.1 | [`sin_tmd`](Mathri/Sin/F64/CR/TMD.lean#L39) |
| **[`sinf`](docs/sinf.md)** | 46.1 / 17.7 | 44.1 / 10.0 | 51.3 / 9.4 | 65.9 / 12.1 | ([`sinf_tmd`](Mathri/Sin/F32/CR/TMD.lean#L91)) |
| **[`sinh`](docs/sinh.md)** | 59.6 / 15.5 | 70.4 / 24.2 | 61.8 / 16.7 |  | [`sinh_tmd`](Mathri/Sinh/F64/CR/SinhTMD.lean#L36) |
| **[`sinhf`](docs/sinhf.md)** | 42.1 / 11.8 | 75.2 / 16.0 | 77.7 / 15.5 | 90.0 / 19.3 | ([`sinhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L87)) |
| **[`sinpi`](docs/pi.md)** | 47.6 / 19.9 | 88.6 / 25.0 | 71.5 / 11.8 | 99.7 / 27.6 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L55), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L58), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L70) |
| **[`sinpif`](docs/pif.md)** | 43.2 / 20.0 | 56.5 / 8.5 | 61.0 / 10.0 | 71.8 / 11.5 | ([`sinpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L111)) |
| **[`tan`](docs/tan.md)** | 78.7 / 22.3 | 130 / 71.3 | 76.8 / 28.9 | 153 / 75.6 | [`tan_tmd`](Mathri/Tan/F64/CR/TMD.lean#L51) |
| **[`tanf`](docs/tanf.md)** | 58.5 / 19.0 | 55.8 / 11.5 | 80.6 / 13.0 | 77.8 / 14.5 | ([`tanf_tmd`](Mathri/Tan/F32/CR/TMD.lean#L124)) |
| **[`tanh`](docs/sinh.md)** | 56.9 / 13.0 | 257 / 183 | 91.0 / 15.6 |  | [`tanh_tmd`](Mathri/Sinh/F64/CR/TanhTMD.lean#L40) |
| **[`tanhf`](docs/sinhf.md)** | 70.2 / 20.9 | 85.1 / 16.9 | 88.3 / 16.7 | 100 / 21.0 | ([`tanhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L97)) |
| **[`tanpi`](docs/pi.md)** | 56.0 / 20.0 | 150 / 78.5 | 102 / 34.0 | 160 / 78.1 | [`tanpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L61), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L70) |
| **[`tanpif`](docs/pif.md)** | 50.0 / 19.9 | 67.8 / 10.3 | 82.1 / 13.0 | 83.0 / 14.0 | ([`tanpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L121)) |

Each timing reads <small>latency / throughput</small> on an Apple M4, `|x| ≤ π/2` (`|x| ≤ 1` for `asinf`, `acosf`, `atanhf`, `asin`, `acos` and `atanh`, `1 ≤ x ≤ 1 + π/2` for `acoshf` and `acosh`, `|x|` for the logarithms, `|x|, |y| ≤ 1` for `hypotf`, `hypot`, `atan2f` and `atan2`, `0 < x ≤ π/2`, `|y| ≤ 4` for `pow`, `powr`, `powf` and `powrf` and the integers `|n| ≤ 4` for `pownf` and `pown`, with the latency chained through the first argument; `pownf`, `pown`, `powrf` and `powr` have no system libm), measured with `tests/bench_table.c`: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). The inputs are shuffled afresh for each repetition, so that the branch predictor cannot learn their order (which makes a branchy function look up to a third faster), and each value is the minimum of three repetitions over 2<sup>18</sup> inputs, then of two alternating runs. The system libm's column is the system's function (`__sinpif` and the like for the π functions); the faithfully rounded column is `_p0`. How each family is built and proved, and the timings of every function, SPMD versions, FMA-free programs and the directed rounding modes included, are in its notes, linked from its name.

The last column lists the axioms that `_cr` needs beyond Lean's standard three (see below); the `_pN` programs need none. An axiom in parentheses is also proved, but by kernel computation too costly for the default build: the default build uses the axiom, and the optional target `MathriTMD` ([`MathriTMD.lean`](MathriTMD.lean)) checks the proof against the axiom's statement and restates the function with the proof in its place, with no axiom beyond Lean's (see Building).

Each program comes with a Lean theorem (named in `mathri.h`) stating its error bound in ulps of the exact result, for every finite input in its domain, and its results on the special inputs (NaN, infinities, signed zeros), as `mathri.h` states for each family. No axioms are used beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`), except for most correctly rounded functions. On top of the proofs, every binary32 function of one argument is tested exhaustively over its domain (its widest SPMD version; the scalar and narrower versions, printed from the same program, are checked against it on a sample that includes every constant of its C), and every binary64 function and every function of two arguments on random and targeted inputs against MPFR (their SPMD versions against the scalar function).

Correct rounding needs to know how close the exact result can come to a rounding boundary (the table-maker's dilemma), which no proof here derives except where integer arithmetic bounds it (`hypotf`) or decides it exactly (`hypot`). Each other correctly rounded function therefore rests on stated axioms, each in the `TMD` module of its function and format (e.g. [`Mathri/Sin/F64/CR/TMD.lean`](Mathri/Sin/F64/CR/TMD.lean)), named in `mathri.h`: one for most, three for binary64 `sinpi` and `cospi`, which share an accurate path and need a separate axiom for `πx` near 0, and two for binary64 `tanpi`. For binary32 it is decided for every input with MPFR by a tool in `tools/tmd_*.c`, and the axiom's file explains how to re-run it; where the axiom is also proved, a generated certificate decides every input again in the Lean kernel. For binary64 it is taken from CORE-MATH's lists of hard-to-round inputs, with a few bits of margin.

An interval version needs a different statement of the dilemma: not that the exact result is far from every rounding boundary, but that no value of the format lies within the kernel's error bound of it (strict). Then the value nearest to the kernel's result and the side the kernel's result lies on give both ends, and neither is the exact result. Its axiom lists the inputs where some value does lie that close, each with the words of both ends: the hard cases, and the inputs whose result is exact, with that value as both ends. It is decided for every binary32 input by the same tool as the correctly rounded function's, run with the argument `in` (e.g. `Mathri.TMD.expf_in_tmd` in [`Mathri/Exp/F32/IN/TMD.lean`](Mathri/Exp/F32/IN/TMD.lean)). Near an exact value of the function (`e^x` near `x = 0`) the statement fails by design, and the program takes a path of its own there.

## Building

The C is in [`c/`](c/), printed from the proofs and committed, so that it can be used and tested without Lean. It is split by what links together:

* `c/mathri.h`: the public names, each with its promise and theorem;
* `c/impl/<program>.c`: one program (with its FMA-free variant and SPMD versions) and the public names that run it;
* `c/shared/`, `c/inline/`, `c/table/`: the functions that several programs call (in `inline/`, as headers, those to be inlined) and the tables, one per file;
* `c/internal.h`: what every file includes; `c/impls.c`: the enumeration of the programs, for the tests (`MATHRI_IMPLS`).

Compile every `.c` file under `c/` (e.g. into a static library, from which a program links only what its functions need), with the flags below. To check the proofs and print the C again, you need Lean (the version in `lean-toolchain`) with Lake:

```sh
lake build                           # checks every proof
lake build mathri-emit               # the C printer, compiled (the first time, with what it imports)
.lake/build/bin/mathri-emit c        # writes c/
tools/reftab.py                      # the reference tables of the exhaustive tests (downloaded)
tools/check_c.py                     # the above, plus exhaustive, SPMD and differential tests (needs MPFR)
tools/check_c64.py                   # the same for binary64: random, SPMD and differential tests
```

The exhaustive tests take the exact values from a reference table per function (`tests/reftab.h`), never from libm: for every input word, the correctly rounded result and the side of the exact value, computed once with MPFR, which give the error to within half an ulp. `tools/reftab.py` downloads the missing tables into `build/reftab` (`MATHRI_REFTAB`) from a release of this repository (390 MB compressed, 4.9 GB unpacked) and checks their SHA-256; `--generate` makes them with MPFR instead, about 5 minutes per function on 16 cores, to the same hashes. `tools/check_c.py` fails without them.

Both scripts skip a function whose C, tests and compiler have not changed since it passed (`CHECK_ALL=1` checks every one), and the emitter when `c/` is newer than it. With `LEAN=0` they test `c/` as it is, without Lean, and skip the differential tests.

Some proofs take several GB of memory. `tools/leanw.py` runs any of the commands above under a watchdog, e.g. `tools/leanw.py lake build`: it kills the process tree above 8 GB (`LEANW_MAX_GB`) or after 25 minutes (`LEANW_TIMEOUT`, in seconds). It counts each process's own memory plus, once, the memory-mapped `.olean` files that all `lean` processes share (`tools/memtree.py`, for macOS, Linux and Windows; on Windows run the tools as `python tools\leanw.py ...`).

A plain `lake build` starts every ready module at once and can go past that limit. `tools/buildpar.py` builds the modules in parallel within a memory budget instead (a clean build takes about 7½ minutes on a 10-core machine). The budget is the larger of 80% of the memory available at the start and 8 GB, unless `--budget GB` or `BUILDPAR_BUDGET` sets it. Each module is its own `lake build`, started when its imports are built and the memory it is expected to need fits, and stopped and retried later if the total still goes over. It learns each module's memory and time in `.lake/buildcost.json`. `--jobs N` (or `BUILDPAR_JOBS`) keeps a machine responsive: at most N modules at once, each `lean` on one thread; `tools/check_c.py` and `tools/check_c64.py` pass it their `NTHREADS`, which also sets the threads of their tests.

`python tools/buildpar.py --root MathriTMD` builds the optional target `MathriTMD`, the proofs of the axioms in parentheses in the table above (around 10 minutes of kernel time on one core per axiom, at most about 6 GB per module); `lake build` alone never builds it.

The emitter only prints functions whose proofs have been checked, and it does not compile if any of them rests on an axiom beyond Lean's three and the `Mathri.TMD` axioms. The generated C is plain C99 with no dependencies (not even libm) beyond `fprintf` and `exit`, with which a correctly rounded program that may fail (`mathri_atan2_cr`, `mathri_pow_cr`, `mathri_powr_cr`, and `mathri_pown_cr` for `|n| > 2^53`, where it has no axiom) reports an input harder to round than its proof allows. But the proofs rely on IEEE 754 binary32 and binary64 semantics, so the C has to be compiled with:

* `-ffp-contract=off`, and no `-ffast-math`,
* `FLT_EVAL_METHOD == 0`.

The C refuses to compile when it can detect a violation.

The proofs also assume round-to-nearest. Each function checks the rounding mode on entry and, in any other mode, sets round-to-nearest for the call and restores the mode afterwards. Most then give the round-to-nearest results in every mode. The `_cr` functions listed in `Mathri.Registry.dirs32` (binary32, one argument), `dirs32Of2` (binary32, two) and `dirs64` (binary64, one) are instead correctly rounded in every mode: in a directed mode they run the interval version, whose ends are strict (they differ exactly where the result is not representable), and return the end the mode selects (`Mathri.Dir32.isRound`, `Dir32Of2.isRound` and `Dir64.isRound` in [`Mathri/Promise.lean`](Mathri/Promise.lean)). The round-to-nearest path is unchanged; the directed modes cost the interval version and the mode switch on top of it (the family's document gives the times). The functions listed in `Mathri.Registry.anyModes32` (one argument) and `anyModes32Of2` (two) have no check: they keep their error bound in every mode (`Mathri.AnyMode32` and `AnyMode32Of2`, with `Mathri.IR.Fn1.runM` and `Fn2.runM`, the program run in a given mode), rounding to binary32 last on the words, the same in every mode, so their results in a directed mode may differ from those in round-to-nearest. The programs in binary32 arithmetic listed in `Mathri.Registry.altModes32` keep the check, but outside round-to-nearest they return a program of the same function from `anyModes32` that keeps a promise at least as strong in every mode (`Mathri.AltMode32`), with no change of mode. An FMA-free variant, which a target without FMA runs, keeps its guard. The checks test these functions in round-down, round-up and round-toward-zero: in binary32 on every input of one argument and on sampled pairs of two, in binary64 on random inputs and on the hard-to-round inputs with their neighbours. On AArch64 the check reads FPCR, which costs nothing measurable on the M4. On x86, reading MXCSR costs about 4.7 ns per call in throughput on Zen 5, so the check is one addition whose rounding tells the mode instead, about one cycle. `-DMATHRI_RM_GUARD=0` drops the check for callers that never leave round-to-nearest, and other targets need it. A scalar function raises the exception flags of C's Annex F (F.10): invalid, divide-by-zero, overflow and underflow where it requires them, and none on a quiet NaN; it never sets `errno`. Inexact is unspecified, and so is an undeserved underflow, as Annex F allows (on x86 the check itself raises inexact; `hypot` may raise underflow on an exact subnormal result). The flags of the interval versions and of the SPMD versions are unspecified. The checks test them on every input of a binary32 function of one argument and on sampled inputs of the others.

Most functions are proved for programs that use fused multiply-add. The C selects them when the target has hardware FMA (`__FMA__` or `__ARM_FEATURE_FMA`, e.g. `-mfma` on x86-64) and `MATHRI_NO_FMA` is not defined; `MATHRI_FMA` tells which way it went. Otherwise each function compiles to a separately proved FMA-free program (the `NoFma` modules, e.g. [`Mathri/Sin/F64/NoFma.lean`](Mathri/Sin/F64/NoFma.lean)) under the same name and with the same bound, named in `mathri.h` next to the main theorem. The public names then run the best program that exists without FMA; a family that cannot serve all its names without FMA is declared only when `MATHRI_FMA` is 1. `NOFMA=1 tools/check_c.py` and `NOFMA=1 tools/check_c64.py` test the FMA-free build and check that it contains no FMA instruction.

A Lean module whose header starts with "Generated by" (the modules of most certified functions, `Gen…`, and their tables and certificates) is written by the script in `tools/` that it names, and should not be edited by hand. Nothing in them is trusted: Lean checks every generated proof.

## Bibliography

- Alexei Sibidanov, Paul Zimmermann and Stéphane Glondu. **The CORE-MATH Project.** 29th IEEE Symposium on Computer Arithmetic (ARITH 2022). <https://core-math.gitlabpages.inria.fr/>. The source of the hard-to-round inputs of binary64 `sin`, `cos`, `tan`, `sinpi`, `cospi` and `tanpi` (`src/binary64/sin/sin.wc`, `src/binary64/cos/cos.wc`, `src/binary64/tan/tan.wc`, `src/binary64/sinpi/sinpi.wc`, `src/binary64/cospi/cospi.wc`, `src/binary64/tanpi/tanpi.wc`) behind `Mathri.TMD.sin_tmd`, `Mathri.TMD.cos_tmd`, `Mathri.TMD.tan_tmd` and the axioms of `Mathri/Pi/F64/CR/TMD.lean`, and of `sinh`, `cosh`, `tanh`, `asinh`, `acosh` and `atanh` (`src/binary64/sinh/sinh.wc`, `src/binary64/cosh/cosh.wc`, `src/binary64/tanh/tanh.wc`, `src/binary64/asinh/asinh.wc`, `src/binary64/acosh/acosh.wc`, `src/binary64/atanh/atanh.wc`) behind `Mathri.TMD.sinh_tmd`, `Mathri.TMD.cosh_tmd`, `Mathri.TMD.tanh_tmd`, `Mathri.TMD.asinh_tmd`, `Mathri.TMD.acosh_tmd` and `Mathri.TMD.atanh_tmd`, and the reference for the correctly rounded functions.
- Robert Joseph George, Will Adkisson and Anima Anandkumar. **FloatLib: Verified Floating-Point Arithmetic in Lean.** arXiv:2609.19352, 2026. <https://arxiv.org/abs/2609.19352>, <https://github.com/lean-dojo/FloatLib>. The floating-point model and its executable binary32/binary64 arithmetic that every proof here is stated in.
- Vincent Lefèvre, Tue Ly and Paul Zimmermann. **Computing Hard-to-Round Cases of sin, cos, tan in Double Precision.** 33rd IEEE International Symposium on Computer Arithmetic (ARITH 2026). <https://www.arith2026.org/papers/Computing%20hard-to-round%20cases%20of%20sin_2C%20cos_2C%20tan%20in%20double%20precisio.pdf>. The search for the binary64 hard-to-round cases of `sin`, `cos` and `tan` that the TMD axioms' margin is taken from.

## License

Mathri is a Public Domain ([equivalent](./LICENSE.txt)) software. This software was mostly written by Gemini 4 Neon and Claude Opus 5.5, after multiple false starts (either by hand or by agents).

