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
| **[`acos`](docs/atan.md)** | 18.6 / 6.0 | 32.4 / 9.7 | 27.5 / 6.2 |  | [`acos_tmd`](Mathri/Atan/F64/CR/TMD.lean#L44) |
| **[`acosf`](docs/atanf.md)** | 10.8 / 4.4 | 23.2 / 3.7 | 24.9 / 4.5 | 29.2 / 5.9 | ([`acosf_tmd`](Mathri/Atan/F32/CR/TMD.lean#L108)) |
| **[`acosh`](docs/asinh.md)** | 19.1 / 4.1 | 24.6 / 7.0 | 24.0 / 6.0 |  | [`acosh_tmd`](Mathri/Asinh/F64/CR/AcoshTMD.lean#L35) |
| **[`acoshf`](docs/asinhf.md)** | 10.2 / 1.5 | 25.1 / 6.0 | 25.2 / 5.8 | 30.3 / 7.0 | ([`acoshf_tmd`](Mathri/Asinh/F32/CR/TMD.lean#L152)) |
| **[`asin`](docs/atan.md)** | 17.1 / 3.8 | 32.9 / 8.9 | 29.1 / 5.2 |  | [`asin_tmd`](Mathri/Atan/F64/CR/TMD.lean#L41) |
| **[`asinf`](docs/atanf.md)** | 10.9 / 3.8 | 26.6 / 4.8 | 24.9 / 4.0 | 29.8 / 4.9 | ([`asinf_tmd`](Mathri/Atan/F32/CR/TMD.lean#L103)) |
| **[`asinh`](docs/asinh.md)** | 24.5 / 7.7 | 26.3 / 7.1 | 25.8 / 6.0 |  | [`asinh_tmd`](Mathri/Asinh/F64/CR/TMD.lean#L36) |
| **[`asinhf`](docs/asinhf.md)** | 11.2 / 2.5 | 30.7 / 6.7 | 28.4 / 6.1 | 34.6 / 7.7 | ([`asinhf_tmd`](Mathri/Asinh/F32/CR/TMD.lean#L90)) |
| **[`atan`](docs/atan.md)** | 18.4 / 8.3 | 26.1 / 6.4 | 21.5 / 3.8 |  | [`atan_tmd`](Mathri/Atan/F64/CR/TMD.lean#L38) |
| **[`atan2`](docs/atan2.md)** | 24.6 / 14.0 | 31.6 / 8.9 | 26.2 / 6.7 |  | [`atan2_tmd`](Mathri/Atan2/F64/CR/TMD.lean#L39) |
| **[`atan2f`](docs/atan2f.md)** | 14.9 / 5.5 | 25.9 / 7.8 | 25.0 / 6.9 | 29.3 / 7.6 | [`atan2f_tmd`](Mathri/Atan2/F32/CR/TMD.lean#L36) |
| **[`atanf`](docs/atanf.md)** | 11.9 / 3.8 | 21.2 / 4.0 | 21.7 / 4.1 | 26.2 / 5.3 | ([`atanf_tmd`](Mathri/Atan/F32/CR/TMD.lean#L98)) |
| **[`atanh`](docs/asinh.md)** | 17.9 / 5.1 | 25.5 / 6.5 | 25.0 / 5.7 |  | [`atanh_tmd`](Mathri/Asinh/F64/CR/AtanhTMD.lean#L40) |
| **[`atanhf`](docs/asinhf.md)** | 12.5 / 3.3 | 26.8 / 6.1 | 24.4 / 5.6 | 30.2 / 7.0 | ([`atanhf_tmd`](Mathri/Asinh/F32/CR/TMD.lean#L169)) |
| **[`cos`](docs/cos.md)** | 15.9 / 4.5 | 16.6 / 5.4 | 10.8 / 2.9 |  | [`cos_tmd`](Mathri/Cos/F64/CR/TMD.lean#L39) |
| **[`cosf`](docs/cosf.md)** | 11.0 / 3.7 | 11.3 / 2.0 | 11.7 / 2.1 | 15.6 / 3.0 | ([`cosf_tmd`](Mathri/Cos/F32/CR/TMD.lean#L94)) |
| **[`cosh`](docs/sinh.md)** | 12.8 / 3.2 | 37.3 / 27.4 | 13.1 / 3.5 |  | [`cosh_tmd`](Mathri/Sinh/F64/CR/TMD.lean#L36) |
| **[`coshf`](docs/sinhf.md)** | 8.7 / 1.8 | 15.8 / 3.0 | 17.3 / 3.3 | 21.5 / 4.4 | ([`coshf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L92)) |
| **[`cospi`](docs/pi.md)** | 11.6 / 3.9 | 20.0 / 6.4 | 14.4 / 2.8 |  | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L55), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L58), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L70) |
| **[`cospif`](docs/pif.md)** | 10.4 / 3.9 | 11.7 / 1.7 | 13.8 / 3.1 | 17.3 / 2.9 | ([`cospif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L116)) |
| **[`exp`](docs/exp.md)** | 14.6 / 3.6 | 13.2 / 3.2 | 13.6 / 2.9 |  | [`exp_tmd`](Mathri/Exp/F64/CR/TMD.lean#L38) |
| **[`exp2`](docs/exp2.md)** | 10.1 / 1.5 | 11.7 / 3.1 | 12.1 / 2.5 |  | [`exp2_tmd`](Mathri/Exp2/F64/CR/TMD.lean#L38) |
| **[`exp2f`](docs/exp2f.md)** | 7.9 / 1.1 | 11.3 / 2.5 | 13.9 / 2.1 | 16.1 / 3.0 | ([`exp2f_tmd`](Mathri/Exp2/F32/CR/TMD.lean#L47)) |
| **[`expf`](docs/expf.md)** | 8.1 / 1.1 | 12.6 / 2.5 | 15.1 / 2.5 | 17.5 / 3.1 | ([`expf_tmd`](Mathri/Exp/F32/CR/TMD.lean#L43)) |
| **[`hypot`](docs/hypot.md)** | 9.9 / 1.2 | 13.6 / 1.8 | 13.6 / 1.8 | 18.0 / 2.9 | — |
| **[`hypotf`](docs/hypotf.md)** | 7.0 / 0.92 | 7.6 / 0.94 | 7.6 / 0.94 | 13.4 / 1.6 | — |
| **[`log`](docs/log.md)** | 11.8 / 3.4 | 21.6 / 5.3 | 15.1 / 3.3 |  | [`log_tmd`](Mathri/Log/F64/CR/TMD.lean#L35) |
| **[`log2`](docs/log2.md)** | 11.9 / 3.6 | 21.1 / 5.0 | 14.2 / 3.2 |  | [`log2_tmd`](Mathri/Log2/F64/CR/TMD.lean#L36) |
| **[`log2f`](docs/log2f.md)** | 10.1 / 1.3 | 16.0 / 2.5 | 12.6 / 2.1 | 21.4 / 3.2 | ([`log2f_tmd`](Mathri/Log2/F32/CR/TMD.lean#L44)) |
| **[`logf`](docs/logf.md)** | 8.2 / 1.5 | 16.9 / 2.7 | 13.4 / 2.1 | 22.0 / 3.6 | ([`logf_tmd`](Mathri/Log/F32/CR/TMD.lean#L70)) |
| **[`pow`](docs/pow.md)** | 20.8 / 7.0 | 35.3 / 14.4 | 30.5 / 9.9 |  | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L50) |
| **[`powf`](docs/powf.md)** | 17.9 / 2.3 | 31.7 / 8.4 | 30.7 / 7.4 |  | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L69) |
| **[`pown`](docs/pow.md)** | — | 27.5 / 12.3 | 23.2 / 8.2 |  | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L50) (`\|n\| ≤ 2^53`) |
| **[`powr`](docs/pow.md)** | — | 35.5 / 12.7 | 30.2 / 8.4 |  | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L50) |
| **[`pownf`](docs/powf.md)** | — | 20.6 / 5.9 | 19.8 / 5.3 |  | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L69), [`pownf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L80) |
| **[`powrf`](docs/powf.md)** | — | 28.6 / 6.0 | 27.8 / 5.4 |  | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L69) |
| **[`sin`](docs/sin.md)** | 15.9 / 4.2 | 16.6 / 5.4 | 10.0 / 2.5 |  | [`sin_tmd`](Mathri/Sin/F64/CR/TMD.lean#L39) |
| **[`sinf`](docs/sinf.md)** | 10.4 / 3.5 | 11.1 / 2.0 | 11.6 / 2.3 | 14.9 / 3.0 | ([`sinf_tmd`](Mathri/Sin/F32/CR/TMD.lean#L91)) |
| **[`sinh`](docs/sinh.md)** | 13.3 / 3.2 | 17.4 / 5.9 | 14.9 / 3.9 |  | [`sinh_tmd`](Mathri/Sinh/F64/CR/SinhTMD.lean#L36) |
| **[`sinhf`](docs/sinhf.md)** | 9.4 / 2.4 | 18.6 / 3.7 | 17.6 / 3.6 | 22.5 / 4.8 | ([`sinhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L87)) |
| **[`sinpi`](docs/pi.md)** | 11.4 / 3.9 | 20.0 / 6.1 | 16.0 / 2.9 |  | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L55), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L58), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L70) |
| **[`sinpif`](docs/pif.md)** | 10.5 / 3.8 | 13.8 / 1.7 | 13.9 / 2.5 | 18.1 / 2.9 | ([`sinpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L111)) |
| **[`tan`](docs/tan.md)** | 18.6 / 4.6 | 30.9 / 17.5 | 17.3 / 6.9 |  | [`tan_tmd`](Mathri/Tan/F64/CR/TMD.lean#L51) |
| **[`tanf`](docs/tanf.md)** | 13.3 / 3.7 | 14.0 / 2.7 | 18.2 / 3.1 | 17.9 / 3.6 | ([`tanf_tmd`](Mathri/Tan/F32/CR/TMD.lean#L124)) |
| **[`tanh`](docs/sinh.md)** | 13.1 / 3.1 | 59.2 / 42.5 | 21.0 / 3.7 |  | [`tanh_tmd`](Mathri/Sinh/F64/CR/TanhTMD.lean#L40) |
| **[`tanhf`](docs/sinhf.md)** | 15.6 / 3.8 | 20.0 / 4.6 | 20.0 / 4.1 | 25.0 / 5.2 | ([`tanhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L97)) |
| **[`tanpi`](docs/pi.md)** | 13.1 / 3.8 | 34.5 / 19.6 | 23.4 / 8.1 |  | [`tanpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L61), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L70) |
| **[`tanpif`](docs/pif.md)** | 11.8 / 3.8 | 16.9 / 2.1 | 18.5 / 3.2 | 20.5 / 3.4 | ([`tanpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L121)) |

Each timing reads <small>latency / throughput</small> on an Apple M4, `|x| ≤ π/2` (`|x| ≤ 1` for `asinf`, `acosf`, `atanhf`, `asin`, `acos` and `atanh`, `1 ≤ x ≤ 1 + π/2` for `acoshf` and `acosh`, `|x|` for the logarithms, `|x|, |y| ≤ 1` for `hypotf`, `hypot`, `atan2f` and `atan2`, `0 < x ≤ π/2`, `|y| ≤ 4` for `pow`, `powr`, `powf` and `powrf` and the integers `|n| ≤ 4` for `pownf` and `pown`, with the latency chained through the first argument; `pownf`, `pown`, `powrf` and `powr` have no system libm), measured with `tests/bench_table.c`: latency is ns per call with each input depending on the previous result, throughput ns per element. The system libm's column is the system's function (`__sinpif` and the like for the π functions); the faithfully rounded column is `_p0`. How each family is built and proved, and the timings of every function, SPMD versions and FMA-free programs included, are in its notes, linked from its name.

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

The emitter only prints functions whose proofs have been checked. The generated C is plain C99 with no dependencies (not even libm) beyond `fprintf` and `exit`, with which a correctly rounded program that may fail (`mathri_atan2_cr`, `mathri_pow_cr`, `mathri_powr_cr`, and `mathri_pown_cr` for `|n| > 2^53`, where it has no axiom) reports an input harder to round than its proof allows. But the proofs rely on IEEE 754 binary32 and binary64 semantics, so the C has to be compiled with:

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

