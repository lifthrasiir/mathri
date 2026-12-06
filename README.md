# 🏮 Mathri: Festive Mathematical Library 🎆

**Mathri** is a mathematical library (libm) designed for the verifiable correctness and maximal applicability. In the current iteration, Mathri aims to provide [Lean](https://lean-lang.org/)-verified implementations of elementary functions with different speed-precision trade-offs.

The name "mathri" is a parody of [inari](https://github.com/unageek/inari), a Rust **in**terval **ari**thmetic library. Sorry.

## Naming rules

```
float mathri_sinf_p3_m65536(float x);
             ---- -- ------
              |    |  |
  func name --+    |  +-- Supported domain, [-65536, 65536] here
                   +----- Logarithmic precision, ±2^3 ulps here
```

`sinf` is the binary32 function and `sin` the binary64 one, as in ISO C.

* Every function starts with `mathri_` to avoid conflicts.
* The following function name is currently always an ISO C name.
* Precision suffixes `_pN` (maximum error ±2<sup>N</sup> ulps) or `_cr` (correctly rounded) follow.
* Anything after that is optional:
    * `_mN` denotes the supported domain [-N, N].
    * Any other suffix (`_cut256`, `_f32`, ...) marks a work version, certified like the others but kept only for measurements.
* A final `_xN` is the SPMD version on vectors of N lanes (see below): `_x4`, `_x8`, `_x16` for binary32 and `_x2`, `_x4`, `_x8` for binary64, i.e. 128-, 256- and 512-bit vectors.

## Functions

### binary32

| Function | Domain | Error bound | Notes |
|---|---|---|---|
| `mathri_sinf_cr` | all inputs | correctly rounded | binary64 table kernel; rests on one explicit axiom (see below) |
| `mathri_sinf_p0` | all inputs | 1 ulp (faithful) | Cody–Waite below 2<sup>15</sup>, Payne–Hanek above |
| `mathri_sinf_p3` | all inputs | 2<sup>3</sup> ulps | |
| `mathri_sinf_p0_m32768` | [-32768, 32768] | 1 ulp (faithful) | |
| `mathri_sinf_p3_m32768` | [-32768, 32768] | 2<sup>3</sup> ulps | |
| `mathri_sinf_p3_m256` | [-256, 256] | 2<sup>3</sup> ulps | |
| `mathri_sinf_p5_m256` | [-256, 256] | 2<sup>5</sup> ulps | |

### binary64

| Function | Domain | Error bound | ns/call on [-π, π] | Notes |
|---|---|---|---|---|
| `mathri_sin_cr` | all inputs | correctly rounded | 5.7 | fast path on the `p0` table with Ziv's test, else `cr_acc`; rests on one explicit axiom (see below) |
| `mathri_sin_cr_acc` | all inputs | correctly rounded | 196 | the accurate path alone (224-bit fixed point) |
| `mathri_sin_p0` | all inputs | 1 ulp (faithful) | 2.6 | 256-entry double-double table, degree 7 |
| `mathri_sin_p2` | all inputs | 2<sup>2</sup> ulps | 2.5 | as `p0` without the exact product |
| `mathri_sin_p10` | all inputs | 2<sup>10</sup> ulps | 2.0 | leading table words only, degree 5 |
| `mathri_sin_p29` | all inputs | 2<sup>29</sup> ulps | 1.7 | shorter reduction, degree 2/3 |

The faithful four and the fast path of `mathri_sin_cr` share the table, a three-part Cody–Waite reduction below 2<sup>30</sup> and a 1152-bit Payne–Hanek reduction above. Throughput is scalar, measured on an Apple M4 with `tests/bench_sin64.c`; the system libm `sin` takes 4.6 ns there.

Each function comes with a Lean theorem (named in `mathri.h`) stating its error bound in ulps of the exact result, for every finite input in its domain. The full-domain functions additionally return NaN for NaN and infinities, and preserve signed zeros. No axioms are used beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`), except for the correctly rounded functions. On top of the proofs, every binary32 function is tested exhaustively over its domain, and every binary64 function on random and targeted inputs against MPFR.

### Vector (SPMD) versions

Every function also comes as `mathri_..._x4`, `_x8` and `_x16` (binary32) or `mathri_..._x2`, `_x4` and `_x8` (binary64), on 128-, 256- and 512-bit vectors (`mathri_f32x4` … `mathri_f64x8` in `mathri.h`): each lane computes exactly what the scalar function computes on it, so the scalar theorem holds for every lane. They are printed from the same verified programs by a second printer, `Mathri/Emit/CVec.lean`, in the SPMD style: each lane runs the program, an arm of a branch runs only when some lane takes it and the lanes are blended by mask, and a rare slow path (`cold`, such as the accurate path of `mathri_sin_cr`) is called as the scalar function on the lanes that need it. The printer prints each operation of the program as one operation of a small layer (`mv_add_f64x4`, `mv_gather_u32x8`, …), lane by lane the scalar operation. On AVX-512 (F, VL, DQ, BW), AVX2 (with FMA) and NEON the layer is written with intrinsics (`Mathri/Emit/CVecLayer.lean`): a vector wider than the target's registers is a struct of registers, and an operation is done register by register, so what the compiler emits does not depend on how it lowers wide or generic vectors. Elsewhere, and with `-DMATHRI_VEC_REFERENCE`, it is the reference layer on GCC/Clang vector types (`-DMATHRI_VEC_NO_BUILTINS`: without clang's vector builtins; `-DMATHRI_VEC_FALLBACK`: per-lane code only). A 64-bit product whose factors are provably below 2^32 is a widening 32-bit multiply (`vpmuludq`, `umull`), and a comparison of 64-bit words gives a mask of 64-bit lanes, which binary64 blends take as it is (it is narrowed to 32-bit lanes only where binary32 work needs it). Table reads are gather instructions on x86 only where they measured faster (`MATHRI_GATHER_MIN`: GCC without AVX-512, from 8 lanes). On x86 the 256-bit functions exist only with AVX and the 512-bit ones only with AVX-512F (`MATHRI_VEC256`, `MATHRI_VEC512` in `mathri.h`), so that their calling convention does not depend on compiler flags; on AArch64 all exist. Every binary32 vector function is tested against its scalar function on every word, bit for bit, and every binary64 one on random and hard-to-round inputs.

Throughput per element on an Apple M4, scalar against vector, `|x| ≤ π/2`: `sinf_p3` 2.2 → 0.52 ns, `sinf_p3_m256` 2.6 → 0.50, `sinf_p0` 2.5 → 0.97, `sinf_cr` 2.0 → 1.46; `sin_p0` 2.7 → 2.2, `sin_p29` 1.7 → 1.4, `sin_cr` 5.6 → 4.7. Each function keeps its vector constants in a `static const` pool read through an opaque pointer, one load each, rather than building them in general registers. `sinf_cr` computes in binary64, so its four lanes take two registers, and on large inputs it is no faster than the scalar function (2.9 against 2.7 ns). The 256- and 512-bit versions are for targets with such registers; on the M4 they run at about the speed of the 128-bit ones (e.g. `sinf_p0` 0.97 / 0.86 / 0.85 ns, `sin_cr` 4.7 / 4.3 / 4.4 ns). On an AMD Zen 5 (Ryzen 7 9700X) with clang and `-march=x86-64-v4` (AVX-512), scalar against 4 / 8 / 16 lanes: `sinf_p3` 1.30 → 0.50 / 0.27 / 0.16 ns, `sinf_p0` 1.86 → 0.99 / 0.44 / 0.24, `sinf_cr` 1.71 → 1.25 / 0.84 / 0.93; binary64, scalar against 2 / 4 / 8 lanes: `sin_p29` 1.76 → 1.36 / 0.93 / 0.77, `sin_cr` 6.61 → 4.73 / 2.90 / 2.25. Differences of a few percent between builds are not to be trusted there: the same object linked in the other order moved `sin_cr` by 5–9%. With AVX2 (`-march=x86-64-v3`) the 8-lane binary32 versions are about twice as fast as the 4-lane ones where the work is binary32 (`sinf_p3` 0.61 → 0.38 ns with GCC), but the 2-lane binary64 versions are no faster than the scalar functions (GCC `sin_p29` 2.19 against 1.83 ns), and neither is `sinf_cr` on large inputs, whose binary64 work fills twice the registers.

Correct rounding needs to know how close `sin x` can come to a rounding boundary (the table-maker's dilemma), which no proof here derives. `mathri_sinf_cr` therefore rests on one stated axiom, `Mathri.TMD.sinf_tmd` in [`Mathri/TMD/Sinf.lean`](Mathri/TMD/Sinf.lean): its 49 hard inputs and the margin around every other input were decided for all binary32 inputs with MPFR by [`tools/tmd_sinf.c`](tools/tmd_sinf.c), and the file explains how to re-run that check. The binary64 functions `mathri_sin_cr` and `mathri_sin_cr_acc` likewise rest on `Mathri.TMD.sin_tmd` in [`Mathri/TMD/Sin.lean`](Mathri/TMD/Sin.lean): no `sin x`, for finite `|x| ≥ 2^-26`, is within `2^-120·|sin x|` of a rounding boundary, taken from CORE-MATH's list of hard-to-round inputs with about 5 bits of margin.

## Building

You need Lean (the version in `lean-toolchain`) with Lake.

```sh
lake build                                   # checks every proof
lake env lean --run MathriEmit.lean build/c  # writes mathri.c, mathri.h
tools/check_c.sh                             # the above, plus exhaustive, SPMD and differential tests (needs MPFR)
tools/check_c64.sh                           # the same for binary64: random, SPMD and differential tests
```

Some proofs take several GB of memory. `tools/leanw` runs any of the commands above under a watchdog, e.g. `tools/leanw lake build`: it kills the process tree above 8 GB (`LEANW_MAX_GB`) or after 25 minutes (`LEANW_TIMEOUT`, in seconds). It counts each process's own memory plus, once, the memory-mapped `.olean` files that all `lean` processes share (`tools/memtree.py`).

A plain `lake build` starts every ready module at once and can go past that limit. `tools/buildpar.py` builds the modules in parallel within it instead (a clean build takes about 7½ minutes on a 10-core machine): each module is its own `lake build`, started when its imports are built and the memory it is expected to need fits, and stopped and retried later if the total still goes over. It learns each module's memory and time in `.lake/buildcost.json`.

The emitter only prints functions whose proofs have been checked. The generated C is plain C99 with no dependencies (not even libm), but the proofs rely on IEEE 754 binary32 and binary64 semantics and fused multiply-add, so the C has to be compiled with:

* `-ffp-contract=off`, and no `-ffast-math`,
* a target with hardware FMA (e.g. `-mfma` on x86-64),
* `FLT_EVAL_METHOD == 0`.

`mathri.c` refuses to compile when it can detect a violation.

The Lean modules under `Mathri/Gen/` are generated by `tools/synth_sinf*.py` and `tools/synth_sin64.py`, and `Mathri/Sin/D1IR.lean` and `Mathri/Sin/C64FKerIR.lean` by `tools/gen_d1ir.py` and `tools/gen_c64fir.py`; they should not be edited by hand. Nothing in them is trusted: Lean checks every generated proof.

## License

Mathri is a Public Domain ([equivalent](./LICENSE.txt)) software. This software was mostly written by Gemini 4 Neon and Claude Opus 5.5 after multiple false starts, either by hand or by agents.

