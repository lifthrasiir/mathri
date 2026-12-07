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

| Function | Corr. Rnd. | Faithf. Rnd. | | | |
|----------|------------|--------------|-|-|-|
| **`mathri_sinf_*`** | `cr`<br><small>10.9 / 1.8</small><br><br><br><br>&nbsp; | `p0`<br><small>11.6 / 2.3</small><br>`p0_m32768`<br><small>11.5 / 2.0</small><br><br>&nbsp; | `p3`<br><small>10.7 / 1.7</small><br>`p3_m32768`<br><small>10.8 / 1.4</small><br>`p3_m256`<br><small>10.8 / 1.4</small> | <br><br><br><br>`p5_m256`<br><small>10.2 / 1.1</small> |
|  | `cr_x4`<br><small>14.6 / 1.4</small><br><br><br><br>&nbsp; | `p0_x4`<br><small>11.1 / 0.94</small><br>`p0_m32768_x4`<br><small>10.4 / 0.73</small><br><br>&nbsp; | `p3_x4`<br><small>9.7 / 0.46</small><br>`p3_m32768_x4`<br><small>9.2 / 0.28</small><br>`p3_m256_x4`<br><small>9.2 / 0.29</small> | <br><br><br><br>`p5_m256_x4`<br><small>8.5 / 0.26</small> |
|  | `cr_x8`<br><small>21.0 / 1.5</small><br><br><br><br>&nbsp; | `p0_x8`<br><small>17.3 / 0.89</small><br>`p0_m32768_x8`<br><small>16.3 / 0.69</small><br><br>&nbsp; | `p3_x8`<br><small>15.3 / 0.51</small><br>`p3_m32768_x8`<br><small>14.5 / 0.35</small><br>`p3_m256_x8`<br><small>14.5 / 0.35</small> | <br><br><br><br>`p5_m256_x8`<br><small>13.8 / 0.32</small> |
|  | `cr_x16`<br><small>27.4 / 1.4</small><br><br><br><br>&nbsp; | `p0_x16`<br><small>20.7 / 0.87</small><br>`p0_m32768_x16`<br><small>19.3 / 0.71</small><br><br>&nbsp; | `p3_x16`<br><small>17.7 / 0.56</small><br>`p3_m32768_x16`<br><small>15.3 / 0.36</small><br>`p3_m256_x16`<br><small>15.4 / 0.36</small> | <br><br><br><br>`p5_m256_x16`<br><small>14.5 / 0.33</small> |
| **`mathri_cosf_*`** | | `p0`<br><small>11.7 / 2.2</small><br>`p0_m32768`<br><small>11.8 / 2.0</small> | | |
|  | | `p0_x4`<br><small>11.4 / 0.92</small><br>`p0_m32768_x4`<br><small>10.7 / 0.66</small> | | |
|  | | `p0_x8`<br><small>17.9 / 0.81</small><br>`p0_m32768_x8`<br><small>17.0 / 0.62</small> | | |
|  | | `p0_x16`<br><small>21.1 / 0.82</small><br>`p0_m32768_x16`<br><small>19.0 / 0.61</small> | | |
| **`mathri_sin_*`** | `cr`<br><small>16.2 / 5.1</small><br>`cr_acc`<br><small>200 / 193</small> | `p0`<br><small>10.0 / 2.6</small><br><br>&nbsp; | `p2`<br><small>10.4 / 2.4</small><br><br>&nbsp; | `p10`<br><small>9.3 / 1.9</small><br><br>&nbsp; | `p29`<br><small>8.8 / 1.7</small><br><br>&nbsp; |
|  | `cr_x2`<br><small>18.7 / 4.3</small><br>`cr_acc_x2`<br><small>401 / 193</small> | `p0_x2`<br><small>13.5 / 2.1</small><br><br>&nbsp; | `p2_x2`<br><small>12.0 / 1.8</small><br><br>&nbsp; | `p10_x2`<br><small>11.1 / 1.5</small><br><br>&nbsp; | `p29_x2`<br><small>10.5 / 1.3</small><br><br>&nbsp; |
|  | `cr_x4`<br><small>28.1 / 4.1</small><br>`cr_acc_x4`<br><small>785 / 195</small> | `p0_x4`<br><small>21.2 / 2.2</small><br><br>&nbsp; | `p2_x4`<br><small>19.6 / 1.9</small><br><br>&nbsp; | `p10_x4`<br><small>17.2 / 1.5</small><br><br>&nbsp; | `p29_x4`<br><small>17.3 / 1.3</small><br><br>&nbsp; |
|  | `cr_x8`<br><small>41.3 / 4.2</small><br>`cr_acc_x8`<br><small>1575 / 196</small> | `p0_x8`<br><small>25.8 / 2.1</small><br><br>&nbsp; | `p2_x8`<br><small>24.6 / 2.1</small><br><br>&nbsp; | `p10_x8`<br><small>20.9 / 1.5</small><br><br>&nbsp; | `p29_x8`<br><small>19.2 / 1.3</small><br><br>&nbsp; |
| **`mathri_cos_*`** | `cr`<br><small>16.6 / 5.4</small><br>`cr_acc`<br><small>207 / 197</small> | `p0`<br><small>10.8 / 3.0</small><br><br>&nbsp; | `p2`<br><small>10.2 / 2.5</small><br><br>&nbsp; | `p10`<br><small>9.6 / 2.2</small><br><br>&nbsp; | `p29`<br><small>9.3 / 2.0</small><br><br>&nbsp; |
|  | `cr_x2`<br><small>20.2 / 4.5</small><br>`cr_acc_x2`<br><small>408 / 198</small> | `p0_x2`<br><small>13.9 / 2.1</small><br><br>&nbsp; | `p2_x2`<br><small>13.0 / 1.9</small><br><br>&nbsp; | `p10_x2`<br><small>11.4 / 1.6</small><br><br>&nbsp; | `p29_x2`<br><small>11.4 / 1.4</small><br><br>&nbsp; |
|  | `cr_x4`<br><small>30.4 / 4.3</small><br>`cr_acc_x4`<br><small>801 / 199</small> | `p0_x4`<br><small>23.9 / 2.3</small><br><br>&nbsp; | `p2_x4`<br><small>20.9 / 2.0</small><br><br>&nbsp; | `p10_x4`<br><small>17.5 / 1.6</small><br><br>&nbsp; | `p29_x4`<br><small>17.0 / 1.4</small><br><br>&nbsp; |
|  | `cr_x8`<br><small>42.0 / 4.3</small><br>`cr_acc_x8`<br><small>1596 / 199</small> | `p0_x8`<br><small>27.1 / 2.2</small><br><br>&nbsp; | `p2_x8`<br><small>24.9 / 2.1</small><br><br>&nbsp; | `p10_x8`<br><small>22.7 / 1.7</small><br><br>&nbsp; | `p29_x8`<br><small>20.3 / 1.5</small><br><br>&nbsp; |

Each entry reads <small>latency / throughput</small> on an Apple M4, `|x| ≤ π/2`, measured with `tests/bench_table.c`: latency is ns per call with each input depending on the previous result, throughput ns per element. The system libm takes 9.7 / 3.7 ns for `sinf`, 11.1 / 3.9 ns for `cosf`, 15.4 / 4.2 ns for `sin` and 16.9 / 4.5 ns for `cos` there. `mathri_sin_cr` takes its accurate path (`cr_acc`) only on rare inputs, but the vector versions of `cr_acc` call the scalar function lane by lane. The faithful four and the fast path of `mathri_sin_cr` share the table, a three-part Cody–Waite reduction below 2<sup>30</sup> and a 1152-bit Payne–Hanek reduction above.

The binary32 `mathri_cosf_p0*` run the reduction modulo π/2 and the two kernels of `mathri_sinf_p0*` at the quadrant `k + 1` (`cos x = sin(x + π/2)`): the Cody–Waite shift is `1.5·2^23 + 1` in place of `1.5·2^23`, so that the word of `t` holds `k + 1`, and the Payne–Hanek path adds one to its quadrant and drops the sign (`cos` is even). They need no branch for tiny inputs, hence a slightly better throughput than `mathri_sinf_p0*`. Their proofs (`Mathri/Cos/F32Q.lean`) reuse those of `sinf`; what is new is the distance from binary32 values to odd multiples of π/2, half that of `2x` (a grid value too) to odd multiples of π, from the same binade rows. They exist only with hardware FMA for now.

The binary64 `mathri_cos_*` run the reduction and the kernel of the `mathri_sin_*` of the same accuracy, the kernel at the table entry `k + 64` (`cos x = sin(x + π/2)`), and return 1 below 2<sup>-27</sup>; the C calls the same kernel function for both. `mathri_cos_cr` does the same with the kernel of `mathri_sin_cr`, and its accurate path (`cr_acc`) is that of `mathri_sin_cr_acc` at the entry `j + 64`. Their timings are close to those of `mathri_sin_*`: up to about 15% slower in scalar throughput on the M4, within a few percent on a Zen 5. Their proofs (`Mathri/Cos/`) reuse those of the kernels; what is new is the bound `|cos x| ≥ 2^-61` for every finite double, as no double is within 17·2<sup>-65</sup> (≈ 2<sup>-60.9</sup>) of an odd multiple of π/2 (`Mathri/Gen/PiDist64H.lean`).

Each function comes with a Lean theorem (named in `mathri.h`) stating its error bound in ulps of the exact result, for every finite input in its domain. The full-domain functions additionally return NaN for NaN and infinities, and preserve signed zeros. No axioms are used beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`), except for the correctly rounded functions. On top of the proofs, every binary32 function is tested exhaustively over its domain, and every binary64 function on random and targeted inputs against MPFR.

Correct rounding needs to know how close `sin x` can come to a rounding boundary (the table-maker's dilemma), which no proof here derives. `mathri_sinf_cr` therefore rests on one stated axiom, `Mathri.TMD.sinf_tmd` in [`Mathri/TMD/Sinf.lean`](Mathri/TMD/Sinf.lean): its 49 hard inputs and the margin around every other input were decided for all binary32 inputs with MPFR by [`tools/tmd_sinf.c`](tools/tmd_sinf.c), and the file explains how to re-run that check. The binary64 functions `mathri_sin_cr` and `mathri_sin_cr_acc` likewise rest on `Mathri.TMD.sin_tmd` in [`Mathri/TMD/Sin.lean`](Mathri/TMD/Sin.lean): no `sin x`, for finite `|x| ≥ 2^-26`, is within `2^-120·|sin x|` of a rounding boundary, taken from CORE-MATH's list of hard-to-round inputs with about 5 bits of margin. `mathri_cos_cr` and `mathri_cos_cr_acc` rest on the same statement for `cos` and finite `|x| ≥ 2^-27`, `Mathri.TMD.cos_tmd` in [`Mathri/TMD/Cos.lean`](Mathri/TMD/Cos.lean), taken from CORE-MATH's list for `cos` (audited by [`tools/tmd_cos.c`](tools/tmd_cos.c)) with about 4 bits of margin.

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

The emitter only prints functions whose proofs have been checked. The generated C is plain C99 with no dependencies (not even libm), but the proofs rely on IEEE 754 binary32 and binary64 semantics, so the C has to be compiled with:

* `-ffp-contract=off`, and no `-ffast-math`,
* `FLT_EVAL_METHOD == 0`.

`mathri.c` refuses to compile when it can detect a violation.

Most functions are proved for programs that use fused multiply-add. The C selects them when the target has hardware FMA (`__FMA__` or `__ARM_FEATURE_FMA`, e.g. `-mfma` on x86-64) and `MATHRI_NO_FMA` is not defined; `MATHRI_FMA` tells which way it went. Otherwise each function compiles to a separately proved FMA-free program under the same name and the same bound, named in `mathri.h` next to the main theorem (for binary32, the program of `mathri_sinf_cr` without its hard cases, faithful with no axiom; for binary64, a faithful program with a Payne–Hanek reduction on every `|x| ≥ 2^-26` and a kernel whose products are split by clearing bits, 28.8 / 7.2 ns, for every accuracy (and the same at the entry `k + 64` for `cos`), and for `mathri_sin_cr` the same reduction and kernel with a wider Ziv test (`3·2^-60`) before the integer accurate path of `mathri_sin_cr_acc`, correctly rounded under the TMD axiom, 40.9 / 16.9 ns (and for `mathri_cos_cr` the same at `k + 64`, the accurate path taking over below 2<sup>-26</sup>): [`Mathri/NoFma/`](Mathri/NoFma/), [`Mathri/Cos/`](Mathri/Cos/)). A function with no FMA-free program is declared only when `MATHRI_FMA` is 1: at the moment `mathri_cosf_p0` and `mathri_cosf_p0_m32768`. `NOFMA=1 tools/check_c.sh` and `NOFMA=1 tools/check_c64.sh` test the FMA-free build and check that it contains no FMA instruction (under `tools/leanw`, the binary32 run needs `LEANW_TIMEOUT=3600`).

The Lean modules under `Mathri/Gen/` are generated by `tools/synth_sinf*.py` and `tools/synth_sin64.py`, and `Mathri/Sin/D1IR.lean` and `Mathri/Sin/C64FKerIR.lean` by `tools/gen_d1ir.py` and `tools/gen_c64fir.py`; they should not be edited by hand. Nothing in them is trusted: Lean checks every generated proof.

## Bibliography

- Alexei Sibidanov, Paul Zimmermann and Stéphane Glondu. **The CORE-MATH Project.** 29th IEEE Symposium on Computer Arithmetic (ARITH 2022). <https://core-math.gitlabpages.inria.fr/>. The source of the hard-to-round inputs of binary64 `sin` and `cos` (`src/binary64/sin/sin.wc`, `src/binary64/cos/cos.wc`) behind `Mathri.TMD.sin_tmd` and `Mathri.TMD.cos_tmd`, and the reference for the correctly rounded functions.
- Robert Joseph George, Will Adkisson and Anima Anandkumar. **FloatLib: Verified Floating-Point Arithmetic in Lean.** arXiv:2609.19352, 2026. <https://arxiv.org/abs/2609.19352>, <https://github.com/lean-dojo/FloatLib>. The floating-point model and its executable binary32/binary64 arithmetic that every proof here is stated in.
- Vincent Lefèvre, Tue Ly and Paul Zimmermann. **Computing Hard-to-Round Cases of sin, cos, tan in Double Precision.** 33rd IEEE International Symposium on Computer Arithmetic (ARITH 2026). <https://www.arith2026.org/papers/Computing%20hard-to-round%20cases%20of%20sin_2C%20cos_2C%20tan%20in%20double%20precisio.pdf>. The search for the binary64 hard-to-round cases of `sin` and `cos` that the TMD axioms' margin is taken from.

## License

Mathri is a Public Domain ([equivalent](./LICENSE.txt)) software. This software was mostly written by Gemini 4 Neon and Claude Opus 5.5 after multiple false starts, either by hand or by agents.

