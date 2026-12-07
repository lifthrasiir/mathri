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
| **[`mathri_sinf_*`](docs/sinf.md)**<br><small>libm 9.7 / 3.7</small> | `cr`<br><small>10.9 / 1.8</small><br><br><br><br>&nbsp; | `p0`<br><small>11.6 / 2.3</small><br>`p0_m32768`<br><small>11.5 / 2.0</small><br><br>&nbsp; | `p3`<br><small>10.7 / 1.7</small><br>`p3_m32768`<br><small>10.8 / 1.4</small><br>`p3_m256`<br><small>10.8 / 1.4</small> | <br><br><br><br>`p5_m256`<br><small>10.2 / 1.1</small> |
|  | `cr_x4`<br><small>14.6 / 1.4</small><br><br><br><br>&nbsp; | `p0_x4`<br><small>11.1 / 0.94</small><br>`p0_m32768_x4`<br><small>10.4 / 0.73</small><br><br>&nbsp; | `p3_x4`<br><small>9.7 / 0.46</small><br>`p3_m32768_x4`<br><small>9.2 / 0.28</small><br>`p3_m256_x4`<br><small>9.2 / 0.29</small> | <br><br><br><br>`p5_m256_x4`<br><small>8.5 / 0.26</small> |
|  | `cr_x8`<br><small>21.0 / 1.5</small><br><br><br><br>&nbsp; | `p0_x8`<br><small>17.3 / 0.89</small><br>`p0_m32768_x8`<br><small>16.3 / 0.69</small><br><br>&nbsp; | `p3_x8`<br><small>15.3 / 0.51</small><br>`p3_m32768_x8`<br><small>14.5 / 0.35</small><br>`p3_m256_x8`<br><small>14.5 / 0.35</small> | <br><br><br><br>`p5_m256_x8`<br><small>13.8 / 0.32</small> |
|  | `cr_x16`<br><small>27.4 / 1.4</small><br><br><br><br>&nbsp; | `p0_x16`<br><small>20.7 / 0.87</small><br>`p0_m32768_x16`<br><small>19.3 / 0.71</small><br><br>&nbsp; | `p3_x16`<br><small>17.7 / 0.56</small><br>`p3_m32768_x16`<br><small>15.3 / 0.36</small><br>`p3_m256_x16`<br><small>15.4 / 0.36</small> | <br><br><br><br>`p5_m256_x16`<br><small>14.5 / 0.33</small> |
| **[`mathri_cosf_*`](docs/cosf.md)**<br><small>libm 11.1 / 3.9</small> | `cr`<br><small>12.3 / 2.0</small><br><br><br><br>&nbsp; | `p0`<br><small>11.7 / 2.2</small><br>`p0_m32768`<br><small>11.8 / 2.0</small><br><br>&nbsp; | `p3`<br><small>12.1 / 1.6</small><br>`p3_m32768`<br><small>12.5 / 1.5</small><br>`p3_m256`<br><small>12.0 / 1.5</small> | <br><br><br><br>`p5_m256`<br><small>11.4 / 1.2</small> |
|  | `cr_x4`<br><small>16.0 / 1.3</small><br><br><br><br>&nbsp; | `p0_x4`<br><small>11.4 / 0.92</small><br>`p0_m32768_x4`<br><small>10.7 / 0.66</small><br><br>&nbsp; | `p3_x4`<br><small>10.5 / 0.46</small><br>`p3_m32768_x4`<br><small>10.6 / 0.29</small><br>`p3_m256_x4`<br><small>9.9 / 0.29</small> | <br><br><br><br>`p5_m256_x4`<br><small>10.0 / 0.28</small> |
|  | `cr_x8`<br><small>22.1 / 1.4</small><br><br><br><br>&nbsp; | `p0_x8`<br><small>17.9 / 0.81</small><br>`p0_m32768_x8`<br><small>17.0 / 0.62</small><br><br>&nbsp; | `p3_x8`<br><small>17.2 / 0.56</small><br>`p3_m32768_x8`<br><small>16.7 / 0.39</small><br>`p3_m256_x8`<br><small>16.3 / 0.39</small> | <br><br><br><br>`p5_m256_x8`<br><small>15.9 / 0.36</small> |
|  | `cr_x16`<br><small>27.1 / 1.4</small><br><br><br><br>&nbsp; | `p0_x16`<br><small>21.1 / 0.82</small><br>`p0_m32768_x16`<br><small>19.0 / 0.61</small><br><br>&nbsp; | `p3_x16`<br><small>18.7 / 0.56</small><br>`p3_m32768_x16`<br><small>17.1 / 0.38</small><br>`p3_m256_x16`<br><small>17.1 / 0.37</small> | <br><br><br><br>`p5_m256_x16`<br><small>16.5 / 0.35</small> |
| **[`mathri_tanf_*`](docs/tanf.md)** | `cr`, `cr_x4`, `cr_x8`, `cr_x16` | `p0`, `p0_x4`, `p0_x8`, `p0_x16` | | |
| **[`mathri_sinpif_*`](docs/pif.md)**<br><small>libm 10.0 / 4.0</small> | `cr`<br><small>14.0 / 2.7</small> | `p0`<br><small>13.5 / 1.5</small> | | |
|   | `cr_x4`<br><small>19.2 / 1.9</small> | `p0_x4`<br><small>14.2 / 1.0</small> | | |
|   | `cr_x8`<br><small>26.7 / 1.9</small> | `p0_x8`<br><small>20.6 / 1.1</small> | | |
|   | `cr_x16`<br><small>36.9 / 2.0</small> | `p0_x16`<br><small>23.7 / 0.99</small> | | |
| **[`mathri_cospif_*`](docs/pif.md)**<br><small>libm 10.2 / 4.1</small> | `cr`<br><small>12.7 / 3.1</small> | `p0`<br><small>11.3 / 1.5</small> | | |
|   | `cr_x4`<br><small>20.1 / 2.1</small> | `p0_x4`<br><small>15.0 / 1.0</small> | | |
|   | `cr_x8`<br><small>28.1 / 2.1</small> | `p0_x8`<br><small>20.7 / 1.1</small> | | |
|   | `cr_x16`<br><small>39.2 / 2.0</small> | `p0_x16`<br><small>23.3 / 0.98</small> | | |
| **[`mathri_tanpif_*`](docs/pif.md)**<br><small>libm 11.5 / 3.8</small> | `cr`<br><small>16.8 / 2.7</small> | `p0`<br><small>16.4 / 2.0</small> | | |
|   | `cr_x4`<br><small>40.2 / 5.0</small> | `p0_x4`<br><small>17.8 / 1.6</small> | | |
|   | `cr_x8`<br><small>50.2 / 5.0</small> | `p0_x8`<br><small>26.1 / 1.6</small> | | |
|   | `cr_x16`<br><small>67.8 / 3.9</small> | `p0_x16`<br><small>34.8 / 1.7</small> | | |
| **[`mathri_exp2f_*`](docs/exp2f.md)** | `cr`, `cr_x4`, `cr_x8`, `cr_x16` | `p0`, `p0_x4`, `p0_x8`, `p0_x16` | | |
| **[`mathri_sin_*`](docs/sin.md)**<br><small>libm 15.4 / 4.2</small> | `cr`<br><small>16.2 / 5.1</small><br>`cr_acc`<br><small>200 / 193</small> | `p0`<br><small>10.0 / 2.6</small><br><br>&nbsp; | `p2`<br><small>10.4 / 2.4</small><br><br>&nbsp; | `p10`<br><small>9.3 / 1.9</small><br><br>&nbsp; | `p29`<br><small>8.8 / 1.7</small><br><br>&nbsp; |
|  | `cr_x2`<br><small>18.7 / 4.3</small><br>`cr_acc_x2`<br><small>401 / 193</small> | `p0_x2`<br><small>13.5 / 2.1</small><br><br>&nbsp; | `p2_x2`<br><small>12.0 / 1.8</small><br><br>&nbsp; | `p10_x2`<br><small>11.1 / 1.5</small><br><br>&nbsp; | `p29_x2`<br><small>10.5 / 1.3</small><br><br>&nbsp; |
|  | `cr_x4`<br><small>28.1 / 4.1</small><br>`cr_acc_x4`<br><small>785 / 195</small> | `p0_x4`<br><small>21.2 / 2.2</small><br><br>&nbsp; | `p2_x4`<br><small>19.6 / 1.9</small><br><br>&nbsp; | `p10_x4`<br><small>17.2 / 1.5</small><br><br>&nbsp; | `p29_x4`<br><small>17.3 / 1.3</small><br><br>&nbsp; |
|  | `cr_x8`<br><small>41.3 / 4.2</small><br>`cr_acc_x8`<br><small>1575 / 196</small> | `p0_x8`<br><small>25.8 / 2.1</small><br><br>&nbsp; | `p2_x8`<br><small>24.6 / 2.1</small><br><br>&nbsp; | `p10_x8`<br><small>20.9 / 1.5</small><br><br>&nbsp; | `p29_x8`<br><small>19.2 / 1.3</small><br><br>&nbsp; |
| **[`mathri_cos_*`](docs/cos.md)**<br><small>libm 16.9 / 4.5</small> | `cr`<br><small>16.6 / 5.4</small><br>`cr_acc`<br><small>207 / 197</small> | `p0`<br><small>10.8 / 3.0</small><br><br>&nbsp; | `p2`<br><small>10.2 / 2.5</small><br><br>&nbsp; | `p10`<br><small>9.6 / 2.2</small><br><br>&nbsp; | `p29`<br><small>9.3 / 2.0</small><br><br>&nbsp; |
|  | `cr_x2`<br><small>20.2 / 4.5</small><br>`cr_acc_x2`<br><small>408 / 198</small> | `p0_x2`<br><small>13.9 / 2.1</small><br><br>&nbsp; | `p2_x2`<br><small>13.0 / 1.9</small><br><br>&nbsp; | `p10_x2`<br><small>11.4 / 1.6</small><br><br>&nbsp; | `p29_x2`<br><small>11.4 / 1.4</small><br><br>&nbsp; |
|  | `cr_x4`<br><small>30.4 / 4.3</small><br>`cr_acc_x4`<br><small>801 / 199</small> | `p0_x4`<br><small>23.9 / 2.3</small><br><br>&nbsp; | `p2_x4`<br><small>20.9 / 2.0</small><br><br>&nbsp; | `p10_x4`<br><small>17.5 / 1.6</small><br><br>&nbsp; | `p29_x4`<br><small>17.0 / 1.4</small><br><br>&nbsp; |
|  | `cr_x8`<br><small>42.0 / 4.3</small><br>`cr_acc_x8`<br><small>1596 / 199</small> | `p0_x8`<br><small>27.1 / 2.2</small><br><br>&nbsp; | `p2_x8`<br><small>24.9 / 2.1</small><br><br>&nbsp; | `p10_x8`<br><small>22.7 / 1.7</small><br><br>&nbsp; | `p29_x8`<br><small>20.3 / 1.5</small><br><br>&nbsp; |
| **[`mathri_tan_*`](docs/tan.md)** | `cr`, `cr_x2`, `cr_x4`, `cr_x8`<br>`cr_acc`, `cr_acc_x2`, `cr_acc_x4`, `cr_acc_x8` | `p0`, `p0_x2`, `p0_x4`, `p0_x8` | `p2`, `p2_x2`, `p2_x4`, `p2_x8` | `p10`, `p10_x2`, `p10_x4`, `p10_x8` | `p29`, `p29_x2`, `p29_x4`, `p29_x8` |
| **[`mathri_sinpi_*`](docs/pi.md)**<br><small>libm 11.0 / 4.1</small> | `cr`<br><small>20.0 / 6.0</small> | `p0`<br><small>16.2 / 2.9</small> | | |
|    | `cr_x2`<br><small>24.1 / 5.6</small> | `p0_x2`<br><small>19.5 / 3.0</small> | | |
|    | `cr_x4`<br><small>35.8 / 5.3</small> | `p0_x4`<br><small>27.3 / 3.2</small> | | |
|    | `cr_x8`<br><small>48.5 / 5.1</small> | `p0_x8`<br><small>33.6 / 3.0</small> | | |
| **[`mathri_cospi_*`](docs/pi.md)**<br><small>libm 11.5 / 3.8</small> | `cr`<br><small>20.0 / 6.3</small> | `p0`<br><small>14.2 / 3.0</small> | | |
|    | `cr_x2`<br><small>24.2 / 5.5</small> | `p0_x2`<br><small>19.7 / 3.1</small> | | |
|    | `cr_x4`<br><small>34.2 / 5.2</small> | `p0_x4`<br><small>29.2 / 3.1</small> | | |
|    | `cr_x8`<br><small>47.0 / 4.9</small> | `p0_x8`<br><small>32.8 / 3.0</small> | | |
| **[`mathri_tanpi_*`](docs/pi.md)**<br><small>libm 13.7 / 3.9</small> | `cr`<br><small>35.5 / 19.8</small> | `p0`<br><small>24.3 / 8.2</small> | | |
|    | `cr_x2`<br><small>52.2 / 18.9</small> | `p0_x2`<br><small>28.1 / 6.6</small> | | |
|    | `cr_x4`<br><small>89.7 / 18.6</small> | `p0_x4`<br><small>42.8 / 6.7</small> | | |
|    | `cr_x8`<br><small>153.7 / 18.7</small> | `p0_x8`<br><small>59.7 / 6.4</small> | | |

Each entry reads <small>latency / throughput</small> on an Apple M4, `|x| ≤ π/2`, measured with `tests/bench_table.c`: latency is ns per call with each input depending on the previous result, throughput ns per element. Under each family's name are the timings of the system libm's function; a family without timings is yet to be measured there. How each family is built and proved is in its notes, linked from its name.

Each function comes with a Lean theorem (named in `mathri.h`) stating its error bound in ulps of the exact result, for every finite input in its domain. The full-domain functions additionally return NaN for NaN and infinities, and the odd ones preserve signed zeros. No axioms are used beyond Lean's standard three (`propext`, `Classical.choice`, `Quot.sound`), except for the correctly rounded functions. On top of the proofs, every binary32 function is tested exhaustively over its domain, and every binary64 function on random and targeted inputs against MPFR.

Correct rounding needs to know how close the exact result can come to a rounding boundary (the table-maker's dilemma), which no proof here derives. Each correctly rounded function therefore rests on stated axioms, each in the `TMD` module of its function and format (e.g. [`Mathri/Sin/F64/CR/TMD.lean`](Mathri/Sin/F64/CR/TMD.lean)), named in `mathri.h`: one for most, three for binary64 `sinpi` and `cospi`, which share an accurate path and need a separate axiom for `πx` near 0, and two for binary64 `tanpi`. For binary32 it is decided for every input with MPFR by a tool in `tools/tmd_*.c`, and the axiom's file explains how to re-run it. For binary64 it is taken from CORE-MATH's lists of hard-to-round inputs, with a few bits of margin.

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

The proofs also assume round-to-nearest. Each function checks the rounding mode on entry and, in any other mode, sets round-to-nearest for the call and restores the mode afterwards, so every mode gives the round-to-nearest results. On AArch64 the check reads FPCR, which costs nothing measurable on the M4. On x86, reading MXCSR costs about 4.7 ns per call in throughput on Zen 5, so the check is one addition whose rounding tells the mode instead, about one cycle. `-DMATHRI_RM_GUARD=0` drops the check for callers that never leave round-to-nearest, and other targets need it. The floating-point exception flags a function raises are unspecified; on x86 the check itself raises inexact.

Most functions are proved for programs that use fused multiply-add. The C selects them when the target has hardware FMA (`__FMA__` or `__ARM_FEATURE_FMA`, e.g. `-mfma` on x86-64) and `MATHRI_NO_FMA` is not defined; `MATHRI_FMA` tells which way it went. Otherwise each function compiles to a separately proved FMA-free program (the `NoFma` modules, e.g. [`Mathri/Sin/F64/NoFma.lean`](Mathri/Sin/F64/NoFma.lean)) under the same name and with the same bound, named in `mathri.h` next to the main theorem. A function with no FMA-free program is declared only when `MATHRI_FMA` is 1. `NOFMA=1 tools/check_c.sh` and `NOFMA=1 tools/check_c64.sh` test the FMA-free build and check that it contains no FMA instruction (under `tools/leanw`, the binary32 run needs `LEANW_TIMEOUT=3600`).

A Lean module whose header starts with "Generated by" (the modules of most certified functions, `Gen…`, and their tables and certificates) is written by the script in `tools/` that it names, and should not be edited by hand. Nothing in them is trusted: Lean checks every generated proof.

## Bibliography

- Alexei Sibidanov, Paul Zimmermann and Stéphane Glondu. **The CORE-MATH Project.** 29th IEEE Symposium on Computer Arithmetic (ARITH 2022). <https://core-math.gitlabpages.inria.fr/>. The source of the hard-to-round inputs of binary64 `sin`, `cos`, `tan`, `sinpi`, `cospi` and `tanpi` (`src/binary64/sin/sin.wc`, `src/binary64/cos/cos.wc`, `src/binary64/tan/tan.wc`, `src/binary64/sinpi/sinpi.wc`, `src/binary64/cospi/cospi.wc`, `src/binary64/tanpi/tanpi.wc`) behind `Mathri.TMD.sin_tmd`, `Mathri.TMD.cos_tmd`, `Mathri.TMD.tan_tmd` and the axioms of `Mathri/Pi/F64/CR/TMD.lean`, and the reference for the correctly rounded functions.
- Robert Joseph George, Will Adkisson and Anima Anandkumar. **FloatLib: Verified Floating-Point Arithmetic in Lean.** arXiv:2609.19352, 2026. <https://arxiv.org/abs/2609.19352>, <https://github.com/lean-dojo/FloatLib>. The floating-point model and its executable binary32/binary64 arithmetic that every proof here is stated in.
- Vincent Lefèvre, Tue Ly and Paul Zimmermann. **Computing Hard-to-Round Cases of sin, cos, tan in Double Precision.** 33rd IEEE International Symposium on Computer Arithmetic (ARITH 2026). <https://www.arith2026.org/papers/Computing%20hard-to-round%20cases%20of%20sin_2C%20cos_2C%20tan%20in%20double%20precisio.pdf>. The search for the binary64 hard-to-round cases of `sin`, `cos` and `tan` that the TMD axioms' margin is taken from.

## License

Mathri is a Public Domain ([equivalent](./LICENSE.txt)) software. This software was mostly written by Gemini 4 Neon and Claude Opus 5.5 after multiple false starts, either by hand or by agents.

