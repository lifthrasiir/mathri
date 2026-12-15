# `mathri_log2f_*`: binary32 base-2 logarithm

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `log2f` | 43.3 / 5.5 | 43.3 / 6.0 | 43.3 / 6.0 | 43.3 / 6.0 |
| `mathri_log2f_cr` | 68.9 / 10.0<br>(69.2 / 10.0) | 195 / 195<br>(195 / 195) | 196 / 197<br>(196 / 197) | 204 / 204<br>(204 / 204) |
| `mathri_log2f_cr_x4` | 83.5 / 6.2<br>(83.5 / 6.1) | 222 / 57.8<br>(222 / 57.7) | 223 / 57.8<br>(223 / 57.8) | 225 / 56.4<br>(223 / 56.6) |
| `mathri_log2f_cr_x8` | 110 / 6.0<br>(110 / 6.1) | 288 / 35.0<br>(287 / 35.0) | 289 / 35.2<br>(289 / 35.3) | 298 / 35.9<br>(299 / 35.9) |
| `mathri_log2f_cr_x16` | 123 / 5.6<br>(123 / 5.6) | 356 / 21.8<br>(356 / 21.7) | 357 / 21.6<br>(356 / 21.6) | 368 / 21.9<br>(367 / 21.8) |
| `mathri_log2f_p0` | 44.0 / 9.0<br>(50.3 / 9.0) | 55.8 / 9.4<br>(62.4 / 10.0) | 55.8 / 9.4<br>(62.4 / 10.0) | 55.8 / 9.4<br>(62.4 / 10.0) |
| `mathri_log2f_p0_x4` | 60.4 / 5.1<br>(66.3 / 5.7) | 74.5 / 8.2<br>(80.5 / 8.8) | 75.0 / 8.2<br>(80.5 / 8.8) | 74.2 / 8.2<br>(80.4 / 8.8) |
| `mathri_log2f_p0_x8` | 85.6 / 4.9<br>(93.1 / 5.6) | 111 / 8.0<br>(117 / 8.4) | 110 / 7.8<br>(116 / 8.4) | 111 / 7.8<br>(116 / 8.4) |
| `mathri_log2f_p0_x16` | 110 / 4.9<br>(114 / 5.5) | 146 / 7.4<br>(155 / 8.0) | 145 / 7.5<br>(155 / 8.0) | 147 / 7.5<br>(155 / 8.0) |
| `mathri_log2f_p1` | 39.0 / 5.5<br>(—) | 116 / 119<br>(—) | 116 / 117<br>(—) | 116 / 119<br>(—) |
| `mathri_log2f_p1_x4` | 50.5 / 3.3<br>(—) | 132 / 33.1<br>(—) | 131 / 33.0<br>(—) | 132 / 33.0<br>(—) |
| `mathri_log2f_p1_x8` | 76.9 / 3.7<br>(—) | 171 / 19.4<br>(—) | 172 / 19.6<br>(—) | 172 / 19.6<br>(—) |
| `mathri_log2f_p1_x16` | 94.6 / 4.5<br>(—) | 213 / 12.9<br>(—) | 213 / 12.9<br>(—) | 213 / 12.9<br>(—) |
| `mathri_log2f_in` | 92.3 / 13.5<br>(92.3 / 13.5) | 171 / 171<br>(171 / 171) | 171 / 171<br>(171 / 171) | 171 / 171<br>(171 / 171) |
| `mathri_log2f_in_x4` | 102 / 9.1<br>(102 / 9.1) | 187 / 47.5<br>(187 / 47.5) | 187 / 47.6<br>(187 / 47.5) | 187 / 47.5<br>(187 / 47.5) |
| `mathri_log2f_in_x8` | 131 / 8.2<br>(132 / 8.2) | 221 / 27.5<br>(222 / 27.6) | 222 / 27.5<br>(222 / 27.5) | 222 / 27.6<br>(221 / 27.6) |
| `mathri_log2f_in_x16` | 148 / 7.5<br>(148 / 7.5) | 248 / 15.4<br>(249 / 15.5) | 248 / 15.4<br>(249 / 15.5) | 249 / 15.4<br>(250 / 15.5) |

## Programs

`mathri_log2f_cr` and `_p0` evaluate `log2 x` in binary64 and round once to binary32 (`_p1` stays in binary32, [below](#within-2-ulp)) (`Mathri/Log2/F32/Fn.lean`). On a positive finite `x`, with `ix` the word of `x` converted to binary64:

    u  = ix + (2^62 - OFF)                    OFF = 0x3fe66aaaaaaaaaab, the word of ≈ 0.7
    k  = (u >> 52) - 1024,  j = (u >> 45) mod 128
    z  = value of the word ix - (k + 1024)·2^52 + 2^62     x = 2^k·z exactly, z ∈ [0.7, 1.4)
    w  = z·R[j] - 1                                        exact, |w| ≤ 1/256
    y  = (k + Lh[j]) + (w·(C1 + w·(C2 + … + w·C7)) + Ll[j])

The 128 intervals of `z` are the binary64 words `OFF + j·2^45`, so `j` and `z` are read off the word with integer operations only (`l2_red` in `Mathri/Log2/F32/Red.lean`). `R[j]` is a multiple of 2<sup>-28</sup> near the reciprocal of the interval's midpoint, which makes `z·R[j]` exact; `Lh[j]` is a multiple of 2<sup>-44</sup> and `Lh[j] + Ll[j]` is within 2<sup>-90</sup> of `-log2 R[j]`, so `k + Lh[j]` is exact. The interval containing 1 has `R = 1` and `Lh = Ll = 0`, and there `y` is the polynomial alone: near `x = 1` the error stays relative to `log2 x`. `Cᵢ` is the binary64 value nearest to (-1)<sup>i+1</sup>/(i·ln 2).

All of it is produced by [`tools/synth_log2f.py`](../tools/synth_log2f.py) and checked by the kernel (`L2Inst` in `Mathri/Log2/F32/Kernel.lean`, with the obligations in `Mathri/Log2/F32/Table.lean`): every table entry against a series enclosure of `log`, the coefficients by a rational bound over the 128-bit enclosure of ln 2. The kernel's error (`l2Ker_spec`) is

* `|y - log2 x| ≤ 7·2^-53·|log2 x| + 8η` when `|x - 1| < 1/32`, where the rounding of `w·P(w)` dominates `log2 x`;
* `|y - log2 x| ≤ 1.75·2^-53·|log2 x| + 8η` otherwise, where `|log2 x| ≥ 1/32`.

`η = 2^-1075` covers the subnormal binary64 results of the polynomial. A binary32 `x ≠ 1` is at least 2<sup>-24</sup> from 1, so `|log2 x| ≥ 2^-25` and the `8η` fits in the relative bound; at `x = 1` the kernel gives a value within `8η` of 0, which rounds to `+0`.

The other inputs are fixed: `±0` give `-∞`, `x < 0` and `-∞` give NaN, `+∞` gives `+∞`, NaN gives NaN.

That is `mathri_log2f_cr`'s program, with the hard cases of its TMD axiom, of which there are none, as exceptions. It uses no FMA, so it is its own FMA-free program and gives the same bits on every target.

### The faithful program

`mathri_log2f_p0` needs far less: a faithful result only needs the kernel within about 2<sup>-26</sup> of `log2 x`, relatively. It keeps the reduction, the tables and the shell, and replaces the tail by a polynomial of degree 3 (`Mathri/Log2/F32/P0/Fn.lean`):

    y  = (k + Lh[j]) + fma(w, fma(w, fma(w, Q3, Q2), Q1), Ll[j])

The tail is a parameter of the kernel (`l2KerG`), and its proof (`l2KerG_spec` in `Mathri/Log2/F32/Kernel.lean`) takes the tail's obligation `L2TailOK tl A`: a value `p` within `A·|w| + 2η` of `log2(1 + w)`, and the result within one rounding of `p + Ll`. The kernel is then within `(2.7·2^-53 + 1.1·A)·|log2 x| + 8η` near 1 and `(1.2·2^-53 + A/8)·|log2 x| + 8η` elsewhere.

`Q1..Q3` are fitted by [`tools/synth_log2f.py`](../tools/synth_log2f.py) by least squares at 64 Chebyshev nodes of `|w| ≤ 1/256`. `L2QInst.approx` checks with `interval` that they are within `3/4·2^-27` of the Taylor polynomial of degree 7 of `log2(1 + w)/w` (whose own remainder is below 2<sup>-55</sup>); with the three roundings the tail meets `A = 2^-27` (`l2qTail_ok`), the kernel is within `0.6·2^-26·|log2 x| + 8η` (`l2qKer_spec`), and the function is faithful with no axiom (`l2qFn_faithful`). The largest error over all 2<sup>32</sup> words is 0.581 ulp.

The program uses FMA. Its FMA-free variant (`Mathri/Log2/F32/P0/NoFma.lean`) evaluates `w·(Q1 + w·(Q2 + w·Q3)) + Ll` with separate roundings, which meet the same `A` (`l2nTail_ok`), so the variant is faithful with the same proof of the kernel.

### Within 2 ulp

`mathri_log2f_p1` (`Mathri/Log2/F32/P1`) computes in binary32, so its vector versions hold twice as many lanes as those of `p0`. It takes positive normal `x` only, read off the word (`bits(x) - 2^23 < 0x7f000000`); every other input goes to `mathri_log2f_p0`. The reduction is the binary64 one's on binary32 words: 128 intervals of 2<sup>16</sup> words from `OFF = 0x3f338000` (≈ 0.7), so that `k`, `j` and `z` are again integer operations on the word (`lq32_red_word` in `Mathri/Log2/F32/P1/Red.lean`):

    u  = bits(x) + (2^30 - OFF),  kk = u >> 23,  j = (u >> 16) mod 128
    z  = value of bits(x) - kk·2^23 + 2^30          x = 2^(kk-128)·z, z ∈ [0.70, 1.40)
    w  = fma(z, R[j], -1)                           exact where R = 1
    s  = fma(kk - 128, CH, Lh[j])                   exact; CH = 1
    lo = fma(kk - 128, CL, Ll[j])                   CL = 0
    q  = fma(w, fma(w, C3, C2), C1)
    p1:  s + fma(w, C0, fma(w·w, q, lo))

The tables (`P2` in `Mathri/Log2/F32/P1/Data.lean`) have `R = 1` and `Lh = Ll = 0` on the seven intervals around 1 (`z ∈ [0.9824, 1.0195)`); elsewhere `R` is a multiple of 2<sup>-20</sup>, `|z·R - 1| ≤ 1/256`, `Lh` a multiple of 2<sup>-16</sup> and `Lh + Ll` within 2<sup>-40</sup> of `-log2 R` (`lq32TabOK`). `C0 = RN(1/ln 2)` and `C1 … C3` fit `log2(1 + w)/w` on `[-9/512, 5/256]`; `interval` checks them within `3·2^-27` of the series to degree 7 (`LQ32Inst`). The same program in base `e` is `mathri_logf_p1` ([logf.md](logf.md)), and the proof is the binary64 `p1`'s ([log2.md](log2.md#within-2-ulp)) with `u = 2^-24`, generic over the base: away from 1, or with `k ≠ 0`, `|log x| ≥ 1/58` and `|w|/L ≤ 0.23·|log_b x|`, and `s + t` is within `0.99u·|log_b x|` (`lq32_gen_real`); around 1 with `k = 0` the result is the tail alone (`lq32_one_real`). The result is within 2 ulp with no axiom (`lq32Fast_spec`, `lq32F_spec`). The largest error over all 2<sup>32</sup> words is 0.739 ulp.

It needs FMA, and has no FMA-free variant: without FMA, `mathri_log2f_p1` and the names it serves run `mathri_log2f_p0`'s FMA-free variant.

## Correct rounding

`mathri_log2f_cr` rests on `Mathri.TMD.log2f_tmd` in [`Mathri/Log2/F32/CR/TMD.lean`](../Mathri/Log2/F32/CR/TMD.lean): the margin `8·2^-53·|log2 x|` when `|x - 1| < 1/32` and `2·2^-53·|log2 x|` otherwise around every positive finite binary32 `x` was decided with MPFR by [`tools/tmd_log2f.c`](../tools/tmd_log2f.c), which finds no hard case (`log2 x` is exact only at powers of two, and those are far from every rounding boundary). The whole function was checked against MPFR on all 2<sup>32</sup> words, bit for bit.

The axiom is also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.log2f_tmd_proved` in [`Mathri/Log2/F32/CR/TMDProof.lean`](../Mathri/Log2/F32/CR/TMDProof.lean) has the axiom's statement and rests on Lean's standard axioms alone, and `MathriTMD.log2f_cr` restates `mathri_log2f_cr` with it. The default build keeps the axiom, because the proof costs minutes of kernel time.

The proof is that of `logf` ([logf.md](logf.md#correct-rounding)) with the lanes `2^μ = e^(μ·log 2)`, enclosed from `2^(2^-48)` by squaring (`Mathri.F32.exp2Base_ok`). If `log2 x ± b` round apart, a midpoint `μ` lies within `b` of `log2 x`, so `log x` lies within `b·log 2` of `μ·log 2` and the margins of `logf` cover it. The output binades run up to `2^7`, for `log2 x ≥ -149`. Two of the inputs near an excepted lane are subnormal, and the regions name their words as well (`Mathri.LaneGeo.nearWord`). There is no hard case. The 130 inputs near an excepted lane are checked directly, `log2 x` between the midpoints of its rounding cell ([`Mathri/Log2/F32/CR/Cell.lean`](../Mathri/Log2/F32/CR/Cell.lean)). [`tools/gen_log2f_cert.py`](../tools/gen_log2f_cert.py) writes the 64 modules of [`Mathri/Log2/F32/CR/Cert/`](../Mathri/Log2/F32/CR/Cert) and the direct checks.

## Interval version

`mathri_log2f_in` returns a strict enclosure `[lo, hi]` of `log2 x` (`Log2Spec32In`, theorem `Mathri.Log2.l2InFn_spec`) (`Mathri.F32.EnclX`: `lo = hi` exactly when `log2 x` is a binary32, so `lo` and `hi` are its directed roundings, which `mathri_log2f_cr` returns in the directed rounding modes). It runs the kernel of `mathri_log2f_cr` inside a shell with both ends (`l2InShell` in `Mathri/Log2/F32/IN/Fn.lean`, shared with `mathri_logf_in`): on a positive finite `x`, the ends from the kernel's value (`tailF`, as in [exp2f.md](exp2f.md#interval-version)); `±0` give `[-∞, -∞]`, `+∞` gives `[+∞, +∞]`, negative inputs and NaN give `[NaN, NaN]`.

The ends enclose `log2 x` strictly when no binary32 lies within the kernel's bound of it: the strict axiom `Mathri.TMD.log2f_in_tmd` in [`Mathri/Log2/F32/IN/TMD.lean`](../Mathri/Log2/F32/IN/TMD.lean), decided by `tools/tmd_log2f.c in` on every positive binary32. It lists the 277 powers of two `2^-149` to `2^127`, where `log2 x` is an integer, with its word as both ends, and nothing else: the program needs no exception, and its result on every listed input is checked by running it (`hard_ok` in `Mathri/Log2/F32/IN/Gen.lean`). The bound is relative to `|log2 x|`, so unlike `exp2f` no input needs a path of its own: away from `x = 1`, `|log2 x| ≥ 2^-26`, so the kernel's value rounds to a nonzero binary32; at `x = 1` the program returns `[+0, +0]`, which the kernel checks by running it (`one_ok` in `Mathri/Log2/F32/IN/Gen.lean`). On the powers of two the result is exact, `[k, k]`.

The strict axiom is also proved, in `MathriTMD`: `Mathri.TMD.log2f_in_tmd_proved` in [`Mathri/Log2/F32/IN/TMDProof.lean`](../Mathri/Log2/F32/IN/TMDProof.lean), restated with `mathri_log2f_in` by `MathriTMD.log2f_in`. If a binary32 `y` lies within `b` of `log2 x`, then `x` lies within the lanes' margin of `2^y`, so the regions are those of `_cr` with the lanes at the binary32 numbers `y` of the output instead of its midpoints (`tools/gen_log2f_cert.py in`, [`Mathri/Log2/F32/IN/Cert/`](../Mathri/Log2/F32/IN/Cert)). The lanes flagged are the integers `y` (`intLane`), where the only binary32 within the margin is `2^y` itself, which is listed (`pow2_listed`, `exact_ok`), one input checked directly to lie between two binary32 numbers with room `b` on both sides (`ptCellOK`, in [`Mathri/Log2/F32/IN/Cell.lean`](../Mathri/Log2/F32/IN/Cell.lean)), and one lane past 128 whose neighbour is no finite binary32.

## Directed rounding modes

`mathri_log2f_p0` and its SPMD versions have no rounding-mode guard, with FMA or without: the program and its FMA-free variant are both faithful in every rounding mode (theorems `Mathri.Log2.F32.P0.Gen.any` and `Mathri.Log2.F32.P0.Gen.noFma_any`, listed in `Mathri.Registry.anyModes32` and `anyModes32NoFma`; proofs in `Mathri/Log2/F32/AnyMode/` and `Mathri/Log2/F32/P0/`). Up to the polynomial every step is exact in any mode, since each exact value lies on the binary64 grid: the extension of `x`, the conversion of `k`, `k - 1024`, `k + Lh`, `z·R` and `w = z·R - 1`. So the reduction is that of round-to-nearest. The three FMAs of the tail and the final sum round, each within `2u·|z| + 2η` instead of `u·|z|`, and the kernel stays within `0.6·2^-26·|log2 x| + 16η` (`l2qKerM_spec`). The FMA-free tail, with its products and sums rounded apart, stays within `2^-27·|w| + 4η` and keeps that bound (`l2nKerM_spec` in `Mathri/Log2/F32/P0/NoFma/Poly.lean`). The last rounding, to binary32, is `Mathri.F32.rndBIR`, as in `mathri_expf_p0`: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes ([expf.md](expf.md#directed-rounding-modes)); the shell `l2ShellBIR` (`Mathri/Log2/F32/P0/Shell.lean`) is faithful around either kernel (`l2ShellR_faithful`). At `x = 1` the kernel's zero comes from a cancellation, which round-down makes `-0`, so the program tests the word of `x` and returns `+0` there. Round-to-nearest results are those of before. On the M4, with the rounding on the words in every mode and the FMA-free program still guarded, this cost 2.7 ns of latency (9.9 / 1.7 with the guard) and took the SPMD versions from about 0.9 to 1.6 ns per element; in round-down the scalar function was 12.5 / 2.2, where the guard's mode switch cost 28.0 / 27.9. `mathri_log2f_p1`, built only with FMA, keeps its guard.

In round-down, round-up and round-toward-zero, `mathri_log2f_cr` and its SPMD versions return the end of `mathri_log2f_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)); they run `mathri_log2f_cr`'s own program first in round-to-nearest, for its exception flags. `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`).

On an AMD Zen 5 (x86-64, AVX-512), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_log2f_cr` | 13.2 / 2.5 | 21.4 / 43.4 | 21.2 / 43.3 | 25.1 / 47.2 |
| `mathri_log2f_cr_x16` | 26.5 / 1.0 | 62 / 2.8 | ≈ RD | ≈ RD |
| `mathri_log2f_in` | 17.4 / 4.5 | 20.3 / 15.3 | ≈ RD | ≈ RD |
| libm `log2f` | 32 / 24.6 | 32 / 24.6 | ≈ RD | ≈ RD |

Most of the cost is the mode switch: each write of MXCSR serializes, so in a directed mode the throughput falls to the latency. `mathri_log2f_in` shows it alone: it only switches to round-to-nearest and back, and costs about 16 ns of throughput there. The program and the interval version add about 5 ns on top. The round-to-nearest path is unchanged. The throughput of the scalar function in the directed modes, about twice its latency, is not understood: `mathri_logf_cr`, built the same way, has equal latency and throughput, and repeated runs of `mathri_log2f_cr` gave 43–60 ns.


## CellPoly

`mathri_log2f_cr` with one polynomial for every rounding mode ([cellpoly.md](cellpoly.md)): no rounding-mode guard, correctly rounded in RN, RD, RU and RZ (and the two away modes of the proof), under the one axiom `Mathri.TMD.log2f_cell`. The program, printed by [`tools/cellpoly`](../tools/cellpoly) (`--features log`, `tools/cellpoly/src/funcs/log.rs`) into [`tools/cellpoly/generated/log2f.c`](../tools/cellpoly/generated/log2f.c), keeps the reduction and the tables of the program above. Only the polynomial changes, to degree 6:

    x = 1:            +0 in every mode (the kernel would give -0 in round-down)
    ±0, x < 0, ±inf, NaN: as above
    otherwise:        k, j, z, w = z·R[j] - 1     exact in every mode
                      q = w·(c1 + w·(c2 + … + w·c6))   Horner in binary64, in the caller's mode
                      return (float)((k + Lh[j]) + (q + Ll[j]))

The generator's linear program holds `P(w)` within `2^-51·|w|` of `log2(1 + w)` beside the cells of the sampled inputs, so that the polynomial stays near the function where the proof needs it. It converged with no hard input and no exception. The largest `|P(w) - log2(1 + w)|` is `2^-59.05`. An exhaustive check over all 2<sup>32</sup> words found 0 wrong results in RN, RD, RU and RZ (`tests/exhaustive_cellpoly.c` checks only positive inputs, so this used a driver with the logarithm's special values).

On an AMD Zen 5 under Windows (MinGW gcc 15, `-O2 -frounding-math -ffp-contract=off`), with `x = 2^u`, `u` uniform in `[-20, 20]`, latency / throughput in ns. Each cell is the minimum of four alternating runs on a shared machine, so the throughputs of the short programs vary by up to 30%:

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CellPoly | 13.4 / 2.4 | 13.4 / 2.9 | 13.4 / 2.8 | 13.5 / 3.2 |
| `mathri_log2f_cr` (guarded) | 14.9 / 2.9 | 23.7 / 23.8 | 24.2 / 23.6 | 33.3 / 31.1 |
| libm `log2f` | 32.9 / 19.1 | 32.8 / 19.1 | 32.2 / 18.8 | 32.3 / 16.4 |

### The proof

The modules are in [`Mathri/Log2/F32/CR/CellPoly/`](../Mathri/Log2/F32/CR/CellPoly):

* `Fn`: the program in MathriIR (`lcpFn`, shared with `logf` as `lcpFnE`), its model in any mode (`lcpKerM`, `lcpShell`) and `lcpFn_runM`. The exceptions, if any, go through the perfect hash of `Mathri.F32.CellPoly`, after the kernel.
* `Err`: the kernel in every mode. The reduction is exact in every mode (`l2KerGM`), and the polynomial is within `2^-50·|w|` of `log2(1 + w)` (`CPAcc`). Then the kernel is within `10.7·2^-52·|log2 x|` of `log2 x` when `|x - 1| < 1/32` and `2.4·2^-52·|log2 x|` otherwise, plus `16η` (`lcpKerM_err`). At `x = 2^n` it is exactly `n` (`lcpKerM_pow2`). Against its real result `Q = k + Lh + Ll + P(w)` it is within `2^-52·|Q| + 2^-52·(4.5·|w| + 2^-43)` (`lcpKerM_Q`).
* `Poly`: `CPAcc` from a bound on `(P(w) - T(w)/ln2Lo)/w`, `T` the Taylor polynomial of degree 9, which the instance proves by `interval`.
* `Near`: the rational check of the inputs near the grid (`lcpNearOK`). For each listed input, with the reduction `(k, j)` that the generator lists and that `red_unique` shows to be the program's own, `Q ± e` lies in the listed cell with the sign of `log2 x`. It also has the check of the exceptions (`lcpExcOK`).
* `Shell`: the special inputs, `+0` at `1`, and the exceptions. It also has the evaluation in each mode of the inputs that the rational check leaves (`lcpHardEval`): the kernel's result must round to the same binary32 as a binary64 inside the cell, which `lcpExcOK` checks.
* `TMD`: the axiom. For every positive finite binary32 `x` that is no power of two, either `x` is listed with the cell of `|log2 x|` on the 25-bit grid, or every real within `b(x)` of `|log2 x|` lies in one cell, with `b(x) = 2^-48·|log2 x|` near 1 and `2^-50·|log2 x|` elsewhere. [`tools/tmd_log2f_cell.c`](../tools/tmd_log2f_cell.c) (`log2f 48 50`) decided it with MPFR (101 minutes on 16 threads of a loaded machine) and lists 204 inputs.
* `Spec`: `lcpFn_spec`, `Log2Spec32RM m` in every mode `m`, and `log2Spec32CR_of_RM` for the family's promise.
* `Gen`, written by [`tools/gen_log2f_cr.py`](../tools/gen_log2f_cr.py): the instance. All 204 listed inputs pass the rational check, so none is evaluated. `Mathri.Log2.F32.CR.CellPoly.Gen.spec` and `.cr` depend on `propext`, `Classical.choice`, `Quot.sound` and `Mathri.TMD.log2f_cell` only.

### The proof of the axiom

`Mathri.TMD.log2f_cell` is also proved, in the optional target `MathriTMD`: `Mathri.TMD.log2f_cell_proved` in [`Mathri/Log2/F32/CR/CellPoly/TMDProof.lean`](../Mathri/Log2/F32/CR/CellPoly/TMDProof.lean), restated with the function by `MathriTMD.log2f_cr_cell`. The proof works from the output side, as the old `log2f_tmd`'s did, with the lanes on the 25-bit grid: if no cell holds `|log2 x| ± b(x)`, a point `μ` of the grid lies within `b(x)` of `|log2 x|` (`Mathri.Log.F32.CR.CellPoly.pt_of_not_cell`), so `x` lies within the margin of the lane `2^(±μ)` of a region of points `μ = (±q0 + J)·2^(k-48)` ([`Mathri/Log/F32/CR/CellPoly/Lanes.lean`](../Mathri/Log/F32/CR/CellPoly/Lanes.lean), shared with `logf`). Each region's check (`checkS`) passes except at lanes whose inputs are checked one by one (`Cert/Cells.lean`): the listed inputs in their cells with no margin (`nearCellOK`), the powers of two, and any other input near an excepted lane with room `b(x)` (`goodCellOK`, `Mathri.Log.F32.CR.CellPoly.gcellOK` with enclosures of `2^μ`). [`tools/gen_log2f_cert.py`](../tools/gen_log2f_cert.py) `cell` writes the 65 modules of [`Mathri/Log2/F32/CR/CellPoly/Cert/`](../Mathri/Log2/F32/CR/CellPoly/Cert), 11–87 s (median 20 s) and 3–6.5 GB each on a loaded machine, about 24 minutes in all.
