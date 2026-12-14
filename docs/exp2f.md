# `mathri_exp2f_*`: binary32 base-2 exponential

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `exp2f` | 34.8 / 4.6 | 34.8 / 5.0 | 34.8 / 5.0 | 34.8 / 5.0 |
| `mathri_exp2f_p0` | 38.7 / 9.0<br>(49.4 / 9.0) | 50.6 / 10.0<br>(61.5 / 11.0) | 50.7 / 9.0<br>(61.6 / 11.0) | 50.7 / 9.0<br>(61.6 / 11.0) |
| `mathri_exp2f_p0_x4` | 51.0 / 5.0<br>(61.9 / 5.8) | 68.2 / 10.1<br>(77.8 / 10.9) | 68.7 / 10.1<br>(77.8 / 10.8) | 68.0 / 10.1<br>(77.9 / 10.8) |
| `mathri_exp2f_p0_x8` | 78.6 / 4.5<br>(88.4 / 5.2) | 111 / 9.5<br>(115 / 10.1) | 111 / 9.5<br>(116 / 10.1) | 111 / 9.5<br>(115 / 10.1) |
| `mathri_exp2f_p0_x16` | 111 / 4.7<br>(118 / 5.3) | 183 / 9.7<br>(196 / 10.3) | 180 / 9.7<br>(197 / 10.3) | 181 / 9.6<br>(196 / 10.4) |
| `mathri_exp2f_p1` | 29.6 / 4.0<br>(—) | 50.6 / 12.0<br>(—) | 50.5 / 12.1<br>(—) | 50.6 / 12.0<br>(—) |
| `mathri_exp2f_p1_x4` | 29.9 / 1.5<br>(—) | 67.7 / 10.1<br>(—) | 68.3 / 10.1<br>(—) | 68.2 / 10.1<br>(—) |
| `mathri_exp2f_p1_x8` | 52.0 / 1.8<br>(—) | 129 / 9.6<br>(—) | 129 / 9.6<br>(—) | 128 / 9.6<br>(—) |
| `mathri_exp2f_p1_x16` | 62.0 / 1.9<br>(—) | 187 / 9.1<br>(—) | 188 / 9.2<br>(—) | 189 / 9.2<br>(—) |
| `mathri_exp2f_in` | 71.7 / 12.1<br>(71.7 / 12.0) | 152 / 152<br>(153 / 153) | 152 / 152<br>(153 / 153) | 152 / 152<br>(153 / 153) |
| `mathri_exp2f_in_x4` | 79.8 / 9.2<br>(80.8 / 9.2) | 181 / 46.4<br>(182 / 46.3) | 181 / 46.2<br>(181 / 46.7) | 182 / 46.6<br>(178 / 45.6) |
| `mathri_exp2f_in_x8` | 118 / 8.7<br>(118 / 8.7) | 229 / 27.9<br>(230 / 27.8) | 230 / 28.0<br>(229 / 28.0) | 230 / 27.9<br>(230 / 27.9) |
| `mathri_exp2f_in_x16` | 151 / 8.1<br>(152 / 8.1) | 307 / 18.8<br>(307 / 18.8) | 307 / 18.8<br>(307 / 18.8) | 307 / 18.8<br>(308 / 18.8) |

`mathri_exp2f_cr` is the one-polynomial program of [Correct rounding](#correct-rounding), not yet timed on the M4; the previous program, the kernel below with six exceptions, took 50.0 / 10.3 in round-to-nearest and about 178 / 179 in the directed modes, through the interval version.

## Programs

`mathri_exp2f_*` evaluate `2^x` in binary64 and round once to binary32 (`Mathri/Exp2/F32/Fn.lean`):

    s  = x + 1.5·2^46;  r = x - (s - 1.5·2^46)       k = round(64x), r = x - k/64 exactly, |r| ≤ 1/128
    te = T[k mod 64]·2^⌊k/64⌋                         exact: the power of two is built from the word of s
    q  = r·(C1 + r·(C2 + r·(C3 + r·(C4 + r·C5))))     ≈ 2^r - 1
    y  = te + te·q

`T[j]` is the binary64 value nearest to 2<sup>j/64</sup> and `Cᵢ` the one nearest to (ln 2)<sup>i</sup>/i!; both are produced by [`tools/synth_exp2f.py`](../tools/synth_exp2f.py) and checked by the kernel (`E2Inst` in `Mathri/Exp2/F32/Kernel.lean`: the table against 64th powers, the coefficients by a rational bound over the 128-bit enclosure of ln 2). Every 2<sup>x</sup> of the range is a normal binary64, so the kernel's error is relative: `|y - 2^x| ≤ 3·2^-53·2^x` (`e2Ker_spec`).

Outside the kernel's range the results are fixed: `x ≥ 128` and `+∞` give `+∞`, `x ≤ -150` and `-∞` give `+0` (2<sup>-150</sup> is the tie between `+0` and the least subnormal, and rounds to the even `+0`), NaN gives NaN.

So the program is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_exp2f_p0` is that program with an FMA core and a last rounding for every rounding mode ([below](#directed-rounding-modes)).

## `p1` in binary32

`mathri_exp2f_p1` computes in binary32 with FMA where `|x| < 126`, and is `mathri_exp2f_p0` elsewhere (`Mathri/Exp2/F32/P1/Fn.lean`):

    t = x + 1.5·2^23;  r = x - (t - 1.5·2^23)       k = round(x) in the word of t, r = x - k exactly, |r| ≤ 1/2
    s = r·r                                          Estrin's scheme:
    p = fma(r, fma(s, fma(s, fma(r, c6, c5), fma(r, c4, c3)), fma(r, c2, c1)), 1)   ≈ 2^r
    s = ofBits((bits(t) + 127 - bits(1.5·2^23)) << 23)   = 2^k, -126 ≤ k ≤ 126
    y = p·s                                          exact: a normal result

The coefficients are a relative least-squares fit by [`tools/synth_exp2f32.py`](../tools/synth_exp2f32.py), which also writes their certificate (`Mathri/Exp2/F32/P1/Cert.lean`, `--estrin`): with the rounding of each step, `p` is within 1.84·2<sup>-24</sup>·2<sup>r</sup> of 2<sup>r</sup> for `|r| ≤ 1/2`, checked by `interval` against the Taylor series of `exp(r·log 2)` to degree 9 and Mathlib's bound on its tail. The product is exact, as `p ≥ 1` at `k = -126` (`x > -126` is a multiple of 2<sup>-17</sup>). So the fast path is within 1.84 ulp of 2<sup>x</sup>: `p1`. The exhaustive test finds at most 1.166 ulp (Horner's scheme: 0.948).

Estrin's scheme has 3 dependent FMAs after `s` where Horner's has 6, and saves about 4 cycles of latency (33.5 → 29.6 in round-to-nearest on the M4). Its error bound is generic (`Mathri.Exp2.e2pE_spec` in [`Mathri/Exp2/F32/P1/Estrin.lean`](../Mathri/Exp2/F32/P1/Estrin.lean)): each FMA is within `u·|z| + η` of its exact argument `z`, the last one within half an ulp of `z ∈ (0, 2)`: at most `u`, and `u/2` for `r ≤ 0`, where `z ≤ 1` (`halfUlp_lt_pow`). The certificate checks the error function in `r` that it gives, with the side conditions that keep `s·d + a` within `[1/8, 3/2]`. Horner's scheme was within 1.79·2<sup>-24</sup>; `tools/synth_exp2f32.py` without `--estrin` still writes its certificate.

It uses FMA, and has no FMA-free variant yet: without `MATHRI_FMA` it is not compiled.

## Correct rounding

`mathri_exp2f_cr` is one program for every rounding mode, with no rounding-mode guard: a polynomial fitted so that the binary64 result lies in the rounding cell of `2^x` (the open interval between two neighbouring binary32 values or midpoints), which rounds as `2^x` does in every mode. [cellpoly.md](cellpoly.md) has the method, after the RLIBM papers, the generator (`tools/cellpoly`) and the proof:

    |x| < 2^-26:        (float)(1 + x)
    x ≥ 128, x < -150:  (float)2^200, (float)2^-200   in the caller's mode: overflow, underflow
    x listed:           (float)z, z in the cell of 2^x  10 exceptions
    otherwise:          the kernel above with k = 64x rounded in the caller's mode and the
                        generator's coefficients; y = te + te·q, (float)y in the caller's mode

`Mathri.Exp2.F32.CR.GenCP.spec` proves it correctly rounded in each of FloatLib's six rounding modes, `GenCP.cr` keeps the family's promise in round-to-nearest, and `Mathri.Registry.crModes32` prints it without the guard (`Mathri.CRMode32`). It rests on `Mathri.TMD.exp2f_cell` in [`Mathri/Exp2/F32/CR/CellPoly/TMD.lean`](../Mathri/Exp2/F32/CR/CellPoly/TMD.lean): every input in `(-150, 128)` with `|x| ≥ 2^-26` that is not an integer has `2^x` inside a cell with a margin of 2<sup>-49</sup>·2<sup>x</sup>, but the 37 it lists with their cells, as [`tools/tmd_exp2f.c`](../tools/tmd_exp2f.c) `cell 1 49` decided with MPFR. The function was checked against the reference table on all 2<sup>32</sup> words in each of the hardware's four modes, bit for bit.

The previous program's axiom, `Mathri.TMD.exp2f_tmd` in [`Mathri/Exp2/F32/CR/TMD.lean`](../Mathri/Exp2/F32/CR/TMD.lean) (6 hard inputs, a margin of `3·2^-53·2^x` around every other), no function uses any longer. It is proved in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.exp2f_tmd_proved` in [`Mathri/Exp2/F32/CR/TMDProof.lean`](../Mathri/Exp2/F32/CR/TMDProof.lean), in about 10 minutes of kernel time, the way `exp2f_cell` can be.

The proof splits the inputs so that `2^x` runs along a geometric sequence `A·ρ^j` over each part:

- `x = ±2^-k·(1 + j·2^-23)`, one binade of `x` for each `k = 1…25` and sign, where `A = 2^(±2^-k)` and `ρ = 2^(±2^-(23+k))`;
- `x = n + j·2^-23` with `n ≥ -126`, where `2^x = 2^n·2^(j·2^-23)` and the 2<sup>23</sup> fractions serve every `n`;
- `x = -m + j·2^-17` for the subnormal results, the same with the output grid `2^-149`;
- the integers, and `|x| < 2^-25`, in closed form.

For each part, [`tools/gen_exp2f_cert.py`](../tools/gen_exp2f_cert.py) writes a module of [`Mathri/Exp2/F32/CR/Cert/`](../Mathri/Exp2/F32/CR/Cert) with outward-rounded 96-bit bounds on `A` and on `ρ^(2^i)`, which the kernel checks by repeated squaring. Its `decide +kernel` theorems then run `Mathri.LaneGeo.check` ([`Mathri/F32/LaneGeo.lean`](../Mathri/F32/LaneGeo.lean)): 2<sup>16</sup> lanes of 197 bits in one natural number, so every big-number operation of the kernel encloses 2<sup>16</sup> values of `2^x` at once. The rows of lanes are built by doubling from the bounds on `ρ^(2^i)`, and each block of rows is scaled by the bound on `ρ^(2^16)`. Each lane checks that the interval `2^x ± 3·2^-53·2^x`, widened by the rounding of the lanes, contains no midpoint of the output grid. The only lanes excepted are the 6 hard cases, which are proved to round to their listed words with no margin. [`Mathri/F32/GeoReal.lean`](../Mathri/F32/GeoReal.lean) turns a passing check into a statement about real numbers and binary32 rounding, and `TMDNear` and `TMDProof` decode each word into its part.

Each of the 52 certificate modules takes 10–14 s and 4–5.5 GB. A search with fewer cases, Lefèvre's or SLZ, would cost more here: the kernel interprets each step about a thousand times slower than it runs one operation on a row of lanes, and at 24 bits those methods save only a factor of about 2<sup>7</sup>.

## Interval version

`mathri_exp2f_in` returns a strict enclosure `[lo, hi]` of `2^x` (`Exp2Spec32In`, theorem `Mathri.Exp2.e2InFn_spec`): `lo = hi` exactly when `2^x` is a binary32, so `lo` and `hi` are `RD(2^x)` and `RU(2^x)` (`Mathri.F32.EnclX` in [`Mathri/F32/Directed.lean`](../Mathri/F32/Directed.lean)), the directed roundings of `2^x`. It runs the kernel above inside a shell with both ends (`e2InFG` in `Mathri/Exp2/F32/IN/Fn.lean`, shared with `mathri_expf_in`):

    x ≥ 128                  [0x1.fffffep127, +∞]
    x < -149                 [+0, 2^-149]
    |x| < 2^-24              [1, 1] at ±0, [1, 1 + 2^-23] above, [1 - 2^-24, 1] below
    a hard input             the listed ends
    otherwise                the ends from the kernel's y

The ends from `y` (`tailF` in `Mathri/F32/Ends.lean`, common to the binary32 interval versions): `c = RN(y)`, `e = y - c` (exact in binary64), and `c`'s word stepped by one away from `c` on the side of `e`'s sign, computed from `e`'s word in integer arithmetic, without a branch (`[c, c]` for `e = 0`). It encloses `2^x` strictly when no binary32 lies within the kernel's bound `3·2^-53·2^x` of `2^x` (`tail_enclX` in `Mathri/F32/EndsX.lean`): then `y` lies on the same side of `c` as `2^x`, no binary32 lies strictly between `c` and `2^x`, and neither end is `2^x`.

That is the strict axiom `Mathri.TMD.exp2f_in_tmd` in [`Mathri/Exp2/F32/IN/TMD.lean`](../Mathri/Exp2/F32/IN/TMD.lean), decided by `tools/tmd_exp2f.c in` on every binary32 input with `|x| ≥ 2^-24` in `(-150, 128)`. It lists 278 inputs: the 276 integers from `-149` to `127` but `0`, where `2^x` is a binary32 and the listed ends are both `2^x`, which the kernel computes exactly, and 2 hard inputs, which the program takes as exceptions. The program's result on every listed input is checked by running it (`hard_ok` in `Mathri/Exp2/F32/IN/Gen.lean`). An exception stores only the lower end's word: `2^x` is not a binary32 there, so the upper end is the next binary32 (`exEnds`), and each exception costs one word per lane, which keeps the SPMD versions' frames small. The chain runs only when `y` lies within `2^-46·|y|` of `RN(y)` (`inTailF`), as it does at every hard input: both `y` and a binary32 lie within the bound of `2^x` there. Elsewhere the ends from `y` are right without the list, and the proof needs nothing new: an unlisted input rests on the axiom either way, and the listed ones are checked by running the program. In the SPMD versions the chain runs only when some lane needs it. That brought `mathri_expf_in` (27 exceptions) from 5.9 to 3.5 ns of throughput; with no exceptions, as in `mathri_log2f_in`, the program has no gate. Below `2^-24` it fails by design: `2^x` lies within the bound of 1 there. The shell's own threshold sits at `-149` rather than `-150`, so that from it up `2^x ≥ 2^-149` and `RN(y)` is nonzero; below it `0 < 2^x < 2^-149`, strictly inside `[+0, 2^-149]`. On the integers the result is exact and the program returns `[2^x, 2^x]`, from `x = -149` (`[2^-149, 2^-149]`) up.

The strict axiom is also proved, in `MathriTMD`: `Mathri.TMD.exp2f_in_tmd_proved` in [`Mathri/Exp2/F32/IN/TMDProof.lean`](../Mathri/Exp2/F32/IN/TMDProof.lean), restated with `mathri_exp2f_in` by `MathriTMD.exp2f_in`. Its regions are those of `expf` ([expf.md](expf.md#interval-version)): one per binade of `x` and sign, `2^x = 2^(m0·h)·ρ^J`, `ρ = 2^h`, with the constants enclosed as `e^(log 2·n·2^-48)` (`Mathri.F32.exp2OK`), checked against the binary32 numbers. [`tools/gen_exp2f_in_cert.py`](../tools/gen_exp2f_in_cert.py) writes them ([`Mathri/Exp2/F32/IN/Cert/`](../Mathri/Exp2/F32/IN/Cert)). The lanes flagged are all listed: the 2 hard cases, each checked to lie strictly between its two ends (`hard_case`), and the integers, each checked to be the integer `n` its word decodes to, listed with the word of `2^n` as both ends (`exact_ok`).

## Directed rounding modes

`mathri_exp2f_p0` and its SPMD versions have no rounding-mode guard: they are faithful in every rounding mode, with FMA (theorem `Mathri.Exp2.F32.P0.Gen.any`) and without it (the FMA-free variant, theorem `Mathri.Exp2.F32.P0.Gen.noFma_any`, listed in `Mathri.Registry.anyModes32NoFma`), in `Mathri/Exp2/F32/P0/`, as `mathri_expf_p0` ([expf.md](expf.md#directed-rounding-modes)): the same FMA core (`e2CoreFmaIR` in `Mathri/Exp2/F32/P0/Core.lean`), or without FMA the core above, and the same last rounding (`Mathri.F32.rndBIR`: the hardware's conversion in round-to-nearest-even, told by binary64 arithmetic on 1 behind a barrier, the rounding on the words in the other modes). In any mode `s = x + SH` lies between the multiples of `1/64` around `x + SH`, so `|x - k/64| ≤ 1/64`, and `r = x - k/64` is rounded (`e2RedM` in `Mathri/Exp2/F32/AnyMode/Red.lean`); the kernel is within `2^-45·2^x` of `2^x` (`e2KerFmaM_spec`, `e2KerM_spec`; the FMA core's error in `Mathri/Exp2/F32/P0/Err.lean`). Before the FMA core and the test of the mode (with the rounding on the words in every mode), on the M4 the rounding cost about 2.4 ns of latency and 0.3 ns of throughput against the hardware's rounding (the scalar function was 11.2 / 1.9 with the guard); in round-down the scalar function is 13.7 / 2.2, where the guard's mode switch cost 31.3 / 31.4.

`mathri_exp2f_p1` computes in binary32 arithmetic; outside round-to-nearest it returns `mathri_exp2f_p0` instead, as `mathri_expf_p1` does `mathri_expf_p0` ([expf.md](expf.md#directed-rounding-modes); theorem `Mathri.Registry.exp2f_p1_any`). In round-down the scalar function is 13.9 / 2.6, where the guard's mode switch cost 26.3 / 26.3.

`mathri_exp2f_cr` and its SPMD versions have no rounding-mode guard either: the same program is correctly rounded in each mode ([Correct rounding](#correct-rounding); `Mathri.Registry.crModes32`). `tools/check_c.py` tests them on every input in round-down, round-up and round-toward-zero, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`). The exceptions are read through a perfect hash of their words (`tools/exhash.py`): a table of keys, and one of the words of their binary64 `z`, which the SPMD versions read only when a lane is an exception.

On an AMD Zen 5 (Ryzen 7 9700X, x86-64, AVX-512, GCC 15 `-O2 -march=native`), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_exp2f_cr` | 9.8 / 1.6 | 9.8 / 1.6 | 9.8 / 1.6 | 9.8 / 1.6 |
| `mathri_exp2f_cr_x16` | 26.9 / 0.94 | 26.9 / 0.95 | 26.8 / 0.94 | 27.2 / 0.95 |
| `mathri_exp2f_in` | 13.3 / 3.8 | 16.3 / 15.8 | 16.2 / 15.8 | 16.4 / 15.8 |
| libm `exp2f` | 25.4 / 6.9 | 25.4 / 7.0 | 25.4 / 6.8 | 25.4 / 6.9 |

The previous `mathri_exp2f_cr`, which took the directed modes from `mathri_exp2f_in` behind a mode switch, ran at 9.3 / 1.7 in round-to-nearest and 21.7 / 21.7 in round-down, and its `_x16` at 24.7 / 0.8 and 54.6 / 2.5: each write of MXCSR serializes, so in a directed mode the throughput fell to the latency. `mathri_exp2f_in` still shows that cost: it switches to round-to-nearest and back.
