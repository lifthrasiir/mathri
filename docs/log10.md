# `mathri_log10_*`: binary64 base-10 logarithm

## Timings

On an Apple M4, measured as in [timings.md](timings.md) on `|x|` for the `|x| ≤ π/2` inputs of the other functions, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `log10` | 50.2 / 19.1 | 50.1 / 19.1 | 50.1 / 19.2 | 50.1 / 19.1 |
| glibc `log10` | 73.3 / 17.2 | 73.3 / 17.5 | 72.6 / 17.4 | 73.4 / 17.6 |
| CORE-MATH `log10` | 57.6 / 13.6 | 57.7 / 13.7 | 57.6 / 13.7 | 57.8 / 13.7 |
| `mathri_log10_cr` | 43.5 / 8.6<br>(88.9 / 28.7) | 178 / 180<br>(202 / 205) | 179 / 179<br>(203 / 207) | 185 / 188<br>(210 / 212) |
| `mathri_log10_cr_x2` | 60.0 / 7.7<br>(106 / 24.2) | 194 / 97.9<br>(205 / 106) | 194 / 98.7<br>(205 / 106) | 196 / 99.3<br>(207 / 107) |
| `mathri_log10_cr_x4` | 84.0 / 8.6<br>(146 / 22.5) | 234 / 56.0<br>(256 / 61.1) | 235 / 56.3<br>(257 / 61.4) | 244 / 58.9<br>(266 / 63.8) |
| `mathri_log10_cr_x8` | 95.3 / 7.7<br>(200 / 20.6) | 285 / 34.1<br>(319 / 39.2) | 286 / 34.4<br>(320 / 38.6) | 298 / 35.6<br>(334 / 40.2) |
| `mathri_log10_p0` | 53.4 / 9.0<br>(71.1 / 15.3) | 62.5 / 10.3<br>(150 / 150) | 62.4 / 10.2<br>(150 / 150) | 62.1 / 10.3<br>(150 / 150) |
| `mathri_log10_p0_x2` | 65.9 / 8.6<br>(76.5 / 11.7) | 74.7 / 9.5<br>(162 / 81.1) | 74.8 / 9.5<br>(162 / 81.2) | 74.9 / 9.5<br>(162 / 81.1) |
| `mathri_log10_p0_x4` | 90.9 / 9.0<br>(103 / 12.3) | 115 / 10.8<br>(194 / 47.0) | 115 / 10.8<br>(195 / 46.9) | 115 / 10.7<br>(194 / 47.0) |
| `mathri_log10_p0_x8` | 103 / 7.8<br>(122 / 10.6) | 127 / 9.4<br>(222 / 26.9) | 127 / 9.4<br>(222 / 26.9) | 127 / 9.4<br>(222 / 26.9) |
| `mathri_log10_in` | 84.5 / 17.8<br>(106 / 28.8) | 168 / 168<br>(187 / 188) | 168 / 168<br>(187 / 188) | 168 / 168<br>(187 / 188) |
| `mathri_log10_in_x2` | 96.9 / 18.8<br>(110 / 25.4) | 191 / 97.5<br>(205 / 105) | 191 / 97.4<br>(205 / 105) | 191 / 97.5<br>(205 / 105) |
| `mathri_log10_in_x4` | 128 / 17.6<br>(149 / 24.1) | 212 / 53.8<br>(231 / 57.6) | 212 / 53.9<br>(231 / 57.6) | 212 / 53.8<br>(231 / 57.7) |
| `mathri_log10_in_x8` | 167 / 17.3<br>(203 / 22.1) | 278 / 34.5<br>(305 / 37.7) | 276 / 34.3<br>(305 / 37.6) | 277 / 34.3<br>(306 / 37.6) |

The M4 cells of `mathri_log10_p0`, the names above it and `_in`, and those of `_cr` in the directed modes, with FMA were taken before [the programs they now run](#with-fma-p20-p2-p0-and-in), and so was every cell without FMA ([log.md](log.md#without-fma)).

## With FMA: `p20`, `p2`, `p0` and `in`

With FMA the public names run `p20`, `p2` and `p0`, and `mathri_log10_in` a fast path, all of [log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel) with the constants of this base (theorems `Mathri.Log10.F64.P20.Gen.certified`, `P2.Gen.certified`, `P0.Gen.certified`, `IN.Gen.certified`). They replace `p4` and `p27`, now work versions with FMA. What follows in "Programs" is the slow paths, the FMA-free programs and the work versions.

On a cloud machine (Intel Xeon, 2.1 GHz TSC, AVX-512, gcc 13.3 with `-O3 -march=native`; not the M4 of the tables above), by `tests/bench_table.c`, latency / throughput in ns of the public names before and after, in round-to-nearest, the minimum of ten rounds or more, half of them in another link order ([log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel)):

| | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_log10_p20` | 15.2 / 3.38 → 11.0 / 3.04 | 17.3 / 2.30 → 13.0 / 1.92 | 23.0 / 1.71 → 18.9 / 1.47 | 26.3 / 1.49 → 23.9 / 1.32 |
| `mathri_log10_p4` | 15.3 / 3.37 → 12.5 / 3.04 | 17.4 / 2.31 → 14.5 / 2.07 | 23.4 / 1.74 → 20.6 / 1.56 | 26.1 / 1.49 → 23.6 / 1.40 |
| `mathri_log10_p1` | 18.1 / 5.83 → 16.9 / 4.36 | 25.7 / 5.11 → 17.7 / 3.01 | 29.4 / 3.28 → 22.0 / 2.21 | 35.5 / 2.56 → 29.6 / 2.05 |
| `mathri_log10_p0` | 18.1 / 5.89 → 16.9 / 4.30 | 25.9 / 5.22 → 17.7 / 3.04 | 29.7 / 3.29 → 22.4 / 2.18 | 34.4 / 2.51 → 29.7 / 2.04 |
| `mathri_log10_cr` | 18.0 / 5.77 → 17.6 / 5.81 | 24.0 / 4.43 → 24.0 / 4.25 | 26.0 / 2.81 → 25.9 / 2.81 | 32.8 / 2.37 → 32.7 / 2.41 |
| `mathri_log10_in` | 33.4 / 13.6 → 18.1 / 6.31 | 38.5 / 11.3 → 20.9 / 5.30 | 42.2 / 7.02 → 23.4 / 3.28 | 59.9 / 5.27 → 32.3 / 2.56 |

Without FMA the names run `p20`, `p3`, `p0` and `cr` of [log.md](log.md#without-fma) (theorems `Mathri.Log10.F64.P20.Gen.noFma`, `P3.GenNoFma.certified`, `P0.Gen.noFma`, `CR.Gen.noFma` and `IN.Gen.noFma`). The FMA-free programs below are the slow paths of `_p0`, `_cr` and `_in`; those of `p4` and `p27` are no longer printed.

## Programs

Both functions are those of the binary64 `log` ([log.md](log.md)) with `log10 2` in place of `log 2`: a kernel of the binary64 `log2` ([log2.md](log2.md)) up to its result `h + l ≈ log2 x`, times `log10 2` as a double-double `LH + LL` (`Mathri/Log10/F64/Fn.lean`):

    rh = h·LH                                    LH = RN(log10 2) = 0x3fd34413509f79ff
    t  = fma(h, LL, fma(h, LH, -rh))             LL = 0xbc49dc1da994fd21; the inner FMA is exact
    p0:  rh + fma(l, LH, t)

`LH + LL` is within 2<sup>-108</sup> of `log10 2`. For a kernel within `K·|log2 x|` whose `|l|` is at most `Lr·|log2 x|`, `rh + l·LH + t` is within `(K + 0.42·Lr·2^-55 + 2^-100)·|log10 x|` of `log10 x` (`lg_sumG` in `Mathri/Log10/F64/Err.lean`): the error of `log`'s with the constants of `log10 2 ∈ (0.30102, 0.30104)` (`Mathri.Log10.lg2_gt`, `lg2_lt` in `Mathri/Log10/Real.lean`, from `log 10 = 3·log 2 + log(5/4)` and FloatLib's enclosures).

`mathri_log10_p0` runs the kernel of `mathri_log2_p0` (`Mathri/Log10/F64/P0/Fn.lean`) and is faithful with no axiom (`lgpFn_faithful`). Without FMA it runs the FMA-free kernel of `mathri_log2_p0` and the product by `log10 2` without FMA (`Mathri/Log10/F64/P0/NoFma.lean`):

    h1 = hi(h, 27),  c = hi(LH, 24) = 5050445·2^-24,  cr = RN((LH - c) + LL)
    p0:  h1·c + (l·LH + (h·cr + (h - h1)·c))

`h1·c` and `(h - h1)·c` are exact (`lg_th` in `Mathri/Log10/F64/NoFma/Err.lean`, `log`'s `l64n_th` for `c ∈ [1/4, 1/2]`), and the sum is faithful with no axiom (`lgnFn_faithful`).

The special inputs are `log2`'s, in its shell (`l64Shell`): `±0` give `-∞`, `x < 0` and `-∞` give NaN, `+∞` gives `+∞`, NaN gives NaN.

## Within 2<sup>4</sup> and 2<sup>27</sup> ulp

`mathri_log10_p4` and `mathri_log10_p27` are `mathri_log2_p3` and `mathri_log2_p26` ([log2.md](log2.md)), each whole (its table and short polynomial on the positive normal inputs, `mathri_log2_p0` on the others), times `LH = RN(log10 2)` (`lgsFnD` in `Mathri/Log10/F64/PnFn.lean`):

    y = log2_pN(x)           N = 3, 26
    return RN(y·LH)

As in binary32, `RN(y·LH)` is within `2^(N+1)` ulp of `log10 x` with no axiom (`Mathri.Log10.lgs64_spec`, `N ≥ 2`): one ulp of `log2 x` is at most four ulps of `log10 x`, and `0 ≤ LH - log10 2 ≤ 2^-57` adds 0.21 ulp. Without FMA they scale the FMA-free `mathri_log2_p3` and `_p26` (`p4NoFma`, `p27NoFma` in `Mathri/Log10/F64/P4/Gen.lean`, `P27/Gen.lean`).

## Correct rounding

With FMA, `mathri_log10_cr` runs the fast path of `log_cr` ([log.md](log.md#the-fast-path-of-cr)) in base 10, as `log2_cr` does ([log2.md](log2.md#correct-rounding)), with `cE = 1.75`: theorem `Mathri.Log10.F64.CR.Gen.cr`. The powers of ten need no lookup there: at `x = 10^k` both ends of the test round to `k`, which may raise *inexact*. Where the test fails, and off the positive normal numbers, it calls the program below, (work version `mathri_log10_cr_base2`). Without FMA the fast path is that of [log.md](log.md#without-fma), with `cE = 2`.

That program first looks `x` up among the powers of ten (`Mathri/Log10/F64/Pow.lean`): `10^0 … 10^22` have distinct exponents modulo 128, so a 128-entry table indexed by the exponent field holds the word of the power of ten with that exponent (or 0), and a second the binary64 `k`. When the word of `x` is in its slot, the result is `k`, exactly and with no flag (`lgPow_hit_round`). Otherwise it runs `log`'s Ziv test on the same values, with `e = RN(rh·2^-63)`:

    lb = rh + fma(l, LH, t - e),  ub = rh + fma(l, LH, t + e)

and when `lb` and `ub` are the same word, `lb` is `RN(log10 x)` (`lgZiv` in `Mathri/Log10/F64/Spec.lean`). Without FMA, it runs `log`'s FMA-free test (`lgnZiv` in `Mathri/Log10/F64/CR/NoFma.lean`) on the head and tail of the FMA-free product (`lgHeadD` in `Mathri/Log10/F64/NoFma/Core.lean`), with `e = RN(|rh|·2^-61)`.

Otherwise it calls the accurate path (`log10_accurate`): `log2`'s up to `T = |S1 - S2| ≈ |log2 x|·2^256` and its sign, then `T' = ⌊T·C/2^256⌋` with `C = ⌊log10 2·2^256⌋` (8 limbs, `Mathri.Log10.lg2N256`, checked by the kernel against FloatLib's enclosures), and `log2`'s output (`gOutT`). `±T'` is within (2<sup>-120</sup> + 2<sup>-180</sup>)·|log10 x|·2<sup>256</sup> of `log10 x·2^256` (`lgT_err` in `Mathri/Log10/F64/CR/Acc.lean`).

It rests on `Mathri.TMD.log10_tmd` in [`Mathri/Log10/F64/CR/TMD.lean`](../Mathri/Log10/F64/CR/TMD.lean): no finite binary64 `x > 0` but one has `log10 x` within 2<sup>-119</sup>·|log10 x| of a rounding boundary. The one is `x = 0x1.e12d66744ff81p+429`, whose `log10` lies 2<sup>-121.78</sup>·|log10 x| above a midpoint: the axiom states its rounding, `0x1.02d4f53729e45p+7`, and the accurate path returns it (a compare and a select at its end, `gLgAcc`). Of the other cases of CORE-MATH's list (`src/binary64/log10/log10.wc`), the closest is `0x1.ed8c87c3bf5cfp-49`, at 2<sup>-115.91</sup>·|log10 x|. `tmd_log10.c` (a variant of `tools/tmd_log.c`) re-checks the list with MPFR, along with 2<sup>21</sup> inputs around 1 and around 2<sup>-1022</sup>.

## Interval version

`mathri_log10_in` (`Mathri/Log10/F64/IN/`, theorem `Mathri.Log10.F64.IN.Gen.certified`) returns a strict enclosure `[lo, hi]` of `log10 x` (`Log10Spec64In`). It first tries the fast path of [log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel), with FMA or [without](log.md#without-fma); what follows is its slow path (`Mathri.Log10.F64.IN.Inst.full`; `inNoFma` without FMA): `log_in`'s with `log10 2` ([log.md](log.md#interval-version)):

    x = 10^k (table above)                 → [k, k]
    l' = fma(l, LH, t);  y = rh + l';  d = (rh - y) + l'
    |d| > |y|·2^-62                        → endsSF(y, d)
    else the accurate path, truncated: c = RZ(log10 x), e = bits(c)

The powers of ten are the only exact results; the table replaces `log_in`'s test of `x = 1`. Past the test, the fast path's ends enclose `log10 x` with no axiom (`lgInFast_encl`, `lgnInFast_encl` without FMA: there `|d| ≤ 2^-13·|log2 x|`, within `log2_in`'s `2^-11·|log10 x|`). The accurate path (`log10_accurate_in`) rounds `T'/2^256` toward zero (`lgAccIn`, `Mathri/Log10/F64/IN/AccOut.lean`).

It rests on `Mathri.TMD.log10_in_tmd` in [`Mathri/Log10/F64/IN/TMD.lean`](../Mathri/Log10/F64/IN/TMD.lean): `log10_tmd` with binary64 numbers in place of midpoints, off the powers of ten and one input, `0x1.ce41d8fa665fap+4`, whose `log10` lies 2<sup>-120.2</sup>·|log10 x| above `0x1.75f49c6ad3badp+0`: the axiom states that it lies strictly between that binary64 and the next, and the accurate path returns the lower one (`hard_encl`). The closest of the others is `0x1.27d838f22d0ap-2`, at 2<sup>-118.76</sup>·|log10 x|, 0.24 bit inside the bound. Off the powers of ten the axiom also makes the enclosure strict (`log10_strict` in `Mathri/Log10/F64/IN/Spec.lean`).

## Directed rounding modes

`mathri_log10_p0` (with FMA) runs, in round-down, round-up and round-toward-zero, a program of its own in the caller's mode on every input, with no change of mode (`Mathri.AltMode64`, `Mathri.Registry.altModes64`, `MATHRI_RM_ALT64` with the bound `0xffffffffffffffff`); round-to-nearest keeps `p0`'s program. That program ([`Mathri/Log10/F64/AnyMode/`](../Mathri/Log10/F64/AnyMode/), theorem `Mathri.Log10.F64.AnyMode.Inst.p0`) is `p0`'s on the kernel of `log2`'s program of every mode ([log2.md](log2.md#directed-rounding-modes)), every operation rounding in the caller's mode, and the last sum replaced by the correction `Mathri.F64.fixDD`:

    rh = h·LH;  t = fma(h, LL, fma(h, LH, -rh));  lo = fma(l, LH, t)       LH + LL ≈ log10 2
    y = rh + lo;  e = (rh - y) + lo;  result y + (e + e)

`fma(h, LH, -rh)` stays exact in any mode (`Mathri.F64.twoProdM'`); the two other roundings cost `2^-52` each (`lg_sumGM`), and `rh + lo` stays within `2^-54 - 2^-60` of `log10 x`, relatively, under which the correction is faithful (`Mathri.F64.fixR_faithful`). The FMA-free `p0` keeps the mode switch. `mathri_log10_p4` and `mathri_log10_p27` (with FMA) run the same program of every mode outside round-to-nearest (`Mathri.Log10.F64.AnyMode.Inst.p4`, `p27`, printed as `mathri_log10_p4_any` and `mathri_log10_p27_any`); without FMA they keep the mode switch.

As for `log` ([log.md](log.md#directed-rounding-modes)): in round-down, round-up and round-toward-zero, `mathri_log10_cr` returns the end of `mathri_log10_in` that the mode selects (entry `log10` of `Mathri.Registry.dirs64`), and without FMA the FMA-free interval version's.

## Tests

Tested outside the shared wiring (scratch harness against MPFR, and CORE-MATH's `cr_log10` with MPFR on a mismatch), with and without FMA: `mathri_log10_cr` bit-exact in round-to-nearest on 10<sup>8</sup> inputs in eight classes (random words, `[1/2, 2]`, near 1, subnormals, near powers of two and of ten), all of `log10.wc` and the exceptions, and its SPMD versions (x2, x4, x8) lane by lane on 10<sup>6</sup> per class; `mathri_log10_in` equal to `[RD, RU]` on the same inputs (exact at the powers of ten); `mathri_log10_p0` faithful in RN, RD, RU and RZ, the largest error 0.513 ulp (0.518 ulp without FMA). The flags: no flag at `10^k`, `k = 0 … 22`, divide-by-zero at `±0`, invalid for `x < 0`, `-∞` and signalling NaNs, at most inexact elsewhere (10<sup>7</sup> random words).
