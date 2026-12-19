# `mathri_log10_*`: binary64 base-10 logarithm

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `log10` | 50.0 / 19.3 | 50.0 / 19.1 | 50.0 / 19.2 | 50.1 / 19.2 |
| `mathri_log10_cr` | 63.8 / 15.3<br>(88.5 / 28.9) | 177 / 179<br>(201 / 205) | 178 / 181<br>(203 / 205) | 185 / 187<br>(209 / 213) |
| `mathri_log10_cr_x2` | 85.9 / 15.2<br>(105 / 24.1) | 195 / 98.7<br>(207 / 106) | 196 / 98.6<br>(208 / 106) | 199 / 98.7<br>(210 / 106) |
| `mathri_log10_cr_x4` | 115 / 14.6<br>(146 / 22.4) | 236 / 57.2<br>(253 / 60.5) | 237 / 57.2<br>(257 / 60.8) | 245 / 59.0<br>(264 / 63.2) |
| `mathri_log10_cr_x8` | 147 / 14.4<br>(202 / 20.8) | 280 / 34.2<br>(316 / 38.8) | 282 / 33.9<br>(319 / 38.4) | 300 / 35.3<br>(336 / 39.8) |
| `mathri_log10_p0` | 52.9 / 10.1<br>(71.1 / 15.3) | 62.0 / 10.2<br>(150 / 150) | 61.4 / 10.2<br>(150 / 150) | 61.7 / 10.2<br>(150 / 150) |
| `mathri_log10_p0_x2` | 65.7 / 8.6<br>(76.6 / 11.8) | 74.7 / 9.5<br>(159 / 77.1) | 74.7 / 9.5<br>(161 / 81.2) | 74.7 / 9.6<br>(161 / 81.2) |
| `mathri_log10_p0_x4` | 91.0 / 8.9<br>(104 / 12.3) | 115 / 10.5<br>(194 / 46.6) | 115 / 10.5<br>(193 / 46.6) | 115 / 10.5<br>(193 / 46.6) |
| `mathri_log10_p0_x8` | 103 / 7.9<br>(121 / 10.6) | 127 / 9.4<br>(221 / 27.0) | 127 / 9.3<br>(221 / 26.9) | 127 / 9.3<br>(221 / 26.9) |
| `mathri_log10_in` | 84.5 / 18.1<br>(106 / 28.9) | 165 / 167<br>(185 / 188) | 164 / 167<br>(186 / 185) | 166 / 167<br>(185 / 186) |
| `mathri_log10_in_x2` | 96.7 / 18.8<br>(110 / 25.2) | 193 / 97.3<br>(205 / 105) | 193 / 97.5<br>(205 / 105) | 193 / 97.0<br>(206 / 105) |
| `mathri_log10_in_x4` | 128 / 17.6<br>(149 / 23.9) | 211 / 52.7<br>(233 / 58.0) | 212 / 52.5<br>(235 / 58.1) | 211 / 52.9<br>(232 / 57.9) |
| `mathri_log10_in_x8` | 162 / 17.1<br>(200 / 21.9) | 265 / 33.5<br>(304 / 38.2) | 267 / 33.5<br>(305 / 39.0) | 265 / 33.5<br>(303 / 38.2) |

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

`mathri_log10_cr` first looks `x` up among the powers of ten (`Mathri/Log10/F64/Pow.lean`): `10^0 … 10^22` have distinct exponents modulo 128, so a 128-entry table indexed by the exponent field holds the word of the power of ten with that exponent (or 0), and a second the binary64 `k`. When the word of `x` is in its slot, the result is `k`, exactly and with no flag (`lgPow_hit_round`). Otherwise it runs `log`'s Ziv test on the same values, with `e = RN(rh·2^-63)`:

    lb = rh + fma(l, LH, t - e),  ub = rh + fma(l, LH, t + e)

and when `lb` and `ub` are the same word, `lb` is `RN(log10 x)` (`lgZiv` in `Mathri/Log10/F64/Spec.lean`). Without FMA, it runs `log`'s FMA-free test (`lgnZiv` in `Mathri/Log10/F64/CR/NoFma.lean`) on the head and tail of the FMA-free product (`lgHeadD` in `Mathri/Log10/F64/NoFma/Core.lean`), with `e = RN(|rh|·2^-61)`.

Otherwise it calls the accurate path (`log10_accurate`): `log2`'s up to `T = |S1 - S2| ≈ |log2 x|·2^256` and its sign, then `T' = ⌊T·C/2^256⌋` with `C = ⌊log10 2·2^256⌋` (8 limbs, `Mathri.Log10.lg2N256`, checked by the kernel against FloatLib's enclosures), and `log2`'s output (`gOutT`). `±T'` is within (2<sup>-120</sup> + 2<sup>-180</sup>)·|log10 x|·2<sup>256</sup> of `log10 x·2^256` (`lgT_err` in `Mathri/Log10/F64/CR/Acc.lean`).

It rests on `Mathri.TMD.log10_tmd` in [`Mathri/Log10/F64/CR/TMD.lean`](../Mathri/Log10/F64/CR/TMD.lean): no finite binary64 `x > 0` but one has `log10 x` within 2<sup>-119</sup>·|log10 x| of a rounding boundary. The one is `x = 0x1.e12d66744ff81p+429`, whose `log10` lies 2<sup>-121.78</sup>·|log10 x| above a midpoint: the axiom states its rounding, `0x1.02d4f53729e45p+7`, and the accurate path returns it (a compare and a select at its end, `gLgAcc`). Of the other cases of CORE-MATH's list (`src/binary64/log10/log10.wc`), the closest is `0x1.ed8c87c3bf5cfp-49`, at 2<sup>-115.91</sup>·|log10 x|. `tmd_log10.c` (a variant of `tools/tmd_log.c`) re-checks the list with MPFR, along with 2<sup>21</sup> inputs around 1 and around 2<sup>-1022</sup>.

## Interval version

`mathri_log10_in` (`Mathri/Log10/F64/IN/`, theorem `Mathri.Log10.F64.IN.Gen.certified`) returns a strict enclosure `[lo, hi]` of `log10 x` (`Log10Spec64In`), `log_in`'s program with `log10 2` ([log.md](log.md#interval-version)):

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
