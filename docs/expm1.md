# `mathri_expm1_*`: binary64 `e^x - 1`

Four programs: `mathri_expm1_p17` and `mathri_expm1_p9` (within 2<sup>17</sup> and 2<sup>9</sup> ulp, no axiom; [The pN tiers](#the-pn-tiers)), `mathri_expm1_p0` (faithful, no axiom) and `mathri_expm1_cr` (correctly rounded to nearest under `Mathri.TMD.expm1_tmd`). All use FMA; without it each runs its own FMA-free program, proved separately ([Without FMA](#without-fma)), but `p17`, which has none: without FMA `mathri_expm1_p10` to `_p17` run the FMA-free `p9`. All are round-to-nearest programs: in another mode the rounding-mode guard (`MATHRI_RM_RETRY`) runs them in round-to-nearest, but `mathri_expm1_cr` takes the directed modes from the interval version `mathri_expm1_in` (strict enclosures under `Mathri.TMD.expm1_in_tmd`, with FMA and without; [Directed rounding modes](#directed-rounding-modes)).

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `expm1` | 53.3 / 16.5 | 53.2 / 16.5 | 53.4 / 16.5 | 53.3 / 16.4 |
| `mathri_expm1_cr` | 61.3 / 14.3<br>(79.3 / 17.5) | 199 / 199<br>(217 / 216) | 203 / 200<br>(216 / 216) | 198 / 194<br>(217 / 216) |
| `mathri_expm1_cr_x2` | 74.2 / 14.4<br>(87.8 / 16.9) | 186 / 93.9<br>(196 / 99.8) | 187 / 94.4<br>(197 / 99.7) | 189 / 94.0<br>(200 / 99.8) |
| `mathri_expm1_cr_x4` | 111 / 15.0<br>(125 / 17.6) | 239 / 57.6<br>(253 / 60.7) | 239 / 57.6<br>(253 / 60.8) | 248 / 60.0<br>(263 / 63.2) |
| `mathri_expm1_cr_x8` | 166 / 16.3<br>(178 / 18.3) | 316 / 38.0<br>(338 / 41.3) | 317 / 38.4<br>(339 / 41.5) | 331 / 39.6<br>(354 / 43.3) |
| `mathri_expm1_p0` | 55.9 / 10.9<br>(73.5 / 12.6) | 135 / 135<br>(154 / 154) | 135 / 135<br>(154 / 154) | 130 / 135<br>(153 / 144) |
| `mathri_expm1_p0_x2` | 62.1 / 9.2<br>(75.3 / 11.6) | 145 / 73.1<br>(160 / 81.0) | 145 / 73.2<br>(160 / 80.7) | 142 / 73.1<br>(159 / 78.0) |
| `mathri_expm1_p0_x4` | 92.5 / 10.2<br>(108 / 12.4) | 183 / 43.2<br>(200 / 47.5) | 182 / 42.8<br>(199 / 47.7) | 183 / 42.7<br>(195 / 47.6) |
| `mathri_expm1_p0_x8` | 122 / 10.5<br>(141 / 12.7) | 220 / 26.1<br>(240 / 28.9) | 220 / 26.1<br>(240 / 28.8) | 219 / 26.1<br>(239 / 28.8) |
| `mathri_expm1_in` | 95.9 / 28.0<br>(114 / 31.0) | 174 / 174<br>(192 / 192) | 174 / 174<br>(192 / 192) | 174 / 174<br>(191 / 191) |
| `mathri_expm1_in_x2` | 91.0 / 19.8<br>(105 / 22.6) | 183 / 92.5<br>(194 / 98.5) | 182 / 92.2<br>(194 / 98.3) | 183 / 92.5<br>(194 / 98.2) |
| `mathri_expm1_in_x4` | 131 / 20.3<br>(146 / 22.9) | 217 / 54.7<br>(230 / 57.7) | 217 / 54.5<br>(230 / 57.7) | 217 / 54.6<br>(230 / 57.8) |
| `mathri_expm1_in_x8` | 201 / 21.0<br>(221 / 23.5) | 299 / 37.1<br>(319 / 39.7) | 300 / 37.3<br>(318 / 39.6) | 300 / 37.1<br>(319 / 39.5) |

In an earlier scratch run in round-to-nearest, CORE-MATH's `cr_expm1` took 60.6 / 14.9 where `mathri_expm1_cr` took 76.1 / 24.5 (88.0 / 26.5).

## Programs

`Mathri/Expm1/F64/`. Both programs share the shell, the two fast paths and the kernel of the binary64 `exp` (`efKer64F` with FMA, `efnKer64` without; [exp.md](exp.md)): `(th, fl, sb)` with `th + fl` within `44·2^-69` of `T = 2^(x/log 2 - ie)`, relatively, and `ie` in the word `sb` (`Fn.lean`):

    ux = bits(x), ax = ux without its sign
    ax < 2^-54                         x                          (±0 and subnormals included; underflow raised)
    ax < 1/16                          the polynomial path
    ax < 0x1.2b708872320e2p5           the exp path               (tested first: no branch on the sign)
    1/16 ≤ x < 0x1.62e42fefa39fp9      the exp path               (the least binary64 above 1024·log 2)
    x ≥ 0x1.62e42fefa39fp9, +∞         +∞                         (overflow raised for a finite x)
    -0x1.2b708872320e2p5 < x ≤ -1/16   the exp path
    x ≤ -0x1.2b708872320e2p5           -1 + 2^-60, which is -1    (e^x < 2^-54 there; inexact)
    -∞                                 -1
    NaN                                NaN

Each fast path gives a pair `(s, l)`, `s + l` close to `e^x - 1` (in the scale `2^-ie` on the exp path), and a width `w`. `p0` returns `RN(s + l)` (scaled back on the exp path); `cr` returns `RN(s + (l - w))` when it equals `RN(s + (l + w))` (Ziv's test, `emZiv_spec`), and calls an accurate path otherwise.

### The polynomial path, `2^-54 ≤ |x| < 1/16`

    hx = x·0.5;  x2h = x·hx;  x2l = x·hx - x2h        exact (an FMA, or Dekker's product)
    s = x + x2h;  e = x2h - (s - x)                    Fast2Sum, exact
    n = (x·x2h)·q,  q ≈ Q(x) = Σ 2x^k/(k + 3)!        Estrin, C₀ … C₉ = RN(2/(k + 3)!)
    l = e + (x2l + n)
    w = |x|·(x2h·2^-51 + 2^-104)

`e^x - 1 = x + x²/2 + x³/2·Q(x)`; Taylor's polynomial is within `|x|³·2^-70` of it (`em_taylor`), Estrin's scheme (`emEst`, `emEstN` in `Fn.lean`) within `3·2^-55` of its polynomial with FMA or without (`emEst_err`, `emEstN_err` in `Horner.lean`), and `s + l` within `δ = 3/2·2^-53·a³ + 3/2·2^-106·a + 2^-190` of `e^x - 1`, `a = |x|` (`em_poly_core`, `emPolyP_spec`); `w` covers `δ` and the roundings of the test. `x/2` and `x2h·2^-51` are exact, and `s - x` is exact by Sterbenz's lemma. `δ` is far below half an ulp of `|e^x - 1| ≥ 15/16·a`, so `p0` is faithful (`emPolyF_spec`).

### The exp path, `1/16 ≤ |x|`

    m = 2^-ie                                           from the word of sb
    x > 0:  A = th,  B = m (0 from 709 up),  F = fl     s + l ≈ T - 2^-ie
    x < 0:  A = m,   B = th,  F = -fl                   s + l ≈ 2^-ie - T
    s = A - B;  e = (A - s) - B;  l = e + F;  w = A·2^-62
    result: RN(…)·2^ie with the sign of x, by adding ie·2^52 to the word

`e^x - 1 = ±2^ie·|T - 2^-ie|`. `A ≥ B`, so the Fast2Sum is exact (`Mathri.Sinh.shErr_spec`); `s + l` lies within `0.47·2^-62·A` of `|T - 2^-ie|`, and `|x| ≥ 1/16` keeps `|T - 2^-ie|` within a small factor of `A` (`em_exp_core`, `emExpPair`, `emExpP_spec`). From 709 up `2^-ie` is below `2^-1000·T` and is dropped (`2^-ie` would be subnormal past `ie = 1022`). The scaling by `2^ie` is exact: the result is normal on the whole path (`emFin_val`, `emExpOut`), so `p0` is faithful (`emExpF_spec`) and `cr`'s test, when it passes, gives `RN(e^x - 1)` (`emExpCRF_spec`).

### The pN tiers

`mathri_expm1_p9` and `mathri_expm1_p17` reuse two whole programs (`Mathri.Expm1.em1PnFn`, `Mathri/Expm1/F64/PnFn.lean`):

    |x| < 17·2^-11      mathri_expm1_p0(x)
    otherwise           e(x) - 1,  e = mathri_exp_p1 (p9) or mathri_exp_p9 (p17)

From `17·2^-11` up in magnitude `e^x ≤ 121·|e^x - 1|` (`exp_le_121`), so `e` within `2^p` ulp of `e^x` and the rounding of the subtraction give `e^x - 1` within `242·2^p + 2` ulp (`subOne_real`, `subOne_fin`): 486 ulp for `exp_p1`'s 2, `123906` for `exp_p9`'s `2^9`. The threshold is `17·2^-11`, not `2^-7`, because at `2^-7` the ratio is above `128` and `p1` would give `p10`. The ends come from the two programs: `±0` from `p0`, overflow, `+∞`, `-∞` (`0 - 1 = -1`) and NaN from `exp` through the subtraction. The subtraction costs one operation after `exp`'s fast path, and the branch is taken one way on all but the small inputs, so the tiers run at about `exp`'s speed. `subOneFn` and the finite case `subOne_fin` take any base function and threshold; `exp10m1`'s tier uses them ([exp10m1.md](exp10m1.md#the-pn-tier)), and `exp2m1`'s is the same shape (`Mathri.Exp2m1.m1DFn`).

In the directed modes the tiers run behind the mode guard, as `p0`.

### The accurate paths of `cr`

Three cold C functions on the word of `x`, each a straight-line program on 32-bit limbs (`Mathri.IR.Lin`), proved to compute a model on natural numbers (`CR/LinAcc.lean`) that lies within `2^-118·|e^x - 1|` of `|e^x - 1|` before `atan`'s output rounds it with the sign (`Mathri.Atan.arcOut`, [atan.md](atan.md)):

- `expm1_accurate_small`, `2^-54 ≤ |x| < 1/16` (`CR/AccS.lean`): the series of `tanh`'s accurate path on `A = |x|·2^190` ([sinh.md](sinh.md); `Mathri.Sinh.gThSer`): `X1 ≈ 2^197·Ce(x²)`, `Y1 ≈ 2^197·|x|·So(x²)`, the even and odd parts of `exp` to degree 21, and `V = ⌊(Y1 + X1 - 2^197)/2^7⌋` for `x > 0`, `⌊(Y1 + 2^197 - X1)/2^7⌋` for `x < 0`, within `7 + 2^190·|x|^22/2^69` of `2^190·|e^x - 1|` (`emSV_real`). One program per sign, behind a test on the sign bit.
- `expm1_accurate`, `1/16 ≤ x < 1024·log 2` (`CR/AccP.lean`): `exp`'s accurate reduction and kernel ([exp.md](exp.md), [exp2.md](exp2.md); `Mathri.Exp.ae64Red`, `Mathri.Exp2.a64KerY`), `Y ≈ (x/log 2 + 2048)·2^128`, `R ≈ 2^128·(2^(Y/2^128 mod 1) - 1)`; `D = 2^128 + R - ⌊2^128·2^(160 - ie)/2^160⌋ ≈ 2^128·(2^(x/log 2) - 1)/2^ie`, `ie = ⌊Y/2^128⌋ - 2048`, and the output of `D·2^62` with `ie` added to the exponent field, as `sinh`'s accurate path with `e^-x` replaced by 1 (`emBD_real`).
- `expm1_accurate_neg`, `-0x1.2b708872320e2p5 < x ≤ -1/16` (`CR/AccN.lean`): the same reduction and kernel, and `V = 2^190 - (2^128 + R)·2^(⌊Y/2^128⌋ - 1986) ≈ 2^190·(1 - e^x)`, output with the sign (`emNV_real`).

`CR/AccPath.lean` applies the axiom to each (`emAccSPath_spec`, `emAccPPath_spec`, `emAccNPath_spec`) and `CR/Spec.lean` assembles the program (`em64CRFG_spec`).

### The axiom

`Mathri.TMD.expm1_tmd` ([`Mathri/Expm1/F64/CR/TMD.lean`](../Mathri/Expm1/F64/CR/TMD.lean)): for every finite binary64 `x` with `2^-54 ≤ |x|` and `-0x1.2b708872320e2p5 < x < 1024·log 2`, `e^x - 1 ± 2^-118·|e^x - 1|` round to the same binary64 in round-to-nearest. It rests on CORE-MATH's list of worst cases (`expm1.wc`). [`tools/tmd_expm1.c`](../tools/tmd_expm1.c) recomputes every listed input with MPFR, and the `2^20` words on each side of `±2^-54`, `±2^-53`, `±2^-52.5`, `-54·log 2`, the lower end and `1024·log 2`: of 12706240 inputs the closest is `0x1.274bbf1efb1a2p-10`, at `2^-112.06·|e^x - 1|`, six bits from the bound. It is not proved in `MathriTMD`.

## Directed rounding modes

`mathri_expm1_in` ([`Mathri/Expm1/F64/IN/`](../Mathri/Expm1/F64/IN)) promises a strict enclosure of `e^x - 1` (`Expm1Spec64In`, `Mathri.F64.EnclX`; theorems `Mathri.Expm1.F64.IN.Gen.certified` and `.inNoFma`, each proved on its own; `#print axioms` gives Lean's three and `Mathri.TMD.expm1_in_tmd`). Wired as entry `expm1` of `Mathri.Registry.dirs64`, `mathri_expm1_cr` takes in round-down, round-up and round-toward-zero the end of it that the mode selects, as the binary64 `exp` does ([exp.md](exp.md#directed-rounding-modes)). It keeps `cr`'s shell, fast paths and kernels, and replaces Ziv's test and the rounding by a step toward zero (`IN/Fn.lean`):

    ax < 2^-54                         endsSF(x, ax): [x, x] at ±0, else [x, next above]   (x = RN(e^x - 1) < e^x - 1)
    otherwise                          endsSF(z, bits z) of a strict truncation z of e^x - 1:
      ax < 1/16                        the polynomial path, then the step
      1/16 ≤ x < 0x1.62e42fefa39fp9    the exp path, then the step, scaled by 2^ie and signed through the word
      x ≥ 0x1.62e42fefa39fp9           the largest finite binary64                         (e^x - 1 ≥ 2^1024: [MAX, +∞])
      -0x1.2b708872320e2p5 < x ≤ -1/16 the exp path
      x ≤ -0x1.2b708872320e2p5         -1 + 2^-53                                          ([-1, -1 + 2^-53])
    +∞, -∞, NaN                        [+∞, +∞], [-1, -1], [NaN, NaN]

The step on a pair `(s, l)` and width `w`: `y = s + l`, `d = (s - y) + l`; if `|d| > w` (on the magnitude words), `y` or the binary64 next to it toward zero, when `d` has the other sign (`stepZ`), else the accurate path of the range. `y` is then a nearest binary64 to `s + l`, and `e^x - 1` is nearer to `s + l` than `y` (`emW_near`, `sinh`'s test with `cr`'s width: `w` covers the error `δ` of `s + l` and the roundings, and `|l| ≤ |e^x - 1|/8`; on the polynomial path from an upper bound on `w`, `emPoly_wUp`). So the step truncates `e^x - 1` strictly (`emPolyStep_trunc`, `emExpStep_trunc`); on the exp path it truncates `|T - 2^-ie|` and the scaling by the word keeps that (`truncOK_scaleZ`, a normal result of either scaling sign).

The accurate paths are `cr`'s three with `atan`'s truncating output (`Mathri.Atan.arcOutZ`) in place of the rounding one, and the sign bit for `x < 0` (`expm1_accurate_in`, `expm1_accurate_neg_in`, `expm1_accurate_small_in`; `IN/LinAcc.lean`, `IN/AccPath.lean`). `expm1_accurate_small_in` first compares the word of `x` with the `138` inputs the axiom lists and returns the listed end toward zero for them.

The axiom `Mathri.TMD.expm1_in_tmd` ([`Mathri/Expm1/F64/IN/TMD.lean`](../Mathri/Expm1/F64/IN/TMD.lean)): for every finite `x` with `|x| ≥ 2^-54` and `-0x1.2b708872320e2p5 < x < 1024·log 2` and not listed, no binary64 lies within 2<sup>-118</sup>·|e<sup>x</sup> - 1| of `e^x - 1`; `e^x - 1` is irrational at every `x ≠ 0`, so no input is exact. `138` inputs come closer, all with `|x| < 2^-37`, where `x + x²/2` lies on or next to a binary64 (the closest at 2<sup>-150.4</sup>·|e<sup>x</sup> - 1|, `x = ±0x1.7fffffffffffdp-49`); the axiom gives for each the two adjacent binary64 numbers `e^x - 1` lies strictly between. [`tools/tmd_expm1.c`](../tools/tmd_expm1.c) `in` recomputes `expm1.wc` of both signs with MPFR, the `2^20` words around `±2^-54`, `±2^-53`, `±2^-52.5`, `-53·log 2`, the lower end and `1024·log 2`, and the brackets of the listed inputs: of 14922340 inputs the closest of the others is `0x1.4ffffffffedap-38`, at 2<sup>-117.993</sup>·|e<sup>x</sup> - 1| (about 12 seconds on 2 threads).

## Without FMA

The FMA-free `p9` (`Mathri.Expm1.F64.P9.Gen.noFma`) composes the FMA-free `p0` and `mathri_exp_p1`'s FMA-free program, by the same theorem. The FMA-free programs of `p0` and `cr` (`noFma` in `P0/Gen.lean` and `CR/Gen.lean`) replace the kernel by `efnKer64` (`mathri_exp_p0`'s FMA-free kernel), Estrin's scheme by plain products (`emEstNIR`, the same `3·2^-55`), and `x·hx - x2h` by Dekker's product (`dkLoIR`); the accurate paths are integer programs and are the same. They are proved by the same theorems with these parts (`em64nFn_spec`, `em64nCRFn_spec`).

## Tests

Against CORE-MATH's `cr_expm1` in the same mode, with MPFR on any disagreement, on the C the printer writes (a scratch harness): every input of `expm1.wc` and its negation (247182) and `10^8` random inputs (log-uniform magnitudes from `2^-60` to `2^9`, and the words around each threshold), in round-to-nearest, down, up and toward zero.

- `cr`, with FMA and without: 0 results other than `RN(e^x - 1)` in each mode (the guard runs round-to-nearest). Its flags in round-to-nearest agree with CORE-MATH's but at `x = 2^-1022`, where the tiny path raises an underflow Annex F allows (the flag helper's undeserved underflow on the least normal).
- `p0`, with FMA and without: 0 results outside the two neighbours of `e^x - 1`; on an MPFR sample of 91571 inputs at most 0.5003 ulp.
- `_in`, with FMA and without: `lo` is CORE-MATH's round-down result and `hi` its round-up result, and the end toward zero its round-toward-zero result, on `expm1.wc` of both signs, the listed inputs, the edges (64 words on each side of each threshold, the integers and half-integers from -60 to 710, the powers of two) and `10^8` random inputs (value-uniform on `[-40, 710]`, uniform on the polynomial range, random words, log-uniform from `2^-60`): 0 differences in 100256848 inputs; the SPMD versions agree with the scalar function.
- The SPMD versions (`_x2`, `_x4`, `_x8`) of all four programs agree with the scalar function bit for bit on the same inputs, shuffled across the lanes: 0 mismatches.
