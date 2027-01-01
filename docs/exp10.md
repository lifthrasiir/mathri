# `mathri_exp10_*`: binary64 base-10 exponential

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#exp10"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/exp10.ryzen-9700x.svg" alt="exp10 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#exp10"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/exp10.apple-m4.svg" alt="exp10 on Apple M4" width="49%"></a>
</p>

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `exp10`: [`exp10_tmd`](../Mathri/Exp10/F64/CR/TMD.lean#L46)

## Programs

The inputs outside the fast path whose result is trivial, tiny and huge `x`, take a [second fast path](optimizing.md#inputs-of-every-magnitude) with no unpredictable branch, in front of the slow one (`Mathri/Exp10/F64/Quick.lean`, `QuickInst.lean`).

Both functions evaluate `10^x` as `2^(x·log2 10)` on one fast path (`Mathri/Exp10/F64/Fn.lean`), the binary64 `exp`'s ([exp.md](exp.md#programs)) with the constants of base 10. The kernel reduces `x` by multiples of `log10 2/4096` (Cody–Waite), then runs the binary64 `exp2`'s table product and the rest of its main path ([exp2.md](exp2.md)) on `x·log2 10`:

    s  = x·INV + 1.5·2^52;  k = s - 1.5·2^52           k = round(4096·x·log2 10), INV ≈ 4096·log2 10
    zh = fma(-k, L2H, x)                               exact
    z  = fma(-k, L2L, zh)                              z ≈ x - k·log10 2/4096, |z| ≤ 3.68·10^-5
    th + tl ≈ T0[i0]·T1[i1]                            exp2's tables, k = 4096·ie + 64·i0 + i1
    p  = C1 + z·(C2 + z·(C3 + z·C4))                   (10^z - 1)/z, Ci ≈ log^i 10/i!
    fl = fma(th·z, p, tl),  y = th + fl                ≈ 10^z·2^(i0/64 + i1/4096) = 2^(x·log2 10 - ie)

As in `exp`, `zh` is exact: `L2H` is a multiple of 2<sup>-66</sup>, and `x` one of 2<sup>-67</sup> unless `k = 0` (`e10_zh_grid`). Unlike `exp`'s, the polynomial has no exact leading coefficient, so `z·C1` is one more rounding inside `p`; the bound on `|z|` is 2.3 times smaller in `x` but the same in `z·log 10`. `INV`, `L2H`, `L2L` and the coefficients `C1 … C4` (the binary64 values nearest to `log^i 10/i!`) come from [`tools/gen/exp/synth_exp10.py`](../tools/gen/exp/synth_exp10.py), and the kernel checks them against both ends of the 128-bit enclosures of log 10 (`Mathri.Exp10.ln10_mem`, `3·log 2 + log(5/4)` from FloatLib's series) and log 2 (`E10Inst64` in `Mathri/Exp10/F64/Kernel.lean`). `th + fl` is within 44·2<sup>-69</sup> of 2<sup>x·log2 10 - ie</sup>, relatively (`e10Ker64_spec`, the error in `e10Main_real`, `Mathri/Exp10/F64/Err.lean`): the bound of `exp2`'s kernels, so the main paths of `exp2` apply unchanged.

The ends of the range are irrational, and the program tests `x` against the binary64 values around them: `x ≥ 0x1.34413509f79ffp8` (the least binary64 above 1024·log10 2) and `+∞` give `+∞`; `x ≤ -0x1.439b746e36b53p8` (the greatest binary64 at or below −1075·log10 2) and `-∞` give `+0`; `|x| < 2^-56` gives `1`; NaN gives NaN. The results below 2<sup>-1022</sup> (`x < -0x1.33a7146f72a42p8`, about −1022·log10 2) are rounded once onto the subnormal grid, as in `exp2`.

So `mathri_exp10_p0` is faithful with no axiom (theorem `Mathri.Exp10.F64.P0.Gen.certified`). Its error, measured on CORE-MATH's hard cases and 10<sup>8</sup> random inputs, is at most 1.0000 ulp, on subnormal results. Both functions need an FMA; see [Without FMA](#without-fma).

## `p0`, `p1` and `p4`

They are those of `exp` ([exp.md](exp.md#p0-p1-and-p4)) with the constants of base 10, on `|x| < 304` (certified in `Mathri/Exp10/F64/PnInst.lean`), and the faithful program of [Programs](#programs), in place, elsewhere. The first coefficient is `C1 = log 10`, so the low part of the reduction enters the linear term multiplied by it, `l = fma(z, C1, fma(-k, L', tr))` with `L' = C1·LG2L`. Without FMA `p0` and `p4` are the same programs with products and sums; `p1` stays [the one on 256 entries](#p1). None needs an axiom. The [timings](#timings) above are older than they are. On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 25 runs, before and after:

| | x1 | x2 | x4 | x8 |
|---|---|---|---|---|
| `exp10_p0`, before | 18.18 / 5.79 | 19.75 / 4.27 | 26.36 / 3.38 | 38.47 / 2.48 |
| `exp10_p0`, now | 12.43 / 4.00 | 15.82 / 2.44 | 20.86 / 1.98 | 25.93 / 1.63 |
| `exp10_p1`, before | 14.84 / 4.00 | 14.65 / 2.43 | 17.57 / 1.65 | 22.25 / 1.18 |
| `exp10_p1`, now | 11.56 / 4.02 | 12.93 / 2.28 | 14.77 / 1.71 | 22.34 / 1.27 |
| `exp10_p4` | 11.06 / 4.02 | 12.20 / 2.28 | 15.50 / 1.60 | 22.13 / 1.25 |
| `exp10_p0` without FMA, before | 17.00 / 6.00 | 18.76 / 4.24 | 22.87 / 2.71 | 35.11 / 2.21 |
| `exp10_p0` without FMA, now | 13.08 / 3.57 | 13.48 / 2.27 | 14.82 / 1.74 | 21.97 / 1.49 |
| `exp10_p4` without FMA | 11.09 / 3.14 | 11.12 / 1.80 | 12.06 / 1.32 | 16.06 / 0.97 |

## `p30`

The SPMD versions of `mathri_exp10_p30` … `_p48` run the table-free program of `exp` ([exp.md](exp.md#p30)) with the constants of base 10, on `|x| < 304` (`Mathri/Exp10/F64/P30/Gen.lean`), and scalar code [`p4`](#p0-p1-and-p4).

## `p1`

With FMA this program is replaced by the one [above](#p0-p1-and-p4) and serves no name; its FMA-free variant is the public `p1` there.

`mathri_exp10_p1` is `mathri_exp_p1` ([exp.md](exp.md)) with the constants of base 10 (`Mathri/Exp10/F64/P1/`), and `mathri_exp10_p0` where `|x| ≥ 304` (read off the word, which also excludes NaN and ±∞):

    s  = fma(x, INV, 1.5·2^52);  n = s - 1.5·2^52      n = round(256·x·log2 10)
    zh = fma(-n, L2H, x)                               exact: L2H a multiple of 2^-62
    z  = fma(-n, L2L, zh)                              z ≈ x - n·log10 2/256, |z| ≤ 5.88·10^-4
    t  = 2^k·T[j]                                      exp2_p1's table, n = 256·k + j
    q  = fma(z, fma(z, fma(z, C4, C3), C2), C1)        ≈ (10^z - 1)/z, Cᵢ those of p0
    y  = fma(t, z·q, t)

One table of 256 entries in place of `p0`'s two, and no double-word tail. `z` is within 2<sup>-64</sup> + 2<sup>-97</sup> of `zt = x - n·log10 2/256` (`e10P1_red`), `z·q` within 3·2<sup>-56</sup> of 10<sup>zt</sup> - 1 (`e10P1Fast_spec`: 2<sup>-60</sup> for the roundings, 45·2<sup>-60</sup> for the polynomial, 2<sup>-60</sup> for `z - zt`), and `exp2_p1`'s last step (`Mathri.Exp2.p1Fin`) gives 2 ulp: theorem `Mathri.Exp10.F64.P1.Gen.certified`, with no axiom. The test finds at most 1.32 ulp (on 2.2·10<sup>7</sup> inputs: random words, the range, the thresholds).

Without FMA (`Mathri/Exp10/F64/P1/NoFma/`, theorem `Mathri.Exp10.F64.P1.NoFma.certified`), the reduction splits `log10 2/256` with a 33-bit `L2H = N/2^42`, so `n·L2H` and `x - n·L2H` are exact, and `z = (x - n·L2H) - RN(n·L2L)` is within 2<sup>-64</sup> + 2<sup>-72</sup> of `zt` (`e10P1n_red`); the polynomial is Estrin's scheme without FMA, `p = z·C1 + z²·((C2 + z·C3) + z²·C4)` (`e10nEstrin_round`, within 2<sup>-60</sup>), and the last step `y = t + t·p` (`Mathri.Exp2.p1nFin`): 2 ulp again, 1.32 ulp measured.

Outside round-to-nearest both use the same paths as `p0` ([Directed rounding modes](#directed-rounding-modes)). A degree-3 program in the manner of `mathri_exp_p9` (one reduction term) would be about 12% faster in latency and no faster in throughput; it was not added. A degree-2 program was no faster still.

## `p49` (Schraudolph's trick)

`mathri_exp10_p49` is the binary64 form of the trick of [`mathri_exp2f_p20`](exp2f.md#p20-in-binary32-schraudolphs-trick) (`Mathri/Exp10/F64/P49/Fn.lean`): where `|x| < 304` (NaN and infinities fail the test)

    s = x·A + 1.5·2^52            a product and a sum, no FMA; the word of s ends in k = round(A·x)
    y = ofBits((bits(s) << 36) + 0x3fef500000000000)       2^(k/2^16 - 11/256) in the linear interpolation

and the faithful `mathri_exp10_p0` elsewhere. The word is within a factor `15/16 … 17/16` of `10^x` (the same chord argument as the binary32 `p20`, `Mathri.Exp2.e2sWord64_spec` in `Mathri/Exp2/F64/SchWord.lean`; `Mathri/Exp2/F64/SchRed.lean` reads `k` off `s`), so `y` is within 2<sup>49</sup> ulp with no axiom (the largest error found over the test inputs is 2<sup>47.5</sup> ulp). The FMA-free `p49NoFma` has the same fast path (it has no FMA) and the FMA-free `p0` as its slow path. Outside round-to-nearest the name runs the program of every mode of `mathri_exp10_p1` (`Mathri.Exp10.F64.AnyMode.Inst.p49`, `altModes64`), as `p1` does.

## Correct rounding

### The first stage

`mathri_exp10_cr` with FMA has two stages. The first, on `2^-54 ≤ |x| < 276`, is a short kernel in plain binary64 with a rounding test; on the 1% of the inputs where the test fails, and outside that range, the program calls the second stage out of line: the whole program `mathri_exp10_cr_dd` (a work version), described [below](#the-second-stage). The first stage ([`Mathri/Exp10/F64/CR/QuickFn.lean`](../Mathri/Exp10/F64/CR/QuickFn.lean), `Mathri.Exp10.quick10Fn`) is [`exp2`'s](exp2.md#the-first-stage), with the same table, on [`exp`'s reduction](exp.md#the-first-stage) with the constants of base 10 (`x - k·log10 2/512`):

    q = fma(r, fma(r², fma(r, D4, D3), fma(r, D2, D1)), tr)    (10^r - 1) + tr

The coefficients are above 2, so their roundings cost more: `t + t·q` is within `5.02·2^-63·t` of 10<sup>x</sup> (`quick10Q_round`; the largest error found is `3.81·2^-63`), and the test multiplies `d` by `1 + 21/2048`. The exact powers `10^n` pass it. No axiom (`quick10Fn_spec`). Timings on an x86 machine: [exp2.md](exp2.md#its-effect-on-x86).

### The second stage

`mathri_exp10_cr_dd` runs the fast path of [Programs](#programs) with `exp2`'s Ziv test, and otherwise, and for every subnormal result, an accurate path: `exp2`'s straight-line integer program after the binary64 `exp`'s reduction with the constant of base 10 (`Mathri/Exp10/F64/CR/`):

    A  = m·2^(E-967)                                    the significand and exponent of |x|, A < 2^117
    P  = ⌊A·I/2^128⌋,  I = ⌊2^148·log2 10⌋              ≈ |x·log2 10|·2^128
    Y  = 2^139 + P  or  2^139 - 2 - P                   ≈ (x·log2 10 + 2048)·2^128, from below

The program is `exp`'s `gRedEY` itself; only `I` changes. It has 150 bits where `exp`'s has 149, but `|x| < 2^9` keeps `A` below 2<sup>117</sup>, so `P` stays below `7·2^136` and `Y` below 2<sup>140</sup> (`gRedE10Y_spec`). `I` is checked against 256-bit enclosures of log 10 and log 2 (`AE10Inst`, `ln10_mem256`). `Y` lies at most 2 units below `(x·log2 10 + 2048)·2^128` (`ae10Red_spec`), which `exp2`'s accurate path allows (`a64AccY_spec`); `ie` stays in range, since the binary64 values with `x·log2 10 > -1075` are at least 2<sup>-45</sup> above it (`e10_lo_margin`).

It rests on `Mathri.TMD.exp10_tmd` in [`Mathri/Exp10/F64/CR/TMD.lean`](../Mathri/Exp10/F64/CR/TMD.lean): no binary64 `x` with `-1075 < x·log2 10 < 1024`, `|x| ≥ 2^-56` and `x ≠ 23` has `10^x` within 2<sup>-118</sup>·10<sup>x</sup> of a rounding boundary of round-to-nearest. The exact cases `10^n`, `1 ≤ n ≤ 22`, are binary64 numbers, half an ulp from the boundaries. `10^23` is a boundary itself: `5^23` has 54 bits, so `10^23` is the midpoint of two binary64 numbers. The axiom leaves `23` out, and the accurate path tests for it and returns `RN(10^11·10^12)`, the product of two binary64 numbers, which rounds the tie to even (`accE10` in `LinAcc.lean`). The test is on the accurate path only; the fast path is right wherever its rounding test passes. CORE-MATH's hard cases of `exp10` (`src/binary64/exp10/exp10.wc`, from Lefèvre's searches and BaCSeL's over every binade of the result) come no closer than 2<sup>-113.57</sup>·10<sup>x</sup> (`0x1.a83b1cf77989p-26`), and [`tools/tmd/tmd_exp10.c`](../tools/tmd/tmd_exp10.c) re-checks the list with MPFR, along with the inputs around the two crossings of tiny inputs with a midpoint and around both ends of the range.

`Mathri.Exp10.F64.CR.Gen.cr` proves it correctly rounded in round-to-nearest; `#print axioms` gives Lean's three and `Mathri.TMD.exp10_tmd`. At the integers `1 … 22` the result is exact but the fast path raises inexact.

## Interval version

With FMA and for `|x| < 304`, `mathri_exp10_in` runs the kernel of [`cr`'s first stage](#the-first-stage) and the neighbour test, as `mathri_exp_in` does ([exp.md](exp.md#interval-version); `Mathri/Exp10/F64/IN/Quick.lean`), and without FMA the same on the FMA-free first stage (`IN.NoFma.certified`). For a tiny `x` and for one past the overflow or the underflow, the ends are constants chosen by selects, as in `mathri_exp_in`. Where the test cannot tell it calls the interval version of the program with an accurate path, one lane at a time, under the same axiom as before, and out of range that program's vector code.

## Directed rounding modes

With FMA, in round-down, round-up and round-toward-zero, the public point programs run a program of the caller's mode for `2^-56 ≤ |x| < 300`. The window test doubles the input word modulo 2^64 to remove the sign and compares the offset from the lower bound to the width of the window (`Mathri.Registry.windows64`, `MATHRI_RM_WINDOW64` in c/prelude.h).

Which program depends on the accuracy. `p0` runs the faithful one. `p1` replaces its correction by a bias ([`Mathri/Exp2/F64/AnyMode/Bias.lean`](../Mathri/Exp2/F64/AnyMode/Bias.lean)): `fma(t, q - B, t)` with `B = 7·2^-57`, just above the error of `t + t·q`, rounds a value that is never above 10<sup>x</sup>, so that round-up cannot pass a power of two that 10<sup>x</sup> lies just below; within 2 ulp (`bias_of`). `p4` and `p30` run the kernel of `p1` in round-to-nearest, which stays within 16 ulp although the reduced argument is twice as long (`deg4_spec`, [`Mathri/Exp10/F64/AnyMode/Deg4.lean`](../Mathri/Exp10/F64/AnyMode/Deg4.lean)); their own polynomial, one degree lower, would not. `p49` runs Schraudolph's trick in every mode (`sch_spec`).

For `|x| < 2^-56` return 1. For finite `|x| ≥ 2048` return +∞ with overflow for positive inputs and +0 with underflow for negative inputs. The remaining inputs use the round-to-nearest program behind the mode switch. SPMD runs the fast path if all lanes are inside the window, otherwise each lane takes its own scalar path. [The selection proof](../Mathri/Exp2/F64/AnyMode/Window.lean) reuses the fast kernel's bound and the proofs for the two ends.

The fast kernel ([`Mathri/Exp10/F64/AnyMode/`](../Mathri/Exp10/F64/AnyMode/)) is [`exp`'s](exp.md#directed-rounding-modes) with `log10 2` for `log 2`:

    s  = fma(x, LG, SH);  k = s - SH                   LG ≈ log2 10: k = n/512, |x/log10 2 - n/512| ≤ 1/511
    z  = fma(k, -L10L, fma(k, -L10H, x))               L10H: log10 2 to 32 bits
    t, tr                                              2^(n/512) ≈ t·(1 + tr), from the word of s
    q  = fma(z², fma(z², fma(z, C5, C4), fma(z, C3, C2)), fma(z, C1, tr))     Cᵢ ≈ (log 10)^i/i!
    y  = fma(t, q, t);  d = t - y;  e = fma(t, q, d);  result fma(2, e, y)

Without FMA, as `exp`'s. `|z| ≤ 1/1698`, `z` within 2<sup>-60</sup> of `x - n·log10 2/512`, `q` within 3·2<sup>-60</sup> of `10^z - 1 + tr`, and `V = t + t·q` within 53·2<sup>-60</sup> of 10<sup>x</sup> (`e10TQ_spec`), which `Mathri.F64.fixR_faithful` turns into a faithful result (`e10Any_spec`, `e10nAny_spec`).

Without FMA, outside round-to-nearest, everything runs in the caller's mode ([`Mathri/Exp10/F64/AnyMode/NoFma/`](../Mathri/Exp10/F64/AnyMode/NoFma/)). Every `pN` runs the program above for `2^-56 ≤ |x| < 256`. This range spans exactly 64 binades, so a shift and subtraction leave one power-of-two comparison. For `|x| < 2^-56`, returning 1 stays within one ulp. For finite `|x| ≥ 2048`, the result is zero on the negative side and positive infinity on the positive side. The code raises the corresponding underflow or overflow flag. The remaining inputs use the accurate path of `cr`. [The common wrapper](../Mathri/Exp2/F64/AnyMode/NoFma/Wide.lean) needs no hard-case axiom. `cr` first tries its rounding test on the FMA-free kernel of the mode, within 27·2<sup>-66</sup> relatively, on `|x| < 307`. `_in` has the two-ended test on that kernel for `2^-56 ≤ |x| < 256` and the exact cases and integer accurate path elsewhere, on `exp10_in_tmd`.

In round-down, round-up and round-toward-zero, `mathri_exp10_cr` takes the end of `mathri_exp10_in` that the mode selects (entry `exp10` of `Mathri.Registry.dirs64`), as the binary64 `exp` does ([exp.md](exp.md#directed-rounding-modes)); without FMA it takes the FMA-free interval version, in the caller's mode. `mathri_exp10_in` ([`Mathri/Exp10/F64/IN/`](../Mathri/Exp10/F64/IN)) promises a strict enclosure of `10^x` (`Exp10Spec64In`, `Mathri.F64.EnclX`; theorems `Mathri.Exp10.F64.IN.Gen.certified` and `.inNoFma`, each proved on its own). It is `mathri_exp2_in`'s shell and main path on `x·log2 10` (`Fn.lean`), around `mathri_exp10_cr`'s kernel, with one change in front:

    x an exact integer in 1 … 22:  [10^x, 10^x]
    otherwise:  exp2_in's main path, its fast path from x·log2 10 ≥ -1021 up

So the integers `1 … 22`, where `10^x` is a binary64, give `[10^x, 10^x]` without a rounding and raise no flag (`exact_enclX` in `Spec.lean`), while non-integer inputs in `[1, 22]` stay on the fast path. A pre-filter `(ux << 16) == 0` (`isExactIR`) skips the range test and table load on nearly all inputs; when the low 48 bits are zero and `1 ≤ x ≤ 22`, `j = (ux - bits(1)) >> 48` indexes the 71-entry table `e10ExTab` holding the word of `10^n` at exact integers and the sign bit elsewhere (`exactSel_eq` in `Fn.lean`, checked by `decide`). A chain of 22 comparisons would keep its masks live in the SPMD versions, past a page of stack in `x8`. Unlike `exp`, it needs no tiny path: `e^x` comes close to the binary64 numbers next to `1` at `x = ±2^-k`, but `10^x = 1 + x·log 10 + …` has no such family, so the main path serves down to `2^-56`, and below it the shell's `endsF(1, x)` (`10^x - 1` has the sign of `x`). `10^23`, a midpoint, needs nothing here.

The accurate path is `mathri_exp2_in`'s, with its truncating output, on the reduction of `mathri_exp10_cr` (`exp10_accurate_in`, `AccIn.lean`). It rests on the axiom `Mathri.TMD.exp10_in_tmd` ([`Mathri/Exp10/F64/IN/TMD.lean`](../Mathri/Exp10/F64/IN/TMD.lean)): off the integers `1 … 22`, no binary64 lies within 2<sup>-118</sup>·10<sup>x</sup> of 10<sup>x</sup>, for `-1074 ≤ x·log2 10 < 1024` and `|x| ≥ 2^-56`. Three inputs come closer, `x0 = 0x1.d7d271ab4eeb4p-2` and `x0 ± 1`, at 2<sup>-118.45</sup>·10<sup>x</sup> below the binary64 above 10<sup>x</sup>. The axiom lists them with the binary64 below 10<sup>x</sup>, and the accurate path returns that enclosure for them before its call. [`tools/tmd/tmd_exp10.c`](../tools/tmd/tmd_exp10.c) `in` checks the axiom against CORE-MATH's `exp10.wc`, the integers, the crossings of 10<sup>x</sup> with `1 + 2^-52` and `1 - 2^-53`, and both ends: OK, the closest of the others at 2<sup>-113.48</sup>·10<sup>x</sup> (`-0x1.f28e0e25574a5p-32`), and the listed three inside their cells (about 1 minute on 2 threads).

The ends are strict: `[10^n, 10^n]` at the integers, `[1, 1]` at `±0`, `[+0, 2^-1074]` below `-1074·log10 2`, `[MAX, +∞]` from `1024·log10 2` up, and elsewhere 10<sup>x</sup> is no binary64 (`e10_ne`: by the axiom, or between the listed binary64 and the next one).

Tested before the shared wiring: the ends against CORE-MATH's `cr_exp10` in round-down, round-up and round-toward-zero (MPFR on a mismatch), on 10<sup>8</sup> random inputs, the edges and `exp10.wc`, the SPMD versions against the scalar function: no difference, with FMA and without.

With FMA, before that cold path, `mathri_exp10_cr` runs a fast path of its own in the caller's mode, with no change of mode, on `|x|` from 2<sup>-57</sup> up to 307 (read off the word; `Mathri.AltDir64`, entry `Mathri.Exp10.F64.AnyMode.Dir.altDir` of `Mathri.Registry.altDirs64`, `MATHRI_RM_ALTDIR64` in c/prelude.h). It is the round-to-nearest fast path ([`Mathri/Exp10/F64/CR/Any…`](../Mathri/Exp10/F64/CR/)) with every operation rounded in the caller's mode: the kernel gives `th + fl` within 27·th·2<sup>-66</sup> of 10<sup>x</sup>·2<sup>-ie</sup> (`a10Ker_spec`: `exp_cr`'s any-mode reduction with `exp10_cr`'s constants, `|z| ≤ 1/13590`, `a10Red_spec`; `fl = fma(th·z, p, tl)` with `p` of degree 3 in `z`), and the Ziv test rounds both `th + (fl - e)` and `th + (fl + e)`, `e = th·2^-61`, in the mode. Rounding is monotone, so when the two agree they are 10<sup>x</sup> rounded in the mode (`Mathri.Exp.acTest_spec`); otherwise the path returns NaN and the entry takes the cold path. The scaling by 2<sup>ie</sup> is on the word and exact, as the range keeps the result normal. On `[2^-57, 307)` the fast path raises no flag but inexact, so the flags are those of the cold path. Theorem `Mathri.Exp10.F64.CR.AnyInst.exp10AltDir` (field `anyMode`): NaN, or 10<sup>x</sup> rounded in the mode, for every finite `x` below 307. The SPMD versions run the same program on their lanes. It brings the scalar function in round-down, round-up and round-toward-zero from 178 / 178 cycles (latency / throughput, Apple M4, with FMA) to 54.4 / 12.5, against 57.1 / 12.6 in round-to-nearest in the same runs; `tools/check_c64.py` finds every result correctly rounded in each mode, hard cases and their neighbours included, and the flags unchanged.

The scalar program first tries there the shorter kernel of [`exp2`](exp2.md#directed-rounding-modes), on 512 steps, with the reduction of round-to-nearest's first stage in the caller's mode (`Mathri.Exp10.F64.AnyMode.QuickInst.quickDir`, [`Mathri/Exp/F64/AnyMode/QuickRed.lean`](../Mathri/Exp/F64/AnyMode/QuickRed.lean)), and the kernel above where its rounding test fails, on 2 to 3% of the inputs. The lanes keep the kernel above.

Outside that window the same program still needs no change of mode ([`Mathri/Exp2/F64/AnyMode/DirEnds.lean`](../Mathri/Exp2/F64/AnyMode/DirEnds.lean), `Mathri.Exp2.DirEnds.withFar`, for the three exponentials). One `fma(a, b, c)` in the caller's mode, its operands chosen with selects and not with branches, gives the result: `x·1 + 1` below 2<sup>-57</sup>, which no binary64 separates from 10<sup>x</sup> (`onePlus_exp`), and is `1` at `±0`; `w·w + 0` with `w = 2^1023` from 309 up and with `w = 2^-1022` from -324 down, the overflow and underflow of the mode with their flags. Between the window and these ends, and on infinities and NaN, it returns NaN and the cold path runs. So the C checks no range (`MATHRI_RM_ALTDIR64A`). On the Apple M4 the cold path of the inputs left, 1 in 180, is the FMA-free `_in` in the caller's mode: two changes of the mode and the interval version with FMA take twice as long there; on x86 they do not, and it stays as it was. Inputs of every magnitude are nearly all outside the window, on either side of it in no order, so a branch there would be mispredicted every other time.

Without FMA, for the directed modes of `mathri_exp10_cr`, [`QuickDir.lean`](../Mathri/Exp2/F64/AnyMode/NoFma/QuickDir.lean) selects the kernel on `2^-58 ≤ |x| < 307`. A shift drops the sign, then one unsigned range test covers both bounds. The scalar and SPMD programs share this test (`fastDir` in [`Dir.lean`](../Mathri/Exp10/F64/AnyMode/NoFma/Dir.lean)). For smaller nonzero magnitudes, adding the least normal binary64 with the sign of `x` to 1 rounds to the required neighbour or to 1 itself. For finite `x ≥ 309` or `x ≤ -324`, a product overflows or underflows in the caller's mode. The remaining inputs, including signed zero and nonfinite inputs, give the undecided word and take the cold path. The same test for an undecided result handles every lane.

## Without FMA

Without FMA, `mathri_exp10_cr` and `mathri_exp10_in` have a first stage in plain binary64 as with FMA (`Mathri/Exp10/F64/NoFma/QuickFn.lean`, as [`exp`'s](exp.md#without-fma)). On the machine of [`p0`, `p1` and `p4`](#p0-p1-and-p4), `cr` goes from 21.49 / 9.33 to 16.68 / 6.03 (x8: 44.55 / 3.38 to 34.75 / 3.01) and `in` from 24.77 / 11.65 to 16.56 / 8.44 (x8: 56.87 / 4.93 to 41.99 / 3.78).

The slow path of `p0`, `cr` and `in` is the double-double program. It is that with FMA with three changes to the kernel (`e10nKer64` in `Mathri/Exp10/F64/NoFma/Kernel.lean`), each proved again:

* The reduction splits `log10 2/4096` as `L2H + L2L` with a 30-bit `L2H = N/2^43`, so `kd·L2H` is exact (`|k| < 2^23`) and `zh = x - kd·L2H` is exact as with FMA; `z = zh - RN(kd·L2L)` is within 2<sup>-68</sup> + 2<sup>-72</sup> of `x - k·log10 2/4096` (`e10n_z` in `Red.lean`). The kernel checks `L2H + L2L` against the enclosures (`E10nRedInst`).
* The table product is `exp2`'s without FMA ([exp2.md](exp2.md#without-fma)), within 2<sup>-70</sup>.
* `fma(th·z, p, tl)` becomes `w = z·p; fl = th·w + (tl + tl·w)`: the low part is multiplied by `1 + w` as well, which keeps the error of the low part of the table out of the budget. `e10nMain_real` gives `44·2^-69` again.

The proofs of `p0` and `cr`, which take any kernel within that bound (`e10FG_spec`, `e10CRFG_spec`), then apply unchanged (`Mathri/Exp10/F64/NoFma.lean`, theorems `Mathri.Exp10.F64.P0.Gen.noFma` and `Mathri.Exp10.F64.CR.Gen.crNoFma`). The accurate path has no FMA. The largest error measured for `p0` without FMA is 1.0000 ulp, on subnormal results.

The all-mode interval kernel of `mathri_exp10_in` uses [`restIR`](../Mathri/Exp2/F64/AnyMode/NoFma/In.lean) outside the main range. For finite nonzero inputs, a wrapping subtraction selects `|x| < 2^-56` or `|x| ≥ 2048`. In the first range, the lower word is the word of 1 minus the sign bit of `x`. In the second it is MAX for positive inputs and +0 for negative inputs. Adding one to that word gives the upper end in all four cases. These are the same ends as in the integer program. Zero, infinities and NaNs still use that program, as do undecided tests.
