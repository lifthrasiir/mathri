# `mathri_exp10f_*`: binary32 base-10 exponential

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). `_cr` and `_in` have an FMA core with FMA and run the core without FMA in the FMA-free build ([Correct rounding](#correct-rounding)), hence the two timings.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `__exp10f` | 41.8 / 5.0 | 41.9 / 5.0 | 41.9 / 5.0 | 41.9 / 5.0 |
| glibc `exp10f` | 38.8 / 5.0 | 38.1 / 5.0 | 35.9 / 5.0 | 38.0 / 5.0 |
| CORE-MATH `exp10f` | 41.9 / 8.4 | 41.9 / 8.6 | 41.9 / 8.8 | 41.9 / 8.8 |
| `mathri_exp10f_cr` | 35.3 / 5.1<br>(53.4 / 6.5) | 41.6 / 7.0<br>(53.4 / 7.0) | 41.6 / 7.0<br>(53.4 / 7.0) | 41.6 / 7.0<br>(53.4 / 7.0) |
| `mathri_exp10f_cr_x4` | 43.5 / 3.5<br>(61.8 / 5.4) | 51.8 / 4.6<br>(61.8 / 5.4) | 51.8 / 4.6<br>(61.8 / 5.4) | 51.8 / 4.6<br>(62.0 / 5.4) |
| `mathri_exp10f_cr_x8` | 65.9 / 3.4<br>(91.8 / 5.3) | 78.1 / 4.6<br>(91.8 / 5.3) | 78.0 / 4.6<br>(91.8 / 5.3) | 77.8 / 4.6<br>(91.8 / 5.3) |
| `mathri_exp10f_cr_x16` | 86.7 / 3.6<br>(114 / 5.4) | 98.4 / 4.5<br>(116 / 5.2) | 97.8 / 4.5<br>(116 / 5.2) | 97.8 / 4.5<br>(116 / 5.2) |
| `mathri_exp10f_p20` | 20.3 / 4.0<br>(23.0 / 4.0) | 41.0 / 8.0<br>(53.8 / 9.0) | 41.0 / 8.1<br>(54.0 / 9.0) | 41.0 / 8.1<br>(53.5 / 9.0) |
| `mathri_exp10f_p20_x4` | 13.2 / 1.3<br>(15.6 / 1.3) | 53.3 / 5.2<br>(62.6 / 6.0) | 53.1 / 5.2<br>(62.6 / 6.0) | 53.5 / 5.2<br>(62.6 / 6.0) |
| `mathri_exp10f_p20_x8` | 38.8 / 1.8<br>(40.6 / 1.8) | 95.0 / 5.5<br>(109 / 6.6) | 95.1 / 5.4<br>(109 / 6.6) | 95.0 / 5.4<br>(109 / 6.6) |
| `mathri_exp10f_p20_x16` | 36.2 / 1.2<br>(49.1 / 1.4) | 121 / 5.4<br>(137 / 6.4) | 120 / 5.4<br>(137 / 6.4) | 120 / 5.5<br>(138 / 6.5) |
| `mathri_exp10f_in` | 56.1 / 7.3<br>(67.2 / 8.1) | 56.1 / 7.3<br>(67.5 / 8.2) | 56.1 / 7.3<br>(67.3 / 8.2) | 56.1 / 7.3<br>(67.4 / 8.2) |
| `mathri_exp10f_in_x4` | 61.6 / 5.7<br>(72.0 / 6.7) | 61.6 / 5.7<br>(71.6 / 6.7) | 61.6 / 5.6<br>(72.3 / 6.8) | 61.6 / 5.6<br>(71.9 / 6.7) |
| `mathri_exp10f_in_x8` | 89.6 / 5.8<br>(102 / 6.5) | 90.3 / 5.7<br>(104 / 6.5) | 90.2 / 5.7<br>(103 / 6.6) | 89.7 / 5.8<br>(103 / 6.6) |
| `mathri_exp10f_in_x16` | 121 / 6.0<br>(133 / 6.8) | 121 / 6.0<br>(133 / 6.9) | 121 / 6.0<br>(133 / 6.8) | 120 / 6.1<br>(132 / 6.8) |

## Programs

The `p0` programs (`Mathri.Exp10.F32.P0.Gen`) evaluate `10^x` as `2^(x·log2 10)` in binary64 and round once to binary32 (`Mathri/Exp10/F32/Fn.lean`): the binary32 `exp`'s programs ([expf.md](expf.md#programs)) with `log2 10` in place of `1/log 2`, and the binary32 `exp2`'s core ([exp2f.md](exp2f.md)) with its table and coefficients:

    t  = x·IH                                         exact: IH has 29 significant bits
    s  = t + 1.5·2^46;  k = round(64t)                s - 1.5·2^46 = k/64
    r  = (t - (s - 1.5·2^46)) + x·IL                  the first term exact, |r| ≤ 1/63
    te = T[k mod 64]·2^⌊k/64⌋;  y = te + te·q(r)      the core of exp2f

`IH + IL` is log2 10: `IH = 0x1.a934f09p1` rounded to 27 fractional bits, `IL` the binary64 value nearest to the rest, so `IH + IL` is within 2<sup>-80</sup> of log2 10. Both come from [`tools/synth_exp10f.py`](../tools/synth_exp10f.py) and are checked by the kernel against both ends of the 128-bit enclosures of log 10 and log 2 (`E10RedInst` in `Mathri/Exp10/F32/Red.lean`; `log 10` is `3·log 2 + log(5/4)` from FloatLib's series, `Mathri.Exp10.ln10_mem`). With `|x| ≤ 46`, `r` is within 2<sup>-56</sup> of `x·log2 10 - k/64` in every rounding mode (`e10RedM`), and the core's bound gives `|y - 10^x| ≤ 2^-45·10^x` in any mode (`e10KerFmaM_spec`, `e10KerM_spec`).

The ends of the range are irrational, and the program tests `x` against the binary32 values around them: `x ≥ 0x1.344136p5` (the least binary32 above 128·log10 2) and `+∞` give `+∞`; `x ≤ -0x1.693c6cp5` (the greatest binary32 below −150·log10 2) and `-∞` give `+0`; NaN gives NaN.

So the program is faithful with no axiom, in every rounding mode and with no mode switch: the last rounding is `Mathri.F32.rndBIR`, as in `mathri_expf_p0` ([expf.md](expf.md#directed-rounding-modes)). They serve no name of their own. With FMA `mathri_exp10f_p0` … `_p6` run the program [below](#p0-with-fma); without FMA `mathri_exp10f_cr`, with its fast path, is faster in every mode, so `mathri_exp10f_p0` … `_p5` and their SPMD versions run `cr`, and `p7` and above run the programs of [`p7` and `p16`](#p7-and-p16) (`Mathri.Registry.exp10f`). With FMA the core runs `exp2f_p0`'s FMA steps (theorems `Mathri.Exp10.F32.P0.Gen.certified` and `.any`); the FMA-free variant runs the core of `exp2f`'s other programs (`.noFma`, `.noFma_any`), each proved on its own. The exhaustive test (every word, in round-to-nearest, down, up and toward zero) finds at most 0.5000 ulp, against the exact `10^x`: the result is always one of the two binary32 values around it.

## `p0` with FMA

`mathri_exp10f_p0` with FMA is the kernel of the scalar `mathri_exp10f_cr` ([exptab.md](exptab.md)), its table of 2<sup>j/256</sup> and its reduction, with a quadratic in place of the quartic, for `|x| < 45.125` (`Mathri.FastM.tail2F` in [`Mathri/Exp2/F32/P0/Tail2.lean`](../Mathri/Exp2/F32/P0/Tail2.lean); `Mathri.Exp10.F32.P0.GenTab`):

    y = fma(te·r, fma(r, C2, C1), te)                  te = 2^(k/256),  C1 = log b,  C2 = (log b)²/2

It is within 2<sup>-26</sup> relatively, half of what a faithful rounding to binary32 allows, with no axiom in round-to-nearest. That one test passes every input whose result is not 0, and some beyond `+∞`: the conversion to binary32 rounds to a subnormal number, or to `+∞`, by itself (`Mathri.FastM.p0_rnd` in [`Mathri/Exp2/F32/P0/FastAll.lean`](../Mathri/Exp2/F32/P0/FastAll.lean)). The table index comes from `x + 2^-24`, so that no subnormal `x` reaches the FMA, where it would cost a hundred cycles or more on x86-64; the reduced argument is of `x` itself (`Mathri/Exp10/F32/NearTab.lean`). The inputs beyond, NaN and the infinities run the program of [Programs](#programs), in the SPMD versions as a call with vector code of its own. Outside round-to-nearest the name runs `mathri_exp10f_p0_dir`, as the other `_pN` do (`Mathri.Registry.exp10f_p0_any`). The [timings](#timings) above are older than it is. On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 120 runs, before and after:

| | x1 | x4 | x8 | x16 |
|---|---|---|---|---|
| `exp10f_p0` (before: `cr`), before | 11.08 / 2.12 | 13.56 / 1.16 | 18.47 / 0.98 | 25.36 / 0.93 |
| `exp10f_p0` (before: `cr`), now | 10.39 / 1.96 | 11.58 / 0.87 | 16.57 / 0.80 | 21.77 / 0.80 |

## `p7` and `p16`

`mathri_exp10f_p7` and `mathri_exp10f_p16` are `mathri_expf_p6` and `_p16` ([expf.md](expf.md#p6-and-p16-in-binary32)) with the constants of base 10 (`Mathri/Exp10/F32/PnFn.lean`), and `mathri_exp10f_p0` where `|x| ≥ 37.5`:

    t = fma(x, L2T, 1.5·2^23);  n = t - 1.5·2^23     L2T ≈ log2 10: n = round(x·log2 10)
    r = fma(n, -LG2H, x)                             exact; one term of log10 2
    p = fma(r, fma(r, fma(r, fma(r, c4, c3), c2), c1), 1)   p7: degree 4, Horner's scheme
    p = fma(r, fma(r, c2, c1), 1)                            p16: degree 2
    y = p·2^n                                        exact: a normal result

`r` is within `125·|LG2H - log10 2| < 1.8·10^-6` of `x - n·log10 2` (`e10pFastL_spec` in `Mathri/Exp10/F32/PnRed.lean`), which costs `1/240000` (about 70·2<sup>-24</sup>) relatively, and `|r| ≤ 0.15052`. Both kernels keep the constant term `1`, so `10^0 = 1` exactly, and are a relative minimax fit by [`tools/synth_exp10f_pn.py`](../tools/synth_exp10f_pn.py), which also writes their certificates (`Mathri/Exp10/F32/P7/Cert.lean`, `Mathri/Exp10/F32/P16/Cert.lean`): with the rounding of each step (`e10pKL_rel` in `Mathri/Exp10/F32/PnPoly.lean`, for coefficients up to 3), degree 4 is within 56.36·2<sup>-24</sup> of 10<sup>r</sup>, degree 2 within 39534·2<sup>-24</sup>. With the reduction, the fast paths are within 2<sup>7</sup> and 2<sup>16</sup> ulp of 10<sup>x</sup>: `p7` and `p16` (`Mathri.Exp10.e10pLFn_spec`; theorems `Mathri.Exp10.F32.P7.Gen.p7`, `Mathri.Exp10.F32.P16.Gen.p16`). The exhaustive test finds at most 104.5 and 27584.5 ulp in round-to-nearest, with the SPMD versions identical lane by lane.

Without FMA (`Mathri/Exp10/F32/NoFma/`; `Mathri.Exp10.F32.P6.NoFma.certified`, `Mathri.Exp10.F32.P16.NoFma.certified`) the reduction takes two terms of `log10 2` and Horner's scheme a rounded product and a rounded sum per step:

    t = x·L2T + 1.5·2^23;  n = t - 1.5·2^23          the product rounded: n may be one off
    r = (x - n·LG2H) - n·LG2L                        LG2H = 0x1.344p-2: n·LG2H and x - n·LG2H exact

`LG2H` has 11 significant bits, so `n·LG2H` is exact for `|n| ≤ 125` and `x - n·LG2H` too; `r` is within 2<sup>-26</sup> of `x - n·log10 2` (`e10pRedN_spec`), which costs 2<sup>-24</sup> relatively. The rounded kernel is bounded by `e10pKNL_rel`: degree 4 within 59.32·2<sup>-24</sup> of 10<sup>r</sup>, so the FMA-free degree-4 program is `p6` (`Mathri/Exp10/F32/P6/NoFma/Cert.lean`), degree 2 within 39534·2<sup>-24</sup> (`p16`). The exhaustive test finds at most 43.0 and 27527 ulp in round-to-nearest. The FMA-free ladder runs `cr` for `p0` … `p5`, `p6` for `p6` … `p15`.

Outside round-to-nearest all four run `mathri_exp10f_p0_dir` (`Mathri.Exp10.F32.P0.GenDir`, with FMA or without), with no rounding-mode guard (`MATHRI_RM_ALT`; `Mathri.Registry.exp10f_p7_any`, `exp10f_p16_any` in `altModes32`, `exp10f_p6nf_any`, `exp10f_p16nf_any` in `altModes32NoFma`). That program is `mathri_exp10f_cr` inside the family's ends, the shell of the `p0` programs (`Mathri.Exp2.e2FnGC` in `Mathri/Exp2/F32/AnyMode/CREnds.lean`), with one test in front for the inputs far from the ends:

    |x| < 37.5:    cr(x) in the caller's mode
    x finite:      x ≥ 0x1.344136p5 → +∞,  x < -0x1.693c6ap5 → +0,  otherwise cr(x)
    x non-finite:  +∞ → +∞, -∞ → +0, NaN → NaN

`cr`'s program is printed once, as a function of its own that both branches call.

`cr` alone cannot be the fallback: correctly rounded in a directed mode, it gives `MAX` for an overflow in round-down and toward zero and the least subnormal for an underflow in round-up, where the family promises `+∞` and `+0`. Between the thresholds `10^x` is at most `MAX`, so its rounding in any direction is finite and within one ulp (`Mathri.Exp2.isRound_err_ulp`), and the shell keeps `p0`'s promise in every mode (`Mathri.Exp10.e10Dir_spec`, theorems `Mathri.Exp10.F32.P0.GenDir.any` and `.noFma_any`), on `cr`'s axiom `Mathri.TMD.exp10f_cell`. It is faster than `mathri_exp10f_p0` in every directed mode.

## `p20` in binary32 (Schraudolph's trick)

`mathri_exp10f_p20` reads `10^x` off the word of a binary32 (Schraudolph's trick, `Mathri/Exp10/F32/P20/Fn.lean`): the word of a float is `2^23·(E + φ)`, and `2^(E - 127)·(1 + φ)` is within a few percent of `2^(E + φ - 127)`. Where `|x| < 37.5` it is

    t = fma(x, a, 1.5·2^23)             the word of t ends in N = round(x·a), a = RN(256·log2 10)
    y = ofBits((bits(t) << 15) + 0x3f7a8000)       the word N·2^15 + 0x3f7a8000: 2^(N/256 - 11/256) in the linear interpolation

and `mathri_exp10f_p0` elsewhere. There is no polynomial, no reduction and no scaling by a power of two. The word `N·2^15 + 0x3f7a8000` is within a factor `15/16 … 17/16` of `2^(x·log2 10)` whenever `|N/256 - x·log2 10| ≤ 1/128` (`Mathri.Real.sch_ratio` in `Mathri/Real/Schraudolph.lean`, the shift by `-11/256` centres the chord's error; `Mathri.Exp2.e2sWord_spec` reads it off the word), so `y` is within `2^20` ulp with no axiom (the largest error over all 2<sup>32</sup> words is about 2<sup>18.6</sup> ulp). Without FMA the sum is `RN(x·a) + 1.5·2^23` (the product error is far inside the slack), the same bound. Outside round-to-nearest the name returns `mathri_exp10f_p0_dir` (`altModes32`, theorem `exp10f_p20_any`).

## Correct rounding

With FMA, the scalar `mathri_exp10f_cr` runs a kernel on a larger table for `2^-8 ≤ |x| < 37.9` (but the inputs of at most four significant bits), in every rounding mode: [exptab.md](exptab.md), `Mathri.Exp10.F32.CR.GenTab`. For every other input, and in the SPMD versions, it runs the program of this section, which is also the certified `mathri_exp10f_cr_cp`. The [timings](#timings) above are older than the table.

`mathri_exp10f_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_expf_cr` ([expf.md](expf.md#correct-rounding), [cellpoly.md](cellpoly.md)): a polynomial fitted so that the binary64 result lies in the rounding cell of `10^x` (on the 25-bit grid `Mathri.F32.g25`), which rounds as `10^x` does in every mode. It is generated by `mathri-cellpoly exp10f --deg 5` ([`tools/cellpoly/src/funcs/exp10.rs`](../tools/cellpoly/src/funcs/exp10.rs); its program, [`tools/cellpoly/generated/exp10f.c`](../tools/cellpoly/generated/exp10f.c)), and the Lean module by [`tools/gen_exp10f_cr.py`](../tools/gen_exp10f_cr.py):

    |x| < 2^-27:                 (float)(1 + x)
    x ≥ 0x1.344136p5, x ≤ -0x1.693c6cp5:  (float)2^200, (float)2^-200 in the caller's mode
    x listed:                    (float)z, z in the cell of 10^x     one input and the integers 1 … 10
    otherwise:                   the reduction above in the caller's mode,
                                 y = te + te·q, q = r·(C1 + … + C5·r^4)

The integers `1 … 10`, where `10^x` is a binary32, are among the listed inputs, with `z = 10^x` exactly, so the result is exact and raises no flag. The one other listed input is `0x417d7f60` (x ≈ 15.84), where the kernel's result lands exactly on a binary32 midpoint in round-to-nearest: ties-to-even happens to round it right, but `Mathri.Exp.efCPInM` accepts only results inside the cell, so the generator lists it with `z` the centre of its cell. The other 47 inputs the axiom lists are hard inputs, whose kernel results in each mode are evaluated by the kernel. The reduction and the table are those of `mathri_exp10f_p0`; only the five coefficients are new.

It rests on the axiom `Mathri.TMD.exp10f_cell` ([`Mathri/Exp10/F32/CR/TMD.lean`](../Mathri/Exp10/F32/CR/TMD.lean)): every binary32 `x` with `-150·log10 2 < x < 128·log10 2`, `|x| ≥ 2^-27` and none of the integers `1 … 10` has `10^x ± 2^-49·10^x` inside one cell of the 25-bit grid, but the 48 it lists with the cell of `10^x`, as [`tools/tmd_exp10f.c`](../tools/tmd_exp10f.c) `cell 1 49` decided with MPFR (35 minutes on 10 threads). Below `2^-27`, `1 + x` rounds like `10^x` in every mode (`e10CP_tiny`, `Mathri/Exp10/F32/CR/Tiny.lean`).

`Mathri.Exp10.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's six rounding modes and `Gen.cr` keeps the family's promise in round-to-nearest. The modules, under [`Mathri/Exp10/F32/CR/`](../Mathri/Exp10/F32/CR): `Fn` (the program and its model), `Tiny`, `Spec` (`|y - 10^x| ≤ 6·2^-52·10^x < 2^-49·10^x` away from the listed inputs; the listed inputs are exceptions, the exact integers, or evaluated in each mode by `float_decide`), and `Gen`. This program has no FMA; the names run the two programs built on it below, with and without FMA.

The emitted program tests one range first: for `2^-27 ≤ |x| < 0x1.344136p5` (`(ux & 0x7fffffff) - 0x32000000 < 0x101a209b`, one unsigned comparison) it runs the kernel and returns `(float)y`, or the exception's `z` by a select, and only the other inputs take the tests above. With FMA the core runs `tr = te·r; y = fma(tr, h, te)`, with `h` by Horner's scheme with FMA (`e2CoreCPFmaIR` in `Mathri/Exp2/F32/CR/CoreFma.lean`), within the same `6·2^-52·10^x` as the core without FMA; the inputs to evaluate are those whose result the new core could round differently, which `Mathri.Exp10.F32.CR.GenFma` (written by `tools/gen_exp10f_cr.py --fma`) lists and checks again. The programs are `Mathri.Exp10.F32.CR.GenFma.cr` (with FMA) and `Mathri.Exp10.F32.CR.NoFma.cr` (without; the kernel above with the fast path), both in `Mathri.Registry.crModes32` and `crModes32NoFma` for the directed modes. They are faster than `mathri_exp10f_p0` in every mode, which therefore serves no name: `mathri_exp10f_p0` runs `cr`.

## Interval version

With FMA, for `-44.8125 < x < 38.5` and in round-to-nearest, `mathri_exp10f_in` runs the kernel of the scalar `cr` ([exptab.md](exptab.md)) and a binary32 neighbour test ([`Mathri/F32/NbrP.lean`](../Mathri/F32/NbrP.lean)):

    lo = (float)(y - w₁);  hi = (float)(y + w₂)        w = 2^i·(1 - 2^-23), 2^i half a binary32 unit of y
    [lo, hi]   if the word of hi is that of lo plus one

`w₁` takes the unit of `y·(1 - 2^-25)` and `w₂` that of `y·(1 + 2^-26)`, which differ only next to a power of two, and neither is less than `2^-150·(1 - 2^-23)`, for the subnormal results. So the test decides 10<sup>x</sup> down to `|x|` about `2^-46` on both sides of 1, and a branch gives the ends for a tiny `x`, below `2^-30`. The range is one test of `|x - c|`. Where the neighbour test cannot tell (about one input in 2<sup>23</sup>, and the exact values), it calls the program below, one lane at a time; for the inputs out of range it calls that program's vector code, and in the directed modes the program runs in place (`Mathri.FastM.fastInFn` in [`Mathri/Exp2/F32/IN/FastM.lean`](../Mathri/Exp2/F32/IN/FastM.lean); `Mathri.Exp10.F32.IN.GenTab`, theorem `spec` in every rounding mode, on the same axiom). As in [`p0`](#p0-with-fma), the table index comes from `x + 2^-24`. Without FMA it does the same with the kernel of the FMA-free `cr` (`Mathri.Exp10.F32.IN.NoFma`). On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 120 runs, before and after:

| | x1 | x4 | x8 | x16 |
|---|---|---|---|---|
| `exp10f_in`, before | 18.11 / 5.39 | 21.37 / 2.10 | 29.08 / 1.79 | 40.55 / 1.82 |
| `exp10f_in`, now | 16.18 / 5.58 | 18.78 / 2.18 | 23.58 / 1.45 | 30.36 / 1.27 |
| `exp10f_in` without FMA, before | 22.82 / 7.10 | 25.54 / 2.50 | 36.34 / 2.03 | 44.83 / 2.02 |
| `exp10f_in` without FMA, now | 22.47 / 7.63 | 24.21 / 2.72 | 29.88 / 1.79 | 37.83 / 1.49 |

The same on inputs of either sign with `log2 |x|` uniform from `-30` to the end of the range, where vectors mix large, small and tiny arguments:

| | x1 | x4 | x8 | x16 |
|---|---|---|---|---|
| `exp10f_in`, before | 17.82 / 5.56 | 21.06 / 2.52 | 29.95 / 2.01 | 42.16 / 1.89 |
| `exp10f_in`, now | 16.34 / 5.57 | 18.87 / 2.18 | 23.64 / 1.46 | 30.23 / 1.28 |
| `exp10f_in` without FMA, before | 20.47 / 6.49 | 23.48 / 2.63 | 31.43 / 2.14 | 42.46 / 2.07 |
| `exp10f_in` without FMA, now | 20.76 / 7.06 | 22.41 / 2.50 | 28.15 / 1.69 | 36.01 / 1.41 |

`mathri_exp10f_in` returns a strict enclosure `[lo, hi]` of `10^x` (`Exp10Spec32In`, theorems `Mathri.Exp10.F32.IN.Gen.spec` and, for the FMA-free variant, `Gen.specNoFma`, in every rounding mode) (`Mathri.F32.EnclX`: `lo = hi` exactly when `10^x` is a binary32, so `lo` and `hi` are its directed roundings): the kernel of `mathri_exp10f_cr` ([Correct rounding](#correct-rounding); with FMA that of `Mathri.Exp10.F32.CR.GenFma`) inside its own interval shell `Mathri.Exp10.e10fInFn` ([`Mathri/Exp10/F32/IN/Fn.lean`](../Mathri/Exp10/F32/IN/Fn.lean)):

    2^-27 ≤ |x| < 0x1.344136p5:   the body       (the fast test of mathri_exp10f_cr)
    |x| < 2^-27:                  [1, 1] at ±0, [1, 1 + 2^-23] for x > 0, [1 - 2^-24, 1] for x < 0
    x ≥ 0x1.344136p5:             [0x1.fffffep127, +∞]
    x < -0x1.66d3e6p5:            [+0, 2^-149]     (the binary32 values below -149·log10 2)
    ±∞, NaN:                      [+∞, +∞], [+0, +0], [NaN, NaN]
    body: x listed ? the ends of its binary64 z : the ends of the kernel's binary64 y

The ends of a binary64 are its rounding `c` to binary32 in the caller's mode and the neighbour of `c` on the side of the binary64 (`Mathri.F32.tail2FM`: one comparison and two selects; for a listed `z`, `tailFM`, which also gives `[c, c]` when `z = c`). They are those of `10^x` in every mode wherever the binary64 lies inside the cell of `10^x` on the 25-bit grid, which the axiom of `mathri_exp10f_cr`, `Mathri.TMD.exp10f_cell`, gives with its margin 2<sup>-49</sup>·10<sup>x</sup> on every input it does not list; the kernel is within 6·2<sup>-52</sup>·10<sup>x</sup>. The 48 inputs the axiom lists are listed with the midpoint of their cell, and the integers `1 … 10`, where `10^x` is a binary32, with `10^x` itself: 58 entries behind a perfect hash of 256 slots (`Mathri/Exp10/F32/IN/Data.lean`, written by `tools/gen_in_cells.py`, and checked in `Gen.lean`). The program has no rounding-mode guard (`Mathri.Registry.anyModesIn`, which lists the FMA-free variant too) and rests on no axiom but `exp10f_cell`. It was checked on all 2<sup>32</sup> inputs in the four rounding modes, with and without FMA (`tools/check_c.py`).

The modules, under [`Mathri/Exp10/F32/IN/`](../Mathri/Exp10/F32/IN): `Fn` (the program and its model), `Spec` (`e10fInFn_spec`: listed inputs by `Mathri.F32.tailM_enclX_cell` and `tailM_exact`, the others by `Mathri.F32.enclX2_of_margin`), `Data` (generated: the table and its hash), `Gen` (the checks of the table and the two certified programs). The shell's `tailFM` for listed inputs is `Mathri.F32.cpTailXFM` ([`Mathri/F32/CellInX.lean`](../Mathri/F32/CellInX.lean)).

