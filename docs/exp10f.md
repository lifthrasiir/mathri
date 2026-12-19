# `mathri_exp10f_*`: binary32 base-10 exponential

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. `_cr` uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `__exp10f` | 41.9 / 5.0 | 41.9 / 5.0 | 41.9 / 5.0 | 41.8 / 5.0 |
| `mathri_exp10f_cr` | 41.3 / 6.0<br>(53.4 / 6.5) | 41.3 / 6.0<br>(53.4 / 6.6) | 41.3 / 6.0<br>(53.4 / 6.5) | 41.3 / 6.0<br>(53.4 / 6.5) |
| `mathri_exp10f_cr_x4` | 51.9 / 4.6<br>(61.8 / 5.5) | 51.8 / 4.6<br>(61.8 / 5.4) | 51.8 / 4.6<br>(61.8 / 5.4) | 51.8 / 4.6<br>(61.8 / 5.4) |
| `mathri_exp10f_cr_x8` | 77.1 / 4.6<br>(91.9 / 5.3) | 77.5 / 4.6<br>(91.8 / 5.3) | 77.5 / 4.6<br>(92.3 / 5.3) | 77.0 / 4.6<br>(92.3 / 5.3) |
| `mathri_exp10f_cr_x16` | 98.3 / 4.5<br>(114 / 5.5) | 98.5 / 4.5<br>(115 / 5.5) | 98.2 / 4.5<br>(115 / 5.5) | 97.9 / 4.5<br>(114 / 5.5) |

## Programs

The `p0` programs (`Mathri.Exp10.F32.P0.Gen`) evaluate `10^x` as `2^(x·log2 10)` in binary64 and round once to binary32 (`Mathri/Exp10/F32/Fn.lean`): the binary32 `exp`'s programs ([expf.md](expf.md#programs)) with `log2 10` in place of `1/log 2`, and the binary32 `exp2`'s core ([exp2f.md](exp2f.md)) with its table and coefficients:

    t  = x·IH                                         exact: IH has 29 significant bits
    s  = t + 1.5·2^46;  k = round(64t)                s - 1.5·2^46 = k/64
    r  = (t - (s - 1.5·2^46)) + x·IL                  the first term exact, |r| ≤ 1/63
    te = T[k mod 64]·2^⌊k/64⌋;  y = te + te·q(r)      the core of exp2f

`IH + IL` is log2 10: `IH = 0x1.a934f09p1` rounded to 27 fractional bits, `IL` the binary64 value nearest to the rest, so `IH + IL` is within 2<sup>-80</sup> of log2 10. Both come from [`tools/synth_exp10f.py`](../tools/synth_exp10f.py) and are checked by the kernel against both ends of the 128-bit enclosures of log 10 and log 2 (`E10RedInst` in `Mathri/Exp10/F32/Red.lean`; `log 10` is `3·log 2 + log(5/4)` from FloatLib's series, `Mathri.Exp10.ln10_mem`). With `|x| ≤ 46`, `r` is within 2<sup>-56</sup> of `x·log2 10 - k/64` in every rounding mode (`e10RedM`), and the core's bound gives `|y - 10^x| ≤ 2^-45·10^x` in any mode (`e10KerFmaM_spec`, `e10KerM_spec`).

The ends of the range are irrational, and the program tests `x` against the binary32 values around them: `x ≥ 0x1.344136p5` (the least binary32 above 128·log10 2) and `+∞` give `+∞`; `x ≤ -0x1.693c6cp5` (the greatest binary32 below −150·log10 2) and `-∞` give `+0`; NaN gives NaN.

So the program is faithful with no axiom, in every rounding mode and with no mode switch: the last rounding is `Mathri.F32.rndBIR`, as in `mathri_expf_p0` ([expf.md](expf.md#directed-rounding-modes)). They serve no name of their own: `mathri_exp10f_cr`, with its fast path, is faster in every mode, with FMA and without, so `mathri_exp10f_p0` … `_p6` and their SPMD versions run `cr`, and `p7` and above run the programs of [`p7` and `p16`](#p7-and-p16) (`Mathri.Registry.exp10f`). With FMA the core runs `exp2f_p0`'s FMA steps (theorems `Mathri.Exp10.F32.P0.Gen.certified` and `.any`); the FMA-free variant runs the core of `exp2f`'s other programs (`.noFma`, `.noFma_any`), each proved on its own. The exhaustive test (every word, in round-to-nearest, down, up and toward zero) finds at most 0.5000 ulp, against the exact `10^x`: the result is always one of the two binary32 values around it.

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

## Correct rounding

`mathri_exp10f_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_expf_cr` ([expf.md](expf.md#correct-rounding), [cellpoly.md](cellpoly.md)): a polynomial fitted so that the binary64 result lies in the rounding cell of `10^x` (on the 25-bit grid `Mathri.F32.g25`), which rounds as `10^x` does in every mode. It is generated by `mathri-cellpoly exp10f --deg 5` ([`tools/cellpoly/src/funcs/exp10.rs`](../tools/cellpoly/src/funcs/exp10.rs); its program, [`tools/cellpoly/generated/exp10f.c`](../tools/cellpoly/generated/exp10f.c)), and the Lean module by [`tools/gen_exp10f_cr.py`](../tools/gen_exp10f_cr.py):

    |x| < 2^-27:                 (float)(1 + x)
    x ≥ 0x1.344136p5, x ≤ -0x1.693c6cp5:  (float)2^200, (float)2^-200 in the caller's mode
    x listed:                    (float)z, z in the cell of 10^x     one input and the integers 1 … 10
    otherwise:                   the reduction above in the caller's mode,
                                 y = te + te·q, q = r·(C1 + … + C5·r^4)

The integers `1 … 10`, where `10^x` is a binary32, are among the listed inputs, with `z = 10^x` exactly, so the result is exact and raises no flag. The one other listed input is `0x417d7f60` (x ≈ 15.84), where the kernel's result lands exactly on a binary32 midpoint in round-to-nearest: ties-to-even happens to round it right, but `Mathri.Exp.efCPInM` accepts only results inside the cell, so the generator lists it with `z` the centre of its cell. The other 47 inputs the axiom lists are hard inputs, whose kernel results in each mode are evaluated by the kernel. The reduction and the table are those of `mathri_exp10f_p0`; only the five coefficients are new.

It rests on the axiom `Mathri.TMD.exp10f_cell` ([`Mathri/Exp10/F32/CR/TMD.lean`](../Mathri/Exp10/F32/CR/TMD.lean)): every binary32 `x` with `-150·log10 2 < x < 128·log10 2`, `|x| ≥ 2^-27` and none of the integers `1 … 10` has `10^x ± 2^-49·10^x` inside one cell of the 25-bit grid, but the 48 it lists with the cell of `10^x`, as [`tools/tmd_exp10f.c`](../tools/tmd_exp10f.c) `cell 1 49` decided with MPFR (35 minutes on 10 threads). Below `2^-27`, `1 + x` rounds like `10^x` in every mode (`e10CP_tiny`, `Mathri/Exp10/F32/CR/Tiny.lean`).

`Mathri.Exp10.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's six rounding modes and `Gen.cr` keeps the family's promise in round-to-nearest. The modules, under [`Mathri/Exp10/F32/CR/`](../Mathri/Exp10/F32/CR): `Fn` (the program and its model), `Tiny`, `Spec` (`|y - 10^x| ≤ 6·2^-52·10^x < 2^-49·10^x` away from the listed inputs; the listed inputs are exceptions, the exact integers, or evaluated in each mode by `float_decide`), and `Gen`. The program has no FMA, so it serves both ladders.

The emitted program tests one range first: for `2^-27 ≤ |x| < 0x1.344136p5` (`(ux & 0x7fffffff) - 0x32000000 < 0x101a209b`, one unsigned comparison) it runs the kernel and returns `(float)y`, or the exception's `z` by a select, and only the other inputs take the tests above. With FMA the core runs `tr = te·r; y = fma(tr, h, te)`, with `h` by Horner's scheme with FMA (`e2CoreCPFmaIR` in `Mathri/Exp2/F32/CR/CoreFma.lean`), within the same `6·2^-52·10^x` as the core without FMA; the inputs to evaluate are those whose result the new core could round differently, which `Mathri.Exp10.F32.CR.GenFma` (written by `tools/gen_exp10f_cr.py --fma`) lists and checks again. The programs are `Mathri.Exp10.F32.CR.GenFma.cr` (with FMA) and `Mathri.Exp10.F32.CR.NoFma.cr` (without; the kernel above with the fast path), both in `Mathri.Registry.crModes32` and `crModes32NoFma` for the directed modes. They are faster than `mathri_exp10f_p0` in every mode, which therefore serves no name: `mathri_exp10f_p0` runs `cr`.
