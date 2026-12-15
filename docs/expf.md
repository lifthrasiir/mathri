# `mathri_expf_*`: binary32 exponential

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `expf` | 35.6 / 4.5 | 35.6 / 5.0 | 35.7 / 5.0 | 35.6 / 5.0 |
| `mathri_expf_cr` | 55.4 / 11.0<br>(55.4 / 11.0) | 186 / 188<br>(186 / 188) | 188 / 189<br>(187 / 189) | 188 / 189<br>(188 / 190) |
| `mathri_expf_cr_x4` | 68.0 / 6.0<br>(68.0 / 6.0) | 231 / 60.3<br>(231 / 60.1) | 232 / 60.0<br>(232 / 60.2) | 233 / 59.6<br>(233 / 59.7) |
| `mathri_expf_cr_x8` | 96.0 / 5.6<br>(95.9 / 5.6) | 317 / 37.3<br>(316 / 37.4) | 317 / 37.3<br>(317 / 37.6) | 326 / 38.3<br>(325 / 38.3) |
| `mathri_expf_cr_x16` | 125 / 5.9<br>(126 / 6.0) | 460 / 28.1<br>(459 / 28.0) | 459 / 28.0<br>(459 / 28.0) | 471 / 28.4<br>(471 / 28.5) |
| `mathri_expf_p0` | 44.3 / 11.0<br>(54.9 / 11.1) | 55.3 / 12.0<br>(66.8 / 12.0) | 55.3 / 12.0<br>(66.8 / 12.0) | 55.2 / 12.0<br>(66.8 / 12.0) |
| `mathri_expf_p0_x4` | 56.0 / 5.4<br>(66.9 / 6.3) | 72.7 / 10.5<br>(84.0 / 11.4) | 72.4 / 10.5<br>(84.0 / 11.5) | 72.2 / 10.5<br>(84.0 / 11.5) |
| `mathri_expf_p0_x8` | 82.4 / 5.0<br>(96.2 / 5.8) | 114 / 9.8<br>(119 / 10.6) | 114 / 9.9<br>(119 / 10.5) | 113 / 9.9<br>(120 / 10.6) |
| `mathri_expf_p0_x16` | 108 / 5.2<br>(120 / 5.7) | 193 / 10.6<br>(206 / 10.7) | 192 / 10.6<br>(207 / 10.8) | 193 / 10.6<br>(207 / 11.0) |
| `mathri_expf_p1` | 33.7 / 5.0<br>(—) | 57.6 / 13.0<br>(—) | 58.3 / 13.0<br>(—) | 58.3 / 13.0<br>(—) |
| `mathri_expf_p1_x4` | 35.6 / 1.6<br>(—) | 73.4 / 10.5<br>(—) | 73.4 / 10.5<br>(—) | 73.6 / 10.6<br>(—) |
| `mathri_expf_p1_x8` | 57.7 / 2.0<br>(—) | 129 / 10.0<br>(—) | 129 / 10.1<br>(—) | 130 / 10.1<br>(—) |
| `mathri_expf_p1_x16` | 60.1 / 1.8<br>(—) | 198 / 9.7<br>(—) | 201 / 9.7<br>(—) | 202 / 9.7<br>(—) |
| `mathri_expf_in` | 76.5 / 13.0<br>(76.4 / 13.0) | 160 / 162<br>(160 / 162) | 160 / 162<br>(160 / 162) | 161 / 161<br>(160 / 161) |
| `mathri_expf_in_x4` | 84.8 / 9.8<br>(84.9 / 9.8) | 186 / 47.7<br>(185 / 47.3) | 185 / 47.7<br>(186 / 48.2) | 185 / 47.0<br>(186 / 47.9) |
| `mathri_expf_in_x8` | 128 / 9.2<br>(128 / 9.2) | 236 / 28.9<br>(237 / 28.8) | 235 / 28.8<br>(237 / 28.9) | 237 / 28.6<br>(236 / 28.9) |
| `mathri_expf_in_x16` | 161 / 8.6<br>(162 / 8.6) | 319 / 20.0<br>(318 / 20.0) | 318 / 20.0<br>(325 / 20.0) | 319 / 20.0<br>(320 / 20.0) |

Against `mathri_exp2f_*` the reduction costs two multiplications and an addition more; the two exceptions of `mathri_expf_cr` are nested selects in its vector versions.

## Programs

`mathri_expf_*` evaluate `e^x` as `2^(x/log 2)` in binary64 and round once to binary32 (`Mathri/Exp/F32/Fn.lean`). The reduction is new; the rest is the binary32 `exp2`'s core ([exp2f.md](exp2f.md), `e2CoreF`), with the same table and coefficients:

    t  = x·IH                                         exact: IH has 29 significant bits
    s  = t + 1.5·2^46;  k = round(64t)                s - 1.5·2^46 = k/64
    r  = (t - (s - 1.5·2^46)) + x·IL                  the first term exact, |r| ≤ 1/127
    te = T[k mod 64]·2^⌊k/64⌋;  y = te + te·q(r)      the core of exp2f

`IH + IL` is 1/log 2: `IH` rounded to 28 fractional bits, `IL` the binary64 value nearest to the rest, so `IH + IL` is within 2<sup>-80</sup> of 1/log 2. Both come from [`tools/synth_expf.py`](../tools/synth_expf.py) and are checked by the kernel against both ends of the 128-bit enclosure of log 2 (`EfRedInst` in `Mathri/Exp/F32/Red.lean`). With `|x| ≤ 105`, `r` is within 2<sup>-59</sup> of `x/log 2 - k/64` (`ef_red`), which moves the core's result by a factor within 1.4·2<sup>-59</sup> of 1, so `|y - e^x| ≤ 13·2^-55·e^x` (`efKer_spec`).

The ends of the range are irrational, and the program tests `x` against the binary32 values around them: `x ≥ 0x1.62e43p6` (the least binary32 above 128·log 2) and `+∞` give `+∞`; `x < -0x1.9fe368p6` (the binary32 values at or below −150·log 2) and `-∞` give `+0`; NaN gives NaN.

So the program is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_expf_cr` is that program with the hard cases of its TMD axiom as exceptions; it uses no FMA, so it is its own FMA-free program and gives the same bits on every target. `mathri_expf_p0` is that program with an FMA core and a last rounding for every rounding mode ([below](#directed-rounding-modes)).

## `p1` in binary32

`mathri_expf_p1` computes in binary32 with FMA where `|x| < 87`, and is `mathri_expf_p0` elsewhere (`Mathri/Exp/F32/P1/Fn.lean`):

    t = fma(x, IL2E, 1.5·2^23);  n = t - 1.5·2^23     n an integer near x/log 2, in the word of t
    r = fma(n, -LN2L, fma(n, -LN2H, x))              the inner fma exact; |r| ≤ 0.3466
    s = r·r                                          Estrin's scheme:
    p = fma(r, fma(s, fma(s, fma(r, c6, c5), fma(r, c4, c3)), fma(r, c2, 1)), 1)   ≈ e^r
    y = p·2^n                                        2^n from the word of t; exact: a normal result

`IL2E` is RN(1/log 2), `LN2H` RN(log 2) and `LN2L` the binary32 value nearest to the rest, so `LN2H + LN2L` is within 2<sup>-53</sup> of log 2. The coefficients are a relative least-squares fit by [`tools/synth_expf32.py`](../tools/synth_expf32.py), which also writes their certificate (`Mathri/Exp/F32/P1/Cert.lean`, `--estrin`): `p` is within 1.61·2<sup>-24</sup>·e<sup>r</sup> of e<sup>r</sup>, rounding included, by the error bound of Estrin's scheme that `mathri_exp2f_p1` uses ([exp2f.md](exp2f.md#p1-in-binary32); `Mathri.Exp.epE_rel`). The rounding of the outer fma and the error of `LN2H + LN2L` change e<sup>r</sup> by a factor within 0.347·2<sup>-24</sup> of 1, so the fast path is within 1.96 ulp of e<sup>x</sup>: `p1`. Horner's scheme was within 1.56·2<sup>-24</sup> but 5 cycles slower (38.7 → 33.8 in round-to-nearest on the M4). The exhaustive test finds at most 1.010 ulp (Horner's scheme: 0.889).

It uses FMA, and has no FMA-free variant yet: without `MATHRI_FMA` it is not compiled.

## Correct rounding

`mathri_expf_cr` rests on `Mathri.TMD.expf_tmd` in [`Mathri/Exp/F32/CR/TMD.lean`](../Mathri/Exp/F32/CR/TMD.lean): its 2 hard inputs and the margin `13·2^-55·e^x` around every other input in `(-150·log 2, 128·log 2)` were decided for all binary32 inputs with MPFR by [`tools/tmd_expf.c`](../tools/tmd_expf.c). The whole function was checked against MPFR on all 2<sup>32</sup> words, bit for bit.

The axiom is also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.expf_tmd_proved` in [`Mathri/Exp/F32/CR/TMDProof.lean`](../Mathri/Exp/F32/CR/TMDProof.lean) has the axiom's statement and rests on Lean's standard axioms alone, and `MathriTMD.expf_cr` restates `mathri_expf_cr` with it. The default build keeps the axiom, because the proof costs about 13 minutes of kernel time.

The proof is that of `exp2f` ([`exp2f.md`](exp2f.md#correct-rounding)), with one change. Each binade of `x` and sign, `x = m·2^(e-23)` with `2^23 ≤ |m| < 2^24` and `-25 ≤ e ≤ 6`, is one region where `e^x = e^(m0·h)·ρ^J`, `ρ = e^h`, `h = 2^(e-23)`, `J = m - m0`; `|x| < 2^-25` is done in closed form. Since `e^x` crosses up to 92 binades in one region, [`Mathri.LaneGeo.checkS`](../Mathri/F32/LaneScale.lean) renormalizes its block scalars (halving them and counting the exponent when they reach 2), and checks each lane against the grid of its own binade: the grid of `[1, 2)` relative to the block for every lane, and the grids of `[1/2, 1)` and `[2, 4)` only in a block whose scalars say that some lane may lie there. A lane may also straddle a power of two, where both ends round to it ([`Mathri/F32/ScaleReal.lean`](../Mathri/F32/ScaleReal.lean)). The constants `e^(n·2^-48)` are enclosed by the kernel from the Taylor series of `e^(2^-48)` and repeated squaring at 176 bits ([`Mathri/F32/ExpEnc.lean`](../Mathri/F32/ExpEnc.lean)). [`tools/gen_expf_cert.py`](../tools/gen_expf_cert.py) writes the 64 modules of [`Mathri/Exp/F32/CR/Cert/`](../Mathri/Exp/F32/CR/Cert), each 9–14 s and 4–5 GB; the only lanes excepted are the 2 hard cases.

## CellPoly

A candidate replacement of `mathri_expf_cr` after `mathri_exp2f_cr` ([exp2f.md](exp2f.md#correct-rounding), [cellpoly.md](cellpoly.md)): one binary64 program, no rounding-mode guard, correctly rounded in FloatLib's six rounding modes. Generated by `mathri-cellpoly expf --deg 5` ([`tools/cellpoly/src/funcs/exp.rs`](../tools/cellpoly/src/funcs/exp.rs)), stored as [`tools/cellpoly/generated/expf.c`](../tools/cellpoly/generated/expf.c):

    |x| < 2^-26:                 (float)(1 + x)
    x ≥ 0x1.62e43p6, x < -0x1.9fe368p6:  (float)2^200, (float)2^-200 in the caller's mode
    x listed:                    (float)z, z in the cell of e^x     10 exceptions
    otherwise:                   t = x·IH (exact), s = t + 1.5·2^46, k = s - 1.5·2^46,
                                 r = (t - k) + x·IL, all in the caller's mode;
                                 y = te + te·q, te = 2^(k/64), q = r·(C1 + … + C5·r^4)

The reduction and the table of `2^(j/64)` are those of `mathri_expf_p0` and `mathri_exp2f_cr` (`1/log 2 ≈ IH + IL`, `Mathri.Exp.F32.Inst.E`); only the five coefficients are new. The reduction rounds in the caller's mode, so `r` depends on it: the generator fits the cells of all six modes at once, from the `r` of each. A fit by the cells alone came out `6.6·2^-52` from `2^r - 1`, more than the proof allows, so the generator also bounds the polynomial to `1.5·2^-52` of `2^r - 1` (`CELLPOLY_EXP_DELTA`); the result is `2^-53.35` from it and fits every cell in every mode after two iterations, with an LP margin of 0.28 ulp. The ten exceptions lie in `[-2^-22, -2^-17)`, where `e^x ≈ 1 + x + x²/2` is close to the grid.

Checked against the reference table on all 2<sup>32</sup> words in round-to-nearest, down, up and toward zero (`tests/exhaustive_cellpoly.c`): 0 wrong in each mode.

Latency / throughput in ns on this machine (x86-64, MinGW gcc 15, `-O2 -march=native -frounding-math`, `x` uniform in `[-87, 88]`), the minimum of two alternating runs; the machine was shared, so only the ratios mean much:

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CellPoly `mathri_expf_cr` | 65.0 / 23.9* | 66.1 / 27.2* | 73.3 / 35.6 | 73.0 / 33.3 |
| current `mathri_expf_cr` | 73.9 / 21.2* | 242 / 241 | 218 / 235 | 231 / 227 |
| MinGW libm `expf` | 301 / 197 | 291 / 188* | 306 / 202 | 216 / 104 |

\* the two runs differ by more than 15%. Load made these about 5–10 times slower than an idle machine. Still, the CellPoly program costs the same in every mode, and it removes the mode switch of the current `_cr` in the directed modes (about 7× there). In round-to-nearest the two are within the noise.

### The axiom

`Mathri.TMD.expf_cell` ([`Mathri/Exp/F32/CR/CellPoly/TMD.lean`](../Mathri/Exp/F32/CR/CellPoly/TMD.lean)): every binary32 `x` in `(-150·log 2, 128·log 2)` with `|x| ≥ 2^-26` has `e^x ± 2^-49·e^x` inside one cell of the 25-bit grid, but the 77 it lists with the cell of `e^x`, as [`tools/tmd_expf.c`](../tools/tmd_expf.c) `cell 1 49` decided with MPFR. `e^x` is exact only at `x = 0`, below the range.

The axiom is also proved, in the optional target `MathriTMD`: `Mathri.TMD.expf_cell_proved` in [`Mathri/Exp/F32/CR/CellPoly/TMDProof.lean`](../Mathri/Exp/F32/CR/CellPoly/TMDProof.lean), restated with the function by `MathriTMD.expf_cr_cell`. The proof is that of `expf_tmd` with the check moved from the midpoints of the binary32 grid to every point of the 25-bit grid, as for `exp2f_cell` ([exp2f.md](exp2f.md#correct-rounding)): the same regions, one per binade of `x` and sign, run [`Mathri.LaneGeo.checkCellS`](../Mathri/F32/ScaleCell.lean), `checkS` with each lane checked against the points of the 25-bit grid of its own binade, with the margin `2^-49·e^x`. The only lanes excepted are inputs listed by the axiom, and each listed input is checked with no margin inside its listed cell (`Cert.near_ok`). [`Mathri/F32/ScaleCellReal.lean`](../Mathri/F32/ScaleCellReal.lean) turns a passing check into a statement about the cells of `g25`, `TMDNear` and `TMDProof` decode each word into its region, and `2^-26 ≤ |x| < 2^-25` is done in closed form. [`tools/gen_expf_cert.py`](../tools/gen_expf_cert.py) `cell` writes the 64 modules of [`Mathri/Exp/F32/CR/CellPoly/Cert/`](../Mathri/Exp/F32/CR/CellPoly/Cert), each 9–15 s and 3–5.5 GB, about 13 minutes in all.

### The proof

`Mathri.Exp.F32.CR.CellPoly.Gen.spec (m : Mode) : ExpSpec32RM m (fn.runM m)` in every mode, and `Gen.cr : CertifiedExpfCR` from it by `expSpec32CR_of_RM`; `#print axioms` gives Lean's three and `Mathri.TMD.expf_cell`. The modules, under [`Mathri/Exp/F32/CR/CellPoly/`](../Mathri/Exp/F32/CR/CellPoly):

- `Fn`: the program as MathriIR (`efCPIR`, the kernel `efKerIR` of `mathri_expf_p0`), its model `efCPF` and `efCPFn_runM`.
- `Err`: the kernel in mode `m` (`efRedM`, `e2CoreCP_spec`): `|r| ≤ 1/63`, `|r - (x/log 2 - k/64)| ≤ 2^-56`, and `y` within `2^-51` of the exact evaluation `Q` of the polynomial.
- `Poly`: `EfPolyOK`, the polynomial within `3·2^-52` of the Taylor series of `2^r` on `|r| ≤ 1/63` (`interval` in `Gen`), and with it `|Q - 2^(k/64+r)| ≤ 15·2^-54·2^(k/64+r)`.
- `Tiny`: `|x| < 2^-26`, where `1 + x` rounds like `e^x` in every mode.
- `Spec`: `|y - e^x| ≤ 6·2^-52·e^x < 2^-49·e^x`, so away from the listed inputs `y` lies in the axiom's cell; the listed inputs are exceptions (`efCPExcOK`) or run in each of the six modes by `float_decide` (`efCPHardEval`), whose result must round like the cell (`efCPInM`): in the cell or a neighbour that `m` rounds the same way, or exactly the binary32 that `m` selects (at 11 positive inputs, with `e^x` just below `1 + j·2^-23`, the kernel returns `1 + j·2^-23` exactly in round-to-nearest). Unlike `mathri_exp2f_cr` there is no rational check of the listed inputs, since `r` depends on the mode. Overflow, underflow and the special inputs as for `mathri_exp2f_cr`.
- `Gen` (written by [`tools/gen_expf_cr.py`](../tools/gen_expf_cr.py), which also replays the kernel exactly in each mode): the coefficients, the exceptions, the 67 inputs evaluated, and the checks.

## Interval version

`mathri_expf_in` returns a strict enclosure `[lo, hi]` of `e^x` (`ExpSpec32In`, theorem `Mathri.Exp.efInFn_spec`) (`Mathri.F32.EnclX`: `lo = hi` exactly when `e^x` is a binary32, so `lo` and `hi` are its directed roundings, which `mathri_expf_cr` returns in the directed rounding modes): the kernel of `mathri_expf_cr` inside the interval shell of `mathri_exp2f_in` ([exp2f.md](exp2f.md#interval-version)), with the thresholds `x ≥ 0x1.62e43p6` (`[0x1.fffffep127, +∞]`) and `x ≤ -0x1.9d1da0p6` (the binary32 values at or below `-149·log 2`: `[+0, 2^-149]`). Its strict axiom `Mathri.TMD.expf_in_tmd` ([`Mathri/Exp/F32/IN/TMD.lean`](../Mathri/Exp/F32/IN/TMD.lean), `tools/tmd_expf.c in`) lists 27 hard inputs, most of them just above `2^-24` in magnitude, where `e^x ≈ 1 + x` comes within the bound `13·2^-55·e^x` of a binary32. The only exact result is `e^0 = 1`, below the axiom's range, so every listed input is inexact.

The strict axiom is also proved, in `MathriTMD`: `Mathri.TMD.expf_in_tmd_proved` in [`Mathri/Exp/F32/IN/TMDProof.lean`](../Mathri/Exp/F32/IN/TMDProof.lean), restated with `mathri_expf_in` by `MathriTMD.expf_in`. The regions are those of `_cr` from `|x| ≥ 2^-24` up, written by `tools/gen_expf_cert.py in` ([`Mathri/Exp/F32/IN/Cert/`](../Mathri/Exp/F32/IN/Cert)), and checked against the binary32 numbers instead of the midpoints (`SCfg.pt`, as for `logf`): a lane that passes has no binary32 within its margin (`Mathri.F32.RegionS.farVal` in [`Mathri/F32/ScaleIn.lean`](../Mathri/F32/ScaleIn.lean)). The lanes flagged are exactly the 27 hard cases; each is checked with no margin to lie strictly between the two listed ends (`Mathri.LaneGeo.betweenS`), which are neighbours, so they enclose `e^x` strictly.

## Directed rounding modes

`mathri_expf_p0` and its SPMD versions have no rounding-mode guard: they are faithful in every rounding mode, with FMA (theorem `Mathri.Exp.F32.P0.Gen.any`, listed in `Mathri.Registry.anyModes32`) and without it (the FMA-free variant, theorem `Mathri.Exp.F32.P0.Gen.noFma_any`, listed in `Mathri.Registry.anyModes32NoFma`), in `Mathri/Exp/F32/P0/`. With FMA the core runs Horner's scheme one FMA per step and its last step as one FMA (`e2CoreFmaIR` in `Mathri/Exp2/F32/P0/Core.lean`, shared with `mathri_exp2f_p0`):

    q = r·fma(r, fma(r, fma(r, fma(r, C5, C4), C3), C2), C1)
    y = fma(te, q, te)

The FMA-free variant runs the core of `mathri_expf_cr`. The binary64 operations round in the caller's mode, and the proof bounds them in any mode (`Mathri/Exp/F32/AnyMode/`, `Mathri/Exp2/F32/AnyMode/`, and for the FMA steps `Mathri.F64.horner_fma` in [`Mathri/F64/Horner.lean`](../Mathri/F64/Horner.lean)): the core is within `2^-46·2^(k/64 + r)` of `2^(k/64 + r)` either way (`e2CoreFmaM_spec`, `e2CoreM_spec`), so `|y - e^x| ≤ 2^-45·e^x` (`efKerFmaM_spec`, `efKerM_spec`), against `13·2^-55·e^x` in round-to-nearest.

The last rounding, to binary32, is `Mathri.F32.rndBIR` ([`Mathri/F32/RndB.lean`](../Mathri/F32/RndB.lean)). It tells the mode by binary64 arithmetic, without reading a mode register: with `a = 1` behind an optimization barrier (`opq64`),

    a - 2^-60 < a + 2^-53

is false in round-to-nearest-even only (both sides round to 1; with ties away the right side is `1 + 2^-52`, upward the same, downward and toward zero the left side is `1 - 2^-53`). In round-to-nearest-even the rounding is the hardware's conversion, `RN` itself; in every other mode it is done on the words (`Mathri.F32.rndWF` in [`Mathri/F32/RndW.lean`](../Mathri/F32/RndW.lean)), the same in every mode and at least as close as round-to-nearest (`rndWF_spec`; `rndBF_spec` for both), with ties to even as round-to-nearest:

    A = |y| word;  E = A >> 52                     897: the exponent field of 2^-126
    E ≥ 897:  R = (A - 896·2^52 + 2^28 - 1 + ((A >> 29) & 1)) >> 29    a carry moves into the exponent field
    E < 897:  R = (m + 2^(s-1) - 1 + ((m >> s) & 1)) >> s,   m = A mod 2^52 + 2^52,  s = 926 - max(E, 863)

The SPMD versions skip the second line when no lane needs it. In the directed modes the results may differ from round-to-nearest's and from `mathri_expf_cr`, within 1 ulp. `tools/check_c.py` tests every input in round-up, round-down and round-toward-zero, the widest SPMD version against MPFR (`tests/exhaustive_sinf.c` under `MATHRI_TEST_RMODE`), the SPMD versions against the scalar function in those modes (`tests/rmode.c`), and the flags in round-to-nearest. On the M4, before the FMA core and the test of the mode (with the rounding on the words in every mode), the rounding cost about 2 ns of latency and 0.4 ns of throughput against the hardware's (the scalar function was 12.4 / 2.2 with the guard); in round-down the scalar function was 14.6 / 2.6, where the guard's mode switch cost 33.5 / 33.7.

`mathri_expf_p1` computes in binary32 arithmetic, whose error budget has no room for the directed modes. It has no mode switch either: outside round-to-nearest it returns `mathri_expf_p0` (`MATHRI_RM_ALT` in `c/internal.h`), which is faithful in every mode, so its promise holds in every mode (theorem `Mathri.Registry.expf_p1_any`, listed in `Mathri.Registry.altModes32`; `Mathri.AltMode32` in [`Mathri/Promise.lean`](../Mathri/Promise.lean)). Round-to-nearest is unchanged. In round-down the scalar function is 15.1 / 3.0, where the guard's mode switch cost 27.2 / 27.2.

In round-down, round-up and round-toward-zero, `mathri_expf_cr` and its SPMD versions return the end of `mathri_expf_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)); they run `mathri_expf_cr`'s own program first in round-to-nearest, for its exception flags. `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`).

On an AMD Zen 5 (x86-64, AVX-512), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (or `FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, latency / throughput in ns, the minimum of two alternating runs:

| Function | RN | RD, RU, RZ |
|---|---|---|
| `mathri_expf_cr` | 10.1 / 1.9 | 21.4 / 21.4 |
| `mathri_expf_cr_x16` | 21.8 / 0.7 | 52.0 / 2.4 |
| `mathri_expf_in` | 13.7 / 3.9 | 16.8 / 15.8 |
| libm `expf` | 30.3 / 9.1 | 30.3 / 9.1 |

Most of the cost is the mode switch: each write of MXCSR serializes, so in a directed mode the throughput falls to the latency. `mathri_expf_in` shows it alone: it only switches to round-to-nearest and back, and costs about 16 ns of throughput there. The program and the interval version add about 5 ns on top. The round-to-nearest path is unchanged.

