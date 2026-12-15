# `mathri_asinhf_*`, `mathri_acoshf_*`, `mathri_atanhf_*`: binary32 inverse hyperbolic functions

## Timings

On an Apple M4, measured as in the [README](../README.md#functions): `asinh` on `|x| ≤ π/2`, `atanh` on `|x| ≤ 1`, `acosh` on `1 ≤ x ≤ 1 + π/2`. Latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `asinhf` | 50.4 / 11.1 | 50.5 / 11.1 | 50.4 / 11.0 | 50.4 / 11.0 |
| `mathri_asinhf_cr` | 122 / 25.6<br>(123 / 25.6) | 247 / 251<br>(252 / 256) | 252 / 256<br>(254 / 254) | 263 / 265<br>(264 / 268) |
| `mathri_asinhf_cr_x4` | 137 / 16.7<br>(137 / 16.6) | 310 / 79.6<br>(307 / 79.3) | 312 / 79.6<br>(308 / 79.3) | 315 / 79.9<br>(314 / 79.6) |
| `mathri_asinhf_cr_x8` | 179 / 15.2<br>(178 / 15.0) | 439 / 53.4<br>(437 / 53.4) | 440 / 53.4<br>(440 / 53.6) | 449 / 54.2<br>(450 / 54.4) |
| `mathri_asinhf_cr_x16` | 235 / 12.9<br>(234 / 12.8) | 627 / 38.8<br>(629 / 38.9) | 630 / 38.9<br>(628 / 38.7) | 640 / 39.0<br>(635 / 39.0) |
| `mathri_asinhf_p0` | 123 / 24.6<br>(124 / 26.2) | 125 / 25.0<br>(126 / 26.8) | 125 / 25.0<br>(126 / 26.7) | 125 / 25.0<br>(126 / 26.7) |
| `mathri_asinhf_p0_x4` | 135 / 16.2<br>(142 / 17.4) | 150 / 19.5<br>(155 / 20.7) | 150 / 19.5<br>(155 / 20.7) | 150 / 19.5<br>(155 / 20.6) |
| `mathri_asinhf_p0_x8` | 174 / 15.2<br>(182 / 15.4) | 197 / 17.0<br>(204 / 18.5) | 197 / 17.0<br>(204 / 18.5) | 197 / 17.1<br>(204 / 18.5) |
| `mathri_asinhf_p0_x16` | 249 / 14.0<br>(250 / 13.0) | 292 / 16.5<br>(292 / 15.9) | 293 / 16.4<br>(292 / 15.8) | 292 / 16.4<br>(292 / 15.8) |
| `mathri_asinhf_in` | 138 / 30.9<br>(138 / 30.9) | 219 / 220<br>(219 / 220) | 219 / 220<br>(219 / 220) | 219 / 220<br>(216 / 220) |
| `mathri_asinhf_in_x4` | 160 / 21.6<br>(160 / 21.6) | 245 / 62.5<br>(246 / 62.6) | 246 / 62.6<br>(246 / 62.4) | 247 / 62.6<br>(246 / 62.7) |
| `mathri_asinhf_in_x8` | 203 / 18.2<br>(203 / 18.2) | 300 / 37.4<br>(300 / 37.3) | 300 / 37.4<br>(301 / 37.3) | 300 / 37.4<br>(300 / 37.4) |
| `mathri_asinhf_in_x16` | 292 / 15.7<br>(293 / 15.7) | 394 / 24.4<br>(394 / 24.4) | 395 / 24.4<br>(392 / 24.4) | 394 / 24.4<br>(393 / 24.4) |
| libm `atanhf` | 58.7 / 16.4 | 58.7 / 16.4 | 58.8 / 16.4 | 58.7 / 16.5 |
| `mathri_atanhf_cr` | 104 / 23.0<br>(104 / 23.0) | 235 / 236<br>(234 / 237) | 236 / 238<br>(234 / 237) | 246 / 248<br>(247 / 251) |
| `mathri_atanhf_cr_x4` | 126 / 16.6<br>(126 / 16.5) | 290 / 75.8<br>(291 / 75.8) | 291 / 76.2<br>(292 / 76.1) | 292 / 76.1<br>(295 / 75.7) |
| `mathri_atanhf_cr_x8` | 168 / 14.2<br>(168 / 14.2) | 416 / 50.2<br>(416 / 50.2) | 418 / 50.3<br>(418 / 50.3) | 427 / 51.4<br>(428 / 51.3) |
| `mathri_atanhf_cr_x16` | 237 / 12.8<br>(237 / 12.8) | 617 / 38.0<br>(617 / 38.2) | 619 / 38.1<br>(621 / 38.1) | 628 / 38.5<br>(629 / 38.6) |
| `mathri_atanhf_p0` | 105 / 21.7<br>(106 / 23.4) | 107 / 22.0<br>(108 / 23.6) | 107 / 22.1<br>(108 / 23.7) | 107 / 22.1<br>(108 / 23.6) |
| `mathri_atanhf_p0_x4` | 116 / 14.6<br>(124 / 16.0) | 131 / 18.1<br>(136 / 18.9) | 131 / 18.1<br>(136 / 18.9) | 131 / 18.1<br>(136 / 19.0) |
| `mathri_atanhf_p0_x8` | 156 / 12.9<br>(163 / 13.4) | 177 / 15.8<br>(184 / 16.6) | 177 / 15.8<br>(185 / 16.5) | 178 / 15.8<br>(184 / 16.6) |
| `mathri_atanhf_p0_x16` | 227 / 13.0<br>(226 / 12.2) | 273 / 15.4<br>(269 / 14.7) | 270 / 15.0<br>(269 / 14.8) | 270 / 15.1<br>(269 / 14.7) |
| `mathri_atanhf_in` | 120 / 28.0<br>(120 / 28.0) | 199 / 201<br>(199 / 201) | 199 / 201<br>(199 / 201) | 199 / 201<br>(199 / 201) |
| `mathri_atanhf_in_x4` | 141 / 19.9<br>(141 / 19.9) | 227 / 58.1<br>(228 / 58.2) | 227 / 58.1<br>(227 / 58.2) | 227 / 58.2<br>(227 / 58.2) |
| `mathri_atanhf_in_x8` | 198 / 17.4<br>(198 / 17.3) | 293 / 36.5<br>(294 / 36.4) | 294 / 36.3<br>(292 / 36.5) | 293 / 36.2<br>(293 / 36.4) |
| `mathri_atanhf_in_x16` | 270 / 15.2<br>(271 / 15.1) | 382 / 23.4<br>(381 / 23.4) | 381 / 23.4<br>(382 / 23.4) | 381 / 23.5<br>(382 / 23.4) |
| libm `acoshf` | 45.0 / 6.0 | 44.1 / 6.0 | 44.2 / 6.1 | 45.0 / 6.0 |
| `mathri_acoshf_cr` | 99.5 / 22.7<br>(99.6 / 22.8) | 236 / 240<br>(236 / 235) | 237 / 240<br>(237 / 236) | 237 / 240<br>(235 / 238) |
| `mathri_acoshf_cr_x4` | 123 / 15.3<br>(123 / 15.3) | 289 / 74.1<br>(288 / 73.9) | 290 / 73.9<br>(288 / 73.6) | 290 / 73.8<br>(291 / 73.9) |
| `mathri_acoshf_cr_x8` | 164 / 13.7<br>(163 / 13.7) | 405 / 49.3<br>(406 / 49.2) | 407 / 49.3<br>(407 / 49.3) | 415 / 50.0<br>(415 / 50.2) |
| `mathri_acoshf_cr_x16` | 221 / 12.2<br>(221 / 12.0) | 594 / 36.3<br>(592 / 36.3) | 594 / 36.3<br>(593 / 36.4) | 605 / 36.7<br>(603 / 36.9) |
| `mathri_acoshf_p0` | 97.9 / 21.2<br>(100 / 22.9) | 110 / 22.7<br>(111 / 24.3) | 110 / 22.7<br>(112 / 24.5) | 110 / 22.7<br>(111 / 24.4) |
| `mathri_acoshf_p0_x4` | 116 / 14.0<br>(123 / 15.2) | 130 / 17.5<br>(136 / 18.6) | 130 / 17.5<br>(136 / 18.5) | 130 / 17.5<br>(136 / 18.6) |
| `mathri_acoshf_p0_x8` | 156 / 12.5<br>(167 / 13.9) | 185 / 15.7<br>(185 / 16.4) | 184 / 15.5<br>(185 / 16.4) | 185 / 15.6<br>(185 / 16.4) |
| `mathri_acoshf_p0_x16` | 226 / 13.1<br>(227 / 11.8) | 270 / 15.3<br>(272 / 14.8) | 270 / 15.3<br>(271 / 14.8) | 269 / 15.2<br>(271 / 14.8) |
| `mathri_acoshf_in` | 121 / 28.2<br>(121 / 28.2) | 197 / 199<br>(197 / 199) | 197 / 199<br>(197 / 198) | 197 / 199<br>(197 / 199) |
| `mathri_acoshf_in_x4` | 140 / 19.4<br>(140 / 19.5) | 226 / 58.1<br>(226 / 58.4) | 226 / 58.1<br>(226 / 58.3) | 226 / 58.0<br>(226 / 58.4) |
| `mathri_acoshf_in_x8` | 188 / 16.3<br>(188 / 16.4) | 278 / 34.0<br>(279 / 34.2) | 278 / 34.2<br>(279 / 34.3) | 278 / 34.1<br>(278 / 34.3) |
| `mathri_acoshf_in_x16` | 256 / 14.4<br>(257 / 14.4) | 378 / 23.1<br>(377 / 23.1) | 378 / 23.2<br>(376 / 23.1) | 378 / 23.2<br>(377 / 22.9) |

## Programs

The three functions share one kernel, `L(u) ≈ log(1 + u)` in binary64 for an argument `u ≥ 0`, and round once to binary32 (`Mathri/Asinh/F32/Fn.lean`). The kernel is the FMA-free binary64 `log2_p0` ([log2.md](log2.md#without-fma), `l64nKer`, with the data `Mathri.Log2.F64.Data.W`) on `vh = RN(1 + u)`, with a correction for the part of `1 + u` that `vh` loses:

    vh = 1 + u,  vl = u - (vh - 1),  q = vl/vh       vh + vl = 1 + u for u ≤ 2^52
    (h, l) = log2 vh
    L(u) = h·LN2 + (l·LN2 + q)                       LN2 = RN(log 2) = 0x3fe62e42fefa39ef

`vh` is at least 1, so the scaling of subnormals in `log2`'s shell (`l64Pre`) does nothing. For `u ≤ 2^52`, `vh - 1` and `vl` are exact, `q = RN(D)` with `D = (1 + u - vh)/vh`, `|D| ≤ 2^-53·(1 + 2^-50)`, and `log(1 + u) = log vh + log(1 + D)` (`lpA` in `Mathri/Asinh/F32/Kernel.lean`); above, `log(1 + u) > 36`, and `q` and `log(1 + u) - log vh` together are within `3·2^-53` (`lpB`). The rounding errors of the four operations around the kernel add to those of `log2` (`lp_real` in `Err.lean`): `L(u)` is within `8·2^-53` of `log(1 + u)` relatively, for `2^-200 ≤ u ≤ 2^130` (`lpF_spec`), and `L(0) = 0` exactly (`lpF_zero`).

With `a = |x|` (`x` itself for `acoshf`), in binary64:

| | argument | the function |
|---|---|---|
| `asinhf` | `u = a + a²/(1 + √(1 + a²))` | `log(1 + u)` |
| `acoshf` | `t = x - 1`,  `u = t + √(t·(t + 2))` | `log(1 + u)` |
| `atanhf` | `u = 2a/(1 - a)` | `log(1 + u)·0.5` |

`a·a` rounds, `1 + a·a` rounds, and the square root is the IEEE operation, the MathriIR node `sqrt64`, printed as an SSE2 or AArch64 instruction so that the C depends neither on libm nor on `errno`. `x - 1` is exact up to `x = 2` (Sterbenz), `a + a` always, `1 - a` from `a = 1/2` up, and the halving of `atanhf` is exact. Each rounding is relative within `v = 2^-53 + 2^-500`, since every operand is above `2^-500`, and the relative errors add through the chains (`rn_step`, `sqrt_step`, `mul_step`, `div_step` in `Red.lean`): `u` is within `3.54·v`, `4.04·v` and `2.02·v` of its exact value, which puts `log(1 + u)` within 4, 6 and `3·2^-53` of the function (`asinhArg_spec`, `acoshArg_spec`, `atanhArg_spec`; `log_step` turns a relative error `δ` of `u` into `δ·(1 + 2δ)` of `log(1 + u)`). Together with `L`, every kernel is within `16·2^-53` of its function (`asinhKer_ok`, `acoshKer_ok`, `atanhKer_ok` in `Core.lean`, in the form `KerOK` the shells of `Spec.lean` take). That is far below half an ulp, so the `_p0` programs are faithful with no axiom (`asinhfG_faithful`, `acoshfG_faithful` and `atanhfG_faithful` in [`Mathri/Asinh/F32/Spec.lean`](../Mathri/Asinh/F32/Spec.lean); the programs are `Mathri.Asinh.F32.Inst`).

The other inputs are fixed, on the words:

| | domain | other inputs |
|---|---|---|
| `asinhf` | every finite `x`, odd | `±∞` give `±∞`; `±0` give `±0`; NaN gives NaN |
| `acoshf` | finite `x ≥ 1` (words `0x3f800000 … 0x7f7fffff`) | `acoshf(1) = +0` (`lpF_zero`); `+∞` gives `+∞`; every input below 1, `-∞` and NaN give a NaN |
| `atanhf` | `|x| < 1`, odd | `±1` give `±∞`; every input outside `[-1, 1]`, `±∞` included, and NaN give a NaN; `±0` give `±0` |

`acoshf` tests `ux - 0x3f800000` against `0x40000000` and `0x40000001`, which separates the finite `x ≥ 1` and `+∞` from the rest with one subtraction.

These programs use no FMA (the `log2` kernel is its FMA-free one). `mathri_<f>_cr` is such a program, so it is its own FMA-free program and gives the same bits on every target; `mathri_<f>_p0` runs it with a `log2` kernel with FMA and another last rounding, and its FMA-free variant as it is ([below](#directed-rounding-modes)). The exhaustive test `tests/exhaustive_sinf.c` checks the `_p0` programs on all 2<sup>32</sup> words against MPFR (through the reference table of the function, `tests/reftab.h`), with the special inputs above.

## Correct rounding

The previous `mathri_<f>_cr` (`Mathri.Asinh.F32.Inst`, replaced by the [CellPoly](#cellpoly) program) is the same program with the hard cases of its TMD axiom as exceptions, keyed on the word of `|x|` for `asinhf` and `atanhf` and on the word of `x` for `acoshf`. The axioms `Mathri.TMD.asinhf_tmd`, `acoshf_tmd` and `atanhf_tmd` in [`Mathri/Asinh/F32/CR/TMD.lean`](../Mathri/Asinh/F32/CR/TMD.lean) take the margin `16·2^-53·|F|` around every input of the domain: the kernel bound, the same for the three. The domain is the words `0 … 0x7f7fffff` for `asinhf` (the finite `x ≥ +0`), `0x3f800000 … 0x7f7fffff` for `acoshf` and `0 … 0x3f7fffff` for `atanhf` (`+0 ≤ x < 1`). [`tools/tmd_asinhf.c`](../tools/tmd_asinhf.c) decided them with MPFR, with `F` enclosed at 128 bits by directed roundings and an input listed exactly when `RN(lo - b)` and `RN(hi + b)` differ, and found 55, 50 and 5 hard cases. The exceptions return the listed words; `HardOK` checks only that the words are finite binary32 values (`asinhf_hard`, `acoshf_hard`, `atanhf_hard`), and the axiom gives their values. The three promises are `asinhfG_cr`, `acoshfG_cr` and `atanhfG_cr` in `Spec.lean`, under `HypTMD`.

The exhaustive test `tests/exhaustive_sinf_cr.c` checks each function against MPFR on all 2<sup>32</sup> words, bit for bit (`tools/check_c.py`, with `ONLY` to select the function).

The axioms of `asinhf` and `acoshf` are also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.asinhf_tmd_proved` and `acoshf_tmd_proved` in [`Mathri/Asinh/F32/CR/TMDProof.lean`](../Mathri/Asinh/F32/CR/TMDProof.lean) have the axioms' statements and rest on Lean's standard axioms alone, and `MathriTMD.asinhf_cr` and `acoshf_cr` restate the two programs with them. The proof works from the output side, as for `logf`. If `F(x) ± b` round apart, a midpoint `μ = (2^24 + 2J + 1)·2^(e-24)` of the output's binade lies within `b` of `F(x)`, and then `x` lies within `K·2^-60·G(μ)` of `G(μ)`, `G = sinh` or `cosh`. The values `G(μ)` of each output binade are a sum or difference of two geometric sequences, as in `sinhf`. [`tools/gen_asinhf_cert.py`](../tools/gen_asinhf_cert.py) writes one region per function and binade (`Mathri.Asinh.F32.CR.Cert`), and the kernel checks that no binary32 number lies within the margin of a lane (`Mathri.LaneGeo.checkH` against grid points). A flagged lane has exactly one binary32 number near it (`Mathri.LaneGeo.nearH`). That input is a listed hard case or one of the 44 other inputs checked directly (`Mathri.Asinh.F32.CR.Cells`): enclosures of `e^(±μ)` at the ends of the result's rounding cell bound `F(x)` inside the cell. Below the regions, `asinh x` rounds to `x` for `x ≤ 2^-13`, and `acosh 1 = 0`. The default build keeps the axioms, because the proofs cost minutes of kernel time.

The axiom of `atanhf` is proved there as well (`Mathri.TMD.atanhf_tmd_proved`, restated as `MathriTMD.atanhf_cr`), from the output side in the same way with `G = tanh`. The lanes `tanh μ` of each output binade are those of the series of `tanhf` ([sinhf.md](sinhf.md), `Mathri.LaneGeo.checkT`), checked against grid points; [`tools/gen_atanhf_cert.py`](../tools/gen_atanhf_cert.py) writes one region per binade from `2^-13` up to `atanh(1 - 2^-24) < 8.6644` (`Mathri.Asinh.F32.CR.AtanhCert`). The margin is `K·2^-60·tanh μ` with `K` from `2^11·(1 + 2^(e+1))`, since `|tanh F - tanh μ|` is at most `|F - μ|` and `μ ≤ (1 + μ)·tanh μ`. A flagged lane has exactly one binary32 number near it, which is a listed hard case or one of the 10 other inputs checked directly (`Mathri.Asinh.F32.CR.AtanhCells`): enclosures of `e^(2μ)` at the ends of the result's rounding cell bound `atanh x` inside the cell, as `tanh μ = 1 - 2/(e^(2μ) + 1)`. Below the regions, `atanh x` rounds to `x` for `x ≤ 2^-13`.

## Interval version

`mathri_asinhf_in`, `mathri_acoshf_in` and `mathri_atanhf_in` return strict enclosures `[lo, hi]` of their functions (`AsinhSpec32In`, `AcoshSpec32In`, `AtanhSpec32In` in `Mathri/Asinh/Spec.lean`; theorems `Mathri.Asinh.asinhInFn_spec`, `acoshInFn_spec`, `atanhInFn_spec` in [`Mathri/Asinh/F32/IN/Spec.lean`](../Mathri/Asinh/F32/IN/Spec.lean)). They are the binary64 kernels of `mathri_<f>_cr` without the final rounding, negated for a negative `x` in the odd `asinh` and `atanh`, inside the interval shell of [`mathri_sinf_in`](sinf.md#interval-version) ([`Mathri/Asinh/F32/IN/Fn.lean`](../Mathri/Asinh/F32/IN/Fn.lean)). The proofs take any kernel within `16·2^-53` of its function (`KerOK`), as those of `_cr` do. Below 2<sup>-12</sup> the ends need no kernel ([`Mathri/Real/HypTiny.lean`](../Mathri/Real/HypTiny.lean)):

- `arsinh x` lies strictly between `x` and its neighbour towards zero (`x - x³/2 ≤ arsinh x < x` for `x > 0`);
- `artanh x` lies strictly between `x` and its neighbour away from zero (`x < artanh x ≤ x + x³/2`, from `tanh s > s - s³/3`).

`±0` give `[x, x]`, `acoshf(1)` gives `[+0, +0]`, `±∞` give `[x, x]` (`asinhf`) and `[+∞, +∞]` (`acoshf`), `atanhf(±1)` gives `[±∞, ±∞]`, and every input outside the domain gives NaN.

The strict axioms `Mathri.TMD.asinhf_in_tmd`, `acoshf_in_tmd` and `atanhf_in_tmd` ([`Mathri/Asinh/F32/IN/TMD.lean`](../Mathri/Asinh/F32/IN/TMD.lean), `tools/tmd_asinhf.c <f> in`) take the kernels' bound `16·2^-53·|F|` plus 2<sup>-150</sup> on every input of the main paths and list 53, 51 and 6 hard inputs with their ends, which the programs take as exceptions (hashed for `asinh` and `acosh`):
- for `asinh` and `atanh`, keyed on the word of `|x|` for both signs;
- for `acosh`, keyed on the word of `x`.

The 2<sup>-150</sup> keeps `+0` out of reach of the kernels' values. The kernel runs the programs on the hard inputs, about 0.13 s each; those of `asinh` (both signs) and `acosh` are split into chunks, one module each (`Mathri.Asinh.F32.IN.HardAsinh<k>`, `HardAcosh<k>`, joined by `Mathri.Asinh.all_of_chunks`), so that they are checked in parallel.

## Directed rounding modes

`mathri_asinhf_p0`, `mathri_acoshf_p0`, `mathri_atanhf_p0` and their SPMD versions have no rounding-mode guard, with FMA or without: the programs and their FMA-free variants are faithful in every rounding mode (theorems `Mathri.Asinh.F32.P0.Inst.{asinhf,acoshf,atanhf}_p0_any` and `…_p0NoFma_any`, listed in `Mathri.Registry.anyModes32` and `anyModes32NoFma`; proofs in `Mathri/Asinh/F32/AnyMode/` and `Mathri/Asinh/F32/P0/`). With FMA the binary64 `log2` kernel runs an FMA at each step of its polynomial (Estrin's scheme) and two in its low part (`l64fKerIR` in `Mathri/Asinh/F32/P0/Fn.lean`):

    q  = fma(w2, fma(w2, fma(wh, C7, C6), fma(wh, C5, C4)), fma(wh, C3, C2)),  w2 = wh·wh
    lo = fma(wh·(wh + (zl + zl)), q, fma(wh, cl, zl·C1h))

The FMA-free variants run the FMA-free kernel. In any mode either kernel is within `2^-47` of `log2 x` (`l64fKerM_spec`, `l64nKerM_spec`), and the rest of the proof takes the kernel as a parameter (`LKerOK`). Each binary64 operation rounds in the caller's mode and is bounded by twice its round-to-nearest error. Division and square root are bounded by `Mathri.F64.divM_spec` and `sqrtM_spec` ([`Mathri/F64/ModeDiv.lean`](../Mathri/F64/ModeDiv.lean), [`ModeSqrt.lean`](../Mathri/F64/ModeSqrt.lean)). The `log1p` step within `2^-30` relative, and every kernel within `2^-28` relative. The last rounding, to binary32, is `Mathri.F32.rndBIR`: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes (see [expf.md](expf.md#directed-rounding-modes)).

In round-up, the old kernels of `asinhf` and `atanhf` lost accuracy below about `2^-65`, through a cancellation around `1 + 2^-52`. Below `2^-12` they now return `x` itself, which is `RN(f(x))` there.

On the M4, without FMA and with the rounding on the words in every mode, in round-to-nearest:
- `asinhf`: 27.9 / 6.0 with the guard, 28.4 / 6.1 without.
- `acoshf`: 22.5 / 5.3 with the guard, 25.2 / 5.8 without.
- `atanhf`: 23.7 / 5.5 with the guard, 24.4 / 5.6 without.
- The x16 versions go from about 2.6–3.0 to 3.2–3.5 ns per element.

In round-down the scalar functions were 28.5 / 6.3, 25.3 / 5.7 and 24.4 / 5.5, where the guard's mode switch cost 44.7 / 44.9, 40.0 / 40.7 and 40.9 / 41.6.

`mathri_<f>_cr` and its SPMD versions run the [CellPoly](#cellpoly) program in every mode, with no rounding-mode guard (`Mathri.Registry.crModes32`). The previous `mathri_<f>_cr` returned, in round-down, round-up and round-toward-zero, the end of `mathri_<f>_in` that the mode selects (`Mathri.Dir32.isRound`), after running its own program in round-to-nearest for the exception flags.

Their timings in each mode are in the table of [Timings](#timings).


## CellPoly

A one-polynomial `mathri_<f>_cr` for each function, after [cellpoly.md](cellpoly.md): one binary64 program with no rounding-mode guard whose result lies in the rounding cell of `F(x)` on the 25-bit grid (`Mathri.F32.g25`), so that its last conversion rounds as `F(x)` does in each of FloatLib's six modes. It is written by the generator (`tools/cellpoly`, `src/funcs/asinh.rs`) as `tools/cellpoly/generated/{asinhf,acoshf,atanhf}.c`. It is the library's `mathri_<f>_cr` and its SPMD versions in every mode (`Mathri.Registry.crModes32`, with the theorems `Mathri.Asinh.F32.CR.CellPoly.Inst.<f>_spec`).

On a Zen 5 (MinGW gcc 15, `-O2 -march=native -ffp-contract=off`), round-to-nearest, latency / throughput in ns, the previous program → CellPoly, the minimum of three alternating runs (two sets agree):

| | scalar | x4 | x8 | x16 |
|-|-|-|-|-|
| `asinhf` | 25.7 / 10.3 → 21.6 / 6.66 | 31.7 / 5.02 → 28.1 / 3.20 | 35.7 / 2.77 → 33.6 / 2.21 | 45.2 / 2.09 → 40.3 / 1.83 |
| `acoshf` | 20.1 / 8.36 → 16.9 / 4.80 | 28.0 / 4.32 → 22.1 / 2.26 | 31.6 / 2.42 → 26.5 / 1.62 | 42.5 / 1.90 → 34.9 / 1.52 |
| `atanhf` | – / 7.64 → – / 5.20 | 6.5 / 4.32 → 7.4 / 2.01 | 9.3 / 2.20 → 10.0 / 1.32 | 44.2 / 1.78 → 32.2 / 1.26 |

The benchmark's latency chain of the scalar `atanhf` does not measure the function (about 1 ns either way). Other builds loaded the machine; several cells' runs differ by more than 15%.

    asinh, atanh: |x| < 2^-12    (float)(x·(1 ∓ 2^-26))           exact; inside the cell next to x
    acosh: x = 1                 +0
    special words                NaN, ±inf, ±1 for atanh (±inf by division), x < 1 for acosh (NaN)
    |x| listed, an exception     (float)(±z), z the middle of the listed cell (perfect hash on |x|)
    otherwise:
      asinh  u = a + a²/(1 + √(1 + a²))      a = |x|, in the caller's mode
      acosh  u = t + √(t·(t + 2))            t = x - 1
      atanh  u = 2a/(1 - a), y·1/2 at the end
      v = 1 + u;  k = exponent of v;  j = its 7 leading fraction bits;  T = 2^k·t_j (low 45 bits cleared)
      r = ((u - (T - 1))·2^-k)·IT[j]         u - (T - 1) exact
      q = r²·((c2 + r·c3 + r²·(c4 + r·c5)) + r⁴·(c6 + r·c7))     Estrin's scheme, no FMA
      y = (k·L2H + LH[j]) + ((k·L2L + LL[j]) + (r + q))           the first sum exact
      return (float)(±y)                     the sign of x before the rounding, in the caller's mode

Every operation rounds in the caller's mode, the conversion included. The 128-entry tables, for `t_j = 1 + j/128`: `IT[j] = RN(1/t_j)`, `LH[j] + LL[j] ≈ log t_j` with `LH[j]` a multiple of 2<sup>-44</sup>, and `L2H + L2L ≈ log 2` likewise. The generator's LP fits `c2 … c7` so that every input's `y`, computed in each of the six modes (by emulation), lies in its cell. It also keeps `|P(r) - (log(1 + r) - r)| ≤ 2^-54·|r| + 2^-66` at every input's `r` (`Hyp::bounds`), so that the polynomial stays within the a-priori bound of the proof; the LP alone moved it to 2<sup>-45</sup> relative. Estrin's scheme rather than Horner's (both without FMA) cuts the latency by about 15 cycles (atanhf, all four modes: 98.5 → 84 cycles, throughput 13.4 → 12.8); its rounding errors, as Horner's, stay below 2<sup>-56</sup>·|y|, as `|q| ≤ r²/2` with `|r| ≤ 2^-7`.

| | `asinhf` | `acoshf` | `atanhf` |
|---|---|---|---|
| inputs listed by the axiom (keyed on the absolute value) | 163 | 144 | 13 |
| of which exceptions | 13 | 12 | 0 |
| other inputs with `F(x)` within 2<sup>-48</sup>·F of the grid (none within 2<sup>-49</sup>) | 94 | 39 | 6 |

The listed inputs that are no exception are those where the program's `y` lies strictly inside the listed cell in all six modes; the C header lists them with their six `y`.

Each function was checked against the reference table (`tools/reftab.py`) on all 2<sup>32</sup> words in each of the hardware's four modes, bit for bit: 0 wrong. On the M4, latency / throughput in cycles (minimum of two alternating runs, `x` uniform in the timing ranges above; `tests/` has no bench for them yet, so these come from a scratch bench with the same method):

| | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `asinhf` | 45.0 / 7.4 | 45.0 / 7.3 | 44.9 / 7.4 | 45.0 / 7.4 |
| `mathri_asinhf_cr` | 125 / 25.6 | 270 / 269 | 263 / 269 | 281 / 281 |
| CellPoly `asinhf` | 102 / 15.6 | 102 / 15.6 | 102 / 15.6 | 99.8 / 15.6 |
| libm `acoshf` | 44.9 / 6.0 | 45.1 / 6.0 | 45.0 / 6.0 | 45.0 / 6.0 |
| `mathri_acoshf_cr` | 103 / 22.3 | 248 / 249 | 248 / 251 | 250 / 247 |
| CellPoly `acoshf` | 86.4 / 13.9 | 86.4 / 13.9 | 85.9 / 13.9 | 86.4 / 13.9 |
| libm `atanhf` | 45.7 / 6.6 | 47.9 / 6.6 | 45.7 / 6.6 | 45.9 / 6.6 |
| `mathri_atanhf_cr` | 107 / 23.1 | 243 / 251 | 247 / 250 | 255 / 261 |
| CellPoly `atanhf` | 84.3 / 13.3 | 83.9 / 13.3 | 83.8 / 13.3 | 82.3 / 13.3 |

The scalar functions only, with FMA available but unused (the C has no FMA). The machine was loaded by other builds during these runs; the two runs of each cell agree within 3%, except the throughput of `mathri_asinhf_cr` in RN (25.6 and 28.1).

**The axioms** `Mathri.TMD.asinhf_cell`, `acoshf_cell` and `atanhf_cell` in [`Mathri/Asinh/F32/CR/CellPoly/TMD.lean`](../Mathri/Asinh/F32/CR/CellPoly/TMD.lean): on the main path (`2^-12 ≤ x` for `asinh`, `1 < x` for `acosh`, `2^-12 ≤ x < 1` for `atanh`), `F(x)` lies inside a cell of the 25-bit grid with a margin of 3·2<sup>-50</sup>·F, unless `x` is listed with its cell. [`tools/tmd_asinhf_cell.c`](../tools/tmd_asinhf_cell.c) `<f> 3 50` decided them with MPFR (a 64-bit filter, then 128-bit directed enclosures). The margin covers the proved error of `y`, at most 11.5·2<sup>-52</sup>·F in every mode (arguments 4, 5 and 3·2<sup>-52</sup> by the AnyMode lemmas, the logarithm 6.5·2<sup>-52</sup>·log(1 + u), `cpLog_spec`).

**The proof** (`Mathri/Asinh/F32/CR/CellPoly/`): `Inst.asinhf_spec m : AsinhSpec32RM m (asinhfFn.runM m)` (and `acoshf_spec`, `atanhf_spec`), the rounding of `F(x)` in each mode on every finite input of the domain with the ends of the family's promise, under the axiom alone; `asinhf_cr` (and the others) is the family's promise `.cr` from it.
- `Fn.lean`: the models (`cpAsinhF`, `cpAcoshF`, `cpAtanhF`) and the MathriIR programs, and that each program runs as its model in every mode (`cp*Fn_runM`).
- `Check.lean`: the rational checks of the exceptions (`z` inside the listed cell) and of the evaluated listed inputs.
- `Poly.lean`: `CPPolyOK`, the polynomial within 2<sup>-52</sup>·|r| of the Taylor polynomial of degree 14 of `log(1 + r) - r` on `[-2^-50, 2^-7 + 2^-50]`, and with the Taylor remainder, of `log(1 + r) - r` (`cpPoly_real`).
- `Tab.lean`: `cpWordsOK`, checked by the kernel: the coefficients are those of `CPPolyOK`; `L2H` and every `LH[j]` are multiples of 2<sup>-44</sup> below 1, `L2L` and `LL[j]` below 2<sup>-44</sup>; `L2H + L2L` and `LH[j] + LL[j]` within 2<sup>-80</sup> of `log 2` and `log(1 + j/128)` (enclosed by the series of `Mathri.Real.Log2`); `|(1 + j/128)·IT[j] - 1| ≤ 2^-53`.
- `Red.lean`, `RedM.lean`: the bits of `v = rnd(1 + u)` (`k`, `j`, `T`, `2^-k`), and the reduction in any mode (`cpRedM_spec`): with `1 + u = 2^k·(1 + j/128)·(1 + ρ)`, `-2^-52 ≤ ρ ≤ 2^-7`, `T - 1` rounds exactly for `k = 0` and within `2·2^-52·2^k` otherwise, `u - rnd(T - 1)` (Sterbenz) and the scaling by `2^-k` are exact, and `r` is within `3.1·2^-53·|ρ| + 1.001·eδ` of `ρ`.
- `Est.lean`: Estrin's evaluation (`cpPolyM_err`) and `s = r + q` within `2.1·2^-52·|r|` of `log(1 + r)` (`cpS_err`).
- `Ker.lean`, `KerReal.lean`: `L(u)` within `6.5·2^-52·log(1 + u)` of `log(1 + u)` in any mode, for `2^-13 ≤ u ≤ 2^130` (`cpLog_spec`): `k·L2H + LH[j]` is exact, the rest rounds three times; either `k = 0` and the error is relative to `ρ`, or `log(1 + u) ≥ 0.49`.
- `KerSpec.lean`: with the arguments, each kernel within `3·2^-50·F` of `F` (`cpKerAs_spec`, `cpKerAc_spec`, `cpKerAt_spec`), the axiom's margin.
- `Main.lean`: the exceptions around the rounded kernel round `±F` in every mode (`cp_main`), with `cpCover`: every listed input is an exception or evaluated.
- `Tiny.lean`: below 2<sup>-12</sup>, `x·(1 - 2^-27)` (`asinh`) and `x·(1 + 2^-26)` (`atanh`) are exact and lie in the cell of `F(x)` next to `|x|`.
- `Spec.lean`, `AsinhSpec.lean`, `AcoshSpec.lean`, `AtanhSpec.lean`, `Nearest.lean`: the promises in every mode (`AsinhSpec32RM` and the like), the special inputs, and round-to-nearest.
- `Inst.lean`, written by [`tools/gen_asinhf_cr.py`](../tools/gen_asinhf_cr.py) from the C: the words, exceptions and hashes; `<f>_poly` (`CPPolyOK` by FloatLib's `interval`; the module builds in about 2 minutes, nearly all of it these checks); `<f>_words` (`cpWordsOK`, about 6 s each in the kernel); the checks of the exceptions and of the evaluated listed inputs against the axioms; their `y` in the six modes by `float_decide`; `<f>_spec` and `<f>_cr`.
