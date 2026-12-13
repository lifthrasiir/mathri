# `mathri_asinhf_*`, `mathri_acoshf_*`, `mathri_atanhf_*`: binary32 inverse hyperbolic functions

## Timings

On an Apple M4, measured as in the [README](../README.md#functions): `asinh` on `|x| ≤ π/2`, `atanh` on `|x| ≤ 1`, `acosh` on `1 ≤ x ≤ 1 + π/2`. Latency is ns per call with each input depending on the previous result, throughput ns per element. The first column runs the programs with FMA, the second the FMA-free ones (`-DMATHRI_NO_FMA`).

| Function | With FMA (ns) | Without FMA (ns) |
|---|---|---|
| libm `asinhf` | 11.2 / 2.5 | |
| `mathri_asinhf_cr` | 30.7 / 6.7 | 30.6 / 6.8 |
| `mathri_asinhf_cr_x4` | 31.5 / 4.1 | 31.6 / 4.0 |
| `mathri_asinhf_cr_x8` | 42.7 / 3.7 | 42.7 / 3.7 |
| `mathri_asinhf_cr_x16` | 58.1 / 3.2 | 57.5 / 3.2 |
| `mathri_asinhf_p0` | 28.4 / 6.1 | 30.5 / 6.6 |
| `mathri_asinhf_p0_x4` | 34.0 / 4.5 | 32.1 / 3.8 |
| `mathri_asinhf_p0_x8` | 47.3 / 4.1 | 41.2 / 3.5 |
| `mathri_asinhf_p0_x16` | 63.4 / 3.5 | 57.8 / 3.0 |
| `mathri_asinhf_in` | 34.6 / 7.7 | |
| `mathri_asinhf_in_x4` | 40.1 / 5.4 | |
| `mathri_asinhf_in_x8` | 51.0 / 4.6 | |
| `mathri_asinhf_in_x16` | 73.7 / 3.9 | |
| libm `atanhf` | 12.5 / 3.3 | |
| `mathri_atanhf_cr` | 26.8 / 6.1 | 26.7 / 6.0 |
| `mathri_atanhf_cr_x4` | 29.0 / 4.0 | 29.3 / 4.0 |
| `mathri_atanhf_cr_x8` | 40.2 / 3.4 | 40.4 / 3.4 |
| `mathri_atanhf_cr_x16` | 56.8 / 3.1 | 56.8 / 3.1 |
| `mathri_atanhf_p0` | 24.4 / 5.6 | 26.3 / 5.9 |
| `mathri_atanhf_p0_x4` | 30.8 / 4.3 | 26.1 / 3.4 |
| `mathri_atanhf_p0_x8` | 41.2 / 3.7 | 39.2 / 3.1 |
| `mathri_atanhf_p0_x16` | 60.4 / 3.3 | 51.9 / 2.7 |
| `mathri_atanhf_in` | 30.2 / 7.0 | |
| `mathri_atanhf_in_x4` | 35.5 / 5.0 | |
| `mathri_atanhf_in_x8` | 49.6 / 4.4 | |
| `mathri_atanhf_in_x16` | 68.1 / 3.8 | |
| libm `acoshf` | 10.2 / 1.5 | |
| `mathri_acoshf_cr` | 25.1 / 6.0 | 25.2 / 6.0 |
| `mathri_acoshf_cr_x4` | 28.0 / 3.7 | 28.3 / 3.7 |
| `mathri_acoshf_cr_x8` | 40.6 / 3.4 | 38.6 / 3.4 |
| `mathri_acoshf_cr_x16` | 53.6 / 3.0 | 54.7 / 3.0 |
| `mathri_acoshf_p0` | 25.2 / 5.8 | 25.2 / 5.9 |
| `mathri_acoshf_p0_x4` | 30.4 / 4.1 | 27.2 / 3.4 |
| `mathri_acoshf_p0_x8` | 43.2 / 3.7 | 39.2 / 3.2 |
| `mathri_acoshf_p0_x16` | 59.5 / 3.2 | 53.5 / 2.7 |
| `mathri_acoshf_in` | 30.3 / 7.0 | |
| `mathri_acoshf_in_x4` | 34.9 / 4.8 | |
| `mathri_acoshf_in_x8` | 46.6 / 4.0 | |
| `mathri_acoshf_in_x16` | 63.5 / 3.6 | |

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

The programs use no FMA (the `log2` kernel is its FMA-free one), so each is its own FMA-free program and gives the same bits on every target. The exhaustive test `tests/exhaustive_sinf.c` checks the `_p0` programs on all 2<sup>32</sup> words against MPFR (through the reference table of the function, `tests/reftab.h`), with the special inputs above.

## Correct rounding

`mathri_<f>_cr` is the same program with the hard cases of its TMD axiom as exceptions, keyed on the word of `|x|` for `asinhf` and `atanhf` and on the word of `x` for `acoshf`. The axioms `Mathri.TMD.asinhf_tmd`, `acoshf_tmd` and `atanhf_tmd` in [`Mathri/Asinh/F32/CR/TMD.lean`](../Mathri/Asinh/F32/CR/TMD.lean) take the margin `16·2^-53·|F|` around every input of the domain: the kernel bound, the same for the three. The domain is the words `0 … 0x7f7fffff` for `asinhf` (the finite `x ≥ +0`), `0x3f800000 … 0x7f7fffff` for `acoshf` and `0 … 0x3f7fffff` for `atanhf` (`+0 ≤ x < 1`). [`tools/tmd_asinhf.c`](../tools/tmd_asinhf.c) decided them with MPFR, with `F` enclosed at 128 bits by directed roundings and an input listed exactly when `RN(lo - b)` and `RN(hi + b)` differ, and found 55, 50 and 5 hard cases. The exceptions return the listed words; `HardOK` checks only that the words are finite binary32 values (`asinhf_hard`, `acoshf_hard`, `atanhf_hard`), and the axiom gives their values. The three promises are `asinhfG_cr`, `acoshfG_cr` and `atanhfG_cr` in `Spec.lean`, under `HypTMD`.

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

`mathri_asinhf_p0`, `mathri_acoshf_p0`, `mathri_atanhf_p0` and their SPMD versions have no rounding-mode guard: they are faithful in every rounding mode (theorems `Mathri.Asinh.F32.Inst.{asinhf,acoshf,atanhf}_p0_any`; proofs in `Mathri/Asinh/F32/AnyMode/`). Each binary64 operation rounds in the caller's mode and is bounded by twice its round-to-nearest error. Division and square root are bounded by `Mathri.F64.divM_spec` and `sqrtM_spec` ([`Mathri/F64/ModeDiv.lean`](../Mathri/F64/ModeDiv.lean), [`ModeSqrt.lean`](../Mathri/F64/ModeSqrt.lean)). The log kernel is within `2^-47` of `log2 x`, the `log1p` step within `2^-30` relative, and every kernel within `2^-28` relative. The last rounding, to binary32, is on the words (`Mathri.F32.rndWF`, see [expf.md](expf.md#directed-rounding-modes)).

In round-up, the old kernels of `asinhf` and `atanhf` lost accuracy below about `2^-65`, through a cancellation around `1 + 2^-52`. Below `2^-12` they now return `x` itself, which is `RN(f(x))` there.

On the M4, in round-to-nearest:
- `asinhf`: 27.9 / 6.0 with the guard, 28.4 / 6.1 without.
- `acoshf`: 22.5 / 5.3 with the guard, 25.2 / 5.8 without.
- `atanhf`: 23.7 / 5.5 with the guard, 24.4 / 5.6 without.
- The x16 versions go from about 2.6–3.0 to 3.2–3.5 ns per element.

In round-down the scalar functions are 28.5 / 6.3, 25.3 / 5.7 and 24.4 / 5.5, where the guard's mode switch cost 44.7 / 44.9, 40.0 / 40.7 and 40.9 / 41.6.

In round-down, round-up and round-toward-zero, `mathri_<f>_cr` and its SPMD versions return the end of `mathri_<f>_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)), on the domain of the function. They run `mathri_<f>_cr`'s own program first in round-to-nearest, for its exception flags.

On an Apple M4, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` and `-frounding-math`, latency / throughput in ns (round-up and round-toward-zero within 7% of round-down):

| Function | RN | RD |
|---|---|---|
| `mathri_asinhf_cr` | 30.7 / 6.4 | 62.0 / 62.9 |
| `mathri_asinhf_cr_x16` | 58.9 / 3.2 | 155.0 / 9.5 |
| `mathri_atanhf_cr` | 26.0 / 5.7 | 58.0 / 58.7 |
| `mathri_atanhf_cr_x16` | 59.3 / 3.2 | 152.8 / 9.4 |
| `mathri_acoshf_cr` | 24.9 / 5.7 | 57.8 / 58.3 |
| `mathri_acoshf_cr_x16` | 55.2 / 3.0 | 145.3 / 8.9 |
