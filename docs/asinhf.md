# `mathri_asinhf_*`, `mathri_acoshf_*`, `mathri_atanhf_*`: binary32 inverse hyperbolic functions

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

The axioms of `asinhf` and `acoshf` are also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.asinhf_tmd_proved` and `acoshf_tmd_proved` in [`Mathri/Asinh/F32/CR/TMDProof.lean`](../Mathri/Asinh/F32/CR/TMDProof.lean) have the axioms' statements and rest on Lean's standard axioms alone, and `MathriTMD.asinhf_cr` and `acoshf_cr` restate the two programs with them. The proof works from the output side, as for `logf`. If `F(x) ± b` round apart, a midpoint `μ = (2^24 + 2J + 1)·2^(e-24)` of the output's binade lies within `b` of `F(x)`, and then `x` lies within `K·2^-60·G(μ)` of `G(μ)`, `G = sinh` or `cosh`. The values `G(μ)` of each output binade are a sum or difference of two geometric sequences, as in `sinhf`. [`tools/gen_asinhf_cert.py`](../tools/gen_asinhf_cert.py) writes one region per function and binade (`Mathri.Asinh.F32.CR.Cert`), and the kernel checks that no binary32 number lies within the margin of a lane (`Mathri.LaneGeo.checkH` against grid points). A flagged lane has exactly one binary32 number near it (`Mathri.LaneGeo.nearH`). That input is a listed hard case or one of the 44 other inputs checked directly (`Mathri.Asinh.F32.CR.Cells`): enclosures of `e^(±μ)` at the ends of the result's rounding cell bound `F(x)` inside the cell. Below the regions, `asinh x` rounds to `x` for `x ≤ 2^-13`, and `acosh 1 = 0`. The default build keeps the axioms, because the proofs cost minutes of kernel time. `atanhf` keeps its axiom.
