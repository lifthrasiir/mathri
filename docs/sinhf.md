# `mathri_sinhf_*`, `mathri_coshf_*`, `mathri_tanhf_*`: binary32 hyperbolic functions

## Programs

The three functions share the binary64 kernel of [`expf`](expf.md) (`efKerF` in `Mathri/Exp/F32/Fn.lean`), run at `a = |x|` and at `-a`, and round once to binary32 (`Mathri/Sinh/F32/Fn.lean`). With `E⁺ ≈ e^a` and `E⁻ ≈ e^-a` the two results, each within `13·2^-55` of its exponential relatively, and `ux` the word of `x`, `ax = ux & 0x7fffffff`:

    coshf:  y = (E⁺ + E⁻)·0.5
    sinhf:  a < 1/8:   y = a + a³·(S3 + a²·(S5 + a²·(S7 + a²·S9)))      a³ as (a·a²)
            otherwise: y = (E⁺ - E⁻)·0.5
    tanhf:  y = (sinh's y)/(cosh's y)

`S3 … S9` are the binary64 values nearest to `1/6`, `1/120`, `1/5040` and `1/362880` (`Mathri/Sinh/F32/Inst.lean`); the polynomial is evaluated in binary64, and the kernel checks them (`ShPolyInst`) against rational bounds. The halving is exact, and the program for `sinhf` and `tanhf` runs the kernel of `expf` only off the polynomial. `sinhf` and `tanhf` are odd: they flip the sign of the result for a negative `x`, and `coshf` is even, so all three work on `ax` and the exceptions of `_cr` are keyed on it.

The errors, relative to the function, in units of `2^-53` (`Mathri/Sinh/F32/Kernel.lean`, `Poly.lean`):

| | kernel | bound | theorem |
|---|---|---|---|
| `coshf` | `(E⁺ + E⁻)·0.5` | 5 | `coshKer_spec`: `E⁺ + E⁻` rounds once |
| `sinhf`, `a < 1/8` | the polynomial | 2 | `shPoly_spec` in `Poly.lean`, for `2^-149 ≤ a ≤ 1/8`: the truncation after `a^9` and the roundings (`sh_horner`, `sh_outer`) |
| `sinhf`, `a ≥ 1/8` | `(E⁺ - E⁻)·0.5` | 28 | `sinhBig_spec`: `E⁺ + E⁻ ≤ 8.2·(E⁺ - E⁻)` there (`Mathri.Real.cosh_le_coth8`), which amplifies the errors of the exponentials |
| `tanhf`, `a < 10` | the quotient | 36 | `tanhKer_spec`: 28 + 5 for the operands, one rounding for the quotient (`tanh_err`) |

`sinhKer_spec` puts the two cases of `sinhf` together at 28. The exponentials are the kernel of `expf` extended past its own range: `sinhf` and `coshf` run it up to the overflow threshold below, `x/log 2` up to 130 where `expf` stops at 128 (the proofs of its reduction and scaling take `k ≤ 8320`; the programs are the same). Every kernel stays below `2^128·(1 - 2^-21)`.

The ends of the range:

| | `ax` | result |
|---|---|---|
| `sinhf` | `≥ 0x42b2d4fd` | `±∞` for a finite `x` (`|sinh x| ≥ 2^128`) and for `±∞` |
| `coshf` | `≥ 0x42b2d4fd` | `+∞` for a finite `x` and for `±∞` |
| `tanhf` | `≥ 0x41200000` (`|x| ≥ 10`) | `±1` for a finite `x` and for `±∞` (`RN(tanh x) = ±1`: `tanh_rn_one`) |

`0x42b2d4fd` is `0x1.65a9fap6`, the least binary32 whose `sinh` and `cosh` reach `2^128`, which lies above the largest finite value and half its ulp. No binary32 has `sinh` or `cosh` between `2^128 - 2^103` and `2^128` (`Mathri/Sinh/Spec.lean`). NaN gives NaN, and `sinhf` and `tanhf` return `±0` on `±0`. `ZeroOK` checks by evaluation that `±0` come back, with and without the exceptions of `_cr`.

With the kernels within `28`, `5` and `36·2^-53` of the functions, far below half an ulp, `mathri_sinhf_p0`, `mathri_coshf_p0` and `mathri_tanhf_p0` are faithful with no axiom (`sinhfFn_faithful`, `coshfFn_faithful` and `tanhfFn_faithful` in [`Mathri/Sinh/F32/Spec.lean`](../Mathri/Sinh/F32/Spec.lean); the programs are `Mathri.Sinh.F32.Inst`). The exhaustive test `tests/exhaustive_sinf.c` checks them on all 2<sup>32</sup> words against MPFR (through the reference table of the function, `tests/reftab.h`), with the special inputs above.

The programs use no FMA, so each is its own FMA-free program and gives the same bits on every target.

## Correct rounding

`mathri_<f>_cr` is the same program with the hard cases of its TMD axiom as exceptions, keyed on the word of `|x|`. The axioms `Mathri.TMD.sinhf_tmd`, `coshf_tmd` and `tanhf_tmd` in [`Mathri/Sinh/F32/CR/TMD.lean`](../Mathri/Sinh/F32/CR/TMD.lean) take the margin `c·2^-53·|F|` around every input of the domain, with `c` = 28, 6 and 36 (the kernel bounds, `coshf`'s rounded up from 5). The domain is the words `0 … 0x42b2d4fc` for `sinhf` and `coshf`, below the overflow threshold, and `0 … 0x411fffff` for `tanhf`, below 10: the functions are odd or even, so the words of `x ≥ +0` suffice. [`tools/tmd_sinhf.c`](../tools/tmd_sinhf.c) decided them with MPFR, with `F` enclosed at 128 bits by directed roundings and an input listed exactly when `RN(lo - b)` and `RN(hi + b)` differ, and found 13, 3 and 13 hard cases. The exceptions return the listed words; `HardOK` checks only that the words are finite binary32 values (`sinhf_hard`, `coshf_hard`, `tanhf_hard`), and the axiom gives their values. The three promises are `sinhfFn_cr`, `coshfFn_cr` and `tanhfFn_cr` in `Spec.lean`, under `HypTMD`.

The axioms of `sinhf` and `coshf` are also proved, in the optional target `MathriTMD` (`python tools/buildpar.py --root MathriTMD`): `Mathri.TMD.sinhf_tmd_proved` and `coshf_tmd_proved` in [`Mathri/Sinh/F32/CR/TMDProof.lean`](../Mathri/Sinh/F32/CR/TMDProof.lean) have the axioms' statements and rest on Lean's standard axioms alone, and `MathriTMD.sinhf_cr` and `coshf_cr` restate the two programs with them. Below `2^-13` the proof is in closed form: `sinh x` rounds to `x` and `cosh x` to `1`, with both ends of the margin. From `2^-13` up, the inputs of each binade `x = (2^23 + J)·2^(e-23)` are a sum or difference of two geometric sequences, `F = (A·ρ^J ± B·ρ^-J)·2^(E0-150)` with `ρ = e^(2^(e-23))`; [`tools/gen_sinhf_cert.py`](../tools/gen_sinhf_cert.py) writes one region per function and binade (`Mathri.Sinh.F32.CR.Cert`), whose lanes the kernel checks against the margin 65536 at a time (`Mathri.LaneGeo.checkH` in [`Mathri/F32/LaneHyp.lean`](../Mathri/F32/LaneHyp.lean)). A flagged lane is a listed hard case, checked with no margin to round to its word, or is checked alone. The default build keeps the axioms, because the proofs cost minutes of kernel time.

The exhaustive test `tests/exhaustive_sinf_cr.c` checks each function against MPFR on all 2<sup>32</sup> words, bit for bit (`tools/check_c.py`, with `ONLY` to select the function).
