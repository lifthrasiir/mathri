# `mathri_sinhf_*`, `mathri_coshf_*`, `mathri_tanhf_*`: binary32 hyperbolic functions

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions). Latency is ns per call with each input depending on the previous result, throughput ns per element. The first column runs the programs with FMA, the second the FMA-free ones (`-DMATHRI_NO_FMA`).

| Function | With FMA (ns) | Without FMA (ns) |
|---|---|---|
| libm `sinhf` | 9.4 / 2.4 | |
| `mathri_sinhf_cr` | 18.6 / 3.7 | 18.9 / 3.7 |
| `mathri_sinhf_cr_x4` | 22.3 / 2.9 | 22.0 / 3.1 |
| `mathri_sinhf_cr_x8` | 33.3 / 2.8 | 34.3 / 2.8 |
| `mathri_sinhf_cr_x16` | 51.9 / 2.8 | 51.8 / 2.9 |
| `mathri_sinhf_p0` | 17.6 / 3.6 | 18.5 / 3.5 |
| `mathri_sinhf_p0_x4` | 22.7 / 3.3 | 20.6 / 2.5 |
| `mathri_sinhf_p0_x8` | 35.3 / 3.1 | 29.7 / 2.4 |
| `mathri_sinhf_p0_x16` | 54.3 / 3.0 | 45.6 / 2.5 |
| `mathri_sinhf_in` | 22.5 / 4.8 | |
| `mathri_sinhf_in_x4` | 28.9 / 4.1 | |
| `mathri_sinhf_in_x8` | 39.5 / 3.9 | |
| `mathri_sinhf_in_x16` | 67.7 / 3.9 | |
| libm `coshf` | 8.7 / 1.8 | |
| `mathri_coshf_cr` | 15.8 / 3.0 | 15.9 / 3.0 |
| `mathri_coshf_cr_x4` | 18.6 / 2.4 | 18.9 / 2.4 |
| `mathri_coshf_cr_x8` | 30.3 / 2.2 | 30.4 / 2.2 |
| `mathri_coshf_cr_x16` | 48.7 / 2.5 | 48.8 / 2.5 |
| `mathri_coshf_p0` | 17.3 / 3.3 | 15.7 / 2.9 |
| `mathri_coshf_p0_x4` | 19.9 / 2.7 | 16.9 / 2.1 |
| `mathri_coshf_p0_x8` | 29.9 / 2.5 | 28.4 / 2.0 |
| `mathri_coshf_p0_x16` | 45.0 / 2.5 | 38.8 / 2.1 |
| `mathri_coshf_in` | 21.5 / 4.4 | |
| `mathri_coshf_in_x4` | 24.3 / 3.5 | |
| `mathri_coshf_in_x8` | 35.8 / 3.2 | |
| `mathri_coshf_in_x16` | 56.5 / 3.1 | |
| libm `tanhf` | 15.6 / 3.8 | |
| `mathri_tanhf_cr` | 20.0 / 4.6 | 19.6 / 4.6 |
| `mathri_tanhf_cr_x4` | 22.8 / 2.9 | 22.5 / 2.9 |
| `mathri_tanhf_cr_x8` | 34.6 / 2.7 | 35.2 / 2.7 |
| `mathri_tanhf_cr_x16` | 58.8 / 3.0 | 58.8 / 3.0 |
| `mathri_tanhf_p0` | 20.0 / 4.1 | 19.6 / 4.5 |
| `mathri_tanhf_p0_x4` | 23.6 / 3.3 | 20.6 / 2.6 |
| `mathri_tanhf_p0_x8` | 37.9 / 3.2 | 32.2 / 2.4 |
| `mathri_tanhf_p0_x16` | 56.9 / 3.2 | 52.6 / 2.9 |
| `mathri_tanhf_in` | 25.0 / 5.2 | |
| `mathri_tanhf_in_x4` | 29.5 / 4.2 | |
| `mathri_tanhf_in_x8` | 42.0 / 3.9 | |
| `mathri_tanhf_in_x16` | 69.9 / 3.9 | |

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

The axiom of `tanhf` is proved there as well (`Mathri.TMD.tanhf_tmd_proved`, restated as `MathriTMD.tanhf_cr`). `tanh` is no sum of geometric sequences, but in a block of lanes `z = c + jh`, with `E = e^(2c)`, `p = 1/(1 + E)`, `q = 1 - p` and `X = e^(2jh) - 1 ≥ 0`, `tanh z = 1 - 2p/(1 + qX)`: a series in the powers of `X`, whose remainder after `D` terms is at most `2p·(qX)^(D+1)`. The rows of `X^n` are built once per region by doubling, as sums of nonnegative terms, and each block needs only its scalars `1 - 2p` and `2p·q^n`, from its `E`, which the check carries from block to block (`Mathri.LaneGeo.checkT` in [`Mathri/F32/LaneTanh.lean`](../Mathri/F32/LaneTanh.lean), proved sound in [`Mathri/F32/TanhReal.lean`](../Mathri/F32/TanhReal.lean)). [`tools/gen_tanhf_cert.py`](../tools/gen_tanhf_cert.py) writes one region per binade from `2^-13` to `10` (`Mathri.Sinh.F32.CR.TanhCert`), with blocks of 2<sup>13</sup> to 2<sup>16</sup> lanes and 3 to 7 powers of `X`. Below `2^-13`, `tanh x` rounds to `x`, with both ends of the margin.

The exhaustive test `tests/exhaustive_sinf_cr.c` checks each function against MPFR on all 2<sup>32</sup> words, bit for bit (`tools/check_c.py`, with `ONLY` to select the function).

## Interval version

`mathri_sinhf_in`, `mathri_coshf_in` and `mathri_tanhf_in` return strict enclosures `[lo, hi]` of their functions (`SinhSpec32In`, `CoshSpec32In`, `TanhSpec32In` in `Mathri/Sinh/Spec.lean`; theorems `Mathri.Sinh.sinhInFn_spec`, `coshInFn_spec`, `tanhInFn_spec` in [`Mathri/Sinh/F32/IN/Spec.lean`](../Mathri/Sinh/F32/IN/Spec.lean)). They are the binary64 kernels of `mathri_<f>_cr` without the final rounding, run on `|x|` (and negated for a negative `x` in the odd `sinh` and `tanh`), inside the interval shell of [`mathri_sinf_in`](sinf.md#interval-version) (`trigInShell`, [`Mathri/Sinh/F32/IN/Fn.lean`](../Mathri/Sinh/F32/IN/Fn.lean)). Below 2<sup>-12</sup> the ends need no kernel ([`Mathri/Real/HypTiny.lean`](../Mathri/Real/HypTiny.lean)):

- `sinh x` lies strictly between `x` and its neighbour away from zero (`x < sinh x ≤ x + x³/2` for `x > 0`);
- `tanh x` lies strictly between `x` and its neighbour towards zero (`x - x³/2 ≤ tanh x < x`);
- `cosh x` lies strictly between `1` and its successor (`1 < cosh x < 1 + 2^-23` for `x ≠ 0`).

`±0` gives `[x, x]` for `sinh` and `tanh` and `[1, 1]` for `cosh`. Past the main paths:

- where `|sinh x|` or `cosh x` reach 2<sup>128</sup> (from the word `0x42b2d4fd` up), the ends are the largest finite binary32 and `+∞`, negated and swapped for a negative `x` in `sinh`;
- from `|x| ≥ 10` up, `1 - 2^-27 ≤ tanh |x| < 1` lies between `1` and its predecessor.

`±∞` give `[x, x]`, `[+∞, +∞]` and `[±1, ±1]`.

The strict axioms `Mathri.TMD.sinhf_in_tmd`, `coshf_in_tmd` and `tanhf_in_tmd` ([`Mathri/Sinh/F32/IN/TMD.lean`](../Mathri/Sinh/F32/IN/TMD.lean), `tools/tmd_sinhf.c <f> in`) take the margins of the `_cr` axioms (28, 6 and 36 times 2<sup>-53</sup>·|F|) plus 2<sup>-150</sup>, on the words from 2<sup>-12</sup> up to the main paths' limits. They list 14, 3 and 15 positive hard inputs with their ends, which the programs take as exceptions for both signs. The 2<sup>-150</sup> keeps `+0` out of reach of the kernels' values (`kerMain`), and `sinh x` and `tanh x` are nonzero on a nonzero `x`.

## Directed rounding modes

`mathri_sinhf_p0`, `mathri_coshf_p0`, `mathri_tanhf_p0` and their SPMD versions have no rounding-mode guard: they are faithful in every rounding mode (theorems `Mathri.Sinh.F32.Inst.{sinhf,coshf,tanhf}_p0_any`, listed in `Mathri.Registry.anyModes32`; proofs in `Mathri/Sinh/F32/AnyMode/`). Each binary64 operation rounds in the caller's mode and is bounded by twice its round-to-nearest error. In any mode the kernel of `cosh` is within `2^-44·cosh a` and that of `sinh` within `2^-41·sinh a` (`2^-51` on the polynomial below 1/8). `tanh`, their quotient, is within `2^-34·tanh a`, with the division bounded by `Mathri.F64.divM_err` ([`Mathri/F64/ModeDiv.lean`](../Mathri/F64/ModeDiv.lean)). The last rounding, to binary32, is on the words (`Mathri.F32.rndWF`, see [expf.md](expf.md#directed-rounding-modes)). It also raises underflow on a subnormal result, so the programs no longer raise it separately. Round-to-nearest results are those of before.

On the M4, in round-to-nearest:
- `sinhf`: 17.1 / 3.7 with the guard, 17.6 / 3.6 without.
- `coshf`: 14.4 / 3.0 with the guard, 17.3 / 3.3 without.
- `tanhf`: 19.3 / 4.0 with the guard, 20.0 / 4.2 without.
- The x16 versions lose about 0.5 ns per element.

In round-down the three scalar functions are 17.5 / 3.7, 17.1 / 3.4 and 20.1 / 4.0, where the guard's mode switch cost 35.1 / 35.6, 33.2 / 34.3 and 37.6 / 38.6.

In round-down, round-up and round-toward-zero, `mathri_<f>_cr` and its SPMD versions return the end of `mathri_<f>_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)). Past the overflow threshold that end is the largest finite binary32 or `±∞`, as IEEE 754 rounds in those modes. They run `mathri_<f>_cr`'s own program first in round-to-nearest, for its exception flags.

On an Apple M4, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` and `-frounding-math`, latency / throughput in ns (round-up and round-toward-zero within 7% of round-down):

| Function | RN | RD |
|---|---|---|
| `mathri_sinhf_cr` | 18.8 / 3.9 | 50.0 / 50.6 |
| `mathri_sinhf_cr_x16` | 53.3 / 2.9 | 151.9 / 9.3 |
| `mathri_coshf_cr` | 16.0 / 3.4 | 50.0 / 50.8 |
| `mathri_coshf_cr_x16` | 49.2 / 2.5 | 129.7 / 7.9 |
| `mathri_tanhf_cr` | 21.1 / 4.1 | 53.6 / 54.4 |
| `mathri_tanhf_cr_x16` | 59.0 / 3.0 | 156.0 / 9.6 |
