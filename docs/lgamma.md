# `mathri_lgammaf_*`: binary32 `lgamma`

ISO C's `lgamma`: `log |Γ(x)|`, with no `signgam` (mathri keeps no global state; for `x > 0`, `Γ(x) > 0`, and for `x < 0` its sign is that of `(-1)^⌈-x⌉`, which needs no `lgamma_r`).

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. `lgammaf` is the system libm's. The programs use no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `lgammaf` | 139 / 71.3<br>(139 / 71.1) | 140 / 68.4<br>(140 / 68.6) | 139 / 69.1<br>(140 / 68.8) | 140 / 68.7<br>(139 / 69.4) |
| `mathri_lgammaf_cr` | 217 / 66.9<br>(217 / 66.6) | 211 / 80.9<br>(211 / 80.7) | 211 / 80.9<br>(211 / 80.7) | 211 / 80.8<br>(211 / 80.5) |
| `mathri_lgammaf_cr_x4` | 384 / 78.2<br>(383 / 78.3) | 384 / 78.3<br>(383 / 78.2) | 384 / 78.2<br>(383 / 78.1) | 384 / 78.2<br>(383 / 78.2) |
| `mathri_lgammaf_cr_x8` | 560 / 62.5<br>(559 / 62.2) | 561 / 62.6<br>(560 / 62.2) | 559 / 62.5<br>(559 / 62.2) | 560 / 62.5<br>(559 / 62.3) |
| `mathri_lgammaf_cr_x16` | 941 / 56.5<br>(934 / 56.4) | 941 / 56.6<br>(934 / 56.5) | 939 / 56.4<br>(935 / 56.5) | 939 / 56.5<br>(935 / 56.5) |

`mathri_lgammaf_p0` runs this program. The `p0` program (a work version) measured 216 / 68.8 in RN and 224 / 84.5 in RD: no faster.

## Programs

Both programs compute `log |Γ(x)|` in binary64 and round once to binary32 (`Mathri/Lgamma/F32/Model.lean`, its MathriIR program in `Mathri/Lgamma/F32/Fn.lean`). On `z = (double)x`, every operation rounding in the caller's mode:

    -42.5 ≤ x < 0x1.18522p5     log |y|, y the kernel of tgammaf            (lkerM)
    0x1.18522p5 ≤ x < x₀        Stirling's series                           (stirM)
    x = x₀ = 0x1.895f1cp121     2^128 - 2^102
    x > x₀                      2^200, the overflow
    x < -42.5                   the reflection                              (reflM)

- **The logarithm** (`logM`, `Mathri/Lgamma/F32/Log.lean`) is `asinhf`'s CellPoly logarithm `L(u) ≈ log(1 + u)` (`Mathri.Asinh.cpLogM`, [cellpoly.md](cellpoly.md)), stretched to every binary64 `2^-190 ≤ v ≤ 2^191`: `w = 1/v` below 1, `w·2^-64` above `2^128`, `w + w` below 2 (which keeps `w - 1` away from `L`'s lower limit `2^-13`), then `L(w - 1)` plus `64·ln 2` or minus `ln 2`, negated for `v < 1`. `logM_err`: within `(9·|log v| + 16)·2^-52`.
- **The kernel's path** (`Mathri/Lgamma/F32/Ker.lean`): `y` is `tgammaf`'s binary64 kernel ([tgamma.md](tgamma.md#programs), relative error `2^-50`, `2^-48` or `2^-46` by region), called as a function (`lgammaf_gamma`), and the result `logM(|y|)`. On this domain `2^-176 ≤ |Γ(x)| ≤ 2^150` (`abs_gamma_ge`), inside the logarithm's.
- **Stirling's series** (`Mathri/Lgamma/F32/Stir.lean`, `StirTail.lean`), for `35 ≤ y ≤ 2^123`: `(y - 1/2)·(log y - 1) + (C0 + s)`, `C0 ≈ (log 2π - 1)/2`, `s = iy·(S1 + i2·(S3 + i2·(S5 + i2·S7)))` with `iy = 1/y`, `i2 = iy²` (Horner's scheme). The remainder of the series is bounded in `Mathri/Real/Stirling.lean` (`Mathri.Real.abs_stirE_le`, from Binet's formula), `log 2π` in `Mathri/Real/Log2Pi.lean`. `stir_err`: within `16·2^-52·log Γ(y)`.
- **The reflection** (`Mathri/Lgamma/F32/Refl.lean`), for `x < -42.5`: with `a = -z`, `i` the integer next to `a` (`(a + 1.5·2^52) - 1.5·2^52`), `f = |a - i|` and `g = 1 - f` (both exact multiples of `2^-18`), `P = Γ(f)·Γ(g) = π/|sin πx|` from the kernel of `tgammaf` twice, and the result `log P - S(1 - z)`, since `|Γ(x)|·Γ(1 - x) = π/|sin πx|`. `refl_err`: within `32·2^-52·|log |Γ(x)||`.
- **The overflow** (`Mathri/Lgamma/F32/Ovf.lean`): `x₀ = 0x1.895f1cp121` is the first binary32 with `log Γ(x)` past the overflow threshold `2^128 - 2^103` (`lgam_ovf`); at its predecessor `0x1.895f1ap121`, `log Γ(x) ≤ maxR - 2^102` (`lgam_le_top`), from Stirling's bounds (`logGamma_near`) and FloatLib's interval logarithm. Stirling's path stays finite up to there. `log Γ(x₀) ≈ (1 - 1.5·2^-26)·2^128` itself lies below `2^128`: rounding down or toward zero gives the largest binary32 without overflow, so at `x₀` the program rounds `2^128 - 2^102`, which rounds the same way in every mode and raises overflow only in the modes that round to infinity; above `x₀`, `2^200` raises it in every mode (`core_ovf`).

`Mathri.Lgamma.core_err` (`Mathri/Lgamma/F32/Err.lean`) puts the paths together into one bound `lgB(x, l) = (A·|l| + B)·2^-52` on `|y - l|`, `l = log |Γ(x)|`:

| `x` | `(A, B)` | path |
|---|---|---|
| `x ≥ 0x1.18522p5` | `(16, 0)` | Stirling's series |
| `x < -42.5` | `(32, 0)` | the reflection |
| `|x| < 2^-18` | `(9, 21)` | `log` of the kernel, its small path |
| `-2.5 ≤ x < 6.5` | `(9, 33)` | `log` of the kernel, its balanced products |
| elsewhere | `(9, 81)` | `log` of the kernel, its blocked products |

The absolute part `B` comes from the kernel's relative error, which the logarithm turns into an absolute one. It matters only near the zeros of `log |Γ|`: at `1` and `2`, and two in each interval `(-n-1, -n)` for `n ≥ 2` while `|Γ|` there still reaches 1 (to `n = 9` or so for binary32 inputs).

`±0` and the negative integers give `+∞` (divide-by-zero), `1` and `2` give `+0`, `±∞` give `+∞`, NaN gives NaN (`endsF`, `Mathri/Lgamma/F32/Ends.lean`). Neither program has an FMA: the same program serves the ladder with FMA and the FMA-free one.

## Correct rounding

`mathri_lgammaf_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_tgammaf_cr`: the axiom `Mathri.TMD.lgammaf_cell` (`Mathri/Lgamma/F32/CR/TMD.lean`) says that the interval of radius `lgB(x, l)` around `|l|` lies in one cell of the 25-bit grid (binary32 values and their midpoints), which rounds as `l` does in every mode (`Mathri.F32.isRound_of_cell_signed`), except at 991 listed inputs. These are exceptions that return the binary64 midpoint of the listed cell, of the listed sign, read through a two-level perfect hash of the word (`Mathri.Lgamma.ExHash2`, `Mathri/Lgamma/F32/Hash2.lean`): the bucket `(w·m1 mod 2^32) >> 24` picks a displacement `D` (256 of them, 16 bits), the slot is `((w·m2 mod 2^32) >> 22) xor D`, and two tables of 1024 slots hold the keys and the binary64 words (13 KB in all). A single multiplicative perfect hash (`tools/exhash.py`) of 991 keys needs `2^15` slots. The tables are data in `Mathri/Lgamma/F32/CR/Exc.lean`, checked against the list in 16 parts (`CR/ExcCert/Slots<c>.lean`, joined by `CR/ExcCert/Slots.lean`) so that the kernel checks them in parallel.

`Mathri.Lgamma.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`LgammaSpec32RM`: within the binary32 range, rounded as `log |Γ(x)|`; past it, the overflow of the mode), and `Gen.cr` keeps the family's promise in round-to-nearest. The directed modes are in `Mathri.Registry.crModes32`. `#print axioms` gives Lean's three and `Mathri.TMD.lgammaf_cell`.

The bound is relative plus an absolute floor, `(A·|l| + B)·2^-52`, rather than the purely relative `2^-49·|l|` of the precedents: near the zeros of `log |Γ|` the result is tiny and the program's error there is absolute (about `2^-46`), which no relative bound covers. The axiom comes from [`tools/tmd_lgammaf_cell.c`](../tools/tmd_lgammaf_cell.c) `reg`: every binary32 below `x₀`, first in double-double (within `2^-90 + 2^-110·|l|`), then with MPFR for the inputs whose double-double value, widened by `lgB` and the double-double's own error, meets the grid. 991 inputs listed (992 sent to MPFR), in 7778 s on 3 threads of an Apple M4. By path: 494 with `-2.5 ≤ x < 6.5` (most of them near the zeros `1` and `2`, by the absolute part), 209 with `|x| < 2^-18`, 142 on Stirling's series, 90 elsewhere on the kernel (among them the negative zeros) and 56 on the reflection.

The scan's output is the list between the markers, byte for byte (the audit command is in the header of `TMD.lean`). [`tools/gen_lgammaf.py`](../tools/gen_lgammaf.py) checks each listed cell and sign against mpmath and writes the exceptions and both `Gen` modules.

## The `p0` program

A work version, which no public name runs: the same binary64 with the last rounding `Mathri.F32.rndBIR` (a binary32 at least as close to `y` as `RN(y)`, with no rounding-mode guard), so within an ulp of `l` wherever `|y - l| ≤ ulp(l)/2` (`Mathri.F32.faithful_of_le`). That holds for every input the axiom does not list (`y` and `l` then share a cell of the 25-bit grid, half an ulp wide) and for a listed input with `|l| ≥ 81/(2^27 - 32)` by its cell, where `lgB ≤ (32·|l| + 81)·2^-52 ≤ 2^-25·|l|`. The other listed inputs, near the zeros of `log |Γ|`, are its exceptions (44 of them, `Mathri/Lgamma/F32/P0/Exc.lean`). `Mathri.Lgamma.F32.P0.Gen.any` proves it within an ulp in every mode (`lgP0Fn_spec`, `Mathri/Lgamma/F32/P0/Spec.lean`); unlike `mathri_tgammaf_p0` it depends on the axiom `Mathri.TMD.lgammaf_cell`, as `mathri_exp2m1f_p0` does on its own.
