# `mathri_lgammaf_*`: binary32 `lgamma`

ISO C's `lgamma`: `log |Γ(x)|`, with no `signgam` (mathri keeps no global state; for `x > 0`, `Γ(x) > 0`, and for `x < 0` its sign is that of `(-1)^⌈-x⌉`, which needs no `lgamma_r`).

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). A cell with one timing is of a program that uses no FMA, or that was timed with FMA only. The `_cr` cells with FMA are of the program that `mathri_lgammaf_cr_all` runs now, before the present `mathri_lgammaf_cr` ([below](#the-cells-of-_cr-with-fma)), which has not been measured on the M4.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `lgammaf` | 139 / 71.3 | 140 / 68.4 | 139 / 69.1 | 140 / 68.7 |
| glibc `lgammaf` | 110 / 62.0 | 111 / 61.9 | 111 / 61.8 | 110 / 61.8 |
| CORE-MATH `lgammaf` | 88.6 / 53.0 | 88.7 / 52.3 | 88.6 / 52.2 | 88.6 / 52.4 |
| `mathri_lgammaf_cr` | 56.6 / 14.4<br>(217 / 68.4) | 212 / 83.8<br>(211 / 82.8) | 212 / 83.7<br>(211 / 82.6) | 212 / 83.8<br>(211 / 82.7) |
| `mathri_lgammaf_cr_x4` | 383 / 78.3<br>(382 / 78.4) | 383 / 78.4<br>(383 / 78.4) | 383 / 78.4<br>(383 / 78.5) | 383 / 78.3<br>(383 / 78.5) |
| `mathri_lgammaf_cr_x8` | 562 / 62.3<br>(561 / 62.3) | 561 / 62.4<br>(561 / 62.4) | 561 / 62.4<br>(562 / 62.3) | 562 / 62.5<br>(561 / 62.5) |
| `mathri_lgammaf_cr_x16` | 943 / 56.8<br>(950 / 56.6) | 944 / 56.8<br>(948 / 56.7) | 943 / 56.9<br>(948 / 56.7) | 944 / 56.9<br>(949 / 56.7) |
| `mathri_lgammaf_in` | 234 / 70.0<br>(234 / 70.3) | 228 / 85.2<br>(228 / 84.8) | 228 / 84.9<br>(228 / 85.0) | 228 / 85.2<br>(228 / 85.3) |
| `mathri_lgammaf_in_x4` | 382 / 79.9<br>(382 / 79.9) | 382 / 80.0<br>(383 / 80.1) | 383 / 80.0<br>(383 / 80.1) | 383 / 79.9<br>(383 / 80.1) |
| `mathri_lgammaf_in_x8` | 566 / 64.1<br>(566 / 64.1) | 567 / 64.1<br>(567 / 64.0) | 567 / 64.0<br>(566 / 64.0) | 567 / 64.1<br>(567 / 64.0) |
| `mathri_lgammaf_in_x16` | 961 / 58.2<br>(960 / 58.1) | 960 / 58.3<br>(959 / 58.2) | 960 / 58.2<br>(959 / 58.1) | 960 / 58.3<br>(960 / 58.1) |

`mathri_lgammaf_p0` runs [the fast program](#the-fast-p0) in round-to-nearest, and `mathri_lgammaf_p0_any` (the program above, with the CellPoly logarithm and the same promise) in the other modes.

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

## The fast p0

`mathri_lgammaf_p0` (`Mathri/Lgamma/F32/P0/FastFn.lean`, `FastSpec.lean`, `GenFast.lean`) keeps the kernel's path of `mathri_lgammaf_cr` but takes the logarithm of `|y|` from the binary64 `mathri_log_p26` ([log.md](log.md)) in place of the CellPoly one, which is most of the cost: no tables of cells, no stretching to `2^-190 ≤ v ≤ 2^191`. For `|x|` in the kernel's domain (`-42.5 ≤ x < 0x1.18522p5`, `Mathri.Lgamma.lgRegionB`) the result is `l' = log_p26(|y|)`. The error of `y` and `Mathri.Real.log_rel` put `l' ` within `2^-25·|log |Γ(x)||` of `log |Γ(x)|` once `|l'| ≥ 2^-16` (`fast_real`), and rounding `l'` on its words then lands within an ulp (`lgFastF_close`). Where `|l'| < 2^-16` (near `1` and `2`, whose relative error is absolute-sized) and outside the kernel's domain, the program is the slow `mathri_lgammaf_p0_any`: Stirling, the reflection, the overflow and the specials are its. The promise is `±2^0` ulp in round-to-nearest; the other modes run `mathri_lgammaf_p0_any` (`Mathri.Registry.altModes32`). The FMA-free ladder runs `mathri_log_p26`'s FMA-free variant.

## The cells of `_cr` with FMA

With FMA, `mathri_lgammaf_cr` in round-to-nearest takes the 44 cells and the reduction of `mathri_tgammaf_cr` ([tgamma.md](tgamma.md#the-cells-of-_cr-with-fma)) on `-2.4375 < x < 3.0625` (`Mathri.Lgamma.F32.CR.Estrin.Gen`, written by [`tools/gen_lgammaf_estrin.py`](../tools/gen_lgammaf_estrin.py)):

    L = c0 + c1·h + … + c11·h^11        log |Γ(x)·(x - n)| next to a pole n, log Γ(x) elsewhere
    v = i < 24 ? |x - n| : 1            a select
    (float)(L - log v)

`log v` comes from the word of `v` and a table of 32 pairs `(c, -log c)`: `v = 2^k·z`, `r = z·c - 1` exact with `|r| ≤ 1/63`, and `log v = k·log 2 - log c + r + r²·q(r)` with `q` of degree 5. It runs beside the polynomial. The interval around `1` has `c = 1`, so `v = 1` gives exactly `0` and one path serves both sides. The other inputs and the other modes run the program above as a cold function (`lgammaf_cr_slow`), and so does the whole FMA-free build.

The result is within `(5·|l| + 49)·2^-53` of `l = log |Γ(x)|`, less than the `(9·|l| + 33)·2^-52` of `Mathri.TMD.lgammaf_cell` there. The 991 inputs which that axiom lists are checked one by one against the binary64 that decides them in the program above, and need no exception here. The proof: `Log`, `LogErr` (the logarithm), `Check` (a cell, against one Taylor model of `log Γ(3 + t)` and the logarithms of the factors `t + a`), `Fn`, `Spec`.

Its effect, on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18.1.3, `-O3 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; round-to-nearest, `|x| ≤ π/2`, latency / throughput. Each cell is the minimum of ten runs, five in each of two link orders. The latencies vary by up to 19% between runs; three to five of the ten throughputs of each program were between 1.15 and 2.03 times the minimum. The new program was timed as printed from Lean, before `c/` had it.

| Function | CORE-MATH | `cr`, before (`cr_all`) | `cr` |
| --- | ---: | ---: | ---: |
| `lgammaf` | 86.4 / 51.2 | 187.7 / 89.5 | 43.0 / 17.1 |

The SPMD versions run the program for every input alone: a lane that leaves the new path would run it by itself, and outside round-to-nearest every lane would.

The printed C agrees with CORE-MATH on all 2<sup>32</sup> inputs in round-to-nearest.

## Correct rounding

`mathri_lgammaf_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_tgammaf_cr`: the axiom `Mathri.TMD.lgammaf_cell` (`Mathri/Lgamma/F32/CR/TMD.lean`) says that the interval of radius `lgB(x, l)` around `|l|` lies in one cell of the 25-bit grid (binary32 values and their midpoints), which rounds as `l` does in every mode (`Mathri.F32.isRound_of_cell_signed`), except at 991 listed inputs. These are exceptions that return the binary64 midpoint of the listed cell, of the listed sign, read through a two-level perfect hash of the word (`Mathri.Lgamma.ExHash2`, `Mathri/Lgamma/F32/Hash2.lean`): the bucket `(w·m1 mod 2^32) >> 24` picks a displacement `D` (256 of them, 16 bits), the slot is `((w·m2 mod 2^32) >> 22) xor D`, and two tables of 1024 slots hold the keys and the binary64 words (13 KB in all). A single multiplicative perfect hash (`tools/exhash.py`) of 991 keys needs `2^15` slots. The tables are data in `Mathri/Lgamma/F32/CR/Exc.lean`, checked against the list in 16 parts (`CR/ExcCert/Slots<c>.lean`, joined by `CR/ExcCert/Slots.lean`) so that the kernel checks them in parallel.

`Mathri.Lgamma.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`LgammaSpec32RM`: within the binary32 range, rounded as `log |Γ(x)|`; past it, the overflow of the mode), and `Gen.cr` keeps the family's promise in round-to-nearest. The directed modes are in `Mathri.Registry.crModes32`. `#print axioms` gives Lean's three and `Mathri.TMD.lgammaf_cell`.

The bound is relative plus an absolute floor, `(A·|l| + B)·2^-52`, rather than the purely relative `2^-49·|l|` of the precedents: near the zeros of `log |Γ|` the result is tiny and the program's error there is absolute (about `2^-46`), which no relative bound covers. The axiom comes from [`tools/tmd_lgammaf_cell.c`](../tools/tmd_lgammaf_cell.c) `reg`: every binary32 below `x₀`, first in double-double (within `2^-90 + 2^-110·|l|`), then with MPFR for the inputs whose double-double value, widened by `lgB` and the double-double's own error, meets the grid. 991 inputs listed (992 sent to MPFR), in 7778 s on 3 threads of an Apple M4. By path: 494 with `-2.5 ≤ x < 6.5` (most of them near the zeros `1` and `2`, by the absolute part), 209 with `|x| < 2^-18`, 142 on Stirling's series, 90 elsewhere on the kernel (among them the negative zeros) and 56 on the reflection.

The scan's output is the list between the markers, byte for byte (the audit command is in the header of `TMD.lean`). [`tools/gen_lgammaf.py`](../tools/gen_lgammaf.py) checks each listed cell and sign against mpmath and writes the exceptions and both `Gen` modules.

## Interval version

`mathri_lgammaf_in` returns a strict enclosure `[lo, hi]` of `log |Γ(x)|` in every rounding mode (`LgammaSpec32In` in `Mathri/Lgamma/Spec.lean`; theorem `Mathri.Lgamma.lgInFn_spec` in [`Mathri/Lgamma/F32/IN/Spec.lean`](../Mathri/Lgamma/F32/IN/Spec.lean), instance in [`Mathri/Lgamma/F32/IN/Gen.lean`](../Mathri/Lgamma/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_lgammaf_cr` (`Mathri.TMD.lgammaf_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the paths of `mathri_lgammaf_cr`, whose error bound is proved in every mode, or the binary64 that `lgammaf_cr` lists for one of its 991 exceptions, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. Every listed cell lies above 2<sup>-149</sup> (`lgNearBig`, decided by the kernel), and so does every unlisted result, by the absolute part of the bound or `lgam_rel_ge`. `1` and `2` give `[+0, +0]`; from `x = 0x1.895f1cp121` the ends are `[max finite, +∞]`; `±0`, the negative integers and `±∞` give `[+∞, +∞]`, NaN NaN.

With FMA and to nearest `mathri_lgammaf_in` runs the kernel of [the cells of `_cr`](#the-cells-of-_cr-with-fma) and the neighbour test `Mathri.F32.nbrF32` (`K = 24·2^52 + 2^44`) where the kernel's value is above `2^-13` in magnitude (`Mathri/Lgamma/F32/IN/Quick.lean`, `lgQuickIn_spec`, in every mode); the program above, a cold function, takes the other inputs and the other modes, and is the FMA-free variant. The cells of `mathri_lgammaf_in` in the table are of the program before.

## The `p0` program

A work version, which no public name runs: the same binary64 with the last rounding `Mathri.F32.rndBIR` (a binary32 at least as close to `y` as `RN(y)`, with no rounding-mode guard), so within an ulp of `l` wherever `|y - l| ≤ ulp(l)/2` (`Mathri.F32.faithful_of_le`). That holds for every input the axiom does not list (`y` and `l` then share a cell of the 25-bit grid, half an ulp wide) and for a listed input with `|l| ≥ 81/(2^27 - 32)` by its cell, where `lgB ≤ (32·|l| + 81)·2^-52 ≤ 2^-25·|l|`. The other listed inputs, near the zeros of `log |Γ|`, are its exceptions (44 of them, `Mathri/Lgamma/F32/P0/Exc.lean`). `Mathri.Lgamma.F32.P0.Gen.any` proves it within an ulp in every mode (`lgP0Fn_spec`, `Mathri/Lgamma/F32/P0/Spec.lean`); unlike `mathri_tgammaf_p0` it depends on the axiom `Mathri.TMD.lgammaf_cell`, as `mathri_exp2m1f_p0` does on its own.

# `mathri_lgamma_*`: binary64 `lgamma`

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing. Outside round-to-nearest the `p0` programs run behind the rounding-mode guard, and `_cr` takes the ends of `_in`.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `lgamma` | 132 / 68.9 | 132 / 67.0 | 132 / 66.8 | 132 / 66.8 |
| glibc `lgamma` | 126 / 67.7 | 160 / 125 | 160 / 125 | 160 / 125 |
| CORE-MATH `lgamma` | 139 / 52.4 | 138 / 53.1 | 138 / 52.9 | 138 / 53.0 |
| `mathri_lgamma_cr` | 142 / 66.2<br>(174 / 90.8) | 273 / 273<br>(308 / 307) | 271 / 273<br>(309 / 307) | 279 / 277<br>(315 / 312) |
| `mathri_lgamma_cr_x2` | 240 / 91.5<br>(272 / 110) | 357 / 180<br>(392 / 198) | 356 / 180<br>(392 / 198) | 360 / 180<br>(394 / 198) |
| `mathri_lgamma_cr_x4` | 434 / 97.8<br>(527 / 122) | 576 / 142<br>(668 / 165) | 577 / 142<br>(668 / 165) | 587 / 144<br>(678 / 167) |
| `mathri_lgamma_cr_x8` | 822 / 99.0<br>(1022 / 124) | 1047 / 130<br>(1254 / 156) | 1048 / 131<br>(1256 / 156) | 1061 / 131<br>(1265 / 157) |
| `mathri_lgamma_in` | 160 / 69.0<br>(191 / 92.7) | 246 / 247<br>(282 / 282) | 246 / 247<br>(282 / 282) | 246 / 247<br>(282 / 282) |
| `mathri_lgamma_in_x2` | 255 / 99.1<br>(288 / 117) | 354 / 179<br>(387 / 196) | 353 / 179<br>(387 / 196) | 353 / 179<br>(387 / 196) |
| `mathri_lgamma_in_x4` | 464 / 106<br>(555 / 129) | 557 / 139<br>(648 / 162) | 557 / 139<br>(648 / 161) | 558 / 139<br>(647 / 162) |
| `mathri_lgamma_in_x8` | 916 / 113<br>(1121 / 139) | 1026 / 128<br>(1231 / 154) | 1024 / 128<br>(1229 / 154) | 1026 / 128<br>(1230 / 154) |
| `mathri_lgamma_p0` | 170 / 77.2<br>(205 / 128) | 260 / 261<br>(292 / 296) | 260 / 261<br>(294 / 295) | 260 / 261<br>(295 / 295) |
| `mathri_lgamma_p0_x2` | 224 / 74.6<br>(275 / 108) | 321 / 161<br>(369 / 186) | 321 / 161<br>(368 / 186) | 321 / 161<br>(368 / 186) |
| `mathri_lgamma_p0_x4` | 317 / 64.5<br>(474 / 107) | 414 / 101<br>(569 / 139) | 414 / 101<br>(569 / 139) | 414 / 101<br>(570 / 139) |
| `mathri_lgamma_p0_x8` | 492 / 59.4<br>(853 / 103) | 595 / 72.9<br>(957 / 118) | 595 / 72.9<br>(958 / 118) | 595 / 72.8<br>(959 / 118) |

The cells of `mathri_lgamma_*` are of the programs before [the quick kernel](#the-quick-kernel); they have not been measured again on the M4.

`mathri_lgamma_cr` is [correctly rounded](#correct-rounding-binary64) and `mathri_lgamma_in` a [strict enclosure](#interval-version-binary64), both on the axiom `Mathri.TMD.lgamma_tmd`.

## The quick kernel

On `-51/32 ≤ x < 77/32` `_cr`, `_in` and `_p0` run the reduction of [`tgamma`'s](tgamma.md#the-quick-kernel), `log |Γ(x)| = log Γ(y) - log |D + Dl|`, and out of it one more C function: for `_cr` the program for every input of [Correct rounding](#correct-rounding-binary64), for `_in` that of [Interval version](#interval-version-binary64), for `_p0` [the program with no axiom](#the-program-with-no-axiom).

- **The table** (`lgT` in `Mathri/Lgamma/F64/QuickData.lean`, [`tools/gen_gammaq.py`](../tools/gen_gammaq.py)): 64 rows of 16 words, a cell of `log Γ(y)` of width `1/32` and degree 10 as in `tgT`, a bound `E_i` of the kernel's error, here absolute, and a threshold `t_i ≥ 2^56·E_i`; certified as `tgT` is (`Mathri.Lgamma.F64.QuickOK.ok`).
- **The logarithm** (`Mathri/Lgamma/F64/QuickLn.lean`, `qLn`): the 256-entry table of the program for every input, `W = m·R - 1` exactly, a polynomial to `W^10` by Estrin's scheme, the high parts summed by two 2Sums: within `2^-66` absolutely on `2^-60 ≤ |D| ≤ 4` (`qLn_spec`).
- **The kernel** (`Mathri/Lgamma/F64/Quick.lean`): the cell less the logarithm by a 2Sum: `q + o` within `E_i` of `log |Γ(x)|`, `E_i` from `2^-59.4` at `y = 13/32` to `2^-62.8` at the other end (`lgQK_spec`).
- **`_cr`** (`lgQCr_spec` in `QuickFn.lean`): `q + (o - E_i)` and `q + (o + E_i)` have the same word; or cold. The bound is absolute, so the test fails oftener as `log |Γ(x)|` gets small, and always at `1` and `2`, whose `+0` the cold program returns.
- **`_in`** (`lgQIn_spec` in `IN/Quick.lean`): for `|q| > t_i`, the ends `q + (o ∓ w)`, `w` half an ulp of `q` less `E_i`, when they are neighbours; or cold.
- **`_p0`** (`lgQP0_spec`): `q + o` for `|q| > t_i`; or cold.

Out of the domain each program calls another one that is not cold, so that SPMD code runs it on its lanes together; the inputs of the domain that fail a test go to a cold copy, lane by lane. For `_p0` it is [`P0.GenFree`](#the-program-with-no-axiom), so that `_p0` rests on no axiom.

## The program with no axiom

`Mathri.Lgamma.F64.P0.GenFree` (the shell `lgIR` in `Mathri/Lgamma/F64/Fn.lean`) is faithful in round-to-nearest with no axiom, with FMA and without. `mathri_lgamma_p0` runs it behind [the quick kernel](#the-quick-kernel). Its programs are in `FnMid.lean` (the middle path), `FnZero.lean` (the zero cells) and `FnBig.lean` beside the shell, on the C functions of `FnPiece.lean`. It shares the cells, the products and Stirling's series of the binary64 `tgamma` and the logarithm kernel of `log2_cr` (`Mathri.Log2.l64KerN`, times `log 2` in double-double: `Mathri.Lgamma.lnK`). Its paths, by `x`:

    |x| < 2^-56:            -log |x|
    -17.5 < x < 8.5:        n = round(x), t = x - n; a zero cell near a zero of log |Γ|, else
                            log Γ(1 + t) from a cell ± log |Π|, Π the product to Γ(x)
    8.5 ≤ x ≤ 184:          log 2 · log2 Γ(x), Stirling's series of tgamma
    184 < x < 2^1015:       Stirling's series in natural logarithm          (+∞ from 2^1015)
    -184 < x ≤ -17.5:       log 2 · log2 |Γ(x)|, the reflection of tgamma
    x ≤ -184:               the reflection in natural logarithm

- **Below `2^-56`** (`Mathri/Lgamma/F64/Tiny.lean`): `|log |Γ(x)| + log |x|| ≤ 4|x|` (`tiny_real`), far below an ulp of `log |x| ≥ 38`: `-log |x|` from `lnK` is within an ulp (`lgTiny_spec`).
- **The middle path** (`-17.5 < x < 8.5`, `Mathri/Lgamma/F64/MidFn.lean`, `Mid*.lean`): `n = RN(x + 1.5·2^52) - 1.5·2^52`, `t = x - n` (exact). The index `2·(n + 17) + [x < n]` picks a zero cell (`Mathri/Lgamma/F64/ZTab.lean`); when `|x - c| ≤ ρ` for its center `c`, a polynomial in `x - c` (`c` a double-double, the first difference exact) gives `log |Γ(x)|` with an error relative to it (`zEv`, `ZCell.lean`, `ZEval.lean`): 28 cells cover the negative zeros from `-2.457` to `-15.99999`, 4 the zeros `1` and `2`. Outside them `|log |Γ(x)|| ≥ 1/64` (`Mathri/Lgamma/F64/Lower.lean`, by certificates of `log |Γ|` at the cells' ends, `Cert/Low.lean`), so an ulp of the result is at least `2^-58`, and an absolute error of `2^-59` suffices. There `log |Γ(x)| = log Γ(1 + t) + σ·log |Π|`: `log Γ(1 + t)` from one of 33 cells of width `1/32` (`Mathri/Lgamma/F64/L1.lean`, within `2^-60`; `(0, 0)` at `t = 0`), and `Π = (x - 1)…(x - n + 1)` for `n ≥ 1` (`σ = 1`, 7 slots) or `t·x·(x + 1)…(x - n - 1)` for `n ≤ 0` (`σ = -1`, 17 slots), as double-double products (`Mathri.Tgamma.ddChain`), then `log |Π| = lnK(|ph|) + pl/ph`. The two Fast2Sums put the larger term first by a comparison of magnitudes (`f2sS`), since the order of the terms is not known. `lgMid_spec`: within an ulp, on every input of the range with `|x| ≥ 2^-56` and no pole, `1` and `2` excepted (the shell returns `+0` there).
- **Stirling's series and the reflection to `±184`** (`Mathri/Lgamma/F64/Wrap.lean`): the double-double `log2 Γ(x)` of `tgamma`'s Stirling path (`tgStir_spec`, within `34·2^-60`) or `log2 |Γ(x)|` of its reflection (`tgX_spec`) times `log 2` in double-double, then rounded (`lgPos_spec`, `lgNeg_spec`).
- **From `184` up** (`Mathri/Lgamma/F64/BigFn.lean`, `Big.lean`, `BigSpec.lean`): `Φ = (y - 1/2)·log y - y + log(2π)/2 + 1/(12y) - 1/(360y³)` with `log y` from `lnK`, the products scaled by `2^-520` above `2^500` and back by `2^520` at the end; within `5·2^-50` of `log Γ(y)` from `184` on (`bg_stir`), and the result faithful (`lgBig_pos`). From `2^1015` on `log Γ(x)` is about `702x > 2^1024` (`lg_ovf`): `+∞` with the overflow flag.
- **From `-184` down** (`Mathri/Lgamma/F64/BigNeg.lean`): `log |Γ(x)| = -(Φ'(y) + E)`, `y = -x`, with `Φ'` the same series with `(y + 1/2)·log y` and `E = log |t| - log Γ(1 + t) - log Γ(1 - t) = log |sin πt| - log π` from the cells at `t` and `-t` (`t = x - round(x)`, or `1/2` from `2^51` on, where every non-integer binary64 is a half-integer); `lgBigN_spec`.

`±0` and the negative integers give `+∞` (divide-by-zero), `1` and `2` give `+0`, `±∞` give `+∞`, NaN gives NaN (ISO C Annex F, F.10.5.3; the integer test is `Mathri.Pow.yNotIntD` on the magnitude word). `Mathri.Lgamma.lgW_spec` (`Mathri/Lgamma/F64/P0/Spec.lean`) proves `LgammaSpec64 _ 0`: within an ulp of `log |Γ(x)|` on every input without a pole, or `+∞` where a value within an ulp of it lies past the largest finite binary64 (`Mathri.F64.Close64`), and the ends. `#print axioms` gives Lean's three.

Without FMA the chain for `n ≤ 0` is in two C functions, `lgamma_chainn_frame_nofma` holding the first 8 of its 17 factors: together they take a stack frame past a page on 8 lanes with AVX-512. `lgamma_cr` and `lgamma_in` split their chain in the same way. The tests (`tests/random_cm64.c`, `-DMATHRI_TEST_LGAMMA`, against CORE-MATH's `cr_lgamma` and MPFR's `mpfr_lgamma`) add inputs around the paths' bounds and within 50 ulp of each zero above; the largest error found is 0.557 ulp.

## Correct rounding (binary64)

`mathri_lgamma_cr` is `log |Γ(x)|` correctly rounded to nearest-even (`LgammaSpec64CR` in `Mathri/Lgamma/Spec.lean`), with the special values of `p0`, and `+∞` above `0x1.754d9278b51a7p+1014`, where `log Γ(x) > 2^1024`. The theorems are `Mathri.Lgamma.F64.CR.Gen.cr` and `crNoFma`, on the axiom `Mathri.TMD.lgamma_tmd`. Neither program has a `fail` node, so no run fails (`CertifiedLgammaCR.noFail`).

Behind [the quick kernel](#the-quick-kernel), the program for every input (`Mathri/Lgamma/F64/CR/Fn.lean`) returns the special values, then runs a fast path in double-doubles with Ziv's test, and an integer accurate path, called cold, where the test fails.

**The fast path** (`Fast.lean`, `FastPDef.lean`) computes `h + l ≈ log |Γ(x)|`, within `2^-66·|log |Γ(x)||` (in a zero cell plus `2^-73·|a₀|`, `a₀ = log |Γ(c)|`), and rounds it when `RN(h + (l - e))` and `RN(h + (l + e))` agree for `e = |h|·2^-65` (in a zero cell `|h|·2^-65 + |a₀|·2^-72`):

    |x| < 2^-56:                -log |x| - γ·x
    -17.5 < x < 8.5, x in one of 30 zero cells:  a₀ + u·H(u), u = x - c (exact)
    -17.5 < x < 8.5 else:       n = round(x), t = x - n, a cell of log Γ(1 + t),
                                ± the logarithm of the product to Γ(x)
    8.5 ≤ x < 2^52:             Stirling's series, 16 terms
    2^52 ≤ x:                   x·(log x - 1) - log x/2 + log(2π)/2, in units of 2^520
    x ≤ -17.5:                  the reflection: the cells at t and -t, log |t|, log y, Stirling at y = -x

The kernels (`FastKer.lean`) are 33 cells of `log Γ(1 + t)` of degree 12 with double-double leading coefficients (Estrin's scheme on the upper ones, then four double-double steps without renormalisation and one Fast2Sum), a logarithm with a 256-entry table (`2^-e` from the exponent bits, its terms summed by 2Sums and one Fast2Sum), and Stirling's series on it. The product of the middle path (`lgFastMid`) is taken only as far as `n` needs: none for `n = 1` (and `log |t|` alone for `n = 0`, `x - 1` for `n = 2`), one multiplication for `n = -1`, and all the slots of the chain (6 for `n ≥ 3`, 17 for `n ≤ -2`) beyond. The cells and zero cells are checked against Taylor models by the kernel (`FastCert`, `FastCheck.lean`), their data from `tools/gen_gamma64fast.py`. On a C prototype the test fails on about 0.037% of the inputs.

**The accurate path** (`lgamma_cell`; `Acc.lean` and `AccCell.lean`, `AccZero.lean`, `AccRel.lean`) is integer arithmetic: `L = log |Γ(x)|` in signed fixed point `2^-192`, by Taylor cells of `log Γ` (49 on `[1/2, 34]`), Stirling's series (19 terms, `1/y` by Newton's iteration) from 32 on, `log Γ(1 + x) - log |x|` on `|x| < 1/2`, the reflection below `-1/2`, and 28 cells around the negative zeros, with `pow`'s accurate logarithm. `L` is within `2^-124·|log |Γ(x)||` (`lgL_spec`), so it names the cell of the grid of binary64 values and midpoints (`Mathri.F64.g54`) holding `|L|`, which the axiom keeps the value away from; `_cr` rounds that cell to nearest. The certificates (`AccCert/`, `decide +kernel`) and data are generated by `tools/gen_gamma64cr.py`.

**The axiom** `Mathri.TMD.lgamma_tmd` (`Mathri/Lgamma/F64/CR/TMD.lean`): for a finite binary64 `x` that is no pole, other than `1` and `2`, with `x ≤ 0x1.754d9278b51a7p+1014`, no point of that grid lies within `2^-122·|log |Γ(x)||` of `|log |Γ(x)||`. It rests on CORE-MATH's list of hard-to-round cases (`lgamma.wc`), complete to about `2^-97`. `tools/tmd_gamma64.c` recomputes the 1,618,151 listed inputs of the domain with MPFR: the closest is at `2^-118.05`, 3.9 bits from the bound.

**Without FMA** (`crNoFma`) the fast path takes its exact products by Dekker's algorithm; the accurate path is the same integer program.

## Interval version (binary64)

`mathri_lgamma_in` returns a strict enclosure `[lo, hi]` of `log |Γ(x)|` (`LgammaSpec64In`; `Mathri.Lgamma.F64.IN.Gen.lgamma_in` and `lgamma_inNoFma`, on the same axiom, proved in `Mathri/Lgamma/F64/IN/Spec.lean`), and never fails (`lgInW_nofail`). `1` and `2` give `[+0, +0]`, the poles and `±∞` `[+∞, +∞]`, NaN NaN, and `x` above the overflow threshold `[max finite, +∞]`. Behind [the quick kernel](#the-quick-kernel), it is the program of `_cr` for every input with the fast path's test replaced by one that the whole interval `h + l ± e` lies between two neighbouring binary64s, and the accurate path's cell giving both ends (`Mathri.F64.cellInW`).

**Directed modes.** In round-down, round-up and round-toward-zero `mathri_lgamma_cr` returns the end of `mathri_lgamma_in` the mode selects (`Mathri.Dir64` in `Mathri.Registry.dirs64`), with the overflow flag above `0x1.754d9278b51a7p+1014` (`Mathri.Emit.Library.dirOverflow`).

