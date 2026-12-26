# `mathri_erfcf_*`: binary32 `erfc`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `erfcf` | [-π/2, π/2] | 89.5 / 32.8 | 89.3 / 32.3 | 89.1 / 32.8 | 89.6 / 32.7 |
| | All (log-uniform) | 49.1 / 28.2 | 49.4 / 28.1 | 49.4 / 28.1 | 48.9 / 28.4 |
| glibc `erfcf` | [-π/2, π/2] | 76.0 / 34.4 | 76.1 / 34.4 | 76.1 / 34.5 | 76.0 / 34.5 |
| | All (log-uniform) | 33.0 / 26.2 | 33.1 / 26.1 | 33.1 / 26.1 | 33.1 / 26.1 |
| musl `erfcf` | [-π/2, π/2] | 92.5 / 41.3 | 92.5 / 40.2 | 93.1 / 40.0 | 93.1 / 40.1 |
| | All (log-uniform) | 41.3 / 25.9 | 41.7 / 26.2 | 41.3 / 25.8 | 41.5 / 25.8 |
| CORE-MATH `erfcf` | [-π/2, π/2] | 65.8 / 12.9 | 65.5 / 12.9 | 65.5 / 12.9 | 65.5 / 12.9 |
| | All (log-uniform) | 30.1 / 19.0 | 30.0 / 19.1 | 30.1 / 19.1 | 30.1 / 19.0 |
| `mathri_erfcf_cr` | [-π/2, π/2] | 38.6 / 8.4<br>(40.3 / 8.4) | 71.5 / 28.1<br>(92.2 / 29.1) | 71.4 / 28.1<br>(91.8 / 28.7) | 72.0 / 28.2<br>(91.9 / 28.7) |
| | All (log-uniform) | 39.1 / 26.4<br>(40.2 / 26.4) | 32.4 / 24.5<br>(34.0 / 24.5) | 32.4 / 24.6<br>(33.9 / 24.4) | 32.5 / 24.6<br>(33.8 / 24.4) |
| `mathri_erfcf_cr_x4` | [-π/2, π/2] | 76.3 / 8.4<br>(67.2 / 7.1) | 196 / 36.8<br>(215 / 37.3) | 196 / 36.7<br>(214 / 37.3) | 195 / 36.5<br>(215 / 37.4) |
| | All (log-uniform) | 67.4 / 11.4<br>(80.7 / 12.3) | 88.8 / 15.8<br>(90.9 / 14.9) | 88.9 / 15.8<br>(91.0 / 15.0) | 88.9 / 15.9<br>(91.1 / 15.0) |
| `mathri_erfcf_cr_x8` | [-π/2, π/2] | 118 / 8.9<br>(103 / 7.2) | 306 / 33.7<br>(325 / 34.6) | 307 / 33.8<br>(325 / 34.6) | 307 / 33.9<br>(325 / 34.6) |
| | All (log-uniform) | 111 / 9.9<br>(129 / 10.5) | 150 / 14.5<br>(150 / 13.5) | 149 / 14.6<br>(150 / 13.5) | 149 / 14.4<br>(150 / 13.5) |
| `mathri_erfcf_cr_x16` | [-π/2, π/2] | 167 / 8.9<br>(151 / 7.2) | 521 / 31.0<br>(509 / 31.0) | 522 / 31.0<br>(507 / 31.1) | 521 / 31.1<br>(507 / 31.0) |
| | All (log-uniform) | 177 / 9.8<br>(186 / 9.8) | 281 / 16.3<br>(246 / 14.6) | 281 / 16.1<br>(246 / 14.7) | 281 / 16.2<br>(246 / 14.6) |
| `mathri_erfcf_p5` | [-π/2, π/2] | 31.4 / 5.0<br>(36.3 / 5.0) | 70.6 / 29.3<br>(90.3 / 30.1) | 71.1 / 29.6<br>(91.0 / 29.8) | 70.7 / 29.4<br>(90.8 / 30.2) |
| | All (log-uniform) | 35.4 / 24.7<br>(38.2 / 25.3) | 33.2 / 26.5<br>(34.7 / 26.4) | 33.1 / 26.4<br>(34.7 / 26.4) | 33.0 / 26.6<br>(34.7 / 26.4) |
| `mathri_erfcf_p5_x4` | [-π/2, π/2] | 50.2 / 3.2<br>(57.9 / 3.5) | 198 / 36.5<br>(215 / 37.4) | 198 / 36.9<br>(215 / 37.4) | 198 / 36.7<br>(215 / 37.3) |
| | All (log-uniform) | 55.4 / 7.8<br>(61.1 / 7.9) | 88.4 / 15.8<br>(89.8 / 14.9) | 88.3 / 15.8<br>(89.8 / 14.9) | 88.7 / 15.8<br>(89.7 / 14.9) |
| `mathri_erfcf_p5_x8` | [-π/2, π/2] | 76.5 / 3.6<br>(82.6 / 3.7) | 321 / 34.6<br>(342 / 35.1) | 321 / 34.5<br>(342 / 35.2) | 321 / 34.5<br>(342 / 35.2) |
| | All (log-uniform) | 84.3 / 5.4<br>(87.9 / 5.5) | 165 / 15.4<br>(166 / 14.3) | 166 / 15.5<br>(166 / 14.3) | 166 / 15.3<br>(165 / 14.3) |
| `mathri_erfcf_p5_x16` | [-π/2, π/2] | 89.7 / 4.1<br>(92.9 / 4.1) | 534 / 31.8<br>(522 / 31.8) | 535 / 31.6<br>(524 / 31.8) | 536 / 31.6<br>(524 / 31.9) |
| | All (log-uniform) | 130 / 6.0<br>(120 / 6.0) | 298 / 17.2<br>(262 / 15.5) | 297 / 17.2<br>(262 / 15.5) | 297 / 17.1<br>(263 / 15.5) |
| `mathri_erfcf_p16` | [-π/2, π/2] | 27.9 / 4.0<br>(30.0 / 4.0) | 70.8 / 29.4<br>(90.7 / 30.2) | 71.0 / 29.4<br>(90.7 / 29.9) | 70.7 / 29.3<br>(90.6 / 30.1) |
| | All (log-uniform) | 33.7 / 23.9<br>(35.4 / 24.4) | 33.1 / 26.6<br>(34.2 / 26.6) | 33.3 / 26.6<br>(34.5 / 26.5) | 33.1 / 26.7<br>(34.6 / 26.6) |
| `mathri_erfcf_p16_x4` | [-π/2, π/2] | 45.9 / 2.5<br>(49.3 / 2.6) | 199 / 36.7<br>(215 / 37.6) | 198 / 36.9<br>(216 / 37.6) | 198 / 36.8<br>(215 / 37.7) |
| | All (log-uniform) | 51.1 / 7.2<br>(53.5 / 7.5) | 88.4 / 15.8<br>(89.8 / 15.0) | 88.4 / 15.8<br>(89.9 / 14.9) | 88.6 / 15.8<br>(89.9 / 15.0) |
| `mathri_erfcf_p16_x8` | [-π/2, π/2] | 74.2 / 3.0<br>(77.2 / 3.0) | 321 / 34.5<br>(341 / 35.1) | 322 / 34.6<br>(342 / 35.3) | 321 / 34.5<br>(344 / 35.3) |
| | All (log-uniform) | 78.6 / 4.7<br>(80.6 / 4.8) | 166 / 15.4<br>(166 / 14.3) | 166 / 15.4<br>(166 / 14.3) | 166 / 15.4<br>(166 / 14.3) |
| `mathri_erfcf_p16_x16` | [-π/2, π/2] | 78.2 / 3.1<br>(80.1 / 3.2) | 537 / 31.9<br>(523 / 31.9) | 535 / 31.9<br>(522 / 31.9) | 535 / 32.0<br>(524 / 31.9) |
| | All (log-uniform) | 101 / 5.0<br>(104 / 4.9) | 297 / 17.1<br>(265 / 15.6) | 296 / 17.2<br>(265 / 15.7) | 297 / 17.1<br>(263 / 15.6) |
| `mathri_erfcf_in` | [-π/2, π/2] | 52.9 / 10.8<br>(55.8 / 11.1) | 88.0 / 31.4<br>(105 / 32.8) | 87.2 / 31.9<br>(106 / 32.8) | 87.4 / 31.5<br>(106 / 32.4) |
| | All (log-uniform) | 32.7 / 26.5<br>(33.0 / 26.4) | 34.2 / 26.4<br>(35.7 / 26.6) | 34.3 / 26.5<br>(35.6 / 26.6) | 34.2 / 26.4<br>(35.6 / 26.6) |
| `mathri_erfcf_in_x4` | [-π/2, π/2] | 76.0 / 8.3<br>(75.6 / 9.0) | 197 / 36.8<br>(227 / 41.1) | 197 / 36.7<br>(226 / 41.1) | 196 / 36.7<br>(226 / 41.2) |
| | All (log-uniform) | 78.6 / 14.6<br>(80.3 / 14.9) | 91.0 / 15.6<br>(95.0 / 16.0) | 90.8 / 15.6<br>(94.9 / 16.0) | 90.9 / 15.5<br>(95.1 / 15.9) |
| `mathri_erfcf_in_x8` | [-π/2, π/2] | 112 / 8.5<br>(117 / 9.4) | 318 / 33.7<br>(342 / 37.4) | 316 / 33.6<br>(342 / 37.5) | 317 / 33.5<br>(342 / 37.3) |
| | All (log-uniform) | 139 / 12.6<br>(134 / 12.7) | 158 / 14.5<br>(154 / 15.0) | 159 / 14.5<br>(154 / 15.0) | 158 / 14.4<br>(154 / 15.0) |
| `mathri_erfcf_in_x16` | [-π/2, π/2] | 149 / 8.2<br>(159 / 9.0) | 525 / 31.8<br>(571 / 35.1) | 528 / 32.0<br>(571 / 35.2) | 524 / 31.9<br>(571 / 35.2) |
| | All (log-uniform) | 229 / 12.8<br>(242 / 13.8) | 276 / 16.5<br>(290 / 17.5) | 277 / 16.6<br>(290 / 17.5) | 277 / 16.5<br>(291 / 17.5) |

The two runs of libm's `erfcf` in RZ with FMA differ by 28% in throughput (40.6 and 52.1).

`mathri_erfcf_p0` to `_p4` run this program; `_p5` to `_p15` and `_p16` up run the [binary32 cells](#the-pn-programs). The timings above are of `cr`.

## The program

`mathri_erfcf_cr` evaluates `erfc x` in binary64 and rounds once to binary32 (`Mathri/Erfc/F32/Fn.lean`), on `a = |x|`:

    0 < a < 2^-26:             y = 1 - 2^-40 (x > 0), 1 + 2^-40 (x < 0)
    x ≥ 0, a < 7/16:           y = 1 - K(a)                 K: erff's kernel (docs/erff.md)
    7/16 ≤ x < 10.0625:        X = -(a·a)                   exact
                               E = t + t·q ≈ e^X            exp's table and polynomial of every mode
                               i = ⌊16a⌋ - 7,  h = a - (2i + 15)/32      exact, |h| ≤ 1/32
                               y = E·P_i(h)                 P_i ≈ erfcx, degree 8, Horner's scheme
    x ≥ 10.0625:               y = 2^-200
    -0x1.f64p1 < x < 0:        y = 1 + K(a)
    x ≤ -0x1.f64p1:            y = 2 - 2^-39

`erfcx x = e^(x²)·erfc x` is smooth and slowly varying, so the cells `[(i + 7)/16, (i + 8)/16)`, `i = 0 … 153`, of `erfc` for `x ≥ 7/16` are cells of `erfcx` times `e^(-x²)`. `P_i` is the interpolant of `erfcx(c_i + h)` at 9 Chebyshev nodes of `|h| ≤ 1/32`, `c_i = (2i + 15)/32`, each coefficient rounded to binary64: 9 tables of 256 entries (154 used), one per degree, and the centers a tenth, from [`tools/gen_erfcf.py`](../tools/gen_erfcf.py) (`Mathri/Erfc/F32/Data.lean`). `e^X` is `exp`'s FMA-free program of every rounding mode up to its table value `t` and polynomial `q` (`Mathri.Exp.expTQ`, [exp.md](exp.md)), then `t + t·q` (`Mathri.Exp.expE`, `Mathri/Exp/F64/AnyMode/Sum.lean`). The program has no FMA: the same code serves both ladders.

Every binary64 operation rounds in the caller's mode, and the proof bounds it in any mode. For a binary32 `x ≠ 0` with `2^-26 ≤ |x|` and `-0x1.f64p1 < x < 10.0625`, `y` is within `2^-49·erfc x` of `erfc x` (`Mathri.Erfc.small_spec`, `pos_spec`, `neg_spec` in `Mathri/Erfc/F32/Kernel.lean`):

- `1 ∓ K`: `K` within `2^-50·erf a` (`Mathri.Erf.ker_spec`), `erf a < 1/2` below `7/16` (from `|erf a| ≤ 2a/√π`), one rounding;
- `E·P`: `a·a` is exact (`a = m·2^e` with `|m| < 2^24`), `E` within `5·2^-54·e^X` (`Mathri.Exp.expE_spec`: `t·q + t` within `53·2^-60·e^X`, `|q| ≤ 1/499`, two roundings), `P_i(h)` within `2^-50·erfcx a` (`Mathri.Erfc.XCell.ok_spec`), one rounding: `6.25·2^-52` in all, and `erfcx a ≥ 1/64` keeps the subnormal-range error terms negligible.

The cells' bounds are certificates on rationals that the kernel checks (`decide +kernel`, `Mathri/Erfc/F32/Cert.lean` and `Cert/Cells<k>.lean`, 4 cells each, 20–60 s per module), on `Mathri/Real/Erfcx.lean`:

- `erfcx (c + h) = e^(2ch + h²)·(erfcx c - 2/√π·∫₀ʰ e^(-2cs - s²) ds)` (`Mathri.Real.erfcx_add`); both exponentials are replaced by Taylor polynomials of degree `M` (`V^M/M! ≤ 2^-66`) with their remainders, `erfcx c` and `2/√π` by FloatLib's enclosures, and the difference to `P_i` (truncated at degree 20) is bounded on 4 pieces of `[-1/32, 1/32]` (`erfcxCellErr`, `abs_sub_erfcx_le_cellErr`). `Enclosure.erfcx c n` is `e^(c²)·erfc c`, which loses `c²·log2 e` bits, below `c = 7` (`n = 66 + ⌈c²·log2 e⌉`, at least 100), and the asymptotic expansion from `c = 7` on (`n = 5⌊c²⌋/4 - 7`); `2/√π` is taken at `n + 64`. The worst cell is at `2^-51.2` of the `2^-50` budget.

Beyond the kernel (`Mathri/Erfc/F32/Range.lean`): `erfc x < 2^-150` from `10.0625` on (`erfc_tiny32`, from `erfc x ≤ e^(-x²)/(x√π)`), the first cell; `erfc x ∈ (2 - 2^-25, 2)` up to `-0x1.f64p1` (`Mathri.Erf.erf_big32`); and for `0 < |x| < 2^-26`, `erfc x` lies in `(1 - 2^-25, 1)` or `(1, 1 + 2^-24)` (`erfc_near0`, from `|erf x| ≤ 2|x|/√π`). There `erfc x` is within `1.13·|x|` of `1`, a grid point, so no relative margin separates it from the grid: the program returns a binary64 inside the cell instead. `+∞` gives `+0`, `-∞` gives `2`, `±0` give `1`, NaN NaN.

With FMA, `mathri_erfcf_cr` runs `Mathri.Erfc.F32.CR.GenFma`: `1 ∓ K` takes the FMA kernel of `erff`, the cells' polynomial one `fma` per Horner step (`Mathri.Exp10m1.hornerFM`), and `E = t + t·q` the single `fma(t, q, t)` (`expEF`, within the same `5·2^-54`). `t` and `q` are those of `expf`'s FMA-free polynomial (`Mathri.Exp.expTQ`). The certificates, the exceptions and the axiom `Mathri.TMD.erfcf_cell` are those of the FMA-free program, and the variant is correctly rounded in every mode as well.

## The cells of `_cr`

`mathri_erfcf_cr` in round-to-nearest runs the scheme of `mathri_erff_cr` ([erff.md](erff.md#the-cells-of-_cr)) on 221 cells of width `1/32`, for `-3.921875 < x < 2.984375` (`Mathri.Erfc.F32.CR.Estrin.Gen` with FMA, `Estrin.NoFma` without; written by [`tools/gen_erfcf_estrin.py`](../tools/gen_erfcf_estrin.py)): `s = x + 1.5·2^18`, and one polynomial of degree 7 of `erfc` around the centre. The other inputs and the other modes go to the function `erfcf_cr_shell` (`Mathri.Erfc.erfcfShellFn`), which rounds a constant where the result is next to `0`, `1` or `2` and runs the program above (`erfcf_cr_slow`) elsewhere.

The kernel is within `2^-49` of `erfc x`, relative, for `|x| ≥ 2^-26`, inside the margin of `Mathri.TMD.erfcf_cell`, and the inputs which that axiom lists are checked one by one. The constant term of the cell around `0` is `1 - 2^-53`: the tiny inputs, whose results are `1` or the binary32 below it, then round the right way.

Its effect, on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18.1.3, `-O3 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; round-to-nearest, `|x| ≤ π/2`, latency / throughput. Each cell is the minimum of ten runs, five in each of two link orders. The latencies vary by up to 19% between runs; three to five of the ten throughputs of each program were between 1.15 and 2.03 times the minimum. The new program was timed as printed from Lean, before `c/` had it.

| Function | CORE-MATH | `cr`, before (`cr_all`) | `cr` |
| --- | ---: | ---: | ---: |
| `erfcf` | 57.5 / 17.9 | 64.8 / 24.6 | 29.2 / 7.4 |

With FMA the SPMD versions run the same cells (`Mathri.Erfc.F32.CR.Estrin.GenSpmd`) after the constants of `erfcf_cr_shell`: a vector whose results are all next to `0`, `1` or `2` evaluates nothing. A lane past `x = 191/64` runs the SPMD version of the program for every input on its vector, as do the other rounding modes.

The printed C agrees with CORE-MATH on all 2<sup>32</sup> inputs in round-to-nearest.

## `_p5`, `_p16` and `_in`

`mathri_erfcf_p5` and `mathri_erfcf_p16` (`Mathri.Erfc.F32.P5.Row.Gen` and `P16.Row.Gen` with FMA, `Row.NoFma` without; written by [`tools/gen_erfcf_row32.py`](../tools/gen_erfcf_row32.py)) are rows of binary32 coefficients, as those of `mathri_erff_p2` ([erff.md](erff.md#_p2-_p16-and-_in)), on one table: 775 cells of width `1/64` for `-501/128 < x < 1049/128`, four words each. `p5` evaluates the degree 3, `p16` the degree 2 on the first three words. The cells are narrow because `erfc` falls by `e^(-2x·h)` over `h`: at `x = 8` a wider cell of so low a degree loses the relative accuracy. Past them the programs [below](#the-pn-programs) run, as `mathri_erfcf_p5_full` and `mathri_erfcf_p16_full`, but for `0`, `1` and `2` where they are the results (`Mathri.Erfc.erfcfShellFn`).

A certificate (`Mathri.Erfc.erfcfCellOK`, [`Mathri/Erfc/F32/Row/Cell.lean`](../Mathri/Erfc/F32/Row/Cell.lean)) serves both, with FMA and without: a polynomial for `erf` on the cell in as many bits as `erfc` needs there (up to 143), checked against an enclosure of `erf` at the centre, and then for each degree the rounding errors and the distance of the polynomials, below `2^-19·erfc x` and `2^-8·erfc x`. No axiom.

`mathri_erfcf_in` (`Mathri.Erfc.F32.IN.Row.Gen`) takes the kernel value of `_cr` in round-to-nearest and the neighbour test, as `mathri_erff_in`, for `|x| ≥ 2^-26`. Where the ends are those next to `0`, `1` or `2` they are constants (`Mathri.Erfc.erfcfInShellFn`); the other inputs and the other modes take the interval program [below](#interval-version), `mathri_erfcf_in_full`.

## The pN programs

`mathri_erfcf_p5` (`2^5` ulp) and `mathri_erfcf_p16` (`2^16` ulp) evaluate `erfc` in binary32 alone (`Mathri.Erfc.pnFn`, `Mathri/Erfc/F32/PnFn.lean`):

    x >= 10.0625 (+inf too):   y = 0
    x <= -0x1.f64p1:           y = 2
    otherwise:                 j = floor(16·|x| + 1/2),  k = j (x >= 0) or 162 + j (x < 0)
                               h = x - c_k                exact, |h| <= 1/32
                               y = G_k(h)                 Horner's scheme in binary32

The 226 cells are centred at `c_k = j/16` (`j <= 161`) and `-j/16` (`j <= 63`). `G_k` has degree 6 (`p5`) or 3 (`p16`), its coefficients are binary32 tables from [`tools/gen_erfcf_pn.py`](../tools/gen_erfcf_pn.py) (`Mathri/Erfc/F32/P5/Data.lean`, `P16/Data.lean`). Each step of Horner's scheme is one `fma` with FMA, a product and a sum without. `±0` give `1`, NaN gives NaN.

Every cell has a certificate (`decide +kernel`, `P5/Cert/`, `P16/Cert/` and their `NoFma/` forms): on pieces of `[-1/32, 1/32]`, `G_k` is compared with `erf` (`erfc = 1 - erf`, `Mathri.Real.abs_sub_erf_le_cellErrK`), and its error with Horner's rounding errors is within `ρ·erfc x + t·2^-150` (`Mathri.Erfc.PCell.spec`); `t·2^-150` absorbs the errors where `erfc x` is subnormal. `ρ·2^24 + t/2 <= 2^p` gives the bound in ulps.

In the other rounding modes `p5` and `p16` run `mathri_erfcf_cr` (`Mathri.Erfc.altErfcf`).

## Interval version

`mathri_erfcf_in` returns a strict enclosure `[lo, hi]` of `erfc x` in every rounding mode (`ErfcSpec32In` in `Mathri/Erfc/Spec.lean`; theorem `Mathri.Erfc.erfcInFn_spec` in [`Mathri/Erfc/F32/IN/CellSpec.lean`](../Mathri/Erfc/F32/IN/CellSpec.lean), instances in [`Mathri/Erfc/F32/IN/Gen.lean`](../Mathri/Erfc/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_erfcf_cr` (`Mathri.TMD.erfcf_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_erfcf_cr` (with FMA, or the FMA-free one: one proof, generic in the Horner scheme and in `e^X`), or the binary64 that `erfcf_cr` lists for an exception, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. Where that binary64 is below 2<sup>-149</sup> the ends are `[+0, 2^-149]`: from about `x = 10.02` `erfc x` lies in `[2^-150, 2^-149)`, below the cells the tail covers, and a lower bound of `erfc` that would move the test off the hot path is not proved (one more comparison and two selects). `±0` give `[1, 1]`, `0 < |x| < 2^-26` the ends `[1 - 2^-24, 1]` or `[1, 1 + 2^-23]` by the sign of `x`; `+∞` gives `[+0, +0]`, `-∞` `[2, 2]`, NaN NaN.

## Correct rounding

`mathri_erfcf_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_erff_cr` ([erff.md](erff.md#correct-rounding)): the axiom `Mathri.TMD.erfcf_cell` (`Mathri/Erfc/F32/CR/TMD.lean`) says that `[erfc x - 2^-49·erfc x, erfc x + 2^-49·erfc x]` lies in one cell of the 25-bit grid, which rounds as `erfc x` does in every mode (`Mathri.CellPoly.isRound_of_cell`), except at 40 listed inputs (26 positive, 14 negative). These are exceptions returning a binary64 inside the cell, read through a perfect hash of the word (`tools/exhash.py`).

`Mathri.Erfc.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`ErfcSpec32RM`), `Gen.cr` keeps the family's promise in round-to-nearest (`erfcSpec32CR_of_RM`), and `Gen.isRound` states every finite input, `±0` included, in every mode, as `Mathri.CRMode32` does. `#print axioms` gives Lean's three and `Mathri.TMD.erfcf_cell`.

The axiom comes from [`tools/tmd_erfcf_cell.c`](../tools/tmd_erfcf_cell.c) `49`: every binary32 with `2^-26 ≤ |x|` and `-0x1.f64p1 < x < 0x1.42p3` with MPFR (`erfc` rounded down and up at 64 bits, then at 160 bits for the inputs whose enclosure, widened by `2^-49·erfc x`, meets the grid), 479993856 inputs, 40 listed, in 1123 s on 3 threads of an Apple M4.
