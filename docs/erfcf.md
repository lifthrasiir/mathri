# `mathri_erfcf_*`: binary32 `erfc`

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). A cell with one timing is of a program that uses no FMA, or that was timed with FMA only. In round-to-nearest only the cell of the scalar `mathri_erfcf_cr` with FMA is of the present programs; the other cells were measured before the programs on tables of rows ([below](#the-cells-of-_cr)) and their FMA-free forms.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `erfcf` | 90.4 / 33.5 | 90.3 / 33.0 | 90.1 / 33.0 | 90.1 / 40.6 |
| glibc `erfcf` | 75.1 / 34.8 | 75.0 / 34.9 | 75.0 / 35.0 | 74.9 / 34.8 |
| CORE-MATH `erfcf` | 67.0 / 12.9 | 67.0 / 12.9 | 67.0 / 12.9 | 67.0 / 12.9 |
| `mathri_erfcf_cr` | 39.0 / 8.8<br>(84.4 / 27.9) | 70.2 / 26.8<br>(84.7 / 27.9) | 70.3 / 26.7<br>(84.7 / 27.6) | 70.2 / 26.8<br>(84.6 / 27.8) |
| `mathri_erfcf_cr_x4` | 168 / 30.8<br>(191 / 33.7) | 169 / 30.4<br>(191 / 33.7) | 169 / 30.4<br>(191 / 33.7) | 169 / 30.4<br>(190 / 33.7) |
| `mathri_erfcf_cr_x8` | 258 / 27.2<br>(296 / 30.6) | 258 / 27.2<br>(296 / 30.7) | 258 / 27.3<br>(295 / 30.3) | 258 / 27.2<br>(296 / 30.6) |
| `mathri_erfcf_cr_x16` | 421 / 24.7<br>(471 / 27.6) | 423 / 24.5<br>(470 / 27.5) | 423 / 24.5<br>(469 / 27.7) | 423 / 24.4<br>(469 / 27.7) |
| `mathri_erfcf_p5` | 47.3 / 8.0<br>(58.8 / 8.3) | 69.4 / 27.7<br>(83.1 / 28.6) | 69.2 / 27.7<br>(83.0 / 28.7) | 69.3 / 27.5<br>(83.1 / 28.7) |
| `mathri_erfcf_p5_x4` | 73.3 / 7.0<br>(87.2 / 6.5) | 168 / 30.6<br>(191 / 33.9) | 168 / 30.7<br>(190 / 34.0) | 168 / 30.6<br>(191 / 33.9) |
| `mathri_erfcf_p5_x8` | 97.6 / 8.2<br>(118 / 8.3) | 274 / 27.9<br>(308 / 31.3) | 272 / 28.0<br>(310 / 31.2) | 273 / 27.9<br>(311 / 31.4) |
| `mathri_erfcf_p5_x16` | 122 / 6.3<br>(129 / 6.5) | 441 / 25.4<br>(483 / 28.2) | 441 / 25.4<br>(485 / 28.0) | 441 / 25.4<br>(485 / 28.1) |
| `mathri_erfcf_p16` | 37.6 / 6.8<br>(43.1 / 7.0) | 69.5 / 27.7<br>(83.3 / 28.3) | 69.4 / 27.5<br>(83.3 / 28.4) | 69.3 / 27.6<br>(83.2 / 28.4) |
| `mathri_erfcf_p16_x4` | 61.7 / 4.5<br>(68.3 / 4.6) | 169 / 30.6<br>(191 / 33.9) | 168 / 30.7<br>(191 / 33.9) | 168 / 30.7<br>(191 / 33.9) |
| `mathri_erfcf_p16_x8` | 87.0 / 4.4<br>(94.8 / 4.8) | 272 / 28.0<br>(310 / 31.3) | 272 / 27.7<br>(312 / 31.4) | 272 / 28.0<br>(309 / 31.3) |
| `mathri_erfcf_p16_x16` | 103 / 5.3<br>(115 / 5.3) | 440 / 25.4<br>(485 / 28.1) | 439 / 25.3<br>(484 / 28.1) | 439 / 25.4<br>(484 / 28.2) |
| `mathri_erfcf_in` | 85.0 / 28.3<br>(98.8 / 29.3) | 85.2 / 28.3<br>(98.9 / 29.0) | 85.6 / 28.2<br>(98.8 / 29.2) | 85.2 / 28.4<br>(98.9 / 29.1) |
| `mathri_erfcf_in_x4` | 186 / 33.1<br>(215 / 36.9) | 186 / 33.2<br>(215 / 36.9) | 186 / 33.2<br>(214 / 36.9) | 186 / 33.2<br>(214 / 36.9) |
| `mathri_erfcf_in_x8` | 274 / 29.0<br>(314 / 33.3) | 272 / 29.2<br>(314 / 33.2) | 273 / 29.2<br>(314 / 33.4) | 273 / 29.2<br>(314 / 33.4) |
| `mathri_erfcf_in_x16` | 450 / 26.8<br>(507 / 30.7) | 451 / 26.9<br>(509 / 30.8) | 451 / 26.8<br>(507 / 30.7) | 452 / 26.8<br>(509 / 30.8) |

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
