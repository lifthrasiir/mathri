# `mathri_tgammaf_*`: binary32 `tgamma`

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). A cell with one timing is of a program that uses no FMA, or that was timed with FMA only. The `_cr` cells with FMA are of the program that `mathri_tgammaf_cr_all` runs now, before the present `mathri_tgammaf_cr` ([below](#the-cells-of-_cr-with-fma)), which has not been measured on the M4.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `tgammaf` | 151 / 57.5 | 152 / 57.4 | 152 / 58.0 | 152 / 57.1 |
| glibc `tgammaf` | 166 / 81.5 | 248 / 239 | 252 / 238 | 250 / 239 |
| CORE-MATH `tgammaf` | 63.6 / 36.0 | 63.6 / 36.1 | 63.6 / 36.0 | 63.8 / 36.1 |
| `mathri_tgammaf_cr` | 51.6 / 14.8<br>(157 / 49.0) | 108 / 43.1<br>(145 / 43.3) | 108 / 43.3<br>(146 / 43.5) | 108 / 43.0<br>(145 / 43.5) |
| `mathri_tgammaf_cr_x4` | 125 / 19.0<br>(161 / 24.8) | 126 / 19.0<br>(162 / 24.7) | 126 / 19.1<br>(161 / 24.8) | 126 / 19.0<br>(161 / 24.8) |
| `mathri_tgammaf_cr_x8` | 183 / 17.2<br>(224 / 21.2) | 183 / 17.2<br>(224 / 21.1) | 183 / 17.1<br>(224 / 21.1) | 183 / 17.1<br>(224 / 21.1) |
| `mathri_tgammaf_cr_x16` | 317 / 17.4<br>(349 / 19.4) | 317 / 17.5<br>(349 / 19.4) | 317 / 17.5<br>(346 / 19.5) | 315 / 17.5<br>(347 / 19.4) |
| `mathri_tgammaf_in` | 135 / 48.6<br>(173 / 50.3) | 124 / 43.1<br>(161 / 44.6) | 124 / 43.1<br>(161 / 44.4) | 124 / 42.9<br>(161 / 44.6) |
| `mathri_tgammaf_in_x4` | 135 / 20.4<br>(172 / 26.5) | 135 / 20.5<br>(172 / 26.5) | 135 / 20.5<br>(172 / 26.5) | 135 / 20.5<br>(172 / 26.4) |
| `mathri_tgammaf_in_x8` | 191 / 18.8<br>(229 / 22.4) | 192 / 18.8<br>(227 / 22.2) | 192 / 18.9<br>(227 / 22.3) | 191 / 18.8<br>(227 / 22.3) |
| `mathri_tgammaf_in_x16` | 323 / 18.0<br>(355 / 20.2) | 323 / 18.0<br>(355 / 20.3) | 324 / 18.1<br>(356 / 20.2) | 322 / 18.0<br>(357 / 20.2) |
| Apple `tgamma` | 158 / 61.6 | 158 / 61.5 | 158 / 61.4 | 158 / 61.6 |
| glibc `tgamma` | 187 / 88.7 | 269 / 262 | 267 / 262 | 269 / 261 |
| CORE-MATH `tgamma` | 130 / 70.4 | 130 / 70.1 | 130 / 70.0 | 130 / 70.1 |
| `mathri_tgamma_p4` | 132 / 43.8<br>(132 / 44.0) | 212 / 213<br>(215 / 214) | 211 / 212<br>(212 / 214) | 211 / 212<br>(213 / 214) |
| `mathri_tgamma_p4_x2` | 203 / 56.0<br>(204 / 56.3) | 294 / 149<br>(293 / 148) | 294 / 148<br>(293 / 148) | 294 / 148<br>(293 / 148) |
| `mathri_tgamma_p4_x4` | 324 / 61.4<br>(324 / 61.5) | 419 / 102<br>(417 / 101) | 419 / 102<br>(417 / 101) | 419 / 102<br>(417 / 101) |
| `mathri_tgamma_p4_x8` | 555 / 66.0<br>(555 / 65.4) | 658 / 80.8<br>(659 / 81.2) | 658 / 80.8<br>(659 / 81.0) | 659 / 80.9<br>(659 / 80.9) |

`mathri_tgammaf_cr` runs this program (`p0` to `p22` run the shorter one of [The `p0` program](#the-p0-program)) in the table above.

## Programs

Both programs compute `Γ(x)` in binary64 and round once to binary32 (`Mathri/Tgamma/F32/Fn.lean`). On the kernel's domain, `2^-128 < |x|`, `-42.5 ≤ x < 0x1.18522p5` (`35.04…`, the first `x` with `Γ(x)` above the largest binary32), the kernel (`kerM`) has two paths:

    |x| < 2^-18:  y = 1/x + (A·x - γ)                            A = γ²/2 + π²/12
    otherwise:    k = ⌊x - 5/2⌋,  t = x - k - 3                   exact, |t| ≤ 1/2
                  p = P(t) ≈ Γ(3 + t)                              P of degree 16, Horner's scheme
                  y = p·N/D

with `N = ∏_{j<k} (x - j - 1)` (for `k > 0`) and `D = ∏_{j<-k} (x + j)` (for `k < 0`), the other one `1`: `Γ(x)·D = Γ(3 + t)·N` (`Mathri.Tgamma.gamma_chain`). Every factor is exact (`x` is a multiple of `2^-41` there and each factor below 64 in magnitude). Where `-5 ≤ k ≤ 3` (`-2.5 ≤ x < 6.5`), `N` and `D` are balanced trees of 3 and 5 factors, each `1` past `k`. Otherwise one product `P` of the `|k|` factors serves as `N` or `D` by the sign of `k` (`prodBM`): with `c = |k| = 8q + r`, `q ≤ 5` blocks of 8 factors and `r ≤ 7` factors taken in reverse order, one test per block and per remainder factor. That keeps the masks of the SPMD versions few, and their stack frames under one page (2.8 KB at most, `x16`).

`P(t) = 2 + t·Q(t)`, `Q` the interpolant of `(Γ(3 + t) - 2)/t` at the 16 Chebyshev nodes of `[-1/2, 1/2]`, each coefficient rounded to binary64, from [`tools/gen_tgammaf.py`](../tools/gen_tgammaf.py) (`Mathri/Tgamma/F32/Data.lean`).

Every binary64 operation rounds in the caller's mode, and the proof bounds it in any mode: `Mathri.Tgamma.ker_spec` gives `|y - Γ(x)| ≤ 2^-48·|Γ(x)|` for `-2.5 ≤ x < 6.5` and `2^-46·|Γ(x)|` elsewhere on the domain, `2^-50·|Γ(x)|` on the small path:

- `P` lies within `2^-57` of `Γ(3 + t)` on `|t| ≤ 1/2`. The bound is a certificate on rationals that the kernel checks (`decide +kernel`, `Mathri/Tgamma/F32/Cert.lean`, `Cert/E<k>.lean`, `Cert/L.lean`, `Cert/G.lean`) against a Taylor model of `Γ(3 + h) = Γ(3)·exp(log Γ(3 + h) - log Γ(3))` on `|h| ≤ 1/2` (`Mathri.Tgamma.g3`): the model of `log Γ(c + h) - log Γ(c)` comes from its expansion in `ψ(c)` and the Hurwitz `ζ(k, c)` with FloatLib's enclosures (`Mathri/Real/LogGammaTM.lean`), the exponential from Taylor's polynomial (`Mathri/Real/TaylorModel.lean`); the difference to `P` is bounded on 32 pieces of `[-1/2, 1/2]`.
- Each product of `n` factors is a node of `n` leaves (`Mathri.Tgamma.ONode`, `Mathri/Tgamma/F32/Chain.lean`): relative error `(1 + 2u)^(n-1) - 1`, with an absolute term for the subnormal range that never applies. `Mathri.Tgamma.treeP_err` bounds any tree of them, `prodB_spec` (`Mathri/Tgamma/F32/Block.lean`) the blocked product, and `assemble` (`Mathri/Tgamma/F32/Err.lean`) the last product and quotient.
- The small path (`Mathri/Tgamma/F32/Tiny.lean`): `Γ(x) = Γ(3 + x)/(x(1 + x)(2 + x))` and the same Taylor model give `|Γ(x) - (1/x - γ + A·x)| ≤ 2^-53/|x|` for `|x| < 2^-18`.

With FMA, `mathri_tgammaf_cr` runs `Mathri.Tgamma.F32.CR.GenFma`, the same program with the 16 Horner steps of `P` one `fma` each (`Mathri.Exp10m1.hornerFM`; `TgWords.fma`). The bound of `hornerFM_err` is that of the two-rounding scheme, so `ker_spec`, the certificates, the exceptions and the axiom are shared, and the variant is correctly rounded in every mode as well. There is no product to split: the factors of `N` and `D` are exact.

Off the kernel's domain the result is a binary64 that rounds as `Γ(x)` does in every mode:

- `±2^200` (overflow) from `0x1.18522p5` on and for `0 < |x| < 2^-128`;
- `±2^-160`, of the sign of `Γ(x)`, below `-42.5`, where `|Γ(x)| < 2^-170`;
- the powers of two `±2^-k`, `40 < k ≤ 128`, where `1/x` is exact and the correction below half an ulp (`pow2M`). At `±2^-128`, `Γ(x) = ±2^128 - γ + …` lies just inside the largest cell: `pow2M` rounds there as `±2^200` does in every mode (`other_subR`, `Mathri/Tgamma/F32/Path.lean`), but raises no overflow where the mode rounds to `±maxR` (RD and RZ at `2^-128`).

`±0` give `±∞` (divide-by-zero), `+∞` gives `+∞`, NaN gives NaN, `-∞` and the negative integers give NaN (invalid) (`endsF`, `Mathri/Tgamma/F32/Ends.lean`). The test for a negative integer comes before the kernel, which would divide by zero there. Neither program has an FMA: the same program serves the ladder with FMA and the FMA-free one.

## The `p0` program

`mathri_tgammaf_p0` (`Mathri.Tgamma.F32.P0.Gen`; with FMA `Mathri.Tgamma.F32.P0.GenFma`, one `fma` per Horner step) is the kernel of `cr` with a shorter polynomial and the last rounding `Mathri.F32.rndBIR` (as in `mathri_erff_p0`, [erff.md](erff.md#the-p0-program)): `P(t) = 2 + t·Q(t)` with `Q` of 8 coefficients instead of 16 (`Mathri/Tgamma/F32/P0/Data.lean`, written by `tools/gen_tgammaf_q.py`), within `2^-26.7` of `Γ(3 + t)` on `|t| ≤ 1/2`. The kernel then lies within `2^-46 + 2·ep` of `Γ(x)`, with `ep = 2^-27` the relative error of the polynomial (`PolyOKe`, `ker_spec_gen` in `Mathri/Tgamma/F32/Core.lean`), which is below `2^-25`, so rounding it is within an ulp (`tgP0Fn_spec` in `Mathri/Tgamma/F32/P0/Spec.lean`). It is faithful in every rounding mode with no axiom and no rounding-mode guard (`Mathri.Tgamma.F32.P0.Gen.any`), and has no exceptions' hash lookup. Where `|Γ(x)|` exceeds the largest binary32 its promise is the overflow of the mode (`Mathri.Tgamma.Ovf`). The names `mathri_tgammaf_p0` to `p22` run it, with FMA and without; the longer polynomial stays in `cr`.

## The cells of `_cr` with FMA

With FMA, `mathri_tgammaf_cr` in round-to-nearest takes 44 cells of width `1/8` on `-2.4375 < x < 3.0625` (`Mathri.Tgamma.F32.CR.Estrin.Gen`, written by [`tools/gen_tgammaf_estrin.py`](../tools/gen_tgammaf_estrin.py)):

    s = x + 1.5·2^20,  i = word(s) - (word(1.5·2^20) - 19)      the cell centred on (i - 19)/8, i < 44
    n = (s + 1.5·2^23) - 13.5·2^20,  t = x - n                  the integer nearest to the centre
    g = c0 + c1·h + … + c13·h^13                                Estrin's scheme with FMA, h = x - (s - 1.5·2^20)
    d = i < 24 ? t : 1
    (float)(g·(1/d))

Next to a pole `n ≤ 0` the polynomial is that of `Γ(x)·(x - n)`, elsewhere that of `Γ(x)`. The choice of `d` is a select, and the reciprocal runs beside the polynomial. The inputs with `|t| ≤ 2^-18` (the integers, their neighbours and the tiny inputs), those outside the cells and the other modes run the program above as a cold function (`tgammaf_cr_slow`).

The result is within `2^-48` of `Γ(x)`, relative, the margin of `Mathri.TMD.tgammaf_cell` there, and the inputs which that axiom lists are checked one by one: no exceptions. The checks compare the coefficients, times the factors `t + a` of the recurrence, with one Taylor model of `Γ(3 + t)` on `|t| ≤ 9/16` (`Wide`, `Check`; the literal in `G`). `mathri_lgammaf_cr` shares the reduction (`Red`; [lgamma.md](lgamma.md#the-cells-of-_cr-with-fma)).

Its effect, on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18.1.3, `-O3 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; round-to-nearest, `|x| ≤ π/2`, latency / throughput. Each cell is the minimum of ten runs, five in each of two link orders. The latencies vary by up to 19% between runs; three to five of the ten throughputs of each program were between 1.15 and 2.03 times the minimum. The new program was timed as printed from Lean, before `c/` had it.

| Function | CORE-MATH | `cr`, before (`cr_all`) | `cr` |
| --- | ---: | ---: | ---: |
| `tgammaf` | 61.3 / 38.0 | 114.5 / 46.6 | 39.5 / 13.1 |

The SPMD versions run the program for every input alone: a lane that leaves the new path would run it by itself, and outside round-to-nearest every lane would.

The printed C agrees with CORE-MATH on all 2<sup>32</sup> inputs in round-to-nearest.

## Correct rounding

`mathri_tgammaf_cr` is one program for every rounding mode, with no rounding-mode guard, as `mathri_erff_cr` ([erff.md](erff.md#correct-rounding), [cellpoly.md](cellpoly.md)): the kernel's value lies within `b(x)` of `Γ(x)`, `b(x) = 2^-50|Γ(x)|` for `|x| < 2^-18`, `2^-48|Γ(x)|` for `-2.5 ≤ x < 6.5` and `2^-46|Γ(x)|` elsewhere, and the axiom `Mathri.TMD.tgammaf_cell` (`Mathri/Tgamma/F32/CR/TMD.lean`) says that this interval lies in one cell of the 25-bit grid (binary32 values and their midpoints), which rounds as `Γ(x)` does in every mode (`Mathri.F32.isRound_of_cell_signed`), except at 138 listed inputs. These, and the integers `1 … 14` (where `Γ(x) = (x - 1)!` is a binary32), are exceptions (152) that return a binary64 inside the cell, of the sign of `Γ(x)` (the integers exactly), read through a perfect hash of the word (`tools/exhash.py`).

`Mathri.Tgamma.F32.CR.Gen.spec` proves it correctly rounded in each of FloatLib's rounding modes (`TgammaSpec32RM`: within the binary32 range, rounded as `Γ(x)`; past it, the overflow of the mode), and `Gen.cr` keeps the family's promise in round-to-nearest. The directed modes are in `Mathri.Registry.crModes32`. `#print axioms` gives Lean's three and `Mathri.TMD.tgammaf_cell`.

The axiom comes from [`tools/tmd_tgammaf_cell.c`](../tools/tmd_tgammaf_cell.c) `50 48 46`: every binary32 of the kernel's domain, first in double-double (the kernel's algorithm with a polynomial of degree 32, within `2^-100`), then with MPFR (`Γ` enclosed at 64 bits, then at 160 bits) for the inputs whose double-double value, widened by `b(x)`, meets the grid. 138 inputs listed, all of them sent to MPFR, in 393 s on 10 threads of an Apple M4.

## Interval version

`mathri_tgammaf_in` returns a strict enclosure `[lo, hi]` of `Γ(x)` in every rounding mode (`TgammaSpec32In` in `Mathri/Tgamma/Spec.lean`; theorem `Mathri.Tgamma.tgInFn_spec` in [`Mathri/Tgamma/F32/IN/Spec.lean`](../Mathri/Tgamma/F32/IN/Spec.lean), instances in [`Mathri/Tgamma/F32/IN/Gen.lean`](../Mathri/Tgamma/F32/IN/Gen.lean)), with no axiom beyond that of `mathri_tgammaf_cr` (`Mathri.TMD.tgammaf_cell`) and no rounding-mode guard (`Mathri.Registry.anyModesIn`). It runs the kernel of `mathri_tgammaf_cr` (with FMA, or the FMA-free one: one proof over `TgWords`), or the binary64 that `tgammaf_cr` lists for one of its 152 exceptions, and takes the binary32 ends of its binary64 in the caller's mode by `Mathri.F32.tail2IR` (one comparison and two selects): by the axiom, that binary64 lies strictly inside the cell of the 25-bit grid that holds the exact value, so its directed roundings are the exact value's. The integers 1 to 14 are exceptions with exact values: their arm takes the ends by `tail3IR` (two comparisons), which gives `[(n-1)!, (n-1)!]`. The kernel reaches results below 2<sup>-150</sup> (`x < -38`): the two lowest cells give `[+0, 2^-149]` or `[-2^-149, -0]` ([`Mathri/Tgamma/F32/IN/Tail.lean`](../Mathri/Tgamma/F32/IN/Tail.lean)), as does `x < -42.5` by the sign of `Γ`. Overflow (`x ≥ 0x1.18522p5`, `0 < x ≤ 2^-128`) gives `[max finite, +∞]`, `-2^-128 ≤ x < 0` `[-∞, -max finite]`; `±0` give `[±∞, ±∞]`, the negative integers, `-∞` and NaN NaN, `+∞` `[+∞, +∞]`.

**The cells of `_cr`** (`Mathri.Tgamma.F32.IN.Gen.certified`, `Mathri/Tgamma/F32/IN/Quick.lean`): to nearest, with FMA, the kernel of [the cells of `_cr`](#the-cells-of-_cr-with-fma), within `2^-48` relatively (`tgKer_spec`), and the neighbour test `Mathri.F32.nbrF32` with `K = 24·2^52 + 2^32`; the program above, a cold function, takes the inputs outside the cells, those that fail the test and the other modes (`tgQuickIn_spec`, in every mode). It is twice as fast in scalar code, but each lane of an SPMD version would read a row of 14 coefficients, and the registry cannot yet give the two forms of an interval function programs of their own (`InImpl`): `mathri_tgammaf_in` still runs `certifiedFull`.

# `mathri_tgamma_*`: binary64 `tgamma`

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing. Outside round-to-nearest the `p0` programs run behind the rounding-mode guard, and `_cr` takes the ends of `_in`.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `tgamma` | 158 / 61.6 | 158 / 61.5 | 158 / 61.4 | 158 / 61.6 |
| glibc `tgamma` | 187 / 88.7 | 269 / 262 | 267 / 262 | 269 / 261 |
| CORE-MATH `tgamma` | 130 / 70.4 | 130 / 70.1 | 130 / 70.0 | 130 / 70.1 |
| `mathri_tgamma_cr` | 155 / 58.1<br>(175 / 72.0) | 281 / 279<br>(303 / 302) | 282 / 280<br>(303 / 302) | 286 / 284<br>(308 / 307) |
| `mathri_tgamma_cr_x2` | 161 / 57.0<br>(176 / 63.9) | 279 / 141<br>(294 / 149) | 278 / 140<br>(295 / 149) | 279 / 140<br>(296 / 149) |
| `mathri_tgamma_cr_x4` | 242 / 47.4<br>(279 / 57.7) | 390 / 94.8<br>(425 / 104) | 392 / 95.1<br>(427 / 104) | 400 / 97.2<br>(436 / 107) |
| `mathri_tgamma_cr_x8` | 363 / 42.7<br>(454 / 54.0) | 519 / 64.0<br>(608 / 75.0) | 526 / 64.2<br>(613 / 75.3) | 536 / 65.3<br>(627 / 76.5) |
| `mathri_tgamma_in` | 169 / 59.6<br>(190 / 74.6) | 255 / 255<br>(278 / 278) | 255 / 255<br>(278 / 279) | 255 / 255<br>(278 / 279) |
| `mathri_tgamma_in_x2` | 175 / 60.0<br>(191 / 67.2) | 274 / 138<br>(291 / 148) | 275 / 138<br>(289 / 146) | 274 / 139<br>(292 / 147) |
| `mathri_tgamma_in_x4` | 283 / 52.1<br>(320 / 62.9) | 372 / 92.8<br>(408 / 103) | 372 / 92.9<br>(409 / 103) | 371 / 92.8<br>(409 / 103) |
| `mathri_tgamma_in_x8` | 394 / 46.5<br>(481 / 57.4) | 498 / 62.6<br>(587 / 73.7) | 504 / 62.7<br>(592 / 73.7) | 502 / 62.7<br>(590 / 73.6) |
| `mathri_tgamma_p0` | 171 / 55.2<br>(203 / 87.0) | 259 / 257<br>(284 / 285) | 258 / 257<br>(283 / 286) | 254 / 257<br>(285 / 286) |
| `mathri_tgamma_p0_x2` | 214 / 58.6<br>(248 / 85.9) | 305 / 154<br>(339 / 170) | 305 / 154<br>(339 / 170) | 304 / 154<br>(340 / 170) |
| `mathri_tgamma_p0_x4` | 324 / 61.7<br>(421 / 91.8) | 419 / 101<br>(516 / 126) | 419 / 101<br>(515 / 126) | 419 / 101<br>(515 / 126) |
| `mathri_tgamma_p0_x8` | 548 / 63.5<br>(698 / 82.7) | 665 / 82.0<br>(813 / 100) | 665 / 82.0<br>(814 / 100) | 666 / 82.1<br>(815 / 100) |

The cells of `mathri_tgamma_*` are of the programs before [the quick kernel](#the-quick-kernel); they have not been measured again on the M4.

`mathri_tgamma_cr` is [correctly rounded](#correct-rounding-binary64) and `mathri_tgamma_in` a [strict enclosure](#interval-version-binary64), both on the axiom `Mathri.TMD.tgamma_tmd`.

## The quick kernel

On `-51/32 ≤ x < 77/32` (`|x| ≤ π/2` included) `_cr`, `_in`, `_p0` and `_p3` run one reduction and one table, with no branch on the integer part, and out of it one more C function: for `_cr` the program for every input of [Correct rounding](#correct-rounding-binary64), for `_in` that of [Interval version](#interval-version-binary64), for `_p0` and `_p3` [the program with no axiom](#the-program-with-no-axiom). The reduction (`Mathri/Lgamma/F64/QuickRed.lean`, shared with [`lgamma`](lgamma.md#the-quick-kernel)):

    s = x + 1.5·2^47,  j = word(s) - (word(1.5·2^47) - 51)     j < 128, or cold
    z = x - (s - 1.5·2^47)                                     exact, |z| ≤ 1/64
    d₁ = j < 64 ? x : 1,   d₂ = j < 32 ? x + 1 : 1             D + Dl = d₁·d₂ exactly; |D| > 2^-60, or cold
    y = x, x + 1 or x + 2, in the cell i = j mod 32 or j - 64  Γ(y) = Γ(x)·(D + Dl), 13/32 ≤ y < 77/32

- **The table** (`tgT` in `Mathri/Lgamma/F64/QuickData.lean`, [`tools/gen_gammaq.py`](../tools/gen_gammaq.py)): 64 rows of 16 words, one row a cell of width `1/32`: a polynomial of degree 10, its two leading coefficients double-doubles, a bound `E_i` of the kernel's error and the word `K_i` of the neighbour test. The kernel certifies each cell against `Γ` by Taylor models of `log Γ` (`QuickCert/`, `Mathri.Lgamma.qTgOK`), and the rounding errors, `E_i` and `K_i` in rational arithmetic (`Mathri.Tgamma.F64.QuickOK.ok`).
- **The kernel** (`Mathri/Tgamma/F64/Quick.lean`): the cell `h + l` (`Mathri.Lgamma.qCell`: Estrin's scheme on the upper coefficients, one Fast2Sum), then `q = h·r`, `r = RN(1/D)`, and `o = ((h - q·D) - q·Dl + l)·r` (`qDiv`). `q + o` is within `E_i·|q|` of `Γ(x)`, `E_i` from `2^-57.8` at `y = 13/32` to `2^-62.2` from `y = 1.5` on (`tgQK_spec`).
- **`_cr`** (`tgQCr_spec` in `QuickFn.lean`): `q + (o - e)` and `q + (o + e)`, `e = |q|·E_i`, have the same word, which is then `RN(Γ(x))` (`Mathri.Lgamma.quick_rn`); or cold.
- **`_in`** (`tgQIn_spec`): the ends `q + (o ∓ w)`, `w` half an ulp of `q` less `K_i`'s share, when they are neighbours (`Mathri/F64/NbrS.lean`); or cold.
- **`_p0`** (`tgQP0_spec`): `q + o`, within an ulp.
- **`_p3`** (`Mathri/Tgamma/F64/P3/Fn.lean`): the high parts of the same coefficients in plain binary64, one division by `D`: within `4·2^-53` for the cell and `7.1·2^-53` in all, `2^3` ulp (`tgP3K_spec`).

Without FMA the exact products are Dekker's and the proofs are the same (`nf`). Out of the domain each program calls another one that is not cold, so that SPMD code runs it on its lanes together: `_cr` and `_in` theirs for every input, `_p0` and `_p3` [`P0.GenFree`](#the-program-with-no-axiom), so that they rest on no axiom. Only the inputs of the domain that fail a test go to a cold copy, lane by lane.

## The program with no axiom

`Mathri.Tgamma.F64.P0.GenFree` (the shell `tgIR` in `Mathri/Tgamma/F64/Fn.lean`) is faithful in round-to-nearest with no axiom, with FMA and without. `mathri_tgamma_p0` and `mathri_tgamma_p3` run it behind [the quick kernel](#the-quick-kernel). Its programs are in `FnMid.lean` (the middle path) and `FnEnds.lean` beside the shell; the cell, the logarithm, the series and the chain step are C functions (`tgCellIR`, `tgL2kIR`, `tgStirIR`, `ddStepIR`), each printed once. It has four paths, by `|x|`:

    |x| < 2^-56:          RN(1/x)                                       (±∞ for |x| ≤ 2^-1024)
    2^-56 ≤ |x| < 8.5:    n = round(x), t = x - n;  Γ(1 + t) from a cell, then the chain to Γ(x)
    8.5 ≤ x < 172:        2^(log2 Γ(x)), Stirling's series                (+∞ from 172)
    -184 < x ≤ -8.5:      ±2^(log2 |Γ(x)|), the reflection                (±0 below -184)

- **Below `2^-56`** (`Mathri/Tgamma/F64/Tiny.lean`): `1/x - 2 ≤ Γ(x) < 1/x` for `0 < x ≤ 1/4` (and its mirror, `Mathri.Real.gamma_small_pos`, `gamma_small_neg`), and `|Γ(x)| > 2^55` there, where an ulp is at least 4: `RN(1/x)` is within an ulp (`tgDiv_spec`). From `|x| ≤ 2^-1024` on (`x` subnormal, the magnitude word at most `2^50`), `|Γ(x)| > 2^1024 - 2` and the program returns `±∞` with the overflow flag (`tgInf_spec`).
- **The middle path** (`2^-56 ≤ |x| < 8.5`, `Mathri/Tgamma/F64/MidFn.lean`, `Mid.lean`): `n = RN(x + 1.5·2^52) - 1.5·2^52`, `t = x - n` (exact, `|t| ≤ 1/2`), `Γ(1 + t)` as a double-double from one of 33 cells of width `1/32` (`k = round(32t)`, `z = 32t - k`, a polynomial of degree 11 in `z` whose two leading coefficients are double-doubles, within `2^-57·Γ(1 + t)`; [`tools/gen_tgamma64.py`](../tools/gen_tgamma64.py), certificates `Mathri/Tgamma/F64/Cert/C<j>.lean`), then `Γ(x) = Γ(1 + t)·(x - 1)…(x - n + 1)` for `n ≥ 1`, or `Γ(1 + t)/(t·x·(x + 1)…(x - n - 1))` for `n ≤ 0`, as double-double products over 8 slots (`Mathri.Tgamma.ddChain`) and a double-double quotient (`ddDiv`). `tgMid_spec`: within an ulp.
- **Stirling's series** (`8.5 ≤ x < 172`, `Mathri/Tgamma/F64/Stir*.lean`): `log2 Γ(x) ≈ (x - 1/2)·log2 x - x/ln 2 + log2(2π)/2 + S(4/x)/ln 2`, with `log2 x` from the kernel of `log2_cr` (`Mathri.Log2.l64KerN`) and `S(q)`, `q = 4/x`, the first 11 terms of the correction `Σ B_2k/(2k(2k-1)x^(2k-1))` (an odd polynomial of degree 21 in `q`, its coefficients rounded to binary64; `Mathri/Real/StirlingK.lean` bounds the remainder, and `stir_log2` puts the series within `2^-59` from `x = 8.5` on). The sum `th + tl` lies within `34·2^-60` of `log2 Γ(x)` (`tgStir_spec`), and the power of two of `rootn` (`Mathri.Pow.pdScale`, the kernel of `exp2`) is within an ulp of `2^(th + tl)` (`tgExp_spec`, from `Mathri.Pow.pd_main`). `Γ(172) = 171! > 2^1024` (`gamma_ge_172`): `+∞` with the overflow flag from `172` on.
- **The reflection** (`-184 < x ≤ -8.5`, `Mathri/Tgamma/F64/Neg*.lean`): with `x = n + t`, `y = -x`, `Γ(x) = (-1)^n·Γ(1 + t)Γ(1 - t)/(t·y·Γ(y))` (`gamma_refl`). `Γ(1 + t)` and `Γ(1 - t)` come from the cells at `t` and `-t` (no second reduction), their product as a double-double, divided by `|t|·y`: `Q`, within `(2^-56 + 2^-82)·Q` (`tgQ_spec`). `log2 |Γ(x)| = log2 Q - log2 Γ(y)`, with `log2 Q` from the same logarithm kernel and `log2 Γ(y)` from the Stirling path, within `63·2^-60` (`tgX_spec`); then the same power of two, with the sign of `(-1)^n·t` (the last bit of `RN(x + 1.5·2^52)` is the parity of `n`). Below `-184` a non-integer binary64 is at least `2^-45` from an integer, so `|Γ(x)| ≤ π/(2^-44·Γ(1 - x)) < 2^-1074` (`Mathri.Real.abs_gamma_le_refl`, `184! > 2^1123`): `+0` with the underflow flag.

`±0` give `±∞` (divide-by-zero), `+∞` gives `+∞`, NaN gives NaN, `-∞` and the negative integers give NaN (invalid) (ISO C Annex F, F.10.5.4; the integer test is `Mathri.Pow.yNotIntD` on the magnitude word). `Mathri.Tgamma.tgW_spec` (`Mathri/Tgamma/F64/P0/Spec.lean`) proves `TgammaSpec64 _ 0`: within an ulp of `Γ(x)` on every input without a pole, or `±∞` where a value within an ulp of it lies past the largest finite binary64 (`Mathri.F64.Close64`), and the ends. `#print axioms` gives Lean's three.

## The first `p4` program

`Mathri.Tgamma.F64.P4.Gen` (FMA and FMA-free) is within `2^4` ulp in round-to-nearest, with no axiom; `mathri_tgamma_p4` runs `_p3` now, and this program is no longer printed as C. It is the shell of `p0` (`tgIRm` in `Mathri/Tgamma/F64/Fn.lean`, the same paths below `2^-56` and from `8.5` on) with another middle path (`Mathri/Tgamma/F64/P4/Fn.lean`, `tgMidD`): the double-double cell of `p0` (`tgGc`, `Γ(1 + t)` within `2^-57`) is rounded to a double `gh = RN(g₁ + g₂)` (within `2^-51·Γ(1 + t)`), the chain of at most eight factors is plain doubles (`dChain`: `gh·(x - 1)…(x - (n - 1))` for `n ≥ 1`, `t·x…(x + (-n - 1))` for `n ≤ 0`), and below `1/2` one division `RN(gh/den)`. No `fma`, no error-free transformation, so both ladders run the same middle path. Each rounding costs `2^-53` relative: the cell `4`, the chain up to `8`, the quotient `1`, so `13·2^-53·|Γ| ≤ 16 ulp` (`tgMidD_spec`, `Mathri/Tgamma/F64/P4/Spec.lean`, the chain by `dChain_spec`). The shell is generic over the middle path (`tgWm_spec`), so the other paths keep their proofs. In the other rounding modes the name keeps the default guard of `p0`. Its SPMD versions run `mathri_tgamma_cr`, which is faster there.

## Correct rounding (binary64)

`mathri_tgamma_cr` is `Γ(x)` correctly rounded to nearest-even (`TgammaSpec64CR` in `Mathri/Tgamma/Spec.lean`), with the special values of `p0`, `±∞` from the overflow threshold on. The theorems are `Mathri.Tgamma.F64.CR.Gen.cr` and `crNoFma`, on the axiom `Mathri.TMD.tgamma_tmd`. Neither program has a `fail` node, so no run fails (`CertifiedTgammaCR.noFail`).

Behind [the quick kernel](#the-quick-kernel), the program for every input (`Mathri/Tgamma/F64/CR/Fn.lean`), by the cases of `x`:

    NaN, ±∞, ±0:                as p0
    x ≥ 0x1.573fae561f648p+7:   +∞                                (gamma_overflow)
    integers:                   NaN below 0; above, the cell of (n - 1)! from a table (tgInt_spec)
    |x| < 2^-106:               the cell of |Γ(x)| from the quotient 1/|x| (tgTiny_spec)
    x ≤ -184:                   the signed zero                    (gamma_underflow)
    else:                       the fast path with Ziv's test, and the accurate path, cold

Below `2^-106`, `Γ(x) = 1/x - γ + O(x)` and `1/x` is at least `2^-106·|1/x|` from every binary64 and midpoint unless `x = ±2^k`, where the sign of `x` says on which side of `2^-k` `Γ(x)` lies. None of these cases uses the axiom.

**The fast path** (`Fast.lean`, `FastIR.lean`) computes `2^ie·(h + l) ≈ Γ(x)` in double-doubles, within `2^-66` relatively, and Ziv's test has the width `|h|·2^-65`:

    |x| < 8.5:           n = round(x), t = x - n; a cell of Γ(1 + t), then the chain to Γ(x)
    8.5 ≤ x:             e^L, L = Stirling's log Γ(x)
    -184 < x ≤ -8.5:     e^L, L = log(G(t)·G(-t)/(|t|·y)) - log Γ(y), y = -x, G(t) ≈ Γ(1 + t)

The chain is taken only as far as `n` needs: none for `n = 1`, one product for `n = 2`; for `n ≥ 3` the product `(x - 1)…(x - n + 1)` from `1`, beside the cell, then one double-double product; for `n ≤ 0` the divisor `t`, `t·x`, or the whole chain below `-1`, and the quotient with one reciprocal of the divisor's high part, also beside the cell (`ddDivR`, `FastDivR.lean`: `2^-85` relatively, as `p0`'s `ddDiv`). Results outside the normal range go to the accurate path, as does a failed test. The kernels are those of [`lgamma`](lgamma.md#correct-rounding-binary64): 33 cells of `Γ(1 + t)` of degree 12 (Estrin's scheme, then double-double steps without renormalisation), the logarithm, `exp` on the double-double tables of `exp2`, and Stirling's series of 16 terms. On a C prototype the test fails on about 0.035% of the inputs.

**The accurate path** (`tgamma_cell`; `Acc.lean`) is `lgamma`'s integer `L = log |Γ(x)|`, here within `2^-130` absolutely (`lgL_abs_spec`), then `|Γ(x)| = 2^(L/log 2)` by `pow`'s accurate exponential and the cell of the grid of binary64 values and midpoints (`Mathri.F64.g54`) holding it, with the sign of `Γ(x)`. `_cr` rounds that cell to nearest. It is one C function, shared by `_cr`, `_in` and both ladders (its Horner steps, products and the engine of `log Γ` are cold C functions of their own, `lg_estep`, `lg_lstep`, `lg_hstep`, `lg_engine`).

**The axiom** `Mathri.TMD.tgamma_tmd` (`Mathri/Tgamma/F64/CR/TMD.lean`): for a non-integer finite binary64 `x` with `2^-106 ≤ |x|` and `-184 < x < 0x1.573fae561f648p+7`, no point of that grid lies within `2^-121·|Γ(x)|` of `|Γ(x)|`. It rests on CORE-MATH's list of hard-to-round cases (`tgamma.wc`), complete to about `2^-95`. `tools/tmd_gamma64.c` recomputes the 539,762 listed inputs of the domain with MPFR: the closest is at `2^-117.19`, 3.8 bits from the bound.

**Without FMA** (`crNoFma`) the fast path takes its exact products by Dekker's algorithm; the accurate path is the same integer program.

## Interval version (binary64)

`mathri_tgamma_in` returns a strict enclosure `[lo, hi]` of `Γ(x)` (`TgammaSpec64In`; `Mathri.Tgamma.F64.IN.Gen.tgamma_in` and `tgamma_inNoFma`, on the same axiom, proved in `Mathri/Tgamma/F64/IN/Spec.lean`), with no `fail` node. Behind [the quick kernel](#the-quick-kernel), the program for every input follows the cases of `_cr`: overflow gives `[max finite, +∞]` or `[-∞, -max finite]`, `x = 1 … 23` give `[(x - 1)!, (x - 1)!]`, the other cases give the ends of the cell of `|Γ(x)|`, and the fast path's test is replaced by one that the whole interval `h + l ± e` lies between two neighbouring binary64s. `±0` give `[±∞, ±∞]`, `+∞` gives `[+∞, +∞]`, the negative integers, `-∞` and NaN NaN.

**Directed modes.** In round-down, round-up and round-toward-zero `mathri_tgamma_cr` returns the end of `mathri_tgamma_in` the mode selects (`Mathri.Dir64` in `Mathri.Registry.dirs64`). The overflow flag is raised above `0x1.573fae561f647p+7` and for `-2^-1024 ≤ x < 2^-1024` (`Mathri.Emit.Library.dirOverflow`).

