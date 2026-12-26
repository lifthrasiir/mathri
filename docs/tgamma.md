# `mathri_tgammaf_*`: binary32 `tgamma`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `tgammaf` | [-π/2, π/2] | 154 / 56.5 | 154 / 56.6 | 154 / 56.4 | 154 / 56.5 |
| | All (log-uniform) | 80.0 / 40.7 | 80.0 / 40.7 | 80.1 / 40.8 | 79.9 / 40.7 |
| glibc `tgammaf` | [-π/2, π/2] | 165 / 81.0 | 248 / 240 | 249 / 239 | 249 / 241 |
| | All (log-uniform) | 76.2 / 53.2 | 120 / 114 | 124 / 115 | 120 / 115 |
| musl `tgammaf` | [-π/2, π/2] | 152 / 85.7 | 152 / 85.7 | 152 / 86.3 | 152 / 85.7 |
| | All (log-uniform) | 77.0 / 48.4 | 76.7 / 47.5 | 76.6 / 47.6 | 76.8 / 47.7 |
| CORE-MATH `tgammaf` | [-π/2, π/2] | 62.7 / 36.0 | 62.7 / 36.1 | 62.6 / 36.0 | 62.6 / 36.0 |
| | All (log-uniform) | 41.9 / 31.0 | 41.8 / 30.9 | 41.7 / 31.0 | 41.6 / 31.1 |
| `mathri_tgammaf_cr` | [-π/2, π/2] | 51.1 / 14.8<br>(156 / 49.0) | 106 / 42.9<br>(144 / 43.4) | 107 / 42.8<br>(145 / 43.4) | 106 / 42.9<br>(144 / 43.4) |
| | All (log-uniform) | 51.7 / 42.6<br>(52.5 / 35.4) | 49.7 / 35.7<br>(51.7 / 35.1) | 49.2 / 35.9<br>(52.2 / 35.1) | 49.1 / 35.7<br>(51.8 / 35.1) |
| `mathri_tgammaf_cr_x4` | [-π/2, π/2] | 125 / 18.9<br>(161 / 24.7) | 125 / 19.1<br>(160 / 24.9) | 125 / 19.1<br>(160 / 24.9) | 125 / 19.1<br>(161 / 24.9) |
| | All (log-uniform) | 133 / 26.2<br>(143 / 26.8) | 133 / 26.2<br>(144 / 26.9) | 133 / 26.1<br>(144 / 26.9) | 132 / 26.1<br>(143 / 26.9) |
| `mathri_tgammaf_cr_x8` | [-π/2, π/2] | 182 / 17.1<br>(224 / 21.1) | 182 / 17.1<br>(224 / 21.1) | 182 / 17.2<br>(224 / 21.2) | 182 / 17.2<br>(224 / 21.2) |
| | All (log-uniform) | 200 / 20.3<br>(221 / 22.1) | 200 / 20.3<br>(221 / 22.3) | 200 / 20.4<br>(222 / 22.3) | 200 / 20.4<br>(221 / 22.3) |
| `mathri_tgammaf_cr_x16` | [-π/2, π/2] | 315 / 17.5<br>(347 / 19.5) | 314 / 17.3<br>(347 / 19.4) | 315 / 17.4<br>(347 / 19.4) | 315 / 17.4<br>(348 / 19.4) |
| | All (log-uniform) | 400 / 23.4<br>(423 / 25.0) | 399 / 23.2<br>(423 / 24.6) | 401 / 23.3<br>(424 / 24.8) | 401 / 23.3<br>(423 / 24.8) |
| `mathri_tgammaf_p0` | [-π/2, π/2] | 92.6 / 46.5<br>(111 / 47.2) | 96.9 / 42.8<br>(112 / 42.7) | 97.1 / 42.5<br>(111 / 43.0) | 97.0 / 42.7<br>(112 / 42.8) |
| | All (log-uniform) | 47.0 / 34.2<br>(48.5 / 34.3) | 53.0 / 35.1<br>(54.2 / 35.2) | 53.1 / 35.2<br>(54.2 / 35.3) | 52.8 / 35.2<br>(54.3 / 35.3) |
| `mathri_tgammaf_p0_x4` | [-π/2, π/2] | 99.4 / 16.1<br>(110 / 17.5) | 115 / 18.5<br>(125 / 20.1) | 115 / 18.5<br>(124 / 20.1) | 115 / 18.6<br>(125 / 20.1) |
| | All (log-uniform) | 113 / 22.4<br>(117 / 22.7) | 123 / 24.1<br>(127 / 24.5) | 123 / 24.1<br>(127 / 24.2) | 122 / 24.1<br>(127 / 24.3) |
| `mathri_tgammaf_p0_x8` | [-π/2, π/2] | 155 / 15.0<br>(163 / 15.9) | 175 / 17.4<br>(183 / 18.6) | 175 / 17.4<br>(184 / 18.6) | 175 / 17.4<br>(183 / 18.6) |
| | All (log-uniform) | 188 / 19.5<br>(192 / 19.8) | 205 / 21.6<br>(210 / 21.9) | 205 / 21.5<br>(210 / 22.0) | 205 / 21.5<br>(210 / 22.1) |
| `mathri_tgammaf_p0_x16` | [-π/2, π/2] | 278 / 15.6<br>(295 / 16.5) | 319 / 18.0<br>(335 / 18.7) | 319 / 18.0<br>(336 / 18.7) | 320 / 18.0<br>(335 / 18.8) |
| | All (log-uniform) | 375 / 21.6<br>(392 / 22.4) | 416 / 24.2<br>(426 / 24.9) | 417 / 24.3<br>(427 / 25.1) | 413 / 24.2<br>(432 / 25.1) |
| `mathri_tgammaf_in` | [-π/2, π/2] | 134 / 48.7<br>(172 / 50.6) | 123 / 42.8<br>(160 / 44.4) | 123 / 42.9<br>(160 / 44.3) | 123 / 42.9<br>(160 / 44.4) |
| | All (log-uniform) | 61.0 / 36.3<br>(63.5 / 36.5) | 60.6 / 36.2<br>(63.4 / 36.5) | 60.7 / 36.0<br>(63.6 / 36.3) | 60.6 / 36.1<br>(63.3 / 36.5) |
| `mathri_tgammaf_in_x4` | [-π/2, π/2] | 134 / 20.4<br>(171 / 26.4) | 134 / 20.5<br>(171 / 26.6) | 134 / 20.5<br>(171 / 26.6) | 133 / 20.5<br>(171 / 26.6) |
| | All (log-uniform) | 145 / 27.2<br>(152 / 27.7) | 145 / 27.3<br>(151 / 27.6) | 145 / 27.3<br>(152 / 27.6) | 146 / 27.4<br>(152 / 27.6) |
| `mathri_tgammaf_in_x8` | [-π/2, π/2] | 191 / 18.7<br>(230 / 22.8) | 190 / 18.7<br>(230 / 22.8) | 190 / 18.8<br>(231 / 22.8) | 190 / 18.8<br>(228 / 22.4) |
| | All (log-uniform) | 211 / 21.7<br>(228 / 23.4) | 211 / 21.8<br>(229 / 23.6) | 212 / 21.8<br>(229 / 23.5) | 211 / 21.7<br>(229 / 23.5) |
| `mathri_tgammaf_in_x16` | [-π/2, π/2] | 322 / 18.1<br>(354 / 20.3) | 323 / 18.1<br>(356 / 20.2) | 321 / 18.1<br>(355 / 20.3) | 322 / 18.1<br>(355 / 20.3) |
| | All (log-uniform) | 405 / 24.1<br>(431 / 25.6) | 403 / 23.9<br>(431 / 25.5) | 404 / 23.9<br>(432 / 25.5) | 402 / 23.8<br>(431 / 25.5) |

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

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing. Outside round-to-nearest the `p0` programs run behind the rounding-mode guard, and `_cr` takes the ends of `_in`.

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `tgamma` | [-π/2, π/2] | 153 / 58.2 | 153 / 58.0 | 153 / 58.1 | 153 / 58.1 |
| | All (log-uniform) | 33.2 / 22.2 | 33.2 / 22.1 | 33.2 / 22.2 | 33.2 / 22.2 |
| glibc `tgamma` | [-π/2, π/2] | 185 / 88.1 | 268 / 260 | 268 / 260 | 268 / 260 |
| | All (log-uniform) | 59.6 / 48.1 | 101 / 96.3 | 104 / 98.9 | 101 / 96.2 |
| musl `tgamma` | [-π/2, π/2] | 145 / 84.5 | 145 / 84.5 | 145 / 84.5 | 146 / 83.7 |
| | All (log-uniform) | 39.4 / 28.9 | 39.1 / 28.1 | 39.1 / 28.0 | 39.1 / 28.0 |
| CORE-MATH `tgamma` | [-π/2, π/2] | 131 / 70.2 | 130 / 70.1 | 130 / 70.2 | 130 / 70.0 |
| | All (log-uniform) | 39.4 / 29.3 | 39.0 / 28.8 | 39.2 / 28.9 | 39.1 / 28.7 |
| GSL `gsl_sf_gamma` | [-π/2, π/2] | 193 / 67.4 | 195 / 67.2 | 193 / 67.2 | 195 / 67.5 |
| | All (log-uniform) | 86.8 / 42.5 | 113 / 47.7 | 86.8 / 42.2 | 113 / 47.5 |
| `mathri_tgamma_cr` | [-π/2, π/2] | 70.2 / 20.6<br>(84.5 / 30.6) | 178 / 178<br>(200 / 201) | 179 / 179<br>(202 / 201) | 187 / 186<br>(207 / 208) |
| | All (log-uniform) | 51.9 / 32.4<br>(53.3 / 33.1) | 161 / 163<br>(171 / 165) | 166 / 164<br>(168 / 166) | 171 / 167<br>(173 / 169) |
| `mathri_tgamma_cr_x2` | [-π/2, π/2] | 96.8 / 23.0<br>(106 / 29.7) | 215 / 108<br>(218 / 112) | 212 / 108<br>(218 / 112) | 215 / 108<br>(220 / 112) |
| | All (log-uniform) | 90.1 / 33.0<br>(91.9 / 34.0) | 186 / 95.5<br>(188 / 96.2) | 186 / 95.2<br>(188 / 96.2) | 188 / 96.0<br>(189 / 96.4) |
| `mathri_tgamma_cr_x4` | [-π/2, π/2] | 145 / 22.7<br>(163 / 28.4) | 280 / 67.1<br>(292 / 70.8) | 281 / 67.4<br>(293 / 70.9) | 291 / 70.1<br>(303 / 73.8) |
| | All (log-uniform) | 153 / 28.9<br>(160 / 30.5) | 262 / 62.7<br>(268 / 64.5) | 263 / 62.9<br>(270 / 64.7) | 273 / 65.8<br>(279 / 67.4) |
| `mathri_tgamma_cr_x8` | [-π/2, π/2] | 201 / 21.3<br>(241 / 27.2) | 359 / 43.6<br>(397 / 48.9) | 358 / 43.7<br>(398 / 49.0) | 373 / 45.6<br>(411 / 50.3) |
| | All (log-uniform) | 276 / 31.4<br>(296 / 34.0) | 414 / 50.7<br>(436 / 53.5) | 413 / 50.6<br>(433 / 53.5) | 426 / 52.3<br>(448 / 55.3) |
| `mathri_tgamma_p0` | [-π/2, π/2] | 63.4 / 15.3<br>(77.9 / 23.7) | 145 / 145<br>(166 / 169) | 145 / 145<br>(166 / 169) | 145 / 145<br>(166 / 169) |
| | All (log-uniform) | 34.8 / 29.0<br>(37.8 / 30.4) | 126 / 126<br>(129 / 126) | 126 / 125<br>(128 / 127) | 126 / 124<br>(128 / 128) |
| `mathri_tgamma_p0_x2` | [-π/2, π/2] | 86.1 / 14.8<br>(92.6 / 22.2) | 162 / 82.7<br>(169 / 86.6) | 162 / 82.7<br>(169 / 88.1) | 163 / 82.3<br>(170 / 86.2) |
| | All (log-uniform) | 86.1 / 33.8<br>(87.4 / 34.2) | 165 / 82.8<br>(164 / 82.9) | 164 / 82.6<br>(164 / 82.9) | 165 / 82.7<br>(164 / 82.8) |
| `mathri_tgamma_p0_x4` | [-π/2, π/2] | 123 / 15.3<br>(141 / 21.4) | 213 / 50.9<br>(221 / 53.5) | 210 / 50.9<br>(221 / 53.6) | 213 / 51.0<br>(221 / 53.6) |
| | All (log-uniform) | 121 / 22.7<br>(124 / 23.9) | 206 / 48.9<br>(211 / 49.1) | 207 / 48.8<br>(211 / 49.1) | 207 / 48.9<br>(211 / 49.1) |
| `mathri_tgamma_p0_x8` | [-π/2, π/2] | 161 / 14.9<br>(196 / 19.8) | 259 / 31.3<br>(296 / 36.2) | 259 / 31.3<br>(295 / 36.1) | 259 / 31.3<br>(295 / 36.3) |
| | All (log-uniform) | 168 / 19.0<br>(182 / 20.8) | 277 / 33.5<br>(284 / 34.7) | 277 / 33.4<br>(284 / 34.6) | 278 / 33.4<br>(284 / 34.6) |
| `mathri_tgamma_p3` | [-π/2, π/2] | 59.1 / 13.4<br>(66.5 / 13.6) | 138 / 139<br>(145 / 147) | 138 / 139<br>(146 / 147) | 138 / 139<br>(145 / 147) |
| | All (log-uniform) | 34.9 / 28.8<br>(37.2 / 30.0) | 126 / 126<br>(128 / 127) | 126 / 126<br>(128 / 127) | 126 / 126<br>(128 / 127) |
| `mathri_tgamma_p3_x2` | [-π/2, π/2] | 81.8 / 11.5<br>(88.5 / 12.6) | 155 / 78.1<br>(162 / 83.3) | 155 / 78.0<br>(162 / 83.2) | 155 / 78.1<br>(162 / 83.3) |
| | All (log-uniform) | 86.2 / 33.7<br>(86.9 / 33.9) | 164 / 83.0<br>(165 / 82.6) | 164 / 82.7<br>(165 / 82.7) | 164 / 82.9<br>(165 / 82.4) |
| `mathri_tgamma_p3_x4` | [-π/2, π/2] | 116 / 11.4<br>(124 / 13.0) | 204 / 48.4<br>(217 / 51.8) | 203 / 48.4<br>(217 / 51.9) | 204 / 48.4<br>(217 / 52.0) |
| | All (log-uniform) | 119 / 22.6<br>(121 / 22.9) | 204 / 47.8<br>(206 / 48.2) | 204 / 47.9<br>(206 / 48.2) | 204 / 48.0<br>(206 / 48.2) |
| `mathri_tgamma_p3_x8` | [-π/2, π/2] | 134 / 11.9<br>(144 / 12.1) | 230 / 28.1<br>(238 / 28.9) | 231 / 28.0<br>(238 / 28.9) | 231 / 28.1<br>(238 / 28.9) |
| | All (log-uniform) | 160 / 18.0<br>(167 / 18.8) | 265 / 32.2<br>(269 / 32.8) | 264 / 32.2<br>(270 / 32.8) | 265 / 32.2<br>(270 / 32.9) |
| `mathri_tgamma_in` | [-π/2, π/2] | 72.7 / 22.8<br>(86.7 / 32.3) | 161 / 160<br>(180 / 180) | 161 / 161<br>(180 / 180) | 161 / 161<br>(181 / 180) |
| | All (log-uniform) | 51.6 / 32.2<br>(52.9 / 33.0) | 144 / 142<br>(145 / 144) | 144 / 142<br>(145 / 144) | 144 / 142<br>(145 / 144) |
| `mathri_tgamma_in_x2` | [-π/2, π/2] | 101 / 26.1<br>(110 / 32.4) | 212 / 106<br>(216 / 111) | 212 / 106<br>(216 / 111) | 212 / 106<br>(216 / 111) |
| | All (log-uniform) | 93.0 / 33.9<br>(95.4 / 34.8) | 184 / 94.0<br>(186 / 94.7) | 184 / 94.2<br>(185 / 94.8) | 184 / 94.1<br>(186 / 94.8) |
| `mathri_tgamma_in_x4` | [-π/2, π/2] | 154 / 25.5<br>(170 / 31.2) | 257 / 64.4<br>(271 / 68.5) | 258 / 64.5<br>(270 / 68.3) | 258 / 64.6<br>(270 / 68.6) |
| | All (log-uniform) | 162 / 30.8<br>(167 / 32.5) | 244 / 60.6<br>(246 / 61.3) | 244 / 60.5<br>(245 / 61.4) | 244 / 60.5<br>(246 / 61.4) |
| `mathri_tgamma_in_x8` | [-π/2, π/2] | 217 / 24.1<br>(258 / 30.0) | 337 / 41.7<br>(382 / 47.1) | 338 / 41.7<br>(382 / 46.9) | 338 / 41.7<br>(382 / 47.0) |
| | All (log-uniform) | 292 / 34.2<br>(313 / 36.5) | 390 / 47.8<br>(409 / 50.3) | 390 / 47.8<br>(408 / 50.5) | 389 / 47.8<br>(409 / 50.4) |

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

