# `mathri_atan2f_*`: binary32 two-argument arctangent

## Timings

Measured as in [timings.md](timings.md) with the latency chained through `y`. Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude. The division `a / b` is on that chain, and the core is the binary64 one of `atanf`.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#atan2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atan2f.ryzen-9700x.svg" alt="atan2f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#atan2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atan2f.apple-m4.svg" alt="atan2f on Apple M4" width="49%"></a>
</p>

The latency of `_in` is chained through `lo`, and its throughput includes storing both ends.

The M4 timings of `_cr` with FMA in round-to-nearest are of the present program ([Rows](#rows)). It and the former one were also measured on a cloud x86 machine (an Intel Xeon virtual machine at 2.1 GHz, clang 18, `-O3 -march=x86-64-v3`, by [`tests/proto/atrig32_bench.c`](../tests/proto/atrig32_bench.c) on the C printed from Lean; time-stamp counter ticks, as the machine gives no cycle counter; the minimum of 10 runs, whose medians are 10–30% higher on this shared machine), latency / throughput:

| Function | new | former `_cr` | CORE-MATH |
|---|---|---|---|
| `atan2f` | 32.2 / 8.6 | 58.3 / 21.0 | 45.2 / 14.3 |

On x86-64 with AVX-512 (Xeon at 2.1 GHz, clang 18, `-O3 -march=native`; ticks of the 2.1 GHz time-stamp counter, latency/throughput, the public names), the programs before → the present ones, for `|x|, |y| ≤ 1`:

| | scalar | `_x4` | `_x8` | `_x16` |
|---|---|---|---|---|
| `_p0` | 37.5/9.4 → 35.6/8.2 | 51.3/4.9 → 47.9/3.9 | 69.0/3.1 → 61.0/2.9 | 82.8/2.8 → 79.2/2.8 |
| `_p2` | 36.6/9.2 → 35.6/8.2 | 42.6/4.2 → 43.2/4.1 | 40.4/2.2 → 40.4/2.1 | 50.5/1.6 → 50.5/1.5 |
| `_p5` | 34.0/10.7 → 34.6/7.9 | 36.2/3.6 → 36.2/3.7 | 32.9/1.8 → 33.2/2.0 | 45.1/1.4 → 45.1/1.4 |
| `_p12` | 34.0/10.7 → 27.5/6.4 | 36.2/3.6 → 36.2/3.6 | 33.1/2.0 → 33.0/1.8 | 45.2/1.4 → 45.1/1.4 |
| `_in` | 72.8/31.6 → 45.5/16.4 | 84.7/10.3 → 57.2/6.0 | 117.2/7.4 → 73.2/4.1 | 135.3/5.9 → 86.8/3.4 |
| `_cr` | 37.4/9.3 → 37.6/9.4 | 71.9/7.0 → 72.1/7.0 | 97.3/5.1 → 97.5/5.1 | 117.5/4.2 → 117.6/4.3 |
| `_cr` in RD | 82.0/51.7 → 53.8/38.7 | 89.8/11.9 → 61.3/9.7 | 134.8/8.8 → 85.2/5.7 | 153.8/6.8 → 101.9/4.2 |

Without FMA, on the same machine with `-O3 -march=x86-64-v2`, before → present:

| | scalar | `_x4` |
|---|---|---|
| `_p0` | 52.7/17.4 → 40.2/9.7 | 66.7/11.5 → 65.9/10.9 |
| `_p2` | 52.0/16.9 → 40.4/9.7 | 65.6/10.9 → 66.2/10.9 |
| `_p5` | 51.5/16.9 → 40.4/9.7 | 64.4/10.9 → 66.0/10.9 |
| `_p12` | 52.1/16.9 → 32.1/6.8 | 65.4/10.9 → 66.6/11.5 |
| `_p13` | 46.3/12.6 → 32.7/7.0 | 59.4/8.7 → 61.3/8.9 |
| `_cr` | 68.1/25.3 → 43.5/11.2 | 90.1/15.5 → 90.3/15.1 |
| `_in` | 77.7/35.7 → 78.4/37.1 | 109.2/22.8 → 110.0/23.9 |

The `_x4` programs and `_in` have not changed there.

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `atan2f`: [`atan2f_tmd`](../Mathri/Atan2/F32/CR/TMD.lean#L40)

## Directed rounding modes

Outside round-to-nearest, `mathri_atan2f_cr` first runs another program in the caller's mode ([why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)). With FMA it is the program of the [rows](#rows), whose proof holds in every mode (`mathri_atan2f_cr_any`, [`Mathri/Atan2/F32/CR/Row/Any.lean`](../Mathri/Atan2/F32/CR/Row/Any.lean)), with the next program as its slow path. Without FMA, and with it where the rows do not decide, it is the angle in binary64 (`tM_spec`, [`Mathri/Atan2/F32/AnyMode/CrFn.lean`](../Mathri/Atan2/F32/AnyMode/CrFn.lean)), rounded if both ends of its error round to one value. What follows is about the arguments where they do not, zeros, infinities and results below 2<sup>-125</sup>.

With FMA the `_pN` programs run `mathri_atan2f_p0_rows` in the other modes: that row program with the faithful `mathri_atan2f_p0_any` as its slow path, so it decides every argument, with no axiom (`Mathri.Atan2.F32.P0.RowAny.any`, [`P0/RowAny.lean`](../Mathri/Atan2/F32/P0/RowAny.lean)).

The kernel of `tM_spec` uses `q₀ - q₀³/3` whenever `q₀ < 2^-12`, with `q₀` the smaller magnitude divided by the larger in binary64. This skips the table and the second division in all four quadrants, including angles close to `±π/2` and `±π`. For the cubic, the relative error term `2^-48 t` suffices in every quadrant. Only the table path needs the extra absolute term `2^-47`.

Without FMA the directed `_pN` programs also try the two ends. Two conversions of the error bounds to binary32 replace rounding a binary64 value to nearest in integer arithmetic. Agreement gives a correctly rounded result, hence the one-ulp bound on this angle of magnitude at most π ([`cr_faithful`](../Mathri/Atan2/F32/AnyMode/CrFn.lean)). Where the ends differ, the ordinary round-to-nearest program for that tier suffices.

In round-down, round-up and round-toward-zero, `mathri_atan2f_cr` and its SPMD versions return the end of `mathri_atan2f_in` that the mode selects (`Mathri.Dir32Of2.isRound`, `atan2f` in `Mathri.Registry.dirs32Of2`, on finite nonzero `y` and `x`; on the zeros and infinities the ends are the directed roundings of C99's values). Their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h). The graphs of [Timings](#timings) link to their timings in each mode.

`mathri_atan2f_p0_any` and its SPMD versions have no rounding-mode guard: the program is faithful in every rounding mode, with FMA (theorem `Mathri.Atan2.F32.P0.Gen.any`, listed in `Mathri.Registry.anyModes32Of2`) and without (`Mathri.Atan2.F32.P0.Gen.noFma_any`, in `anyModes32Of2NoFma`); proofs in `Mathri/Atan2/F32/AnyMode/` and `Mathri/Atan2/F32/P0/`. It was `mathri_atan2f_p0` until that name took the round-to-nearest program of [the `_pN` programs](#the-_pn-programs), and it is the slow path of `mathri_atan2f_p0_rows`, which the `_pN` with FMA run in the other modes (`MATHRI_RM_ALT`). The FMA-free `_p0`, `_p12` and `_p13` use the two-end test above ([`Pn.lean`](../Mathri/Atan2/F32/AnyMode/Pn.lean)). They fall back to the ordinary program for zeros, infinities and NaNs. Without FMA, `_in` too first takes the binary32 cell of that angle and its error bound in the caller's mode ([`InFn.lean`](../Mathri/Atan2/F32/AnyMode/InFn.lean)). Every binary64 operation rounds in the caller's mode, the division within `2^-52` relatively of `Q = a/b` (`Q ≥ 2^-277` is far from the subnormals), and the core as in [`atanf`](atanf.md#directed-rounding-modes): with FMA the core with three more FMAs of `mathri_atanf_p0`, without it the FMA-free core. The last rounding, to binary32, is `Mathri.F32.rndBIR`: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes (see [expf.md](expf.md#directed-rounding-modes)). One change to the program comes from the directed modes: the tiny branch takes `q0 < 2^-12` rather than `2^-26`. Round-up takes the core's table index to 1 for a tiny `q`, which leaves an absolute error of about `2^-48`, too large against `arctan q` below `2^-12`. There `pred64(q0)` is within `2^-25` of `arctan Q` instead (`Q - arctan Q ≤ Q³/3`). Between `2^-26` and `2^-12` round-to-nearest results can differ from before, within the same bound. The other branches are within `2^-30` of the magnitude of the result. Without FMA and with the rounding on the words in every mode, in round-down this program, then `mathri_atan2f_p0`, took 25.2 / 6.7 ns, and its SPMD versions ran as in round-to-nearest. Against the guarded program it replaced, timed the same day, round-to-nearest cost more: 25.0 / 6.9 ns against 23.5 / 6.3 for the scalar function, 3.8 ns per element against 2.8 at `x4` and 3.4 against 2.8 at `x16`.

## Programs

`atan2f(y, x)` (`Mathri/Atan2/F32/Fn.lean`) works on the magnitude and puts the sign of `y` back at the end, as a xor on the word. With `a`, `b` the smaller and the larger of `|x|` and `|y|` (compared as words, `inv` when `|y| > |x|`), converted to binary64:

    q0 = a / b                       in binary64, within 2^-53 relatively of Q = a/b
    x > 0, |y| ≤ |x|, q0 < 2^-26  →  RN32(pred64(q0))
    otherwise                     →  q = q0 (0 below 2^-60), K = K(q),
                                     r = K, π/2 - K (x > 0) or π - K, π/2 + K (x < 0), by inv
                                     then the tail on r

`K(q) ≈ arctan q` is the binary64 core of [`atanf`](atanf.md) (`Mathri.Atan.atKF`), within `7·2^-53·arctan q` of it, and `r` is within `12·2^-53·G` of the magnitude `G` of the result (`a2fBody_cases` in `Mathri/Atan2/F32/Kernel.lean`). The tail of `_p0_any` rounds `r` to binary32 by `Mathri.F32.rndBIR` (on the words outside round-to-nearest), which is faithful with no axiom in every rounding mode (`Mathri/Atan2/F32/P0/`, above).

In `_p0_any` the tiny branch takes `q0 < 2^-12` and rounds by `rndBIR` (see above); in `_cr` and `_in` it is as here. The tiny branch is exact reasoning, not an error bound (`Mathri/Atan2/F32/Tiny.lean`). There `arctan Q` is below `Q` by less than `Q³/3`, at most `2^-52·Q`. A quotient of two binary32 values is never a binary32 midpoint (its odd part would need 25 bits), and its distance from one is at least `min(Q, 2^(c-1))/2^24` relative, a multiple of the quotient's grid. So `arctan Q` and `Q` round the same way, and so does the binary64 just below `q0`, which lies in `[Q(1 - 2^-50), Q)`. The branch costs one subtraction on the word.

Below `2^-60` the core is skipped (the clamp): `K = 0`, `r` is `RN64(π/2)` or `RN64(π)`, and `arctan Q < 2^-60` keeps it within the same bound (`clamp_C`).

The special values follow C99 Annex F (`Mathri.Atan2.Atan2Ends32` in `Mathri/Atan2/Spec.lean`): NaN in gives NaN; `atan2(±0, x)` is `±0` for `x` with a clear sign bit (`+0` included) and `±RN(π)` otherwise; `atan2(±y, ±0)` is `±RN(π/2)`; `atan2(±∞, x)` is `±RN(π/2)`, `±RN(π/4)` or `±RN(3π/4)`; `atan2(±y, ±∞)` is `±0` or `±RN(π)`. Apple's libm returns `RD(π)` for `atan2f(±0, -x)`; glibc and CORE-MATH return `RN(π)`, as here.

Without FMA the SPMD `_cr` and `_in` run these programs, which use none, and the SPMD `_p0` the FMA-free polynomial program of [the `_pN` programs](#the-_pn-programs); the scalar `_cr` and `_p0`, and with FMA the three, run on the [rows](#rows). `_p0_any` runs the core with FMA of `mathri_atanf_p0`, and the FMA-free core without FMA.

## The `_pN` programs

Two programs run on the [rows](#rows) of `mathri_atan2f_cr`, with less work after the division and no rounding test. The table gives them with FMA:

| Program | Kernel | Bound | Runs the names |
|---|---|---|---|
| `mathri_atan2f_p0` | the rows' kernel in binary64 with `p` of degree 1 (`Mathri.Atan2.Row.rowFn32`, `F32/P0/Row.lean`) | 1 ulp | `_p0`, `_p1`, and the scalar `_p2` to `_p11` |
| `mathri_atan2f_p12` | in binary32, `v = fma(g, fma(h, k, t), C)`, `k ≈ 1 - 1/6144` (`rowFnF32`, `F32/P12/Row.lean`) | 2<sup>12</sup> ulp | the scalar `_p12` and above |

The kernel of `_p0` is within `2^-25.3` of `atan2(y, x)`, relatively, below the half ulp that a faithful rounding allows (`2^-25`). The error of its polynomial counts in full only in the row of the centre 0, where `h` is the whole result; in the others `|h|` is at most 0.136 of it (`Mathri.Atan2.Row.RowArg.cases`), so the fit weights the two ranges accordingly ([`tools/gen/atrig/gen_atan2_row_pn.py`](../tools/gen/atrig/gen_atan2_row_pn.py)). `_p0` has no lower end to its quotients: below the rows it takes the row of the centre 0, which is exact however small the quotient is, and the smaller operand may be subnormal (`Mathri.Atan2.Row.rowIR32W`, `Shell32W.lean`). Only `max(|x|, |y|) < 2^-99` and the special values call the FMA-free `_p0`, cold. The far quotients matter to the SPMD versions, which call a cold function once for each lane. `_p12` has tables of its own, those of `_cr` rounded to binary32, takes `|x|` and `|y|` below `2^126`, for the denominator of `h`, and calls `_p0`, cold, below the rows and for subnormal operands. No axiom. In the other rounding modes they run `mathri_atan2f_p0_rows`.

Without FMA the scalar functions run both, with `a - c·b`, `c·a + b` and the other sums of products in two roundings (`F32/P0/NoFma/Row.lean`, `P12/NoFma/Row.lean`): `_p0` runs the names up to `_p11` and `_p12` those above, `_p13` included. `c·b` and `c·a`, with a centre of 24 bits, are exact in binary64. The SPMD versions keep the polynomial programs of the last paragraph below: without FMA there is no gather either, and the lookups cost more than the division saves.

The SPMD versions of `_p2` to `_p4` and of `_p5` and above run the programs below, which read no table.

`mathri_atan2f_p2` and `_p5` (within 2<sup>2</sup> and 2<sup>5</sup> ulp) run the polynomials of [`atanf`](atanf.md)'s `p1` and `p4` in binary32 arithmetic with FMA, on the same quotient (`Mathri/Atan2/F32/Pn/`, `P2/`, `P5/`, generated by [`tools/gen/atrig/synth_atan2f_pn.py`](../tools/gen/atrig/synth_atan2f_pn.py)). `atanf_p13`'s polynomial gives 2<sup>13</sup> ulp the same way but was within 10% of `_p5`'s speed, so with FMA the SPMD versions of `mathri_atan2f_p13` run `_p5`. With `a ≤ b` the magnitudes as words and `q = RN32(a/b) ∈ [0, 1]`:

    k, C, D = 1, 0, 0  (x > 0, |y| ≤ |x|),   -1, π/2   (x > 0, |y| > |x|)
              -1, π    (x < 0, |y| ≤ |x|),    1, π/2   (x < 0, |y| > |x|)       C + D: π/2 or π in two binary32
    r = fma(k, q, C) + fma(q·(k·q²), P(q²), D)
    x > 0, |y| ≤ |x|, q < 2^-12  →  q

The choices are selects of constants, so the general case has no branch. The proof is that of `atanf_p1`'s tiers (`Mathri.Atan2.Pn.A2Tier`, around `Mathri.Atan.F32.P1`'s analyzer): the four quadrants are four kinds of `r`, each checked on pieces of the values of `q` (`Pcs.lean`) against `G = C + D + k·arctan(a/b)` with the polynomial's error, `|arctan(a/b) - arctan q|` (`q` within an ulp of `a/b`) and those of `C` and `D`. `p2` takes `p1`'s polynomial in `q² - S0` (degree 10), whose 2 ulp the quotient's rounding pushes to 4 at `q` near 1. Below `2^-12` in the first octant the analyzer's floor for tiny values is too coarse, and `q` itself is within `2^2` ulp of `arctan(a/b)` (`tiny_close`); in the other quadrants `G ≥ π/4`. Outside round-to-nearest both run `mathri_atan2f_p0_rows` (`MATHRI_RM_ALT`, `Mathri.Registry.altModes32Of2`).

The SPMD `mathri_atan2f_p0` and `mathri_atan2f_p13` without FMA run `atanf`'s FMA-free kernel, in binary64 (`Mathri/Atan2/F32/NoFma/`, `P13/NoFma.lean`, `P0/NoFma.lean`; without FMA `_p2` and `_p5` run `_p0`). With `q = RN64(a/b)`, `t = q + q·s·P(s)`, `s = q·q`, with the polynomials of the FMA-free `atanf_p13` (degree 4) and `atanf_p0` (degree 9), then `r = t, π/2 - t, π - t` or `π/2 + t` in binary64 (all computed, then selected), and the conversion to binary32. `t` is within `B·q + 2^-189` of `arctan q` (`Mathri.Atan.atNT_abs`, `B` the polynomial's bound), so `r` is within `(B + 2^-52)·Q + 2^-188` of `arctan Q` in the first octant and within `B + 2^-49` of `G ≥ π/4` elsewhere; the conversion makes it `1/2 + 2^25·c` ulp with `c = 3/2·(B + 2^-48)` (`Mathri.Atan2.NoFma.atan2fN_spec`). That is 0.95 ulp for degree 9 and `2^11.66` ulp for degree 4. Below `Q = 2^-130` the bound is absolute and stays under an ulp of the subnormal result, so there is no tiny branch. These are round-to-nearest programs: in the other modes both run the FMA-free `mathri_atan2f_p0_any` (`Mathri.Atan2.F32.P0.Gen.noFma`, `Mathri.Registry.altModes32Of2NoFma`).

## Correct rounding

`mathri_atan2f_cr` runs Ziv's test on `r` (`Mathri/Atan2/F32/CR/Fn.lean`, `Ziv.lean`): with `lo = RN32(r·(1 - 2^-47))` and `hi = RN32(r·(1 + 2^-47))`, the products rounded to binary64 lie below and above `G`, so `lo = hi` is `RN32(G)`. Otherwise it calls the cold function `atan2f_accurate(a, b, x < 0, inv)`, a straight-line program on 64-bit words (`Mathri/Atan2/F32/CR/Lin.lean`) that reuses the accurate path of the binary64 [`atan`](atan.md):

    X = M_b·2^138,  Y = M_a·2^(E_a + 1023 - E_b - 885)      Y/X = a/b exactly (a/b ≥ 2^-61)
    θ = arc_theta(X, Y)                                      within 2^-139·arctan(a/b)·F + 8, F = 2^190
    V = θ, PI2 - θ, PI2 + θ or 2·PI2 - θ                     within 2^-130·G·F of G·F
    RN32(V/F)                                                 from the top bits of V (arcOut32)

The clamp never reaches it: the instance decides that Ziv's test passes on `RN64(π/2)` and `RN64(π)` (`clamp_ziv` in `Mathri/Atan2/F32/Inst.lean`), and the tiny branch keeps `a/b ≥ 2^-26` for the first octant, where `θ`'s absolute error `8` needs `arctan(a/b) ≥ 2^-28`.

The axiom `Mathri.TMD.atan2f_tmd` in [`Mathri/Atan2/F32/CR/TMD.lean`](../Mathri/Atan2/F32/CR/TMD.lean) says that outside the tiny range, `atan2(y, x)` rounds as everything within `2^-90·|atan2(y, x)|` of it. The `2^64` pairs cannot be enumerated; [`tools/tmd/tmd_atan2f.c`](../tools/tmd/tmd_atan2f.c) enumerates the `2^30` rounding boundaries instead. Up to a power of two, `|y/x| = Y/X` with `2^23 ≤ Y, X < 2^24`, and a ratio whose arctangent comes within `2^-80·m` of a boundary `m` is within `2^-51.5 < 1/(2X²)` of `tan m` (scaled to `[1/2, 2)`), so by Legendre's theorem it is a convergent of the continued fraction of `tan m`. The tool checks every such convergent with MPFR (about 6.8·10<sup>9</sup> of them, 2 hours on 10 cores of an Apple M4) and finds two ratios within `2^-80·m`, both at `2^-89.15·m`: `y/x` near `1.5·2^-22`, where `z - z³/3` comes close to a midpoint. They are among the worst cases CORE-MATH lists in `src/binary32/atan2/atan2f.wc`, and `mathri_atan2f_cr` matches MPFR on all 4781 pairs of that list, in all four quadrants.

## Rows

`mathri_atan2f_cr` with FMA, and in scalar code without, runs a program with one division and a table of 401 centres ([`Mathri/Atan2/F32/CR/Row/Fn.lean`](../Mathri/Atan2/F32/CR/Row/Fn.lean)). With `lo ≤ hi` the words of `|y|` and `|x|` in order, `a` and `b` their values:

    hi ≥ 2^-99, lo > 0, hi finite                                else the slow path
    c, t = row max(lo - hi + 25·2^23, 0)/2^19 of the table       c ≈ a/b, t = RN(arctan c)
    C, g = row (signs of y and x, |y| > |x|)                     atan2(y, x) = C + g·arctan(a/b)
    h = fma(-c, b, a)/fma(c, a, b)                               arctan(a/b) = arctan c + arctan h
    v = fma(g·h, p(h²), fma(g, t, C))                            p of degree 3
    v rounded, unless its low 28 bits are within 256 of 0 or 2^28   else the slow path

The difference of the two words bounds `log2(a/b)` closely enough to choose the centre before the quotient is known, so the division runs once, on the reduced argument, `|h| ≤ 0.0387`. Below 2<sup>-5</sup> the centre is 0, and row 0, with `c = t = 0`, serves every quotient below about 2<sup>-25</sup>, however small: `h` is then the whole quotient. So arguments of every magnitude take one path, with no test on the quotient. Every binary32 and every midpoint of two has zeros in the low 28 bits of its binary64, subnormal ones too, and `v` is within `2^-46` of the result, relatively, in every mode (`kerM_close` in [`KerM.lean`](../Mathri/Atan2/Row/KerM32.lean)). So where the test passes, no point at which a rounding changes lies between `v` and the result, and `v` rounds as it does in the caller's mode, whatever that is, and of whatever size (`Mathri.Atan2.Row.cellFn_cases`, [`Cell32.lean`](../Mathri/Atan2/Row/Cell32.lean)). The shell takes a subnormal smaller operand, as that of [`_p0`](#the-_pn-programs). SPMD code runs the same program. Without FMA it is an earlier one, which asks for `lo ≥ 2^-126` and tests the distance of `v` from the midpoints of normal results alone: `RN32(v)`, unless the low 29 bits of `v` are within 96 of `2^28` or `|v| < 2^-126`. A centre is a multiple of `2^-24`, chosen among those near the middle of its row for an angle within `2^-60` of a binary64 value, relatively: the binary64 `mathri_atan2_p0` takes `t` for `arctan c` ([atan2.md](atan2.md#programs)). The rounding test keeps `v` away from the midpoints of binary32. The slow path is the program of [Correct rounding](#correct-rounding); with FMA it is called for about one input in half a million by the test and for the special values. For the other rounding modes see [above](#directed-rounding-modes). Without FMA (`Mathri.Atan2.F32.CR.Row.Gen.crNoFma`) `a - c·b` is still exact but for one rounding, and the other sums of products take a second one, which the rounding test covers too.

The fast path is proved with no axiom (`cellFn_cases`; without FMA `Mathri.Atan2.Row.model_cases` in [`Spec.lean`](../Mathri/Atan2/F32/CR/Row/Spec.lean)); `mathri_atan2f_cr` still rests on `Mathri.TMD.atan2f_tmd` through its slow path. Every error is relative to a term that the result bounds, so one analysis serves every row (`ker_spec` in [`Ker.lean`](../Mathri/Atan2/F32/CR/Row/Ker.lean)): in round-to-nearest `v` lies within `90·2^-53` of the result, relatively, of which the polynomial has up to `50·2^-53`. Lean's kernel checks for each row that the centre serves every quotient whose words differ by that much (`rowQ` in [`Check.lean`](../Mathri/Atan2/F32/CR/Row/Check.lean), `quot_range` in [`Red.lean`](../Mathri/Atan2/F32/CR/Row/Red.lean)) and that `t` is `arctan c`, and it bounds the polynomial's error by its Chebyshev coefficients. The rounding test without FMA covers `96·2^-53` ([`Gate.lean`](../Mathri/Atan2/F32/CR/Row/Gate.lean)). The tables are from [`tools/gen/atrig/gen_atan2f_row.py`](../tools/gen/atrig/gen_atan2f_row.py).

Tested on the first centres, of 20 bits, in round-to-nearest against CORE-MATH, with GCC and clang: 3·10<sup>9</sup> random pairs of several distributions, its list of hard cases, the special values and the edges of the rows: 0 wrong; and by `tools/check_c.py` against MPFR, in the directed modes too, on 4.3·10<sup>7</sup> tests: 0 bad. On the present ones, by `tests/random_atan2f.c` against MPFR in the four modes: 1.3·10<sup>8</sup> tests with FMA (10228547 of them hard ratios) and 4.3·10<sup>7</sup> without: 0 bad. The program before it sent the small quotients to the slow path; the two agree in every bit on 3.6·10<sup>7</sup> pairs, a third of them near the midpoints of subnormal results. The present program with FMA, for every mode, was tested against MPFR with that of `atan2pif` and `mathri_atan2f_p0_rows`, in the modes each runs in: 3.8·10<sup>7</sup> tests, 0 bad, and its SPMD versions against it, bit for bit.

## Interval version

With FMA, `mathri_atan2f_in` and its SPMD versions run the kernel of the [rows](#rows) and cut its value `v` by its word ([optimizing.md](optimizing.md#the-neighbour-test-in), `Mathri.F32.cutIR`, `Mathri.Atan2.Row.rowInFn32`, `F32/IN/Row.lean`): the word with its low 29 bits cleared and the next such word are the ends, unless those bits are near `0` or `2^29`. `v` is within `2^-47` of `atan2(y, x)`, relatively; the test asks for `2^-37` and rejects about one input in ten thousand. The shell is that of [`_p0`](#the-_pn-programs), for every quotient. The rejected inputs, results below `2^-124` and the inputs outside the shell call the program below, cold; it alone needs the axiom. In the directed modes it first runs the kernel in the caller's mode and reads the binary32 cell of `|v|(1 ± 2^-45)` on the words, of any size (`Mathri.Atan2.Row.inAnyFn`, [`In32M.lean`](../Mathri/Atan2/Row/In32M.lean); `Mathri.Registry.tryIns`), and changes the mode only where that is undecided. The fast path is proved with no axiom (`rowInFn32_cases`). Without FMA `mathri_atan2f_in` is the program below.

`mathri_atan2f_in` (`Mathri/Atan2/F32/IN/`) promises `Atan2Spec32In` (`Mathri/Atan2/Spec.lean`): on finite nonzero `y`, `x` a strict enclosure `[lo, hi]` of `atan2(y, x)` (`Mathri.F32.EnclX`; `atan2(y, x)` is never a binary32 there), so `lo = RD` and `hi = RU`; `[NaN, NaN]` on a NaN; on the zeros and infinities the directed roundings of C99's values, `[±0, ±0]` where that value is a zero, else the binary32 below and above `±π`, `±π/2`, `±π/4` or `±3π/4`. It runs the same shell on the magnitude and negates and swaps the ends for a `y` with its sign bit set. Only the ends of the general case are new:

    tiny branch (x > 0, |y| ≤ |x|, q0 < 2^-26)  →  [RD32(p), RU32(p)], p = pred64(q0)
    otherwise, r as for _cr:
      the gate: r more than 2^-46·r from every binary32   →  [RD32(r), RU32(r)]
      else atan2f_in_accurate(a, b, x < 0, inv)            →  [w, w + 1], w the word of V/F truncated

The tiny branch is exact reasoning again (`Mathri/Atan2/F32/IN/Tiny.lean`): `arctan Q` and the binary64 `p` just below `q0` lie strictly between the same two consecutive binary32, which `Mathri.F32.tailIR` gives from `p`. The gate is two word operations on `r` (`a2fGate` in `IN/Gate.lean`): `r` is within `12·2^-53·G` of `G`, so its two directed roundings are `G`'s. The clamp passes it (`clamp_gate`, decided in `IN/Gen.lean`). The accurate path is `_cr`'s, with the output truncated instead of rounded (`arcOut32T` in `IN/AccOut.lean`), and `V` within `2^-130·G·F` of `G·F`.

The ends of the accurate path are strict by the axiom `Mathri.TMD.atan2f_in_tmd` in [`Mathri/Atan2/F32/IN/TMD.lean`](../Mathri/Atan2/F32/IN/TMD.lean): outside the tiny range, every binary32 lies more than `2^-86·|atan2(y, x)|` from `atan2(y, x)`. [`tools/tmd/tmd_atan2f.c`](../tools/tmd/tmd_atan2f.c) decides it with the argument `v` as for `_cr`, with the `2^30` binary32 values of `[2^-27, π)` as the boundaries instead of the midpoints. It finds six ratios within `2^-80·m` of a binary32 `m`, the closest at `2^-85.15·m`: `y/x` near `1.5·2^-21` and `1.5·2^-20`, where `z - z³/3` comes close to a binary32. The search ran on Google Colab, 15 chunks of about 450 million convergents each.

The test (`tests/random_atan2f.c`) checks the functions against MPFR, bit for bit for `_cr`, on random pairs, every quadrant, the tiny range and the clamp, subnormals, the special words, and pairs built from the convergents of `tan m` for random midpoints `m`, which fail Ziv's test and run the accurate path. With `-DMATHRI_TEST_DIR` (built with `-frounding-math`) it checks `mathri_atan2f_cr` in each directed mode against MPFR's directed `atan2`, and with `-DMATHRI_TEST_IN` both ends of `mathri_atan2f_in` against RD and RU, on the same pairs. With `-DMATHRI_TEST_ANY` it runs each `_pN` program and `mathri_atan2f_p0_any` in each directed mode: the special values as in round-to-nearest, the others within an ulp of MPFR. `tests/driver.c spmd` checks every SPMD version against the scalar function, and `tests/driver.c modes` the SPMD versions of `mathri_atan2f_cr` as the scalar function in each directed mode.
