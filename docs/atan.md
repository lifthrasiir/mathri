# `mathri_atan_*`, `mathri_asin_*`, `mathri_acos_*`: binary64 inverse trigonometric functions

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#atan"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atan.ryzen-9700x.svg" alt="atan on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#atan"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atan.apple-m4.svg" alt="atan on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#asin"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asin.ryzen-9700x.svg" alt="asin on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#asin"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asin.apple-m4.svg" alt="asin on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#acos"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acos.ryzen-9700x.svg" alt="acos on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#acos"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acos.apple-m4.svg" alt="acos on Apple M4" width="49%"></a>
</p>

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench/bench_table.py` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `atan` | 26.0 / 24.8 | 23.2 / 8.0 | 16.7 / 5.0 |
| `asin` | 24.4 / 13.5 | 24.2 / 14.6 | 19.0 / 8.1 |
| `acos` | 24.0 / 9.4 | 24.8 / 15.8 | 18.6 / 8.1 |

The SPMD versions of `atan_cr` with FMA run the new program as well; those of `asin_cr` and `acos_cr` run the program before, at its speed.

The scalar programs beside the ones they replace, on another shared virtual machine (time-stamp counter ticks, not core cycles; Clang 18, `-O3 -march=native`; all of them in one interleaved run, the minimum of 40 rounds), in round-to-nearest, latency / throughput:

| Function | `_cr` | `_p0`, before | `_p0` | lower tiers, before | lower tier | `_in`, before | `_in` |
|---|---|---|---|---|---|---|---|
| `atan` | 44.7 / 12.6 | 50.5 / 9.5 | 36.3 / 7.5 | 45.8 / 10.7 (`_p27`) | 32.5 / 5.7 (`_p22`) | 103 / 47.2 | 51.7 / 19.5 |
| `asin` | 42.8 / 16.4 (before 51.3 / 19.9) | 46.8 / 14.6 | 37.3 / 8.1 | 44.0 / 9.4 (`_p26`) | 32.5 / 6.1 (`_p18`) | 78.3 / 46.0 | — |
| `acos` | 41.4 / 15.5 (before 51.0 / 19.5) | 44.6 / 15.5 | 36.4 / 9.4 | 43.3 / 10.5 (`_p26`) | 32.6 / 5.9 (`_p19`) | 77.3 / 45.3 | — |

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `acos`: [`acos_tmd`](../Mathri/Atan/F64/CR/TMD.lean#L48)
* `asin`: [`asin_tmd`](../Mathri/Atan/F64/CR/TMD.lean#L45)
* `atan`: [`atan_tmd`](../Mathri/Atan/F64/CR/TMD.lean#L42)

## Programs

The three functions share one core, `K(qh, ql) ≈ arctan(qh + ql)` for a double-double `q` in `[0, 1]`, and reduce to it as `atanf`, `asinf` and `acosf` do ([`atanf.md`](atanf.md)), here in double-double arithmetic. The exact products of the reductions, `p + e = a·b`, are `p = RN(a·b)` and `e = fma(a, b, -p)` with FMA; the FMA-free programs (`…NoFma` in the `Inst` modules) split the factors by clearing low bits of their words instead (`Mathri.NoFma.nf_prod2`). Both meet the same bounds (`prodF_spec`), so one proof, over `fm : Bool`, covers both. The core `K2` of the correctly rounded fast path keeps its two split products in both. With FMA, `atan`, with one product, is about 3% faster. With FMA, `asin_p0` and `acos_p0` run programs of their own ([below](#asin-and-acos-with-fma)); their FMA-free variants and the `cr` programs keep this reduction.

### The core

`K` returns `(H, L)` (`Mathri/Atan/F64/Kernel.lean`):

    qh < 2^-4·(1 + 2^-7):  S = qh·qh,  H = qh,  L = ql + qh·(S·P(S))        P: the Taylor series to q^13
    otherwise:             t = qh rounded to 7 significant bits (word + 2^45, low 46 bits cleared)
                           h = ((qh - t) + ql)/(1 + qh·t),  S = h·h          qh - t exact, |h| ≤ 2^-7·q
                           H = Th[j],  L = Tl[j] + (h + h·(S·(C3 + S·(C5 + S·C7))))

`Th[j] + Tl[j]` is within 2<sup>-100</sup>·arctan t of `arctan t`, `j = (word(t) - word(2^-4)) >> 46`. The points `t` run over `2^-4·(1 + k/64)` up to `1`: 257 of them, but the Taylor branch takes every `qh` that rounds to `t = 2^-4`, so the table has 256 entries and `t = 1` (index 256) reads entry 0. [`tools/gen/atrig/synth_atan64.py`](../tools/gen/atrig/synth_atan64.py) writes the tables and the coefficients `Ck = RN(±1/k)` to `Mathri/Atan/F64/P0/Data.lean`, and the kernel checks every entry against FloatLib's rational enclosure of the arctangent (degree 54). `a64Ker_spec`: for `2^-56 ≤ qh ≤ 1` and `|ql| ≤ 2^-50·qh`, `H + L` is within 2<sup>-56</sup>·arctan q of `arctan q` (about 11·2<sup>-60</sup> in the proof).

### The reductions

With `a = |x|`:

    atan:  a ≤ 1:            ±(H + L) of K(a, 0)
           1 < a < 2^54:     ±((π/2)h + (π/2)l - (H + L)) of K(1/a)
    asin:  a < 1/√2:         ±(H + L) of K(a/√(1 - a²))
           1/√2 ≤ a < 1:     ±(π/2 - K(√(1 - a²)/a))
    acos:  a < 1/√2:         π/2 ∓ K(a/√(1 - a²))                  (∓: the sign of x)
           1/√2 ≤ a < 1:     K(√(1 - a²)/a) for x > 0, π - K(…) for x < 0

The quotients are double-doubles: `qh = RN(n/d)` and `ql = ((n - p - e) + nl - qh·dl)/d`, with `p + e ≈ qh·d` and `n - p` exact by Sterbenz's lemma. `1 - a²` is `1 - p - e` for `a < 1/√2`, and `(1 - a)·(1 + a)` above, where `1 - a` and the error of `1 + a` are exact; the square root is `sh = sqrt(wh)` and `sl = (wh - sh² + wl)/(2sh)`. Each step is within 2<sup>-65</sup> relatively (`a64DivS_spec`, `a64DivA_spec`, `a64Sqrt_spec`, `a64WLo_spec`, `a64WHi_spec`; about 2<sup>-70</sup> in the proofs). `C ± K` for `C = π/2, π` is a Fast2Sum of `Ch ± H`, exact, then `s + (e + (Cl ± L))` rounded once (`a64CombSub_spec`, `a64CombAdd_spec`). The branches on `a` compare words (`1/√2` against the word of `RN(1/√2)`).

#### Scalar and SPMD programs

The scalar programs branch on `a`, and each arm runs the core. An SPMD version runs both arms where its lanes disagree, four for `acos`, so it costs two to four cores. The SPMD versions therefore run their own programs (`atan64VIR`, `asin64VIR`, `acos64VIR`, and `atan64CRIR … true` in `cr`; `Rung.spmd` in [`Mathri/Registry.lean`](../Mathri/Registry.lean)), proved separately to compute the same functions as the scalar ones:

- `atan` selects the operand pair: `(a, 0)` or the quotient `1/a`. Only the division is in a branch.
- `asin` and `acos` compute both `1 - a²` and the square root of the one chosen. They then select the numerator and denominator (`(a, √…)` or `(√…, a)`) and run one shared division, `ql = (lo ? x - qh·sl : x + sl)/d`, which is the step `a64DivA` or `a64DivS` of that case, word for word.
- The core then runs once, and the final combinations (`K`, `π/2 - K`, `π/2 + K`, `π - K`) are all computed and selected.

In scalar code these programs do more work on every path: up to 9% more latency and 15 to 50% more time per element (`asin_p0`: 37.4 / 8.7 against 34.5 / 5.9 ns), so the scalar programs keep the branches. Before the FMA programs, with eight lanes, `acos_p0_x8` took 51 / 5.3 ns where the branching program took 104 / 11.3.

The other inputs: `atan` returns `x` for `|x| < 2^-27` and `±RN(π/2)` for `|x| ≥ 2^54` and `±∞`; `asin` returns `x` for `|x| < 2^-26` and `±RN(π/2)` at `±1`; `acos` returns `RN(π/2)` for `|x| < 2^-55`, `+0` at `1` and `RN(π)` at `-1`. Outside `[-1, 1]`, `asin` and `acos` return a NaN, as on a NaN. With FMA, the scalar `atan_p0`, `_p22` and `_cr` in round-to-nearest choose between the two ends without a branch (`endsIR` in [`Ends.lean`](../Mathri/Atan/F64/Ends.lean)), before the call of the slow path: inputs of every magnitude are nearly all there, and a branch would mispredict on half of them.

### `asin` and `acos` with FMA

With FMA, `asin_p0` and `acos_p0` reduce with `w = a²` below `1/2` and `w = (1 − a)/2` (exact) from `1/2` up (`arcsin a = π/2 − 2·arcsin √w`; `acos` via `π/2 − arcsin`, `2·arcsin √w`, `π − 2·arcsin √w`). One select-based kernel `sqTail` evaluates `C + ku + (w − zh²)·zh·kq + ku·w·P(w)`, with `P` of degree 13 by Estrin's scheme and Fast2Sum on `C + ku` (`Mathri/Atan/F64/P0/SqFn.lean`; `ku = K·zh`, `kq = (K/2)·RN(1/w)`, the term in `w − zh²` correcting `zh = RN(√w)`, zero below `1/2`):

    a < 1/2:   w = RN(a·a),          zh = a
    a ≥ 1/2:   w = (1 - a)·(1/2),    zh = RN(√w)
    (K, C):    asin (1, 0) below 1/2, (-2, π/2) above;  acos (-1, π/2) on x for |x| < 1/2,
               (2, 0) for x ≥ 1/2, (-2, π) for x ≤ -1/2
    s = Ch + ku,  e = (Ch - s) + ku                                 Fast2Sum
    c = fma(fma(-zh, zh, w), zh·kq, Cl) + e,  t = fma(ku·w, P(w), c),  y = s + t

Every operand is computed and the arms are selects, so the program has no branch besides the special inputs (those of the programs above), and the SPMD versions run it too. `P`'s error is certified by kernel-checked positivity of integer polynomials (`Mathri/Atan/F64/P0/SqPos.lean`, with the data of `SqData.lean`, generated by [`tools/gen/atrig/synth_asin64.py`](../tools/gen/atrig/synth_asin64.py)): they bound the error of the derivative of `z + z³·P(z²)` against `(1 − v)^(-1/2)` by `3·2^-59` on `[0, 1/4]`, and the mean value theorem puts `arcsin z` within `(11/10)·2^-57·|z|` of `z + z³·P(z²)` (`sq_approx` in `SqApprox.lean`). The evaluation of `P` is within `0.28·2^-53` (`sqPoly_err` in `SqPoly.lean`), and the tail within `0.7·2^-53·|ku·w| + 2^-98` (`sqTail_err` in `SqTail.lean`). Theorems `asinSqF_faithful` and `acosSqF_faithful` (`SqAsin.lean`, `SqAcos.lean`); the programs are `Mathri.Atan.F64.P0.SqInst.asin_p0` and `acos_p0`. The largest error measured is 0.62 ulp.

### `atan`: one division up to 255

`mathri_atan_p0`, with and without FMA, and `mathri_atan_cr` with FMA run the core on `a` itself up to `a < 255`, not on `1/a` above 1. That leaves one division on that range, not two. The table is extended to 1024 points `t = 2^-8·(1 + k/64)·2^⌊k/64⌋`, from `2^-8` up to `t < 256` (`Mathri/Atan/F64/XData.lean`, as double-doubles within 2<sup>-100</sup>·arctan t). Its first 512 entries are those of the `cr` fast path (`FastData`, below), which reads them from this table too (`Mathri.Atan.F64.XData.W`): a program that needs both ranges holds one table. [`tools/gen/atrig/synth_atan64x.py`](../tools/gen/atrig/synth_atan64x.py) generates `XData`: it computes the 512 new entries as `π/2 − arctan(1/t)` with rationals, and Lean checks each against FloatLib's enclosure of the arctangent, in windows of 32. `t` is `a` rounded to 7 significant bits, as in `K`, and `j = (word(t) − word(2^-8)) >> 46` (`a64TWX_spec` in `Mathri/Atan/F64/XTab.lean`: `|a − t| ≤ 2^-7·a`, and `a − t` is exact). With `h = (a − t)/(1 + a·t)`, `arctan a = arctan t + arctan h`, and `|h| ≤ 2^-7` on the whole range because `1 + a·t` grows with `a`:

    p0:  a < 2^-4·(1 + 2^-7):  K(a, 0), the Taylor branch above
         a < 255:              h = (a - t)/d,  d = fma(a, t, 1)  (without FMA: 1 + RN(a·t))
                               S = h·h,  RN(Th[j] + (Tl[j] + (h + h·(S·(C3 + S·(C5 + S·C7))))))
         a ≥ 255:              π/2 - K(1/a), as before

The result before its last rounding is within 2<sup>-56</sup>·arctan a of `arctan a` (`a64KerXB_spec` in `Mathri/Atan/F64/P0/XKerF.lean`), so the program is faithful with no axiom (`atan64XF_faithful`). The real-number part of the bound is in `P0/XKerR.lean`, the model and its IR (`atan64XIR fm`, one `Bool` for FMA) in `P0/XFn.lean`, the theorem in `P0/XSpec.lean`. The programs are `Mathri.Atan.F64.P0.XInst.atan_p0` and `atan_p0NoFma`. The SPMD versions run the same program, so `atan64VIR` no longer backs either `p0`. On random inputs the largest error is 0.511 ulp, with and without FMA.

`Mathri.Atan.F64.CR.XInst.atan_cr`, the program of `mathri_atan_cr` with FMA outside its [first stage](#the-two-stage-programs-with-fma), replaces the table branch of `K2` above `2^-8·(1 + 2^-7)` by the same reduction, as a double-double (`a64KX` in `Mathri/Atan/F64/CR/XFn.lean`):

    n = a - t                                    exact
    dh = fma(a, t, 1),  dl = fma(a, t, 1 - dh)   1 + a·t = dh + dl, up to 2^-106 relatively
    zh = n/dh,  zl = RN(1/dh)·(fma(-zh, dh, n) - zh·dl)   the two divisions are independent
    S = zh·zh,  c = zh·(S·(C3 + … + S·C11))
    (H, e) = Fast2Sum(Th[j], zh),  L = e + (Tl[j] + (zl + c))

`H + L` is within 2<sup>-68</sup>·arctan a of `arctan a`, and `|L| ≤ 2^-12·arctan a` (`kx_real` in `CR/XKerR.lean`, the quotient `zh + zl` within 2<sup>-97</sup> in `CR/XKerQ.lean`, `a64KX_spec` in `CR/XKerF.lean`). That is inside the 37·2<sup>-69</sup> that Ziv's test of the fast path allows (`ZivIn`), so the test and the accurate path are unchanged (`atan64CRXF_spec` in `CR/XSpec.lean`). Above 255 the fast path is `π/2 − K2(1/a)`, as before. The program is `Mathri.Atan.F64.CR.XInst.atan_cr`. Its SPMD versions run it too, and the accurate path is `atan_accurate` of `Mathri.Atan.F64.CR.Inst`. Without FMA, the program of `CR.Inst` (`atan_crNoFma`) is that of the SPMD versions of `mathri_atan_cr` and the slow path of the scalar one ([below](#atan-on-cells-of-x)).

### Cells of x²

With FMA, the scalar `mathri_atan_p0`, `asin_p0` and `acos_p0`, and all the lower tiers, evaluate `f(x) = x·S(x²)`, `S(w) = arctan(√w)/√w` or `arcsin(√w)/√w`, by one polynomial for each of 128 cells of `x²` (256 for `atan`) (`Mathri/Atan/F64/Geo/`), with no division, no square root, no reduction and no step on the sign of `x`:

    u = fma(x, x, 1)                 (asin, acos: fma(-x, x, 1 - 2^-53))
    j = (word(u) >> 48) & 127        16 cells for each of 8 binades of u; & 255, 16 binades, for atan
    w, c0, …, cn = the row j
    t = fma(x, x, -w),  q = c1 + c2·t + … + cn·t^(n-1)      Estrin's scheme
    atan, asin:  fma(x, c0, (x·t)·q)
    acos_p0:     p + pl = x·c0,  s + e = C - p  (exact),  s + fma(-(x·t), q, (e - pl) + Cl)
    acos_p19:    fma(-x, fma(t, q, c0), C)                  C + Cl ≈ π/2

`S` is singular at `w = -1` (`atan`) or `w = 1` (`asin`, `acos`), so cells geometric in the distance `u` to the singularity need one degree for all: `n = 8` for `p0` and `n = 4` for `atan_p22`, `asin_p18` and `acos_p19`. The row index is the exponent and the leading bits of `u` as they stand, hence the rows are rotated. `w` is not the middle of the cell but a binary64 near it for which `S(w)` is a number of 26 bits up to about 2<sup>-63</sup> (as in Gal's accurate tables), so `c0` needs no second word and the last FMA rounds once. The rows take 10 KB for `p0` and 6 KB for a lower tier, twice that for `atan`; `acos` uses those of `asin`.

The range is `2^-27 ≤ |x| < 255` for `atan`, `2^-26 ≤ |x| < 0x1.fef8p-1`, just below `1 - 2^-9`, for `asin`, and from 2<sup>-55</sup> for `acos`. Below it the result is `x`, or `RN(π/2)` for `acos`, at once; elsewhere the program before (`P0.XInst`, `P0.SqInst`) is called as a cold function. With 8 binades for `atan`, as at first, the range ended at 15.875, and inputs on both sides of it cost a mispredicted branch and the call: on `|x| ≤ 20` the throughput was 12.3 against 8.0 now (and 8.8 of the program before).

[`tools/gen/atrig/gen_atan_geo.py`](../tools/gen/atrig/gen_atan_geo.py) finds the rows and nothing of it is trusted. The proof needs no enclosure of the functions (`Mathri/Real/ArcGeo.lean`): `S` satisfies `S + 2w·S' = g(w)` with `g = 1/(1 + w)` or `1/√(1 - w)`, so a polynomial that satisfies it up to a small remainder on every cell, and agrees with its neighbour at the ends of the cells, is close to `S`, from `w = 0` on. The kernel checks such polynomials within 2<sup>-65</sup> (`Mathri/Atan/Geo/{Atan4,Asin4}.lean`; `Anch.close`). Each row is then compared with the polynomial of its cell in integers (`apxB`) and its rounding errors are bounded by `SL.absRun`, relatively to `x`, or to `arccos x` for `acos` (`rowOK`, `rowOKc`, `rowOKr`; two rows for each kernel check). Theorems `atan_spec`, `asin_spec`, `acos_spec8`, `acos_spec4`, with no axiom.

| Tier | Error proved | Largest measured against binary128 |
|------|--------------|---------------------------|
| `atan_p0`, `asin_p0`, `acos_p0` | faithful | 0.605, 0.509, 0.522 ulp |
| `atan_p22` | 2<sup>22</sup> ulp | 2.8·10<sup>6</sup> ulp |
| `asin_p18` | 2<sup>18</sup> ulp | 1.8·10<sup>5</sup> ulp |
| `acos_p19` | 2<sup>19</sup> ulp | 2.9·10<sup>5</sup> ulp |

**Without FMA** the scalar `asin_p0`, `acos_p0` and the three lower tiers run on the same tables (`Mathri/Atan/F64/NoFma/Geo*.lean`, theorems `asin_spec8n`, `acos_spec8n`, `atan_spec4n`, `asin_spec4n`, `acos_spec4n`, instances in `P0/NoFma/GeoInst.lean` and `P{22,18,19}/NoFma/Gen.lean`, no axiom). The lower tiers take each `fma` as two operations. For `p0`, `xh` is `x` with its 27 low bits cleared and `xl = x - xh`:

    t = (xh·xh - w) + xl·(x + xh)
    asin:  xh·c0 + (xl·c0 + (x·t)·q)
    acos:  p = xh·c0,  s + e = C - p,  s + ((e - xl·c0) + (Cl - (x·t)·q))

`xh·xh` is exact, and so is `xh·c0`, since `c0` has 26 bits; that is what the 26 bits are for. The proof starts the same analysis of the rows from the larger errors of `t` and of the two halves of `x·c0` (`t_split`, `runN`). On an x86 virtual machine, built for `x86-64-v2` (time-stamp counter ticks, latency / throughput, the minimum of 50 interleaved rounds):

| | before | on cells |
|---|---|---|
| `asin_p0` | 101 / 32.2 | 38.0 / 9.5 |
| `acos_p0` | 102 / 35.7 | 39.3 / 11.1 |
| `atan_p27` (now `_p22`) | 41.6 / 12.0 | 30.3 / 5.1 |
| `asin_p26` (now `_p18`) | 34.7 / 9.3 | 31.0 / 5.5 |
| `acos_p26` (now `_p19`) | 34.0 / 10.3 | 35.4 / 5.6 |

`atan_p0` without FMA stays as it was: on its cells it gained 16% of latency and lost 11 to 29% of throughput. `asin_p2` and `asin_p10` run `asin_p0` (latency up 7 to 9%, throughput a fifth to a third less time); `acos_p2`, whose latency is 11% below that of `acos_p0`, stays.

The lanes of an SPMD version would load a row each, so the SPMD versions keep the programs without tables: those of `p0` through `Rung.spmd`, and below it `rungAt` pairs a scalar program with the `p2`, `p10`, `p12`, `p26` or `p27` of the [next sections](#within-2n-ulp-atan_p3-_p12-_p27-asin_p2-acos_p2-_p10-_p26). A name between two of the new tiers, such as `asin_p10`, runs `p0` in scalar code.

`atan_p0`, `atan_p22`, `asin_p0` and `asin_p18` return a subnormal `x` as it is and do not raise the underflow flag for it, which the programs before them did; only the `_cr` functions promise flags.

### Faithful

The result before its last rounding is within 2<sup>-54</sup>·|f| of `f`, so every program is faithful with no axiom (`atan64F_faithful`, `asin64F_faithful`, `acos64F_faithful` in `Mathri/Atan/F64/P0/Spec*.lean`; the programs are `Mathri.Atan.F64.P0.Inst`; with FMA, `asin` and `acos` are `Mathri.Atan.F64.P0.SqInst`, above; `atan` is `Mathri.Atan.F64.P0.XInst`, above). The largest errors measured by `tests/random_atan64.c` are 0.511 ulp for `atan`, 0.513 for `asin` and 0.511 for `acos` (0.62 for the programs of `SqInst`).

### Within 2<sup>N</sup> ulp: `atan_p3`, `_p12`, `_p27`; `asin_p2`, `acos_p2`, `_p10`, `_p26`

These tiers drop the table and the correction terms of `p0`. They keep one polynomial `T(z) = z + z³·P(z²)` and one select-based tail, `s = Ch + ku`, `e = (Ch − s) + ku`, `y = s + fma(ku·w, P(w), Cl + e)` (`pnTail` in `Mathri/Atan/F64/PnTail.lean`). The selects are as in `p0`, so the scalar and SPMD versions run the same program:

    atan:   a ≤ 1: ku = a;     a > 1: ku = −RN(1/a), C = π/2;       w = RN(ku·ku), P on [0, 1]
    asin:   the reduction of asin_p0 with FMA without its correction term: ku = a or −2·RN(√w), P on [0, 1/4]
    acos:   likewise, with the four cases of acos_p0

`atan_p3` is proved (`Mathri.Atan.F64.P3.Inst`) but not in the ladder: the names `atan_p3` … `_p11` run `atan_p0`, and `atan_p3`'s polynomial serves `atanpi_p4` and `atan2_p3`.

| Tier | `P` | Error proved | Largest measured vs `_cr` |
|------|-----|--------------|---------------------------|
| `atan_p3` | 22 coefficients, Estrin on `y = RN(w − 1/2)` | 2<sup>3</sup> ulp | 1 ulp |
| `atan_p12` | 16 coefficients | 2<sup>12</sup> ulp | 749 ulp |
| `atan_p27` | 10 coefficients | 2<sup>27</sup> ulp | 2.8·10<sup>7</sup> ulp |
| `asin_p2`, `acos_p2` | 13 coefficients | 2<sup>2</sup> ulp | 1 ulp |
| `asin_p10`, `acos_p10` | 10 coefficients | 2<sup>10</sup> ulp | 442 ulp |
| `asin_p26`, `acos_p26` | 6 coefficients | 2<sup>26</sup> ulp | 2.5·10<sup>7</sup> ulp |

The coefficients are fitted with rounding in the loop: each coefficient is rounded in turn and the remaining ones are refitted. The shifted `atan_p3` polynomial was then adjusted by a few ulps. Shifting to `y = w − 1/2` keeps Estrin's partial sums small for the alternating coefficients of `arctan`.

[`tools/gen/atrig/synth_atan64_pn.py`](../tools/gen/atrig/synth_atan64_pn.py) writes, for each tier, `AtanData`/`AsinData`, `AtanCert`/`AsinCert`, `AtanPoly`/`AsinPoly` and `Inst` under `Mathri/Atan/F64/P<N>/`. Its `--fit` option recomputes the fits.

- **Approximation bound `ε`.** It comes from kernel-checked positivity of integer polynomials on boxes, as for `asin_p0`. The derivative of `T` is compared against `1/(1 + v)` or `(1 − v)^(-1/2)`, and the mean value theorem turns that into `|arctan z − T(z)| ≤ ε·z` (`pn_atan_approx`, `pn_asin_approx` in `PnApprox.lean`).
- **Lipschitz constant `L` of `v·P(v)`.** For `atan` it is checked the same way (`pn_lip`). For `asin` it is `hbLip`.
- **Evaluation error `EP`.** `sq_mulB` and `sq_fmaB` bound each node.

The generic part is in `Mathri/Atan/F64/Pn*.lean`. That part covers the shell of special inputs, which is that of `p0`, in `PnShell.lean`; the tail; and the three reductions (`pnAtanF_spec`, `pnAsinF_spec`, `pnAcosF_spec`). Each takes `AtanPolyOK` or `AsinPolyOK` and three numeric conditions on `N`.

Without FMA, `atan_p27` (in its SPMD versions only) and `asin_p2`, `_p10`, `_p26` and `acos_p2`, `_p26` have programs of their own (`…NoFma`, `Mathri.Atan.pnAtanGIR true` …): the same coefficients, with each `fma(a, b, c)` computed as `RN(RN(a·b) + c)`, in the polynomial (`AtanPolyNf`, `AsinPolyNf`) and in the tail (`pnTailG true`). The tail bound `pnK EP MP` covers the extra rounding of `m·p` when the evaluation is within `pnEP0 true EP MP = EP − (MP + EP)·2^-53` of `P`, so the reductions' theorems (`pnAtanF_spec` …) hold for both forms; they are proved at the same steps as with FMA. The scalar names run the [cells of x²](#cells-of-x) without FMA from `atan_p22`, `asin_p18` and `acos_p19` on (`rungAt`). The other FMA-free `pN` names (`atan_p3`, `_p12`, and `atan2`'s) run the FMA-free `p0` program, and the FMA-free `acos_p10` … `_p25` run `acos_p2` (`Inst.acos_p10NoFma` is proved but not in the ladder: it gained 2–9% on `p2`).

## Correct rounding

`mathri_atan_cr`, `mathri_asin_cr` and `mathri_acos_cr` (`Mathri.Atan.F64.CR.Inst`) run a fast path, test whether its result settles the rounding (Ziv's test), and otherwise run an accurate path on integers. They rest on the axioms `Mathri.TMD.atan_tmd`, `asin_tmd` and `acos_tmd` ([`Mathri/Atan/F64/CR/TMD.lean`](../Mathri/Atan/F64/CR/TMD.lean)): every real within 2<sup>-122</sup>·|f| (`atan`) or 2<sup>-117</sup>·|f| (`asin`, `acos`) of `f(x)` rounds to nearest as `f(x)`. [`tools/tmd/tmd_atan64.c`](../tools/tmd/tmd_atan64.c) recomputes CORE-MATH's lists of hard cases with MPFR: the closest come within 2<sup>-116.53</sup>, 2<sup>-111.42</sup> and 2<sup>-111.24</sup>. The special inputs above return the same words as the `p0` programs; those words are correctly rounded too (`Mathri/Atan/F64/CR/FastSpecRound.lean`).

### The two-stage programs with FMA

The scalar `mathri_atan_cr`, `mathri_asin_cr` and `mathri_acos_cr` with FMA put a shorter first stage in front of the programs of this section. It computes `f(x)` as an unevaluated sum `s + L` of two binary64 numbers, `L` small, forms the result `y = s + L`, and then asks whether the error of `s + L` could have changed the rounding. Computing the residual and testing it do not delay `y`: the branch on the test is predicted, so `y` is already on its way to the caller. An input whose test fails, and every input outside the first stage's range, takes a cold call of the previous program (for `atan` in range, of the accurate path directly). The SPMD versions of `atan_cr` run the same program, whose lanes outside the range run the previous one together, as a vector function out of line (`Mathri.Emit.Vec.vecRest`), not one by one. Those of `asin_cr` and `acos_cr`, which would lose throughput with it, and the FMA-free programs are unchanged.

**The test** (`Mathri/Atan/F64/CR/ZTest.lean`) accepts `y` when

    fma(L - (y - s), c, y) = y            (y - s and the difference are exact)

If `s + L` is within `ε·|y|` of `f` and `2^54·ε·c < c - 1`, an accepted `y` is `RN(f)` (`zt_spec`): the residual, enlarged by `c`, still does not reach the midpoint next to `y`. The constant `c` is thus set by the error bound that is proved, one per kernel and range:

| Function, range of `a = \|x\|` | Error of `s + L`, relative to `f` | `c - 1` | Inputs that fail |
|---|---|---|---|
| `atan`, `2^-8·(1 + 2^-7) ≤ a < 255` | 2<sup>-68</sup> | 2<sup>-13</sup> | 0.013% of `\|x\| ≤ π/2` |
| `atan`, `2^-27 ≤ a` below that | 2<sup>-64</sup> | 2<sup>-9</sup> | |
| `asin`, `2^-26 ≤ a < 1` | 1.4·2<sup>-61</sup>; 2.68·2<sup>-61</sup> from 1/2 up | 2<sup>-6.5</sup>; 2<sup>-5.5</sup> | 1.6% of `\|x\| ≤ 1` |
| `acos`, `2^-55 ≤ a < 1` | 0.67·2<sup>-61</sup>; 1.4·2<sup>-61</sup> from `x = 1/2` up | 2<sup>-7.5</sup>; 2<sup>-6.5</sup> | 0.67% of `\|x\| ≤ 1` |

**`atan`** (`ZFn.lean`, `ZRed.lean`, `ZKerR.lean`, `ZKerF.lean`, `ZSpec.lean`) uses the points `t` and the table of [one division up to 255](#atan-one-division-up-to-255), with the quotient left as `zh + R·res`, never renormalized:

    n = a - t (exact),  dh = fma(a, t, 1),  dl = fma(a, t, 1 - dh)
    zh = n/dh,  R = 1/dh,  S = zh·zh,  res = fma(-zh, dl, fma(-zh, dh, n))
    (s, e) = Fast2Sum(Th[j], zh),  L = fma(zh·S, P(S), fma(R, res, Tl[j])) + e

Below the table `s = a` and `L = (a·S)·P(S)`, `S = a·a`.

**`asin` and `acos`** (`Row*.lean`) approximate `S(w) = arcsin(√w)/√w` on `0 ≤ w ≤ 1/4` by 33 rows of 8 coefficients, one row per `w ≈ j/128`:

    a < 1/2: w = a·a, m = a or -x;    else w = (1 - a)·1/2, m = ±2·√w  (with a correction ml)
    s0 = fma(u, v, 1.5·2^45): j in its low bits,  t = w - j/128 by one more fma
    f = C + m·S(w),  C = 0, π/2 or π

Whether `a < 1/2` only selects operands, so there is no branch, and `asin` and `acos` share the kernel. [`tools/gen/atrig/gen_asin64_rows.py`](../tools/gen/atrig/gen_asin64_rows.py) writes the rows; the kernel checks each of them in integer arithmetic against the polynomial that `SqCertA.lean` and `SqCertB.lean` certify (`RowChk.lean`), so no new enclosure of an arcsine is needed.

The theorems are `Mathri.Atan.F64.CR.ZInst.atan_cr`, `RowGen.asin_cr` and `RowGen.acos_cr`, on the same axioms as before. The names `mathri_asin_cr` and `mathri_acos_cr` run the [next section's](#asin-and-acos-on-cells-of-x) programs instead; the rows serve the [interval versions](#interval-versions) `asin_in` and `acos_in`. [`tests/proto/atrig64.c`](../tests/proto/atrig64.c) is the C the programs were designed in, with its test against CORE-MATH and MPFR and its benchmark.

### asin and acos on cells of x²

The scalar `mathri_asin_cr` and `mathri_acos_cr` with FMA (`Mathri/Atan/F64/CR/Geo*.lean`, `Mathri.Atan.F64.CR.GeoGen`) take their first stage from the [cells of x²](#cells-of-x), with no square root: the kernels of `asin_p0` and `acos_p0`, on rows with one coefficient more (degree 9, 12 KB for both functions), stopped before the last addition:

    asin:  s + pl = x·c0 (exact),                    L = fma(x·t, q, pl)
    acos:  p + pl = x·c0,  s + e = C - p (exact),    L = fma(-(x·t), q, (e - pl) + Cl)
    tol = fma(|L|, 7.25·2^-53, 2^-60·|s|)            acos: fma(|L|, 7.25·2^-53, 2^-61)
    s + L, if s + (L - tol) = s + (L + tol), else the program of `CR.Inst`, a cold call

`t`, `x·t` and `q` each have a relative error of a few units of 2<sup>-53</sup>, so the error of `s + L` is at most 6.11·2<sup>-53</sup>·|L| and a constant part from the polynomial and from what `L` adds to (`geo_real`): it vanishes towards the middle of a cell, where `L` does. A test with a constant bound, as above, would have to allow for the ends of the cells everywhere and reject more inputs; this one rejects 2.6% of those of `asin` and 1.3% of those of `acos`, for `x` uniform in the range. An accepted result is the rounding of `f` because rounding is monotone (`geo_test`). The kernel checks for each row that the polynomial is within 2<sup>-61</sup> of `S`, that `q` is within 3.1·2<sup>-53</sup> of its value, relatively, and that the two splits are exact (`rowOK9`, `rowOK9c`).

Without FMA (`Mathri/Atan/F64/CR/NoFma/Geo*.lean`, `Mathri.Atan.F64.CR.NoFma.GeoGen`) the same first stage runs on the same table, with `t` and `x·c0` from the halves of `x` as in [`asin_p0`](#cells-of-x) without FMA. The kernel then checks `q` within 3.2·2<sup>-53</sup>, the error is at most 8.5·2<sup>-53</sup>·|L| (`asin`) and 9.5·2<sup>-53</sup>·|L| (`acos`), and the test allows 11·2<sup>-53</sup>·|L| (`geo_realN`). Built for `x86-64-v2` on the same machine, `asin_cr` takes 53 / 22.0 where it took 87 / 62.5, and `acos_cr` 52 / 20.5 where it took 87 / 63.5.

Below the cells the result is `x` (`asin`) or `RN(π/2)` (`acos`), and the programs test for that first (`tinyFirst` in [`TinyFirst.lean`](../Mathri/Atan/F64/CR/TinyFirst.lean), also without FMA): of the inputs spread over all exponents nearly every one is there, and in the slow path it would cost a call out of line.

The SPMD versions with FMA (`Mathri.Atan.F64.CR.GenV`) keep the square root on Zen 5 and the other processors, behind such an arm. For `acos` that one is for `|x| < 2^-27` ([`NearPi2.lean`](../Mathri/Atan/F64/CR/NearPi2.lean)): `s + L = RN(π/2) + RN(π/2 - RN(π/2) - x)` is within 2<sup>-79</sup> of `acos x`, so the rounding test of the cells passes but for one `x` in about 300 above 2<sup>-55</sup>, and a lane there no longer has the others wait for the kernel. On the Apple M4 the SPMD versions run the cells themselves (`mathri_asin_cr_v`, `mathri_acos_cr_v`), a lane whose test fails the scalar slow path. By `tools/bench/m4est.py`, over eight sets of inputs in [-1, 1], that takes `acos` from 19 cycles to 15, 14 and 14 at `x2`, `x4` and `x8`, and `asin`, whose test fails twice as often, from 18, 18 and 19 to 17, 17 and 16. All the failing lanes in one vector function took no less, and at `x8` more.

The SPMD `acos_p0`, `p2`, `p10` and `p26` with FMA return `RN(π/2) + RN(π/2 - RN(π/2) - x)`, within an ulp, below 2<sup>-26</sup> ([`AcosNear.lean`](../Mathri/Atan/F64/P0/AcosNear.lean), `mathri_acos_p0_v`, …) for the same reason, except on the Apple M4, where the test for it would slow the other inputs.

### atan on cells of x²

Without FMA the scalar `mathri_atan_cr` runs the first stage of `asin_cr` above on `2^-27 ≤ |x| < 255` (`Mathri.Atan.F64.CR.NoFma.GeoGen.atan_cr`, `GeoAtanSpec.lean`), and the program of `CR.Inst` elsewhere and on a rejected input, 8.9% of them for `x` uniform in the timed range. Built for `x86-64-v2` on the same machine it takes 55.7 / 24.3 where it took 90.1 / 36.0; the SPMD versions keep the program before.

The rows are its own (24 KB, `GeoAtanData.lean`): the rows of `atan_p0` stop at degree 8, which leaves an error of 2<sup>-55.8</sup>, relatively, and 128 rows of twice the width leave 2<sup>-57.4</sup> with one coefficient more than these and still 2<sup>-60.9</sup> with two, where 256 rows of degree 9 leave 2<sup>-61.6</sup> and the test allows 2<sup>-60</sup>. A table of half the binades would end at 16 (see [above](#cells-of-x)).

Two things differ from `asin` in the proof. `c0` falls to about 2<sup>-7.4</sup> for large `x`, so the certified polynomials have to be within 2<sup>-71</sup> of `S`, not 2<sup>-65</sup>: they are, and `Mathri/Atan/Geo/Atan4Fine.lean` checks it (`Anch.close_of`). And the part of the error of `t` that is not relative to `x² - w` is 2<sup>-74</sup>·x² without FMA (`t_split8`), so the check of a row also bounds `|q|·x²` by `2·c0`.

With FMA the same first stage is proved on the same table (`Mathri.Atan.F64.CR.GeoGen.atan_cr`, `crAtan_spec`; it rejects 6.3%), as the work version `mathri_impl_atan_cr_cells`: on the x86 machine it takes 40.0 / 14.7 against the 42.3 / 11.5 of the program with one division, 5% less latency for 28% more time per element. On the M4 `tools/bench/m4est.py` estimates 21% less latency for 60% more time per element; which of the two `atan_cr` runs there waits for timings on a real one.

### The fast path

The fast path (`Mathri/Atan/F64/CR/Fast.lean`) runs the reductions of `p0` and a core `K2` that keeps `arctan q` as a double-double:

    qh < 2^-8·(1 + 2^-7):  S = qh·qh,  H = qh,  L = ql + (qh·(S·P(S)) - S·ql)      P: Taylor to q^9
    otherwise:             t, j as in K, on 512 points from 2^-8
                           1 + qh·t + ql·t as (dh, dl),  h = (qh - t + ql)/(dh + dl) as (hh, hl)
                           c = hh·(S·(C3 + … + S·C11)),  S = hh·hh
                           (H, e) = Fast2Sum(Th[j], hh),  L = e + (Tl[j] + (hl + c))

`H + L` is within 2<sup>-68</sup>·arctan q of `arctan q` (`a64K2_spec`), and each reduction within 2<sup>-67</sup>. With FMA, `atan_cr` runs this core on `a` itself up to 255 instead, on the extended table ([above](#atan-one-division-up-to-255)). For `asin_cr`, `acos_cr`, `asin_in`, and `acos_in` (both scalar and SPMD, with and without FMA), the arctangent-table fast path is replaced by a branchless square-root double-double fast path (`Mathri/Atan/F64/CR/Sq*.lean`, data from [`tools/gen/atrig/synth_asin64_cr.py`](../tools/gen/atrig/synth_asin64_cr.py)): using `asin_p0`'s reduction `w = a²` (`a < 1/2`) or `w = (1 - a)/2` (`a ≥ 1/2`), a double-double correction for `√w`, and a degree-17 minimax polynomial `P(w)` with double-double leading terms `c0..c3` and Estrin tail `c4..c17` (certified by kernel-checked positivity in `SqCertA.lean` and `SqCertB.lean`), it produces `(h, l)` within `37·2^-69·|f|` of `f` without division or table lookup. Ziv's test compares the words of `RN(h + RN(l - e))` and `RN(h + RN(l + e))`, `e = RN(h·2^-63)`: when they agree, it is `RN(f)` (`Mathri.Sin.c64_ziv`, which allows 37·2<sup>-69</sup>). It fails on about 0.15% of the inputs. [`tools/gen/atrig/synth_atan64cr.py`](../tools/gen/atrig/synth_atan64cr.py) writes the 512 double-double entries `arctan t` and the coefficients to `Mathri/Atan/F64/CR/FastData.lean`.

### The accurate path

The accurate path (`Mathri/Atan/F64/CR/Acc.lean`) is a model on natural numbers in fixed point `F = 2^190`, run by straight-line word programs on 32-bit limbs (`Mathri/Atan/F64/CR/Lin*.lean`). Every function becomes `θ = arctan(Y/X)` for integers `0 < Y ≤ X`, `F ≤ X < 2F`:

    atan, a ≤ 1:   (X, Y) = (F, a·F)                              V = θ
    atan, a > 1:   (X, Y) = (M·2^138, 2^(1213-e))                  V = PI2 - θ
    asin, acos:    A = a·F,  S ≈ √(F² - A²)
                   a < 1/√2: (X, Y) = (2S, 2A),  else (2A, 2S)     V = θ, PI2 ± θ or 2·PI2 - θ

`S`: `W = F² - A²` exactly, normalized by `4^k` to `wt ∈ [F/4, F)`, four Newton steps of `1/√` from a 1024-entry seed (`Mathri/Atan/F64/CR/AccSqrt*.lean`: within 2<sup>-145</sup>). `θ`: `j ≤ 128·Y/X < j + 1.27` from a 1024-entry table of `2^24/(t + 1025)`, the exact rotation `X1 = 128·X + j·Y`, `Y1 = 128·Y - j·X` (`arctan(Y/X) = arctan(j/128) + arctan(Y1/X1)`), four Newton steps of the reciprocal of `X1`, and the series of `arctan(Y1/X1)` to the 21st power with every product truncated (`Mathri/Atan/F64/CR/AccTheta*.lean`: within 2<sup>-140</sup>·θ·F + 8). `V` is within 2<sup>-130</sup>·|f|·F of `f·F`, and the output is the word of `±RN(V/F)` (`Mathri.Sin.c64Bits`), which is `RN(f)` by the axiom (`atanAcc_spec`, `asinAcc_spec`, `acosAcc_spec`). [`tools/gen/atrig/synth_atan64_acc.py`](../tools/gen/atrig/synth_atan64_acc.py) writes the tables to `Mathri/Atan/F64/CR/AccData.lean`, checked against FloatLib's enclosures of the arctangent and of π. The C functions are `atan_accurate`, `asin_accurate` and `acos_accurate`, sharing `arc_theta` and `arc_sqrt`.

### Tests

`tools/check_c64.py` runs every input of CORE-MATH's lists of hard cases through the C programs against MPFR (`tests/random_atan64.c`): 167,744 for `atan`, 498,256 for `asin` and 528,186 for `acos`, all correctly rounded, as are the random inputs.

## Interval versions

`mathri_atan_in`, `mathri_asin_in` and `mathri_acos_in` (`Mathri/Atan/F64/IN/`, theorems `Mathri.Atan.F64.IN.Inst.atan_in`, `asin_in`, `acos_in`) return an enclosure `[lo, hi]` of f(x) with no finite binary64 strictly inside (`AtanSpec64In`, `AsinSpec64In`, `AcosSpec64In`). They run the fast and accurate paths of `cr` without their last rounding; as in `mathri_log2_in`, each gives a binary64 `c` and a word `e` whose sign is that of f(x) - `c`, and the ends are `endsSF(c, e)` (`Mathri/F64/EndsS.lean`):

    atan:  |x| < 2^-27          → endsSF(x, bits(-x)): [x⁻, x] for x > 0, [x, x⁺] for x < 0, [x, x] at ±0
           |x| ≥ 2^54, ±∞       → [RN(π/2), its successor], negated for x < 0
    asin:  |x| < 2^-26          → endsSF(x, bits(x)): [x, x⁺] for x > 0, [x⁻, x] for x < 0, [x, x] at ±0
           x = ±1               → [RN(π/2), its successor], negated for x = -1
    acos:  |x| < 2^-55          → [RN(π/2), its successor]
           x = 1, x = -1        → [+0, +0], [RN(π), its successor]
    otherwise:  (h, l) = the fast path (for atan and asin on |x|, with the sign of x on both words),
                y = h + l,  d = (h - y) + l
           |d| > |y|·2^-62      → endsSF(y, d)
           else the accurate path, truncated: c = RZ(f(x)), e = bits(c)

With FMA, the scalar and SPMD versions of `mathri_atan_in` run the first stage of [`atan_cr`](#the-two-stage-programs-with-fma) and the neighbour test instead (`Mathri/Atan/F64/IN/Near.lean`, `Mathri.Atan.F64.IN.NearInst.atan_in`). The test (`Mathri/F64/Nbr*.lean`) takes the binary64 `y` nearest to the kernel's `a + b` and the sign of the rest, and one step of `y` in that direction gives the other end, when the rest is not too small to tell the side of `y` on which f(x) lies; that fails for 0.9% of the inputs, which call the program above as a cold function, and it alone needs the axiom. Outside the first stage's range (`Mathri/Atan/F64/IN/Far.lean`) `255 ≤ |x| < 2^54` has a kernel of its own, π/2 + arctan z with z = -1/|x|, the first stage's polynomial and the same test, and the tiny and the huge inputs are one choice of words without a branch, so only a NaN or a failed test costs a vector a scalar call. `asin_in` and `acos_in` have the same programs (`NearInst.asin_in`, `acos_in`, whose test fails for 2 to 3%), in scalar code; in the SPMD versions they would be slower at `x4` and `x8`, so those run the program above (`Mathri.Registry.inSpmd`).

Not done: first stages on [cells of x²](#cells-of-x) without FMA for all three, in scalar code. A C prototype, unproved, took 66 / 30 for `atan_in`, 63 / 28 for `asin_in` and 63 / 25 for `acos_in` on an x86 virtual machine (`x86-64-v2`, time-stamp counter ticks), where the present programs took 97 / 45, 94 / 68 and 96 / 68.

The tiny branches need no axiom: there `RN(f(x)) = x` (as in `cr`), so no binary64 lies between `x` and f(x), and atan x - x has the sign of -x, asin x - x that of x (`atan_tiny_encl`, `asin_tiny_encl`). Neither does the fast test: it asks of `(h, l)` what Ziv's test of `cr` asks (`ZivIn`, `Mathri.Log2.l64InFast_encl`). The accurate paths compute the same `V` as `cr`'s and truncate `V/F` toward zero (`arcOutZ` and `gArcOutZ` in `AccOut.lean` and `LinAcc.lean`: `Mathri.Log2.c64BitsZ` where `arcOut` has `c64Bits`); they are the cold functions `atan_accurate_in`, `asin_accurate_in` and `acos_accurate_in`. `V` is within 2<sup>-133</sup>·|f|·F of |f|·F (`θ` is within 2<sup>-139</sup>; the 2<sup>-130</sup> of `cr` is a loose bound), so the truncation is RZ(f(x)) when no binary64 lies within 2<sup>-133</sup>·|f(x)| of f(x).

The axioms (`Mathri.TMD.atan_in_tmd`, `asin_in_tmd`, `acos_in_tmd` in [`Mathri/Atan/F64/IN/TMD.lean`](../Mathri/Atan/F64/IN/TMD.lean)) are the `cr` axioms with binary64 numbers in place of midpoints, at 2<sup>-132</sup> for `atan` and `asin` and 2<sup>-119</sup> for `acos`, on the inputs of the main paths. CORE-MATH's lists hold the cases of every rounding mode, from 2<sup>-27</sup> (`atan`) and 2<sup>-26</sup> (`asin`) up, about a thousand per binade. The closest are `0x1.e000000000546p-21` for `atan`, at 2<sup>-126.42</sup>·|atan x|, `0x1.dfffffffff02ep-20` for `asin`, at 2<sup>-126.01</sup>, and `0x1.fd737be914578p-11` for `acos`, at 2<sup>-115.88</sup>. The first two belong to families near `1.875·2^-k`, where x - x³/3 (x + x³/6) is nearly a binary64: for `atan` `k` = 19, 20, 21 come within 2<sup>-114.42</sup>, 2<sup>-120.42</sup>, 2<sup>-126.42</sup>, and the family ends at `k` = 21, where x³/3 leaves the grid of `x` (for `asin` at `k` = 18, 19, 20). A search of the inputs within 2048 ulps (32768 for `asin`) of `(a/2^⌊log2 a⌋)·2^-k`, odd `a` < 64, `k` = 17..27, finds no closer one. For `acos`, below 2<sup>-26</sup>, where the list stops, `tools/tmd/tmd_atan64.c in acos` bounds each binade at once: there acos x = π/2 ∓ |x| ∓ s(|x|) with s(t) = asin t - t below an ulp of `x`, and `x` lies on the grid of the binary64 near π/2, so the distance from acos x to them is at least that from π/2 ∓ s to the grid of `x`.

`tools/check_c64.py` runs the inputs of `tests/random_atan64.c` and those of CORE-MATH's lists with their neighbours (503,232 for `atan`, 1,494,768 for `asin`, 528,186 for `acos`) through the three functions, with and without FMA: both ends are RD and RU of f(x) on every one, and the SPMD versions agree with the scalar ones lane by lane.

## Directed rounding modes

With FMA, the three functions first run another program in the caller's mode ([`Mathri/Atan/F64/AnyMode/`](../Mathri/Atan/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)): `atan` for every finite `x`, `asin` and `acos` for `|x| < 1`. One kernel, `amK`, gives `arctan(qh + ql)` as `h + l` within 2<sup>-63</sup> of it in every mode (`amK_spec`), from the table and polynomials of `cr`; `atan` calls it on `|x|`, or on `1/|x|` from 255 on, and `asin` and `acos` on `|x|/√(1 - x²)` or its inverse, a quotient of double-doubles. The `pN` of `atan` return the faithful sum; those of `asin` and `acos` have programs of their own (below). `cr` returns the rounded one if the rounding test decides, which fails on about 0.3% of the inputs. The `pN` of `atan` end with `nudgeDD` ([`Mathri/F64/Nudge.lean`](../Mathri/F64/Nudge.lean)): a quarter of a unit added to `l`, against the direction of the mode, puts the exact sum beyond the value, so that one addition rounds it to a neighbour of the value. `atan` runs the kernel for `2^-27 ≤ |x| < 2^54` only, and not elsewhere ([`Wide.lean`](../Mathri/Atan/F64/AnyMode/Wide.lean)): with `b` = `x` below and `±RN(π/2)` above, chosen without a branch, the `pN` return `b`, and `cr` returns `b ∓ 2^-60·b` by one FMA, toward zero from `x` and away from it from `±RN(π/2)`, which rounds as `atan x` in every directed mode (`fmaStep_isRound`). `cr` leaves `|x| < 2^-1020` to the change of mode. What follows is about those and the other `|x|`.

The scalar `asin_cr` and `acos_cr` first run the kernels of their round-to-nearest programs on [cells of x²](#asin-and-acos-on-cells-of-x), on the same table, in the caller's mode ([`Cell*.lean`](../Mathri/Atan/F64/AnyMode/CellFn.lean)). Every rounding may be off by an ulp, not half of one, so `s + L` is within 12.3·2<sup>-53</sup>·|L| (`ker9M`, `ker9cM`) and the test allows 14.5·2<sup>-53</sup>·|L| (`testM`), twice what it allows in round-to-nearest; where it does not decide, the double-double program runs. The first test of both is for the arguments below the cells. There `acos` is the sum of the two parts of `π/2` in the caller's mode (`acos_tiny`), and below 2<sup>-27</sup> `asin` is `fma(x, 2^-54, x)`, which the mode rounds as it would `asin x` (`tiny_round`), for subnormal `x` too, with the flags of that rounding, and is `x` for a zero; so only `|x| ≥ 1` is left to the interval version. The SPMD versions have that arm, but not the cells.

`asin_in` and `acos_in` with FMA run the same two kernels in the directed modes, in scalar code the cells before the double-double programs, in the SPMD versions the latter alone ([`CellIn.lean`](../Mathri/Atan/F64/AnyMode/CellIn.lean), `asinCellIn_spec`, `acosCellIn_spec`, `asinDDIn_spec`, `acosDDIn_spec`). Where the rounding test on the cells decides, its value `lb` is f(x) rounded in the caller's mode, and the sign of `(s - lb) + L`, when it exceeds the width of the test, tells on which side of `lb` f(x) lies: `lb` and its neighbour there are the ends, the same in every mode. In round-to-nearest they keep their programs, which are faster there. In both the arguments below 2<sup>-26</sup> (`asin`) and 2<sup>-55</sup> (`acos`) come first, in scalar code ([`TinyIn.lean`](../Mathri/Atan/F64/IN/TinyIn.lean)): with `w` the word of `x` and `σ` its sign bit, the ends of `asin_in` are the words `w + σ` and `w + 1 - σ`, or `x` twice for a zero. Each name has two entries of `Mathri.Registry.AnyNoFma.insWithFma`, one scalar and one for the SPMD versions.

The scalar `pN` of `asin` and `acos` run the FMA-free programs on `x·S(x²)` (next paragraph), the arguments below the table first (`shellTIR`). In the SPMD versions all of them, `p0` to `p26`, run one program each, `asinSqvFn` and `acosSqvFn` ([`Sq*.lean`](../Mathri/Atan/F64/AnyMode/SqFn.lean)): the table-free kernel of `asin_p0` and `acos_p0` in round-to-nearest ([above](#asin-and-acos-with-fma)) with the ending `fixDD`, so that no lane loads a row of a table. In any mode `s + t` is within 0.21·2<sup>-52</sup> of `asin a` from `1/2` up, and within 0.242·2<sup>-52</sup>, relatively, below; `fixDD` needs half an ulp, which next to `1/2` is twice what its relative bound asks (`fixDD_half` in [`Mathri/F64/ModeFixHalf.lean`](../Mathri/F64/ModeFixHalf.lean)). `acos` returns the faithful `π/2 - x` below 2<sup>-26</sup>. Against MPFR the largest error is 0.75 ulp in the three modes, on 6 million random inputs each.

Without FMA, outside round-to-nearest, they run in the caller's mode on every finite input ([`Mathri/Atan/F64/AnyMode/NoFma/`](../Mathri/Atan/F64/AnyMode/NoFma/)): `h + l` within 2<sup>-63</sup> + 2<sup>-79</sup> of `atan x`, and within 11·2<sup>-66</sup> of `asin x` or `acos x`. The `pN` of `atan` return it faithfully rounded; those of `asin` and `acos` run the FMA-free programs on `x·S(x²)` below 0.998, faithful or, for the loose ones, within 2<sup>18</sup> (`asin_p18`, `p26`) and 2<sup>19</sup> ulp (`acos_p19`, `p26`). `cr` first tries its rounding test on `h + l`, and `_in` takes its ends from it.

In round-down, round-up and round-toward-zero, `mathri_atan_cr`, `mathri_asin_cr` and `mathri_acos_cr` and its SPMD versions return the end of `mathri_<f>_in` that the mode selects (`Mathri.Dir64.isRound`, entry `atan`, `asin`, `acos` of `Mathri.Registry.dirs64`); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h), and without FMA they take the FMA-free interval version, in the caller's mode. The round-to-nearest path is unchanged. The theorems cover every finite input of each domain: the interval versions promise strict enclosures (`AtanSpec64In`, `AsinSpec64In`, `AcosSpec64In`, `Mathri.F64.EnclX`); [`Mathri/Atan/F64/IN/Strict.lean`](../Mathri/Atan/F64/IN/Strict.lean) gives the values that are no binary64. `atan`: ±0 give `[x, x]`; below 2<sup>-27</sup> atan x rounds to nearest to `x` and is not `x` (`arctan_ne_tiny`), so the ends `endsSF(x, bits(-x))` are strict, `[+0, 2^-1074]` and `[-2^-1074, -0]` at ±2<sup>-1074</sup> (`Mathri.F64.enclX_ends`); from 2<sup>54</sup> up atan x lies strictly between `RN(π/2)` and its successor (`pi2_ne`, from π to 20 digits); between, `atan_in_tmd` (`atan_strict`). `asin`: ±0 give `[x, x]`; below 2<sup>-26</sup> as for `atan` (`arcsin_ne_tiny`); at ±1 `pi2_ne`; between, `asin_in_tmd`; and |asin x| ≥ |x| ≥ 2<sup>-1074</sup> (`asin_strict`). `acos`: `[+0, +0]` at `1`; elsewhere `acos_in_tmd`, with acos x ≥ 2<sup>-27</sup> (`acos_strict`).

`tools/check_c64.py` tests them in each mode against MPFR on random inputs and on CORE-MATH's hard cases with their neighbours (`tests/random_atan64.c`), the SPMD versions against the scalar function (`tests/driver.c modes`), and the flags on sampled inputs.

On an AMD Ryzen 7 9700X (Zen 5, `-O2 -march=native`), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, the scalar throughput in ns, the minimum of two alternating runs (on a busy machine: cells vary by up to 30%): `atan` 12.4 in RN, 54–59 in RD, RU, RZ (`_in`: 19.9, 34–37); `asin` 19.8, 75–80 (27.2, 41–49); `acos` 22.0, 70–80 (26.7, 38–45). That is about the cost of `mathri_<f>_in` in the same mode, which pays the mode switch, plus `cr`'s own program.
