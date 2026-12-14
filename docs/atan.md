# `mathri_atan_*`, `mathri_asin_*`, `mathri_acos_*`: binary64 inverse trigonometric functions

## Timings

On an Apple M4, measured as in the [README](../README.md#functions): `atan` on `|x| ≤ π/2`, `asin` and `acos` on `|x| ≤ 1`. Latency is ns per call with each input depending on the previous result, throughput ns per element. The first column runs the programs with FMA, the second the FMA-free ones (`-DMATHRI_NO_FMA`).

| Function | With FMA (ns) | Without FMA (ns) |
|---|---|---|
| libm `atan` | 18.4 / 8.3 |  |
| `mathri_atan_cr` | 26.1 / 6.4 | 26.2 / 6.6 |
| `mathri_atan_cr_x2` | 30.1 / 6.0 | 30.4 / 6.2 |
| `mathri_atan_cr_x4` | 39.2 / 5.6 | 39.5 / 5.7 |
| `mathri_atan_cr_x8` | 51.8 / 5.1 | 51.8 / 5.3 |
| `mathri_atan_p0` | 21.5 / 3.8 | 22.3 / 3.9 |
| `mathri_atan_p0_x2` | 21.9 / 3.0 | 22.5 / 3.4 |
| `mathri_atan_p0_x4` | 29.3 / 3.3 | 30.1 / 3.5 |
| `mathri_atan_p0_x8` | 38.6 / 3.3 | 35.7 / 3.2 |
| libm `asin` | 17.1 / 3.8 |  |
| `mathri_asin_cr` | 32.9 / 8.9 | 38.4 / 10.4 |
| `mathri_asin_cr_x2` | 37.8 / 7.7 | 39.0 / 8.4 |
| `mathri_asin_cr_x4` | 46.8 / 7.1 | 48.2 / 7.9 |
| `mathri_asin_cr_x8` | 58.8 / 6.1 | 62.0 / 6.8 |
| `mathri_asin_p0` | 29.1 / 5.2 | 33.8 / 6.2 |
| `mathri_asin_p0_x2` | 31.7 / 5.0 | 33.0 / 5.8 |
| `mathri_asin_p0_x4` | 38.6 / 4.8 | 40.1 / 5.4 |
| `mathri_asin_p0_x8` | 47.9 / 4.5 | 51.0 / 4.7 |
| libm `acos` | 18.6 / 6.0 |  |
| `mathri_acos_cr` | 32.4 / 9.7 | 36.5 / 11.0 |
| `mathri_acos_cr_x2` | 38.0 / 8.1 | 39.7 / 9.1 |
| `mathri_acos_cr_x4` | 47.7 / 7.8 | 48.8 / 8.5 |
| `mathri_acos_cr_x8` | 62.1 / 6.7 | 66.5 / 7.3 |
| `mathri_acos_p0` | 27.5 / 6.2 | 32.8 / 7.6 |
| `mathri_acos_p0_x2` | 31.7 / 5.4 | 33.0 / 6.2 |
| `mathri_acos_p0_x4` | 39.4 / 5.2 | 40.8 / 5.8 |
| `mathri_acos_p0_x8` | 48.2 / 4.6 | 52.6 / 5.5 |

## Programs

The three functions share one core, `K(qh, ql) ≈ arctan(qh + ql)` for a double-double `q` in `[0, 1]`, and reduce to it as `atanf`, `asinf` and `acosf` do ([`atanf.md`](atanf.md)), here in double-double arithmetic. The exact products of the reductions, `p + e = a·b`, are `p = RN(a·b)` and `e = fma(a, b, -p)` with FMA; the FMA-free programs (`…NoFma` in the `Inst` modules) split the factors by clearing low bits of their words instead (`Mathri.NoFma.nf_prod2`). Both meet the same bounds (`prodF_spec`), so one proof, over `fm : Bool`, covers both. The core `K2` of the correctly rounded fast path keeps its two split products in both. With FMA, `atan`, with one product, is about 3% faster. With FMA, `asin_p0` and `acos_p0` run programs of their own ([below](#asin-and-acos-with-fma)); their FMA-free variants and the `cr` programs keep this reduction.

### The core

`K` returns `(H, L)` (`Mathri/Atan/F64/Kernel.lean`):

    qh < 2^-4·(1 + 2^-7):  S = qh·qh,  H = qh,  L = ql + qh·(S·P(S))        P: the Taylor series to q^13
    otherwise:             t = qh rounded to 7 significant bits (word + 2^45, low 46 bits cleared)
                           h = ((qh - t) + ql)/(1 + qh·t),  S = h·h          qh - t exact, |h| ≤ 2^-7·q
                           H = Th[j],  L = Tl[j] + (h + h·(S·(C3 + S·(C5 + S·C7))))

`Th[j] + Tl[j]` is within 2<sup>-100</sup>·arctan t of `arctan t`, `j = (word(t) - word(2^-4)) >> 46`. The points `t` run over `2^-4·(1 + k/64)` up to `1`: 257 of them, but the Taylor branch takes every `qh` that rounds to `t = 2^-4`, so the table has 256 entries and `t = 1` (index 256) reads entry 0. [`tools/synth_atan64.py`](../tools/synth_atan64.py) writes the tables and the coefficients `Ck = RN(±1/k)` to `Mathri/Atan/F64/P0/Data.lean`, and the kernel checks every entry against FloatLib's rational enclosure of the arctangent (degree 54). `a64Ker_spec`: for `2^-56 ≤ qh ≤ 1` and `|ql| ≤ 2^-50·qh`, `H + L` is within 2<sup>-56</sup>·arctan q of `arctan q` (about 11·2<sup>-60</sup> in the proof).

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

The scalar programs branch on `a`, and each arm runs the core. An SPMD version runs both arms where its lanes disagree, four for `acos`, so it costs two to four cores. The SPMD versions therefore run their own programs (`atan64VIR`, `asin64VIR`, `acos64VIR`, and `atan64CRIR … true` in `cr`; `Member.spmd` in [`Mathri/Promise.lean`](../Mathri/Promise.lean)), proved separately to compute the same functions as the scalar ones:

- `atan` selects the operand pair: `(a, 0)` or the quotient `1/a`. Only the division is in a branch.
- `asin` and `acos` compute both `1 - a²` and the square root of the one chosen. They then select the numerator and denominator (`(a, √…)` or `(√…, a)`) and run one shared division, `ql = (lo ? x - qh·sl : x + sl)/d`, which is the step `a64DivA` or `a64DivS` of that case, word for word.
- The core then runs once, and the final combinations (`K`, `π/2 - K`, `π/2 + K`, `π - K`) are all computed and selected.

In scalar code these programs do more work on every path: up to 9% more latency and 15 to 50% more time per element (`asin_p0`: 37.4 / 8.7 against 34.5 / 5.9 ns), so the scalar programs keep the branches. Before the FMA programs, with eight lanes, `acos_p0_x8` took 51 / 5.3 ns where the branching program took 104 / 11.3.

The other inputs: `atan` returns `x` for `|x| < 2^-27` and `±RN(π/2)` for `|x| ≥ 2^54` and `±∞`; `asin` returns `x` for `|x| < 2^-26` and `±RN(π/2)` at `±1`; `acos` returns `RN(π/2)` for `|x| < 2^-55`, `+0` at `1` and `RN(π)` at `-1`. Outside `[-1, 1]`, `asin` and `acos` return a NaN, as on a NaN.

### `asin` and `acos` with FMA

With FMA, `asin_p0` and `acos_p0` reduce with `w = a²` below `1/2` and `w = (1 − a)/2` (exact) from `1/2` up (`arcsin a = π/2 − 2·arcsin √w`; `acos` via `π/2 − arcsin`, `2·arcsin √w`, `π − 2·arcsin √w`). One select-based kernel `sqTail` evaluates `C + ku + (w − zh²)·zh·kq + ku·w·P(w)`, with `P` of degree 13 by Estrin's scheme and Fast2Sum on `C + ku` (`Mathri/Atan/F64/P0/SqFn.lean`; `ku = K·zh`, `kq = (K/2)·RN(1/w)`, the term in `w − zh²` correcting `zh = RN(√w)`, zero below `1/2`):

    a < 1/2:   w = RN(a·a),          zh = a
    a ≥ 1/2:   w = (1 - a)·(1/2),    zh = RN(√w)
    (K, C):    asin (1, 0) below 1/2, (-2, π/2) above;  acos (-1, π/2) on x for |x| < 1/2,
               (2, 0) for x ≥ 1/2, (-2, π) for x ≤ -1/2
    s = Ch + ku,  e = (Ch - s) + ku                                 Fast2Sum
    c = fma(fma(-zh, zh, w), zh·kq, Cl) + e,  t = fma(ku·w, P(w), c),  y = s + t

Every operand is computed and the arms are selects, so the program has no branch besides the special inputs (those of the programs above), and the SPMD versions run it too. `P`'s error is certified by kernel-checked positivity of integer polynomials (`Mathri/Atan/F64/P0/SqPos.lean`, with the data of `SqData.lean`, generated by [`tools/synth_asin64.py`](../tools/synth_asin64.py)): they bound the error of the derivative of `z + z³·P(z²)` against `(1 − v)^(-1/2)` by `3·2^-59` on `[0, 1/4]`, and the mean value theorem puts `arcsin z` within `(11/10)·2^-57·|z|` of `z + z³·P(z²)` (`sq_approx` in `SqApprox.lean`). The evaluation of `P` is within `0.28·2^-53` (`sqPoly_err` in `SqPoly.lean`), and the tail within `0.7·2^-53·|ku·w| + 2^-98` (`sqTail_err` in `SqTail.lean`). Theorems `asinSqF_faithful` and `acosSqF_faithful` (`SqAsin.lean`, `SqAcos.lean`); the programs are `Mathri.Atan.F64.P0.SqInst.asin_p0` and `acos_p0`. The largest error measured is 0.62 ulp.

### Faithful

The result before its last rounding is within 2<sup>-54</sup>·|f| of `f`, so every program is faithful with no axiom (`atan64F_faithful`, `asin64F_faithful`, `acos64F_faithful` in `Mathri/Atan/F64/P0/Spec*.lean`; the programs are `Mathri.Atan.F64.P0.Inst`; with FMA, `asin` and `acos` are `Mathri.Atan.F64.P0.SqInst`, above). The largest errors measured by `tests/random_atan64.c` are 0.511 ulp for `atan`, 0.513 for `asin` and 0.511 for `acos` (0.62 for the programs of `SqInst`).

## Correct rounding

`mathri_atan_cr`, `mathri_asin_cr` and `mathri_acos_cr` (`Mathri.Atan.F64.CR.Inst`) run a fast path, test whether its result settles the rounding (Ziv's test), and otherwise run an accurate path on integers. They rest on the axioms `Mathri.TMD.atan_tmd`, `asin_tmd` and `acos_tmd` ([`Mathri/Atan/F64/CR/TMD.lean`](../Mathri/Atan/F64/CR/TMD.lean)): every real within 2<sup>-122</sup>·|f| (`atan`) or 2<sup>-117</sup>·|f| (`asin`, `acos`) of `f(x)` rounds to nearest as `f(x)`. [`tools/tmd_atan64.c`](../tools/tmd_atan64.c) recomputes CORE-MATH's lists of hard cases with MPFR: the closest come within 2<sup>-116.53</sup>, 2<sup>-111.42</sup> and 2<sup>-111.24</sup>. The special inputs above return the same words as the `p0` programs; those words are correctly rounded too (`Mathri/Atan/F64/CR/FastSpecRound.lean`).

### The fast path

The fast path (`Mathri/Atan/F64/CR/Fast.lean`) runs the reductions of `p0` and a core `K2` that keeps `arctan q` as a double-double:

    qh < 2^-8·(1 + 2^-7):  S = qh·qh,  H = qh,  L = ql + (qh·(S·P(S)) - S·ql)      P: Taylor to q^9
    otherwise:             t, j as in K, on 512 points from 2^-8
                           1 + qh·t + ql·t as (dh, dl),  h = (qh - t + ql)/(dh + dl) as (hh, hl)
                           c = hh·(S·(C3 + … + S·C11)),  S = hh·hh
                           (H, e) = Fast2Sum(Th[j], hh),  L = e + (Tl[j] + (hl + c))

`H + L` is within 2<sup>-68</sup>·arctan q of `arctan q` (`a64K2_spec`), and each reduction within 2<sup>-67</sup>. The result `(h, l)`, `C ± (H + L)` with an exact Fast2Sum of `Ch ± H` where the function subtracts from or adds to `C`, is within about 27·2<sup>-69</sup>·|f| of `f` in the worst case (`asin` and `acos` near `1/√2`). Ziv's test compares the words of `RN(h + RN(l - e))` and `RN(h + RN(l + e))`, `e = RN(h·2^-63)`: when they agree, it is `RN(f)` (`Mathri.Sin.c64_ziv`, which allows 37·2<sup>-69</sup>). It fails on about 0.15% of the inputs. [`tools/synth_atan64cr.py`](../tools/synth_atan64cr.py) writes the 512 double-double entries `arctan t` and the coefficients to `Mathri/Atan/F64/CR/FastData.lean`.

### The accurate path

The accurate path (`Mathri/Atan/F64/CR/Acc.lean`) is a model on natural numbers in fixed point `F = 2^190`, run by straight-line word programs on 32-bit limbs (`Mathri/Atan/F64/CR/Lin*.lean`). Every function becomes `θ = arctan(Y/X)` for integers `0 < Y ≤ X`, `F ≤ X < 2F`:

    atan, a ≤ 1:   (X, Y) = (F, a·F)                              V = θ
    atan, a > 1:   (X, Y) = (M·2^138, 2^(1213-e))                  V = PI2 - θ
    asin, acos:    A = a·F,  S ≈ √(F² - A²)
                   a < 1/√2: (X, Y) = (2S, 2A),  else (2A, 2S)     V = θ, PI2 ± θ or 2·PI2 - θ

`S`: `W = F² - A²` exactly, normalized by `4^k` to `wt ∈ [F/4, F)`, four Newton steps of `1/√` from a 1024-entry seed (`Mathri/Atan/F64/CR/AccSqrt*.lean`: within 2<sup>-145</sup>). `θ`: `j ≤ 128·Y/X < j + 1.27` from a 1024-entry table of `2^24/(t + 1025)`, the exact rotation `X1 = 128·X + j·Y`, `Y1 = 128·Y - j·X` (`arctan(Y/X) = arctan(j/128) + arctan(Y1/X1)`), four Newton steps of the reciprocal of `X1`, and the series of `arctan(Y1/X1)` to the 21st power with every product truncated (`Mathri/Atan/F64/CR/AccTheta*.lean`: within 2<sup>-140</sup>·θ·F + 8). `V` is within 2<sup>-130</sup>·|f|·F of `f·F`, and the output is the word of `±RN(V/F)` (`Mathri.Sin.c64Bits`), which is `RN(f)` by the axiom (`atanAcc_spec`, `asinAcc_spec`, `acosAcc_spec`). [`tools/synth_atan64_acc.py`](../tools/synth_atan64_acc.py) writes the tables to `Mathri/Atan/F64/CR/AccData.lean`, checked against FloatLib's enclosures of the arctangent and of π. The C functions are `atan_accurate`, `asin_accurate` and `acos_accurate`, sharing `arc_theta` and `arc_sqrt`.

### Tests

`tools/check_c64.py` runs every input of CORE-MATH's lists of hard cases through the C programs against MPFR (`tests/hard_sin64.c` with `-DMATHRI_TEST_ATAN` and the like): 167,744 for `atan`, 498,256 for `asin` and 528,186 for `acos`, all correctly rounded, as are the random inputs.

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

The tiny branches need no axiom: there `RN(f(x)) = x` (as in `cr`), so no binary64 lies between `x` and f(x), and atan x - x has the sign of -x, asin x - x that of x (`atan_tiny_encl`, `asin_tiny_encl`). Neither does the fast test: it asks of `(h, l)` what Ziv's test of `cr` asks (`ZivIn`, `Mathri.Log2.l64InFast_encl`). The accurate paths compute the same `V` as `cr`'s and truncate `V/F` toward zero (`arcOutZ` and `gArcOutZ` in `AccOut.lean` and `LinAcc.lean`: `Mathri.Log2.c64BitsZ` where `arcOut` has `c64Bits`); they are the cold functions `atan_accurate_in`, `asin_accurate_in` and `acos_accurate_in`. `V` is within 2<sup>-133</sup>·|f|·F of |f|·F (`θ` is within 2<sup>-139</sup>; the 2<sup>-130</sup> of `cr` is a loose bound), so the truncation is RZ(f(x)) when no binary64 lies within 2<sup>-133</sup>·|f(x)| of f(x).

The axioms (`Mathri.TMD.atan_in_tmd`, `asin_in_tmd`, `acos_in_tmd` in [`Mathri/Atan/F64/IN/TMD.lean`](../Mathri/Atan/F64/IN/TMD.lean)) are the `cr` axioms with binary64 numbers in place of midpoints, at 2<sup>-132</sup> for `atan` and `asin` and 2<sup>-119</sup> for `acos`, on the inputs of the main paths. CORE-MATH's lists hold the cases of every rounding mode, from 2<sup>-27</sup> (`atan`) and 2<sup>-26</sup> (`asin`) up, about a thousand per binade. The closest are `0x1.e000000000546p-21` for `atan`, at 2<sup>-126.42</sup>·|atan x|, `0x1.dfffffffff02ep-20` for `asin`, at 2<sup>-126.01</sup>, and `0x1.fd737be914578p-11` for `acos`, at 2<sup>-115.88</sup>. The first two belong to families near `1.875·2^-k`, where x - x³/3 (x + x³/6) is nearly a binary64: for `atan` `k` = 19, 20, 21 come within 2<sup>-114.42</sup>, 2<sup>-120.42</sup>, 2<sup>-126.42</sup>, and the family ends at `k` = 21, where x³/3 leaves the grid of `x` (for `asin` at `k` = 18, 19, 20). A search of the inputs within 2048 ulps (32768 for `asin`) of `(a/2^⌊log2 a⌋)·2^-k`, odd `a` < 64, `k` = 17..27, finds no closer one. For `acos`, below 2<sup>-26</sup>, where the list stops, `tools/tmd_atan64.c in acos` bounds each binade at once: there acos x = π/2 ∓ |x| ∓ s(|x|) with s(t) = asin t - t below an ulp of `x`, and `x` lies on the grid of the binary64 near π/2, so the distance from acos x to them is at least that from π/2 ∓ s to the grid of `x`.

`tools/check_c64.py` runs `tests/random_atan64.c` with `-DMATHRI_TEST_IN` and the inputs of CORE-MATH's lists with their neighbours (503,232 for `atan`, 1,494,768 for `asin`, 528,186 for `acos`) through the three functions, with and without FMA: both ends are RD and RU of f(x) on every one, and the SPMD versions agree with the scalar ones lane by lane.
