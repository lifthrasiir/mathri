# `mathri_exp2_*`: binary64 base-2 exponential

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `exp2` | 43.2 / 6.0 | 43.8 / 6.0 | 44.4 / 6.0 | 44.4 / 6.0 |
| glibc `exp2` | 32.8 / 5.6 | 31.9 / 6.0 | 32.8 / 6.0 | 32.6 / 6.0 |
| CORE-MATH `exp2` | 56.7 / 8.8 | 56.7 / 8.7 | 56.7 / 8.7 | 56.7 / 8.7 |
| `mathri_exp2_cr` | 30.0 / 6.3<br>(65.1 / 12.3) | 53.0 / 13.3<br>(178 / 178) | 53.0 / 13.3<br>(180 / 179) | 53.0 / 13.3<br>(181 / 179) |
| `mathri_exp2_cr_x2` | 41.3 / 6.3<br>(66.8 / 12.1) | 161 / 81.6<br>(165 / 83.9) | 161 / 81.6<br>(165 / 83.8) | 166 / 81.5<br>(169 / 83.9) |
| `mathri_exp2_cr_x4` | 62.9 / 6.8<br>(92.6 / 11.7) | 205 / 48.6<br>(216 / 51.3) | 207 / 49.2<br>(216 / 51.4) | 217 / 51.6<br>(226 / 53.9) |
| `mathri_exp2_cr_x8` | 77.0 / 6.6<br>(114 / 11.5) | 231 / 27.3<br>(275 / 33.2) | 232 / 27.7<br>(277 / 33.3) | 242 / 28.9<br>(289 / 34.4) |
| `mathri_exp2_p0` | 28.7 / 5.0<br>(32.8 / 5.0) | 36.8 / 6.0<br>(41.6 / 6.0) | 36.8 / 6.0<br>(41.6 / 6.0) | 36.8 / 6.0<br>(41.5 / 6.0) |
| `mathri_exp2_p0_x2` | 38.3 / 4.0<br>(39.1 / 4.5) | 46.2 / 4.0<br>(47.3 / 4.6) | 46.2 / 4.0<br>(47.3 / 4.6) | 46.2 / 4.0<br>(47.5 / 4.5) |
| `mathri_exp2_p0_x4` | 61.8 / 4.2<br>(62.5 / 4.7) | 78.4 / 4.9<br>(80.2 / 5.5) | 78.4 / 4.9<br>(80.1 / 5.5) | 78.5 / 4.8<br>(80.0 / 5.5) |
| `mathri_exp2_p0_x8` | 64.5 / 4.3<br>(72.5 / 4.5) | 82.5 / 4.8<br>(86.8 / 5.2) | 82.5 / 4.9<br>(87.2 / 5.2) | 82.5 / 4.8<br>(86.9 / 5.2) |
| `mathri_exp2_p1` | 27.6 / 4.0<br>(31.2 / 5.0) | 36.8 / 6.0<br>(41.6 / 6.0) | 36.8 / 6.0<br>(41.6 / 6.0) | 36.8 / 6.0<br>(41.5 / 6.0) |
| `mathri_exp2_p1_x2` | 30.5 / 3.0<br>(32.9 / 3.5) | 46.5 / 4.0<br>(47.2 / 4.5) | 46.5 / 4.0<br>(47.3 / 4.5) | 46.5 / 4.0<br>(47.3 / 4.5) |
| `mathri_exp2_p1_x4` | 52.9 / 3.7<br>(56.0 / 3.6) | 78.2 / 5.3<br>(80.1 / 5.4) | 78.2 / 5.4<br>(80.2 / 5.4) | 78.2 / 5.3<br>(80.0 / 5.4) |
| `mathri_exp2_p1_x8` | 58.5 / 3.2<br>(63.3 / 3.5) | 81.3 / 4.7<br>(86.9 / 5.0) | 81.3 / 4.7<br>(86.7 / 5.0) | 81.2 / 4.7<br>(86.6 / 5.0) |
| `mathri_exp2_p49` | 22.3 / 4.0<br>(22.2 / 4.0) | 36.8 / 6.0<br>(41.7 / 6.0) | 36.8 / 6.0<br>(41.6 / 6.0) | 36.8 / 6.0<br>(41.6 / 6.0) |
| `mathri_exp2_p49_x2` | 15.5 / 3.0<br>(15.5 / 3.0) | 46.2 / 4.0<br>(47.3 / 4.5) | 46.2 / 4.0<br>(47.3 / 4.5) | 46.2 / 4.0<br>(47.3 / 4.5) |
| `mathri_exp2_p49_x4` | 38.7 / 2.1<br>(38.6 / 2.1) | 78.3 / 4.9<br>(80.3 / 5.5) | 78.4 / 4.9<br>(80.2 / 5.5) | 78.4 / 4.8<br>(80.2 / 5.5) |
| `mathri_exp2_p49_x8` | 38.4 / 1.9<br>(38.4 / 1.9) | 80.8 / 4.5<br>(87.9 / 4.9) | 80.7 / 4.5<br>(87.8 / 4.9) | 80.8 / 4.5<br>(87.8 / 4.9) |
| `mathri_exp2_in` | 57.4 / 9.1<br>(71.3 / 12.8) | 139 / 140<br>(155 / 154) | 140 / 140<br>(155 / 154) | 139 / 140<br>(155 / 154) |
| `mathri_exp2_in_x2` | 73.4 / 10.3<br>(73.5 / 14.1) | 156 / 79.0<br>(162 / 82.7) | 156 / 79.1<br>(162 / 82.4) | 156 / 79.1<br>(162 / 82.5) |
| `mathri_exp2_in_x4` | 89.5 / 10.2<br>(103 / 14.2) | 181 / 45.8<br>(193 / 47.6) | 181 / 45.7<br>(188 / 47.8) | 181 / 45.7<br>(192 / 47.7) |
| `mathri_exp2_in_x8` | 108 / 10.1<br>(146 / 14.6) | 212 / 26.9<br>(258 / 31.9) | 212 / 26.9<br>(256 / 32.0) | 212 / 26.9<br>(257 / 32.0) |

## Programs

Both functions share one fast path (`Mathri/Exp2/F64/Fn.lean`):

    s  = x + 1.5·2^40;  z = x - (s - 1.5·2^40)        k = round(4096x), z = x - k/4096 exactly, |z| ≤ 2^-13
    i1 = k mod 64, i0 = ⌊k/64⌋ mod 64, ie = ⌊k/4096⌋    read from the word of s
    th + tl ≈ T0[i0]·T1[i1]                            double-double product of double-double tables
    P  = C1 + (z·C2 + z²·(C3 + z·C4))                   (2^z - 1)/z
    fl = (th·z)·P + tl,  y = th + fl                    ≈ 2^(x - ie)

`T0[i]` and `T1[i]` are double-doubles of 2<sup>i/64</sup> and 2<sup>i/4096</sup>, `Cᵢ` the binary64 values nearest to (ln 2)<sup>i</sup>/i!; [`tools/synth_exp2.py`](../tools/synth_exp2.py) writes them to `Mathri/Exp2/F64/Data.lean`, and the kernel checks them (the tables against 64th and 4096th powers, the coefficients by a rational bound over the 128-bit enclosure of ln 2). `th + fl` is within 37·2<sup>-69</sup> of 2<sup>x - ie</sup>, relatively (`e64Ker_spec`).

The result is `y` scaled by 2<sup>ie</sup>, by adding `ie·2^52` to its word. When the result is subnormal (`x < -1022`), `mathri_exp2_p0` adds `(ie + 64)·2^52` instead, which stays normal, and multiplies by 2<sup>-64</sup>: one rounding onto the subnormal grid.

Outside the kernel's range the results are fixed: `x ≥ 1024` and `+∞` give `+∞`, `x ≤ -1075` and `-∞` give `+0` (2<sup>-1075</sup> is the tie between `+0` and the least subnormal, and rounds to the even `+0`), `|x| < 2^-56` gives `1`, NaN gives NaN. All the range tests compare words.

So `mathri_exp2_p0` is faithful with no axiom. On normal inputs `2^-56 ≤ |x| < 1012`, `mathri_exp2_p0` (both with and without FMA, `Mathri/Exp2/F64/P0/`, data from [`tools/synth_exp2_p0.py`](../tools/synth_exp2_p0.py)) runs a single 256-entry double-double table of 2<sup>j/256</sup> (`T0[j] + T1[j]`) with pre-scaled `th = 2^⌊n/256⌋·T0[n mod 256]` and a degree-5 Estrin polynomial for `(2^r - 1)/r` (`|r| ≤ 2^-9`), falling back to the 4096-entry shell above only outside that range (cold `exp2_p0_slow` / `exp2_p0_nofma_slow`). The shared shell (`Mathri/Exp2/F64/FastPre.lean`, also used by `exp`, `exp10`, `exp2_cr`, and `exp2_in`) checks `|x| < 1024` first so the common normal path takes one comparison before entering the kernel, and pre-scales `T0[i0]` by `2^ie` directly on its word in `exp2_cr` and `exp2_in` when `|x| < 1012`. Both `cr` and `in` need an FMA (`tl`); see [Without FMA](#without-fma).

## `p1` and `p4`

Both are the kernel of [`cr`'s first stage](#the-first-stage) without its rounding test and without the table's tail, on `|x| < 1012`, and the program of `mathri_exp2_p0`, in place, elsewhere (`Mathri/Exp2/F64/PnFn.lean`, `Mathri.Exp2.pn2Fn`; certified in `Mathri/Exp2/F64/PnInst.lean`). The [timings](#timings) above are older than they are.

    s = x + 1.5·2^43;  z = x - (s - 1.5·2^43)          z = x - n/512, exact
    t = 2^(n/512)                                      one load, shifted into the exponent
    q = fma(z², p(z), z·C1);  y = fma(t, q, t)

`p` has degree 2 in `p1` and degree 1 in `p4`, where `C2` is raised by `0.828·h²·C4` to absorb most of the missing term. `exp` and `exp10` share the ends ([exp.md](exp.md#p0-p1-and-p4)). Neither needs an axiom. Without FMA `p4` is the same program with products and sums (`PnInst.p4NoFma`); `p1` stays [the one on 256 entries](#without-fma), which is no slower. On a 2.1 GHz Xeon (gcc `-O3 -march=native`, AVX-512), latency / throughput in ns per element, the minimum of 25 runs, before and after:

| | x1 | x2 | x4 | x8 |
|---|---|---|---|---|
| `exp2_p1`, before | 12.33 / 3.73 | 12.43 / 2.28 | 15.10 / 1.53 | 21.15 / 1.14 |
| `exp2_p1`, now | 10.35 / 3.72 | 11.22 / 2.13 | 12.97 / 1.47 | 21.26 / 1.16 |
| `exp2_p4` | 9.20 / 3.72 | 10.70 / 2.13 | 14.16 / 1.39 | 21.27 / 1.14 |
| `exp2_p4` without FMA | 8.80 / 3.06 | 9.65 / 1.75 | 11.16 / 1.20 | 16.95 / 0.92 |

## `p30`

With FMA the SPMD versions of `mathri_exp2_p30` … `_p48` run the table-free program of `exp` ([exp.md](exp.md#p30)) with the constants of base 2, on `|x| < 1012` (`Mathri/Exp2/F64/P30/Gen.lean`). Scalar code, and every version without FMA, runs [`p4`](#p1-and-p4): there the program's two products by `1` are operations of their own, and it is no faster.

## `p1`

With FMA this program is replaced by the one [above](#p1-and-p4) and serves no name; its FMA-free variant is the public `p1` there.

`mathri_exp2_p1` replaces the double-double tables with one table where `|x| < 1012`, and is `mathri_exp2_p0` elsewhere (`Mathri/Exp2/F64/P1/Fn.lean`):

    s = x + 1.5·2^44;  r = x - (s - 1.5·2^44)       n = round(256x), r = x - n/256 exactly, |r| ≤ 2^-9
    t = ofBits(bits(T[n mod 256]) + ⌊n/256⌋·2^52)    = 2^⌊n/256⌋·T[n mod 256], read from the word of s
    q = fma(r, fma(r, fma(r, C4, C3), C2), C1)        (2^r - 1)/r, Horner
    y = fma(t, r·q, t)

`T[j]` is the binary64 nearest to 2<sup>j/256</sup>, written by [`tools/synth_exp2_p1.py`](../tools/synth_exp2_p1.py) to `Mathri/Exp2/F64/P1/Data.lean` and checked by the kernel against 256th powers; `Cᵢ` are `mathri_exp2_p0`'s coefficients, the binary64 values nearest to (ln 2)<sup>i</sup>/i!. The bound below 1012 keeps `t` and `t·r·q` normal. The table's rounding costs up to 1 ulp (none at `j = 0`, where `T[0] = 1`), the final rounding 1/2 and the polynomial, dominated by its missing degree-5 term, 3/8: within 15/8 ulp of 2<sup>x</sup> (`e64p1Fn_spec`), so `p1`. The random tests find at most 1.33 ulp.

It uses FMA; without it, `mathri_exp2_p1` runs the variant of [Without FMA](#without-fma).

## `p49` (Schraudolph's trick)

`mathri_exp2_p49` is the binary64 form of the trick of [`mathri_exp2f_p20`](exp2f.md#p20-in-binary32-schraudolphs-trick) (`Mathri/Exp2/F64/P49/Fn.lean`): where `|x| < 1012` (NaN and infinities fail the test)

    s = x·2^16 + 1.5·2^52            a product and a sum, no FMA; the word of s ends in k = round(2^16·x)
    y = ofBits((bits(s) << 36) + 0x3fef500000000000)       2^(k/2^16 - 11/256) in the linear interpolation

and the faithful `mathri_exp2_p0` elsewhere. The word is within a factor `15/16 … 17/16` of `2^x` (the same chord argument as the binary32 `p20`, `Mathri.Exp2.e2sWord64_spec` in `Mathri/Exp2/F64/SchWord.lean`; `Mathri/Exp2/F64/SchRed.lean` reads `k` off `s`), so `y` is within 2<sup>49</sup> ulp with no axiom (the largest error found over the test inputs is 2<sup>47.5</sup> ulp). The FMA-free `p49NoFma` has the same fast path (it has no FMA) and the FMA-free `p0` as its slow path. Outside round-to-nearest the name runs the program of every mode of `mathri_exp2_p1` (`Mathri.Exp2.F64.AnyMode.Inst.p49`, `altModes64`), as `p1` does.

## Correct rounding

### The first stage

`mathri_exp2_cr` with FMA has two stages. The first, on `2^-54 ≤ |x| < 920`, is a short kernel in plain binary64 with a rounding test; on the 0.8% of the inputs where the test fails, and outside that range, the program calls the second stage out of line: the whole program `mathri_exp2_cr_dd` (a work version), described [below](#the-second-stage). The first stage ([`Mathri/Exp2/F64/CR/QuickFn.lean`](../Mathri/Exp2/F64/CR/QuickFn.lean), `Mathri.Exp2.quickFn`):

    s  = x + 1.5·2^43;  r = x - (s - 1.5·2^43)         n = round(512x) in the word of s, r = x - n/512 exactly
    t  = ofBits(T[n mod 512] + (bits(s) <<< 43))       2^⌊n/512⌋·RN(2^((n mod 512)/512))
    tr                                                 the table's relative rest: 2^(j/512) = T[j]·(1 + tr)
    q  = fma(r, fma(r², fma(r, C4, C3), fma(r, C2, C1)), tr)
    y  = fma(t, q, t)                                  the result
    d  = fma(t, q, t - y)                              t + t·q - y
    y, if fma(d, 1 + 2^-7, y) = y

* **One multiplication by the table.** An entry is one binary64 and a relative rest, 16 bytes, so `t + t·q` needs no product of double-doubles. The words of the table are stored with `j·2^43` taken off, so that adding the shifted word of `s` gives both the entry's exponent and its fraction with one addition.
* **The test is off the result's path.** `y` is returned as it is computed; `d` and the comparison feed only a predicted branch.
* **The range.** Below 920 no operation underflows: `r` is a multiple of `2^-43` at the largest `|x|`, so the bits of `t·q` stay above `2^-1074`. Up to 989 the results would still be right, but the products raise a spurious underflow flag from about 950 on.
* **The error.** `t + t·q` is within `3.86·2^-63·t` of 2<sup>x</sup> (`quickQ_round`, `quickV_err`); the largest found is `3.42·2^-63`. When adding `(1 + 2^-7)·d` to `y` still rounds to `y`, everything within that error of `t + t·q` does (`resTest`): either `d/2^7` exceeds the error, or `|d|` is so small that 2<sup>x</sup> is closer to `y` than half the gap below it.
* **The table** ([`tools/synth_exp2_quick.py`](../tools/synth_exp2_quick.py)) is checked by the kernel against 512th powers (`quickTabOK`), within `2^-74`. `exp` and `exp10` read the same one; `expm1`, `sinh` and `cosh` read its like with values of 42 bits.

The first stage needs no axiom (`quickFn_spec`), and `cr` rests on that of the second stage.

### Its effect on x86

These timings of the first stages of the seven binary64 exponentials and hyperbolic functions come from a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang 18, `-O3 -march=native`) and do not compare with the M4 timings above. They are ns from `tests/bench_table.c` in round-to-nearest, `|x| ≤ π/2`, latency / throughput, the minimum of 16 runs; the machine gives no cycle counter. "Before" is the work version `_cr_dd`; `x8` is a call of the 8-lane version / its cost per element. `expm1`, `sinh`, `cosh` and `tanh` also have a [double-double stage](sinh.md#the-second-stages-of-cr) before the program with an integer path, and were timed separately from the other three, with it ("`cr`") and without.

| Function | CORE-MATH | `cr`, before | `cr`, first stage only | `cr` | `cr_x8`, before | `cr_x8` |
|---|---:|---:|---:|---:|---:|---:|
| `exp` | 13.7 / 4.03 | 14.1 / 5.27 | | 10.1 / 3.09 | 25.4 / 1.82 | 20.4 / 1.42 |
| `exp2` | 13.6 / 4.10 | 10.6 / 3.40 | | 7.9 / 2.86 | 24.1 / 1.59 | 19.5 / 1.33 |
| `exp10` | 13.5 / 4.41 | 13.9 / 5.38 | | 10.7 / 3.23 | 26.6 / 1.83 | 19.2 / 1.65 |
| `expm1` | 16.3 / 5.90 | 15.3 / 6.33 | 11.9 / 4.68 | 12.1 / 4.32 | 36.4 / 3.12 | 30.1 / 2.50 |
| `sinh` | 16.5 / 8.62 | 17.9 / 8.99 | 14.7 / 7.21 | 13.3 / 5.59 | 55.4 / 5.38 | 34.9 / 3.06 |
| `cosh` | 15.4 / 7.85 | 16.8 / 8.03 | 12.9 / 5.19 | 12.6 / 4.71 | 36.9 / 3.32 | 26.5 / 2.04 |
| `tanh` | 27.2 / 11.93 | 25.5 / 9.40 | 17.5 / 6.54 | 16.9 / 5.92 | 60.2 / 4.87 | 33.8 / 2.88 |

The machine is noisy: medians lie 10–60% above the minima. They agree on the gain of `cr` over the program before it. The double-double stage alone is a clear gain for `sinh` and for the 8-lane versions; for scalar `expm1`, `cosh` and `tanh` it is within the noise here (the median throughput of `tanh` was worse with it, 9.72 against 8.12), though in runs that alternate the two in one process (`tests/proto/bench_exp64_e2.c`) it saved 3–7% of the latency.

### The second stage

`mathri_exp2_cr_dd`, which is also the FMA-free `mathri_exp2_cr` up to its kernel ([Without FMA](#without-fma)), runs the fast path on the 4096-entry shell with Ziv's test: with `e = th·2^-63`, if `th + (fl - e)` and `th + (fl + e)` round to the same binary64, that is the correctly rounded `2^(x - ie)`, and scaling is exact. Otherwise, and for every subnormal result, it calls the accurate path, a straight-line integer program (`Mathri/Exp2/F64/CR/Acc.lean`, `LinAcc.lean`):

    Y  = (x + 2048)·2^128                               exact, from the word of x
    x  = ie + i0/64 + u,  u < 2^-6                      the fields of Y
    p  ≈ (2^u - 1)·2^128                                degree 13 in u, truncated 128-bit products
    R  = A[i0] + p + A[i0]·p/2^128 ≈ (2^(x - ie) - 1)·2^128,  A[i] = ⌊(2^(i/64) - 1)·2^128⌋

and rounds `2^128 + R` half up at bit 53 (or at the subnormal bit), straight into the word of the result. Every approximation is from below, within about 2<sup>-124</sup> relatively.

It rests on `Mathri.TMD.exp2_tmd` in [`Mathri/Exp2/F64/CR/TMD.lean`](../Mathri/Exp2/F64/CR/TMD.lean): no binary64 `x` in `(-1075, 1024)` with `|x| ≥ 2^-56` has `2^x` within 2<sup>-118</sup>·2<sup>x</sup> of a rounding boundary. CORE-MATH's hard cases of `exp2` (`src/binary64/exp2/exp2.wc`) come no closer than 2<sup>-112.54</sup>·2<sup>x</sup>, the axiom keeps five bits of margin, and [`tools/tmd_exp2.c`](../tools/tmd_exp2.c) re-checks the list with MPFR along with 2<sup>20</sup> inputs on each side of 0.

## Interval version

With FMA and for `|x| < 958`, `mathri_exp2_in` runs the kernel of [`cr`'s first stage](#the-first-stage) and the neighbour test, as `mathri_exp_in` does ([exp.md](exp.md#interval-version); `Mathri/Exp2/F64/IN/Quick.lean`). Without FMA it does the same on the FMA-free first stage, for `|x| < 1012` and on `t` scaled to `[1, 2)` (`IN.NoFma.certified`). Below 1.4375·2<sup>-53</sup> the ends are those next to 1. Where the test cannot tell it calls the program below, one lane at a time, and out of range that program's vector code.

`mathri_exp2_in` (`Mathri/Exp2/F64/IN/`, theorem `Mathri.Exp2.F64.IN.Gen.certified`) returns an enclosure `[lo, hi]` of 2<sup>x</sup> with no finite binary64 strictly inside (`Exp2Spec64In`). It runs the kernel and the accurate path of `mathri_exp2_cr` without their last rounding: each returns a binary64 `c` and a word `e` whose sign is that of 2<sup>x</sup> - `c`, and the ends are `endsF(c, e)` (`Mathri/F64/Interval.lean`): `[c, c]` for `e = 0`, otherwise `c` and its neighbour on the side of `e`.

    x ≥ 1024                    → [MAX, +∞]
    x < -1074                   → [+0, 2^-1074]
    |x| < 2^-56                 → endsF(1, x)            2^x - 1 has the sign of x
    otherwise, from -1021 up:
      y = th + fl;  d = (th - y) + fl                  th - y exact (Sterbenz), d = RN(th + fl - y)
      |d| > th·2^-62  →  endsF(y·2^ie, d)
    else the accurate path, truncated: c = ⌊2^x⌋ on the binary64 grid, e = (R ≠ 0)

The fast test needs no axiom: past it, 2<sup>x - ie</sup> is nearer to `th + fl` than `y` is, so no binary64 lies between `y` and 2<sup>x - ie</sup> (`ends_encl_near` in `Mathri/F64/Ends.lean`, `e64InFast_encl`). The accurate path computes the same `2^128 + R` as `cr`'s but truncates where `cr` rounds half up, and sets the top bit of its output word when `R ≠ 0` (`a64OutIn`, `LinOut.lean`). The truncation is `RD(2^x)` when no binary64 lies within 2<sup>-118</sup>·2<sup>x</sup> of 2<sup>x</sup>; at an integer `x`, `R = 0` and the result is exact, `[2^x, 2^x]`.

That is `Mathri.TMD.exp2_in_tmd` in [`Mathri/Exp2/F64/IN/TMD.lean`](../Mathri/Exp2/F64/IN/TMD.lean): `exp2_tmd` with binary64 numbers in place of midpoints, off the integers and for `|x| ≥ 2^-56`. CORE-MATH's list holds the cases of every rounding mode; the closest is `0x1.bfbbde44edfc5p-25`, at 2<sup>-112.43</sup>·2<sup>x</sup>, and `tools/tmd_exp2.c in` re-checks the list along with 2<sup>21</sup> inputs around each crossing of tiny inputs with `1 - 2^-53` and `1 + 2^-52`.

Without FMA, `mathri_exp2_in` runs the FMA-free kernel of [Without FMA](#without-fma); the accurate path is integer code.

## Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_exp2_cr` and its SPMD versions return the end of `mathri_exp2_in` that the mode selects (`Mathri.Dir64.isRound`, entry `exp2` of `Mathri.Registry.dirs64`); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h), and without FMA they take the FMA-free interval version. The round-to-nearest path is unchanged. The theorem covers every finite `x`: `mathri_exp2_in` promises a strict enclosure (`Exp2Spec64In`, `Mathri.F64.EnclX`), proved path by path ([`Mathri/Exp2/F64/IN/Spec.lean`](../Mathri/Exp2/F64/IN/Spec.lean)). At the integers from -1074 to 1023 2<sup>x</sup> is a binary64, and the accurate path returns `[2^x, 2^x]` (`a64AccInY_spec`: `R = 0` and a zero sign word); wherever the fast path passes its test, 2<sup>x</sup>, nearer to its `v` than `RN(v)` is, is no binary64 (`Mathri.F64.enclX_near`), so at the integers it is the accurate path that answers. Off the integers the axiom `exp2_in_tmd` keeps every binary64 away on the accurate path; the tiny shell gives `[1, 1]` at `x = ±0` and no binary64 elsewhere (`Mathri.F64.enclX_rn`); from 1024 up 2<sup>x</sup> is beyond the largest finite value; below -1074 the ends are `[+0, 2^-1074]` (`enclX_min`).

With FMA, before that cold path, `mathri_exp2_cr` runs a fast path of its own in the caller's mode, with no change of mode, on `|x|` from 2<sup>-54</sup> up to 1021 (read off the word; `Mathri.AltDir64`, entry `exp2AltDir` of `Mathri.Registry.altDirs64`, `MATHRI_RM_ALTDIR64` in c/prelude.h). It is the round-to-nearest fast path ([`Mathri/Exp2/F64/CR/Any…`](../Mathri/Exp2/F64/CR/)) with every operation rounded in the caller's mode: the kernel gives `th + fl` within 27·th·2<sup>-66</sup> of 2<sup>x</sup>·2<sup>-ie</sup> (`a2Ker_spec`: `s = x + 1.5·2^40`, `z = x - (s - 1.5·2^40)` rounded once, `|z| ≤ 1/4095`, `a2Red_spec`; the polynomial's bound on that wider range checked by `decide`, `a2PolyOK`), and `exp_cr`'s Ziv test rounds both `th + (fl - e)` and `th + (fl + e)`, `e = th·2^-61`, in the mode. Rounding is monotone, so when the two agree they are 2<sup>x</sup> rounded in the mode (`Mathri.Exp.acTest_spec`); otherwise the path returns NaN and the entry takes the cold path. The scaling by 2<sup>ie</sup> is on the word and exact, as the range keeps the result normal. On `[2^-54, 1021)` the fast path raises no flag but inexact, so the flags are those of the cold path but for inexact on the exact results at the integers, which it may raise, as the round-to-nearest program does (C Annex F leaves inexact unspecified); below 2<sup>-54</sup> an intermediate could underflow, and the cold path takes those inputs. Theorem `Mathri.Exp2.F64.CR.AnyInst.exp2AltDir` (field `anyMode`): NaN, or 2<sup>x</sup> rounded in the mode, for every finite `x` below 1021. The FMA-free build and the SPMD versions keep the cold path alone. It brings the scalar function in round-down, round-up and round-toward-zero from 166 / 166 cycles (latency / throughput, Apple M4, with FMA) to 53 / 13.3, against 43.3 / 7.5 in round-to-nearest in the same runs; `tools/check_c64.py` finds every result correctly rounded in each mode, hard cases and their neighbours included, and the flags unchanged.

`mathri_exp2_p0` and `mathri_exp2_p1` (with and without FMA) run, in round-down, round-up and round-toward-zero and on `|x| < 1000` (read off the word), a program of their own in the caller's mode, with no change of mode (`Mathri.AltMode64`, `Mathri.Registry.altModes64`, `MATHRI_RM_ALT64` in c/prelude.h); every other input goes to the round-to-nearest program behind the mode switch, as before. That program ([`Mathri/Exp2/F64/AnyMode/`](../Mathri/Exp2/F64/AnyMode/)) is `p0`'s with two changes:

    s  = x + 1.5·2^43;  r = x - (s - 1.5·2^43)      s = SH + n/512 with |x - n/512| ≤ 2^-9 in every mode
    t  = 2^⌊n/512⌋·T[n mod 512],  q = r·P(r) + Trel  P: p0's polynomial, T: 512 entries
    y  = fma(t, q, t);  d = t - y;  e = fma(t, q, d);  result fma(2, e, y)
    without FMA: a = t·q;  y = t + a;  e = (t - y) + a;  result y + (e + e)

A reduction to the nearest multiple of 1/256 doubles `|r|` when `x + SH` rounds in a directed mode; multiples of 1/512 keep `|r| ≤ 2^-9`, the bound of `p0`'s polynomial, and `r` itself is now rounded (not exact for tiny `x`), which the proof absorbs. Every rounding of the kernel is within `2u` instead of `u`; `V = t + t·q` stays within 55·2<sup>-60</sup> of 2<sup>x</sup> (`anyFast_spec`, `anynFast_spec`). A last rounding of `V` in a directed mode is not faithful near a binary64 for any error of `V`, so the last three operations correct it (`Mathri.F64.fixR`): `d = t - y` is exact (Sterbenz), `e` is `V - y` rounded, and `y + 2e` rounded is within 1 ulp of 2<sup>x</sup> whenever `|V - 2^x| ≤ (2^-54 - 2^-60)·2^x` (`Mathri.F64.fixR_faithful`; in round-to-nearest it is not, which is why round-to-nearest keeps `p0`'s program). The SPMD versions run the SPMD versions of that program when every lane is below 1000, and the scalar function lane by lane otherwise, so they give the scalar function's results in every mode. `tools/check_c64.py` runs the random test in each directed mode as well (`-DMATHRI_TEST_RMODE` in `tests/random_exp2_64.c`).

`tools/check_c64.py` tests them in each mode against MPFR on random inputs and on CORE-MATH's hard cases with their neighbours (`-DMATHRI_TEST_DIR` in `tests/random_exp2_64.c`, `tests/dir64.h`, and in `tests/hard_sin64.c`), the SPMD versions against the scalar function (`tests/rmode.c`), and the flags on sampled inputs.

On an AMD Ryzen 7 9700X (Zen 5, `-O2 -march=native`), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, the scalar throughput in ns, the minimum of two alternating runs (on a busy machine: cells vary by up to 30%): `mathri_exp2_cr` 7.9 in RN, 38–39 in RD, RU, RZ; `mathri_exp2_in` 9.6 in RN, 26–31 in the others. That is about the cost of `mathri_exp2_in` in the same mode, which pays the mode switch, plus `cr`'s own program.

## Without FMA

Without FMA, `mathri_exp2_cr` and `mathri_exp2_in` have a first stage in plain binary64 as with FMA (`Mathri/Exp2/F64/NoFma/QuickFn.lean`, as [`exp`'s](exp.md#without-fma), for `|x| < 1012`), and the double-double program of this section as the slow path. On the machine of [`p1` and `p4`](#p1-and-p4), `cr` goes from 19.38 / 8.10 to 13.32 / 5.21 (x8: 40.42 / 3.15 to 32.70 / 2.75) and `in` from 21.66 / 10.21 to 13.41 / 7.85 (x8: 46.48 / 3.77 to 39.81 / 3.33).

Only the low part `tl` of the table product needs an FMA. Without it, `mathri_exp2_p0` and `mathri_exp2_cr` run the same programs with the product split as in `log2` ([log2.md](log2.md#without-fma), `Mathri.NoFma.nf_prod2`), then summed by Fast2Sum (`e64nTT` in `Mathri/Exp2/F64/NoFma/Kernel.lean`):

    p  = hi(t0h, 27)·hi(t1h, 26)                                    exact
    u  = (hi(t0h, 27)·(t1h - hi(t1h, 26)) + (t0h - hi(t0h, 27))·t1h) + (t0h·t1l + t0l·t1h)
    th = p + u,  tl = (p - th) + u                                  exact: p and th are multiples of 2^-53

`th + tl` is within 2<sup>-71</sup> of the product of the double-doubles (`e64nTT_spec`), in place of 2<sup>-100</sup>. The rest of the kernel's proof takes up to 2<sup>-70</sup> (`e64Fl`), so the kernel keeps the bound `37·2^-69` (`e64nKer_spec`), and the proofs of `p0` and `cr`, which take any kernel that meets it (`e64FG_spec`, `e64CRFG_spec`), apply unchanged (`Mathri/Exp2/F64/NoFma.lean`). The largest error measured for `p0` is 0.750 ulp, on subnormal results, as with FMA. They take 15.3 / 3.0 ns (`p0`) and 14.8 / 3.6 ns (`cr`), against 12.2 / 2.5 and 11.9 / 3.3 with FMA on the same machine.

`mathri_exp2_p1` without FMA (`Mathri.Exp2.F64.Inst.p1NoFma`, `Mathri/Exp2/F64/P1/NoFma/`) keeps the reduction, the table and the coefficients of [`p1`](#p1), and replaces the two FMA steps:

    p = r·C1 + r²·((C2 + r·C3) + r²·C4)         Estrin's scheme, ≈ 2^r - 1
    y = t + t·p

Off `|x| < 1012` it runs `p0` without FMA, as with FMA. Each rounding of `p` is bounded by `u·|z| + η` (`|r| ≤ 2^-9`); those of `r·C1` and of the last sum, each below 2<sup>-62</sup>, dominate, and `p` stays within 2<sup>-60</sup> of the polynomial, the bound of the FMA scheme (`nfEstrin_round`, shared with `exp_p1`), so within `3·2^-56` of `2^r - 1`. `t·p` is below 2<sup>k-7</sup>, so its rounding adds at most 2<sup>k-61</sup>, within the slack of the FMA program's last step (`p1Fin_of`, which takes any result near `t·p + t`): 2 ulp (`p1nFin`, `e64p1nFn_spec`). The random tests find at most 1.32 ulp, as with FMA.

On an AMD Zen 5 (Ryzen 7 9700X, GCC 15 `-O2 -march=native`, `tests/bench_table.c` with `-DMATHRI_BENCH_REPS=20 -DMATHRI_BENCH_PASSES=20 -DMATHRI_BENCH_SHUFFLE=0`, the minimum of four alternating runs on a loaded machine), latency / throughput in ns:

| Function | without FMA | with FMA |
|---|---|---|
| `mathri_exp2_p1` | 6.3 / 1.2 | 5.9 / 1.2 |
| `mathri_exp2_p1_x8` | 15.0 / 0.62 | 14.0 / 0.60 |
| `mathri_exp2_p0` | 13.9 / 5.2 | 11.5 / 4.8 |
| libm `exp2` | 25.8 / 7.1 | |

Before, `mathri_exp2_p1` without FMA ran `p0` (14.0 / 5.3).
