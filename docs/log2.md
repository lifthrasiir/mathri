# `mathri_log2_*`: binary64 base-2 logarithm

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#log2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log2.ryzen-9700x.svg" alt="log2 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#log2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log2.apple-m4.svg" alt="log2 on Apple M4" width="49%"></a>
</p>

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `log2`: [`log2_tmd`](../Mathri/Log2/F64/CR/TMD.lean#L40)

## With FMA: `p20`, `p2`, `p0` and `in`

With FMA the public names run `p20`, `p2`, `p1` (not on the Apple M4) and `p0`, and `mathri_log2_in` a fast path, all of [log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel) with the constants of this base (theorems `Mathri.Log2.F64.P20.Gen.certified`, `P2.Gen.certified`, `P0.Gen.certified`, `IN.Gen.certified`). They replace `p3` and `p26`, now work versions with FMA. What follows in "Programs" is the slow paths, the FMA-free programs and the work versions.

On a cloud machine (Intel Xeon, 2.1 GHz TSC, AVX-512, gcc 13.3 with `-O3 -march=native`; not the M4 of the graphs above), by `tests/bench_table.c`, latency / throughput in ns of the public names before and after, in round-to-nearest, the minimum of ten rounds or more, half of them in another link order ([log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel)):

| | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_log2_p20` | 14.1 / 3.32 → 11.3 / 3.05 | 15.9 / 2.20 → 13.3 / 2.01 | 21.5 / 1.67 → 18.9 / 1.52 | 24.5 / 1.48 → 23.6 / 1.33 |
| `mathri_log2_p3` | 14.0 / 3.34 → 12.7 / 3.10 | 16.0 / 2.20 → 14.6 / 2.02 | 21.8 / 1.66 → 20.3 / 1.56 | 24.5 / 1.48 → 23.8 / 1.40 |
| `mathri_log2_p1` | 17.2 / 3.74 → 17.4 / 3.86 | 19.0 / 2.66 → 18.9 / 2.70 | 24.5 / 2.02 → 24.4 / 2.04 | 28.4 / 1.85 → 29.0 / 1.88 |
| `mathri_log2_p0` | 18.6 / 5.09 → 17.0 / 4.33 | 23.9 / 4.68 → 18.0 / 3.15 | 28.0 / 2.96 → 21.9 / 2.20 | 33.3 / 2.34 → 29.8 / 2.04 |
| `mathri_log2_cr` | 16.8 / 5.51 → 18.1 / 5.64 | 23.5 / 4.21 → 23.8 / 4.21 | 25.2 / 2.83 → 25.8 / 2.85 | 31.5 / 2.31 → 32.5 / 2.38 |
| `mathri_log2_in` | 31.2 / 12.5 → 18.1 / 6.49 | 36.8 / 10.7 → 20.4 / 5.11 | 41.9 / 6.23 → 23.8 / 3.44 | 53.1 / 4.13 → 31.7 / 2.59 |

Without FMA the names run `p20`, `p3`, `p0` and `cr` of [log.md](log.md#without-fma) (theorems `Mathri.Log2.F64.P20.Gen.noFma`, `P3.GenNoFma.certified`, `P0.Gen.noFma`, `CR.Gen.noFma` and `IN.Gen.noFma`). The FMA-free programs of [Programs](#programs) below are the slow paths of `_p0`, `_cr` and `_in`; those of `p1`, `p3` and `p26` are no longer printed.

## Programs

Both functions share one reduction and its tables (`Mathri/Log2/F64/Fn.lean`); `mathri_log2_cr`'s fast path then evaluates a long polynomial in double-double, `mathri_log2_p0` a short one. A subnormal `x` is first scaled by 2<sup>52</sup>, exactly; then, on the positive normal `x' = 2^k·z`:

    u  = bits(x') + (2^62 - OFF)                 OFF = 0x3fe66aaaaaaaaaab, the word of ≈ 0.7
    k  = (u >> 52) - 1024,  j = (u >> 45) mod 128
    z  = value of bits(x') - (k + 1024)·2^52 + 2^62          z ∈ [0.7, 1.4)
    zr = z·R[j],  zl = fma(z, R[j], -zr),  wh = zr - 1       w = wh + zl = z·R[j] - 1 exactly
    s0 = k + Lh[j]                                            exact
    P1 = C1 + C2·w + w²·(C3 + … + C9·w^6)                     ≈ log2(1 + w)/w, C1 and C2 double-doubles, as p1h + lo
      q  = fma(wh, S, C3)                                     S = C4 + … + C9·wh^5 by Estrin's scheme in FMAs
      lo = fma(wh·(wh + 2zl), q, ((p1e + ul) + C1l) + fma(C2l, wh, C2h·zl))
    th + tl ≈ w·P1                                            th = wh·p1h, its low part by an FMA
      tl = fma(wh, p1h, -th) + fma(wh + zl, lo, zl·p1h)
    h  = s0 + th,  l = ((s0 - h) + th + tl) + Ll[j]           Fast2Sum

The reduction is the one of `log2f` (`Mathri/Log2/Red.lean`): the 128 intervals of `z` are the binary64 words `OFF + j·2^45`, so `k`, `j` and `z` come off the word with integer operations only. `R[j]` is a multiple of 2<sup>-28</sup> near the reciprocal of the interval's midpoint, which makes `w` exact with one FMA; `Lh[j]` is a multiple of 2<sup>-42</sup> and `Lh[j] + Ll[j]` is within 2<sup>-96</sup> of `-log2 R[j]`, so `k + Lh[j]` is exact. The interval containing 1 has `R = 1` and `Lh = Ll = 0`, and there `h + l` is the polynomial alone: near `x = 1` the error stays relative to `log2 x`. `C1h + C1l` and `C2h + C2l` are double-doubles of `1/ln 2` and `-1/(2 ln 2)`, the other `Cᵢ` the binary64 values nearest to (-1)<sup>i+1</sup>/(i·ln 2).

[`tools/gen/log/synth_log2.py`](../tools/gen/log/synth_log2.py) writes the data to `Mathri/Log2/F64/Data.lean`, and the kernel checks them (`L64Inst`, with the table obligations shared with `log2f` in `Mathri/Log2/Table.lean`): every table entry against a series enclosure of `log`, the coefficients by a rational bound over the 128-bit enclosure of ln 2. The proof of the reduction takes the body after the table reads as a parameter (`l64KerB_spec` in `Mathri/Log2/F64/Spec.lean`): a body within `c·|w| + …` of `s0 + Ll[j] + log2(z·R[j])` gives `h + l` within `(1.1·c + 2^-80)·|log2 x|` of `log2 x`. For the body above, `h + l` is within 37·2<sup>-69</sup>·|log2 x| of `log2 x`, with `|l| ≤ 2^-12·|log2 x|` (`l64Main_spec`). The proof of the body (`l64BodyM_ok` in `Mathri/Log2/F64/Core.lean`) takes its middle, `q`, `lo` and `tl`, as a parameter that keeps `L64MidOK`: each step one rounding of the corresponding sum in the error analysis (`l64_err_real`). With FMA (`l64MidF_ok` in `MidF.lean`) an FMA rounds the same sum once, its product exact; without FMA (`l64Mid0_ok` in `Mid.lean`) the products round, and `q` is Estrin's scheme in rounded operations. `q = C3 + wh·S` keeps one rounding of the size of `C3`, so both are within 2<sup>-53</sup> of the exact polynomial, and both bodies keep the same bound. A binary64 `x ≠ 1` has `|log2 x| ≥ 2^-54`, and at `x = 1` both `h` and `l` are 0.

The other inputs are fixed: `±0` give `-∞`, `x < 0` and `-∞` give NaN, `+∞` gives `+∞`, NaN gives NaN. All the range tests compare words.

### The faithful program

A faithful result only needs `h + l` within 2<sup>-54</sup>·|log2 x|. `mathri_log2_p0` (`Mathri/Log2/F64/P0`) keeps the reduction and the tables, and drops the double-double `P1`:

    th + t1 = wh·C1h                                  t1 = fma(wh, C1h, -th), exact
    q  = fma(w2, fma(w2, fma(wh, C7, C6), fma(wh, C5, C4)), fma(wh, C3, C2h))       w2 = wh·wh
    lo = fma(wh, C1l, zl·C1h) + (wh·(wh + 2zl))·q
    h  = s0 + th,  l = (((s0 - h) + th + t1) + lo) + Ll[j]
    p0:  h + l

The coefficients are the first seven of the fast path, without `C2l`; `q` (Estrin's scheme) runs beside the sum `h`. `l64PolyOK7` checks that `w·(C1 + w·(C2h + w·(C3 + …)))` is within 3·2<sup>-57</sup>·|w| of `log2(1 + w)` (`l64Approx7`), and the body's error, with every rounding, is within 2<sup>-55</sup>·|w| (`l64p_err`, `l64pBody_ok`): the terms not computed (`zl·C1l`, `zl²·…`) and the error of `q` are multiplied by `zl` or `w²`. So `h + l` is within 1.1·2<sup>-55</sup>·|log2 x|, and `mathri_log2_p0` is faithful with no axiom (`l64pFn_faithful`). The largest error measured is 0.503 ulp.

### Within 2 ulp

`mathri_log2_p1` (`Mathri/Log2/F64/P1`) takes positive normal `x` only, read off the word (`bits(x) - 2^52 < 0x7fe0000000000000`); every other input goes to `mathri_log2_p0`. It keeps the reduction, but its own tables (`P2` in `Mathri/Log2/F64/P1/Data.lean`) have `R = 1` and `Lh = Ll = 0` on the six intervals around 1 (`z ∈ [0.9857, 1.0182)`), and its arithmetic stays in binary64:

    w  = fma(z, R[j], -1)                  exact where R = 1
    s  = fma(k, CH, Lh[j])                 exact; CH = 1
    lo = fma(k, CL, Ll[j])                 CL = 0
    q  = fma(w4, fma(w2, C7, fma(w, C6, C5)), fma(w2, fma(w, C4, C3), fma(w, C2, C1)))
    p1:  s + fma(w, C0, fma(w2, q, lo))    w2 = w·w, w4 = w2·w2

The same program computes `log x` in base `e` (`mathri_log_p1`, [log.md](log.md)), so the proof is generic over the base `b`, with `L = log b`: `Lh + Ll` within 2<sup>-94</sup> of `-log R / L`, `CH + CL` within 2<sup>-95</sup> of `log 2 / L`, `CH` a multiple of 2<sup>-42</sup> so that `s` is exact (`lq64TabOK`, `lq64BaseOK`). `C0 = RN(1/L)` and `C1 … C7` are a least-squares fit of `log(1 + w)/(L·w)` on `[-1/69, 1/54]`, the range of `w`; `interval` checks the polynomial within 2<sup>-55</sup> of the series to degree 10 there (`LQ64Inst`, `Mathri.Log2.p1Approx`). [`tools/gen/log/synth_log_p1.py`](../tools/gen/log/synth_log_p1.py) writes the data of both bases and the kernel checks them.

With `x = 2^k·z`, `1 + w* = z·R` and `w = RN(w*)`, `log_b x = k·log_b 2 + λ + log(1 + w*)/L`, and `s + t` adds the rounding errors of `w`, `lo` and the tail to those of the tables and the polynomial (`p1_sum`, `p1_tail` in `Mathri/Log2/P1/Err.lean`). Two cases (`lq64Fast_spec` in `Mathri/Log2/F64/P1/Core.lean`):

* `k ≠ 0`, or `z` off the intervals around 1: there `|w| ≤ 1/255` and `|log z| ≥ 1/71`, or else `|log x| ≥ 0.26·|k|`, so `|w|/L` and `|w*|/L` are at most `0.28·|log_b x|`, and `s + t` is within `0.99u·|log_b x|` (`lq64_gen_real`, `u = 2^-53`);
* `k = 0` around 1: `w = z - 1` exactly, `s = lo = 0`, the result is `t`, and `w·C0` dominates it (`lq64_one_real`).

Either way the result is within `2u·|log_b x|`, hence 2 ulp, with no axiom (`lq64F_spec` in `Mathri/Log2/F64/P1/Spec.lean`). The largest error measured is 0.70 ulp.

### Within 8 ulp and within 2<sup>26</sup> ulp

`mathri_log2_p3` and `mathri_log2_p26` (`Mathri/Log2/F64/PnFn.lean`) keep `p1`'s test, shell and reduction, with one table of `-log R / L` rounded to binary64 and no correction terms:

    w  = fma(z, R[j], -1),  w2 = w·w
    s  = fma(k, C, T[j])                   C = RN(log_b 2) = 1, T[j] = RN(-log R[j] / L)
    a  = fma(w, C0, s)                     s + w in base e (C0 = 1)
    p3:  q = fma(w4, C5, fma(w2, fma(w, C4, C3), fma(w, C2, C1)))      w4 = w2·w2
    p26: q = fma(w, C2, C1)
    fma(w2, q, a)

`R = 1` and `T = 0` on the interval around 1 only (`z ∈ [0.9974, 1.0026)`), so `|w| ≤ 1/255` everywhere, and the other intervals stay at least 1/385 away from 1 (`lrTabOK` in `Mathri/Log2/F64/PnTable.lean`). The same program computes `log x` (`mathri_log_p3`, `mathri_log_p26`), and the proof is generic over the base as `p1`'s. `C0 = RN(1/L)` and `C1 …` are a least-squares fit of `log(1 + w)/(L·w)` on `[-1/255, 1/255]`, which `interval` checks against the series within `φ·|w|` (`lrPoly`): about 2<sup>-54.5</sup> for `p3`, 2<sup>-27.4</sup> for `p26`. [`tools/gen/log/synth_log_pn.py`](../tools/gen/log/synth_log_pn.py) writes the data to `Mathri/Log2/F64/P3/Data.lean` and `P26/Data.lean`.

Three cases bound the result, each within `6.3u·|log_b x| + 1.51·φ·L·|log_b x|` (`lr_one_real`, `lr_far_real`, `lr_k_real` in `Mathri/Log2/F64/PnErr.lean`, `lr64Fast_spec` in `PnCore.lean`): `k = 0` with `R = 1`, where `w = z - 1` exactly and `s = 0`; `k = 0` elsewhere, where `|log z| ≥ 1/386` against `|w| ≤ 1/256`; and `k ≠ 0`, where `|log x| ≥ 0.26·|k|`. This gives 6.8 ulp for `p3` and 2<sup>25.7</sup> ulp for `p26`, with no axiom (`lr64Fn_log2` in `PnSpec.lean`). The largest errors measured are 2.39 ulp and 2<sup>25.40</sup> ulp. Their FMA-free variants are at the end of [Without FMA](#without-fma).

### Without FMA

`p0` and `cr` use FMA for three exact products: `zl`, `ul` and the low part of `th`; `cr` also in `q`, `lo` and `tl`. Without FMA, the slow path of `mathri_log2_cr` runs the same program with Dekker's products in their place and rounded products in `q`, `lo` and `tl` (`l64dKer` in `Mathri/Log2/F64/NoFma/Kernel.lean`). Every factor is at most 8, and a product is zero or has both factors at least 2<sup>-60</sup>, so Dekker's product is exact there (`l64dTP`). The kernel therefore keeps its bound of 37·2<sup>-69</sup>·|log2 x| (`l64dMain_ok`), and Ziv's test and the accurate path are unchanged: correctly rounded under the same axiom (`l64nCRFn_spec` in `Mathri/Log2/F64/CR/NoFma.lean`). The FMA-free binary64 powers run the same kernel.

`mathri_log2_p0` has its own FMA-free program for the slow path (`Mathri/Log2/F64/P0/NoFma`): `p0`'s shell, tables and coefficients, with a body without FMA. `R` is a multiple of 2<sup>-28</sup> with at most 29 bits, so the reduction splits `z` and `R` and keeps every part but one exact (`l64n_red` in `Red.lean`):

    zh = hi(z, 29),  rh = hi(R, 31)                    24 and 22 bits
    A  = zh·R - 1,   B = (z - zh)·R                     A exact
    E  = (z - zh)·(R - rh) - (B - (z - zh)·rh)          = (z - zh)·R - B, exact
    wh = A + B,      zl = ((A - wh) + B) + E            A - wh exact (Fast2Sum)

`wh + ζ = z·R - 1` exactly, with `|ζ| ≤ 2^-59` and `zl = RN(ζ)`; `wh` is a multiple of 2<sup>-81</sup>, and `ζ = 0` where `R = 1`. `C1h` splits into `c1 = hi(C1h, 30)` (23 bits) and `cl = RN((C1h - c1) + C1l)`, both data words, so `wh·c1 = hi(wh, 27)·c1 + (wh - hi(wh, 27))·c1` with both products exact (`l64n_th` in `Kernel.lean`):

    th = hi(wh, 27)·c1,  t1 = (wh - hi(wh, 27))·c1
    q  as in p0, each fma(a, b, c) as a·b + c
    lo = (wh·cl + zl·C1h) + (wh·(wh + 2zl))·q
    h  = s0 + th,  l = (((s0 - h) + th + t1) + lo) + Ll[j]

Each rounding added is multiplied by `wh` or `ζ`: the body stays within 2<sup>-55</sup>·|w| (`l64n_err` in `Err.lean`, `l64nBody_ok`), the bound of `p0`'s, so the same proof of the reduction gives a faithful `mathri_log2_p0` with no axiom (`l64nFn_faithful` in `Mathri/Log2/F64/P0/NoFma.lean`). The largest error measured is 0.503 ulp, and it takes 16.8 / 3.9 ns on an Apple M4.

`mathri_log2_p1` has its own FMA-free program (`Mathri/Log2/F64/P1/NoFma`), with the same tables and coefficients. Its two products that must be exact split their factors (`Mathri.NoFma.nf_prod2`, `hi(a, k)` clears the low `k` bits of the word of `a`), and every other FMA becomes a product and a sum:

    zh = hi(z, 27),  p = zh·hi(R, 26)                        exact
    w  = (p - 1) + (zh·(R - hi(R, 26)) + (z - zh)·R)         p - 1 exact
    s  = k·CH + Lh[j],  lo = k·CL + Ll[j]                    s exact
    q  as in p1, each fma(a, b, c) as a·b + c
    ch = hi(C0, 27)
    p1:  s + (ch·hi(w, 26) + ((ch·(w - hi(w, 26)) + (C0 - ch)·w) + (w2·q + lo)))

`w` is within `u·|w*| + 2^-71` of `w*`, and `z - 1` exactly where `R = 1`. Every part of `w` is a multiple of 2<sup>-106</sup>, so `w` is zero or at least 2<sup>-106</sup> and its split is exact (`lq64n_w` in `Red.lean`). Estrin's scheme keeps its `3u` with each product rounded before its sum (`lq64_q_real`). The tail is within `u·|V| + 16u·w² + 4u·|lo| + 2^-71·|w| + 2^-185` of `V = w·P(w) + lo` (`lq64n_tail_real` in `Err.lean`); at `x = 1` every step is zero. This leaves both cases within their bounds, `0.99u` and `2u` (`lq64n_gen_real`, `lq64n_one_real`). The other inputs go to `cr`'s shell (`l64Shell`), which scales a subnormal `x` by 2<sup>52</sup> with the offset 1076 in place of 1024 (`l64Pre`); the fast path covers every finite `x > 0`. It is within 2 ulp with no axiom (`lq64nFn_log2` in `Mathri/Log2/F64/P1/NoFma.lean`); the largest error measured is 0.70 ulp, and it takes 17.2 / 3.5 ns (the accurate path alone 113 / 97 ns).

`mathri_log2_p26` and `mathri_log2_p3` have FMA-free programs too (theorems `Mathri.Log2.F64.P26.Gen.p26NoFma` and `P3.Gen.p3NoFma`), with `PnFn`'s test, reduction, tables and coefficients, and the FMA-free `p0` as the fallback. `p26` turns every FMA into a product and a sum, each rounded (`Mathri/Log2/F64/P26/NoFma`):

    w  = z·R[j] - 1,  w2 = w·w,  q = w·C2 + C1
    s  = k·C + T[j],  a = w·C0 + s                     s + w in base e
    p26: w2·q + a

Rounding `z·R[j]` leaves `w` within `3·2^-53` of `z·R[j] - 1`, and off 1 `|log_b x| ≥ 1/386`: the three cases (`lrn_one_real`, `lrn_far_real`, `lrn_k_real` in `Err.lean`, through `lrn_assemble` in `Mathri/Log2/F64/NoFma/PnErr.lean`) are each within `4096u·|log_b x| + 1.51·φ·L·|log_b x|`, and the instance checks `4097u + 1.51·φ·L ≤ 2^26·u` (`lr64nFast_spec` in `Core.lean`): within 2<sup>26</sup> ulp with no axiom (`lr64nFn_log2` in `Mathri/Log2/F64/P26/NoFma.lean`). The largest error measured is 2<sup>25.40</sup> ulp, as with FMA.

`p3` cannot round those products: off 1, `|w|/(L·|log_b x|)` reaches 1.51 and `|T[j]|/|log_b x|` 2.5, so rounding `z·R[j]` or `w·C0` costs as much as an ulp each. Its program (`Mathri/Log2/F64/P3/NoFma/Fn.lean`) splits both as `p1`'s does, and ends in a sum of two parts:

    zh = hi(z, 27),  w = (zh·hi(R, 26) - 1) + (zh·(R - hi(R, 26)) + (z - zh)·R)
    q  = w4·C5 + (w2·(w·C4 + C3) + (w·C2 + C1))        w2 = w·w, w4 = w2·w2
    m  = w2·q,  ch = hi(C0, 27)
    b  = (k + T[j]) + ch·hi(w, 26)                     C = 1; ch·hi(w, 26) exact
    e  = (ch·(w - hi(w, 26)) + (C0 - ch)·w) + m
    p3: b + e

In base `e` (`C0 = 1`) the split moves to `k·C`: `ch = hi(C, 27)`, `b = (k·ch + T[j]) + w` with `k·ch` exact, and `e = k·(C - ch) + m`. As with FMA, only `k·C + T[j]` (exact when `k = 0`), `b` and the last sum round at the size of the result. Estrin's scheme without FMA keeps `3u` (`q5n_real` in `Kernel.lean`). `b + e - m` is within `(1 + u)·Es + u·|w·C0 + k·C + T| + 2^-70·|w| + 2^-75·|k| + 2u·|m| + 4η` of `w·C0 + k·C + T`, `Es` the error of `k·C + T[j]` (`lr3n_tail2`, `lr3n_tailE` in `Err.lean`, `η = 2^-190`), and the three cases are within 2.6u, 6.1u and 6.1u·|log_b x|, all under `7u·|log_b x| + 1.51·φ·L·|log_b x| + 16η` (`lr3_one_real`, `lr3_far_real`, `lr3_k_real`; `lr3nFast_spec` in `Core.lean`, where at `x = 1` every step is zero). That is 7.5 ulp, with no axiom (`lr3nFn_log2` in `Mathri/Log2/F64/P3/NoFma.lean`). The largest error measured is 1.94 ulp (2.39 with FMA).

On an AMD Zen 5 (MinGW gcc 15, `-O2 -march=native`, with `-DMATHRI_NO_FMA` for the FMA-free builds), latency / throughput in ns, the minimum of six alternating runs on a loaded machine (* a row whose runs varied by more than 15%). Without FMA the names ran the FMA-free `mathri_log2_p1` before:

| | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| FMA-free `mathri_log2_p26` | 8.28 / 1.45* | 13.8 / 1.44 | 15.4 / 1.01* | 18.3 / 0.826* |
| FMA-free `mathri_log2_p3` | 12.5 / 3.50 | 16.9 / 2.99 | 20.4 / 1.71* | 22.7 / 1.07 |
| before: FMA-free `mathri_log2_p1` | 14.1 / 4.51 | 21.6 / 4.38 | 24.7 / 2.45* | 25.2 / 1.41 |
| `mathri_log2_p26` with FMA | 7.48 / 1.44* | 12.8 / 1.46 | 14.8 / 0.983* | 17.6 / 0.800* |
| `mathri_log2_p3` with FMA | 9.05 / 1.73 | 14.4 / 1.56 | 16.2 / 1.01* | 19.1 / 0.838* |
| libm `log2` | 40.5 / 31.8 | | | |

Without FMA, `p26` costs about 10% over its FMA program, and has three times the throughput of the FMA-free `p1` in scalar and 1.7 times at x8. `p3` pays twice for its splits in scalar throughput against its FMA program, but still gains 11% in latency and 22–32% in throughput over the FMA-free `p1` at every width, so without FMA the scalar and the SPMD `p3` names run it, and the `p26` names the FMA-free `p26` (`Mathri.Registry.log2`, `ladderNoFma`).

## Correct rounding

With FMA, `mathri_log2_cr` runs the fast path of `log_cr` ([log.md](log.md#the-fast-path-of-cr)) in base 2, theorem `Mathri.Log2.F64.CR.Gen.cr`. The leading coefficient is a double-double `C0h + C0l ≈ 1/log 2`:

    t = v·C0h,  h = s + t,  l = fma(v2, q, fma(v, C0h, s - h) + fma(v, C0l, lo))

with `CH = 1`, `CL = 0` and `cE = 5.875`. `s - h` is exact, so that the first FMA is `(s - h) + t` and the error of `t` in one rounding, far below what counts ([`CR/Tail.lean`](../Mathri/Log/F64/CR/Tail.lean), `lfLQ_spec`). At a power of two `v = 0` and `h` is the exponent. Where the test fails, and off the positive normal numbers, it calls the rest of this section (work version `mathri_log2_cr_base2`). Without FMA the fast path is that of [log.md](log.md#without-fma), with `cE = 6.625`.

That program runs the kernel of [the faithful one](#the-faithful-program) with Ziv's test: with `e = h·2^-63`, if `h + (l - e)` and `h + (l + e)` round to the same binary64, that is `RN(log2 x)` (`Mathri.Sin.c64_ziv`, shared with `sin`). Otherwise it calls the accurate path on the word of `x'`, its sign bit set when `x` was scaled. That path is a straight-line integer program in 256-bit fixed point (`Mathri/Log2/F64/CR/Acc.lean`, `LinAcc.lean`), on the same reduction:

    Z = z·2^53,  P = Z·Rn[j] = z·R[j]·2^96              Rn[j] = R[j]·2^43, exact
    a = |w|·2^128 = |P - 2^96|·2^32,  neg = (w < 0)      exact, a ≤ 2^120
    q = c₁ ∓ a·(c₂ ∓ a·(… ∓ a·c₁₆))                     cᵢ ≈ 2^127/(i·ln 2), every product truncated
    M = 2·a·q ≈ |log2(1 + w)|·2^256
    S1 = (k + 2048)·2^256 + Λ[j] (+ M if w ≥ 0),  S2 = 2049·2^256 (+ M if w < 0)

with `Λ[j] ≈ (1 - log2 R[j])·2^256`, so that `S1 - S2 ≈ log2 x·2^256` within 2<sup>-120</sup>·|log2 x|·2<sup>256</sup> (`l64AccKer_err`); `-` gives the alternating series of `log2(1 + w)` and `+` that of `-log2(1 - |w|)`, all of whose terms have one sign. The output takes `T = |S1 - S2|` and its sign, and rounds `T/2^256` to nearest-even straight into the word of the result with the rounding of `sin` (`Mathri.Sin.c64Bits`, at bit 64 or 32 of `T` depending on `T ≥ 2^256`); `T = 0` (`x = 1`) gives `+0`. Its word program (`gAcc`: reduction, kernel, output) is printed as the cold function `log2_accurate`.

It rests on `Mathri.TMD.log2_tmd` in [`Mathri/Log2/F64/CR/TMD.lean`](../Mathri/Log2/F64/CR/TMD.lean): no finite binary64 `x > 0` has `log2 x` within 2<sup>-114</sup>·|log2 x| of a rounding boundary, unless `log2 x` is itself a binary64 number. CORE-MATH's hard cases of `log2` (`src/binary64/log2/log2.wc`) come no closer than 2<sup>-108.75</sup>·|log2 x|, the axiom keeps five bits of margin, and [`tools/tmd/tmd_log2.c`](../tools/tmd/tmd_log2.c) re-checks the list at every exponent with MPFR, along with 2<sup>21</sup> inputs around 1 and around 2<sup>-1022</sup>.

## Interval version

`mathri_log2_in` (`Mathri/Log2/F64/IN/`, theorem `Mathri.Log2.F64.IN.Gen.certified`) returns an enclosure `[lo, hi]` of log2 x with no finite binary64 strictly inside (`Log2Spec64In`). It first tries the fast path of [log.md](log.md#the-tiers-and-in-on-the-fast-paths-kernel), with FMA or [without](log.md#without-fma); what follows is its slow path (`Mathri.Log2.F64.IN.Inst.full`). That runs the reduction, the kernel and the accurate path of `mathri_log2_cr` without their last rounding: each returns a binary64 `c` and a word `e` whose sign is that of log2 x - `c`, and the ends are `endsSF(c, e)` (`Mathri/F64/EndsS.lean`), the signed form of `exp2_in`'s `endsF`: `[c, c]` for `e = 0`, otherwise `c` and its neighbour on the side of `e`, stepping the word of a negative `c` the other way.

    x' a power of two (no fraction bits)  → c = (E + 1) - a = log2 x, e = 0     every step exact
    y = h + l;  d = (h - y) + l                        h - y exact (Sterbenz), d = RN(h + l - y)
    |d| > |y|·2^-62                       → endsSF(y, d)
    else the accurate path, truncated: c = RZ(log2 x), e = bits(c)

The exact results are those at the powers of two (`l64Pow2_spec`); every other input is no power of two (`l64_notPow2`), and there log2 x is no binary64. The fast test needs no axiom: past it, log2 x is nearer to `h + l` than `y` is, so no binary64 lies between `y` and log2 x (`l64InFast_encl`). The accurate path computes the same `T = |S1 - S2|` as `cr`'s but truncates `T/2^256` toward zero where `cr` rounds to nearest (`c64BitsZ`, `l64OutZ` in `AccOut.lean`), so that log2 x - `c` has the sign of `c` and the word of `c` is its sign word; its word program is printed as the cold function `log2_accurate_in`. The truncation is `RZ(log2 x)` when no binary64 lies within 2<sup>-114</sup>·|log2 x| of log2 x.

That is `Mathri.TMD.log2_in_tmd` in [`Mathri/Log2/F64/IN/TMD.lean`](../Mathri/Log2/F64/IN/TMD.lean): `log2_tmd` with binary64 numbers in place of midpoints, off the powers of two. CORE-MATH's list holds the cases of every rounding mode; the closest is `0x0.585557dd6216dp-1022`, at 2<sup>-109.37</sup>·|log2 x|, and `tools/tmd/tmd_log2.c in` re-checks the list at every exponent.

Without FMA, the slow path runs the kernel with Dekker's products, as that of `mathri_log2_cr` does, with the same test and bound.

## Directed rounding modes

With FMA, `mathri_log2_cr` first runs [the fast path](log.md#the-fast-path-of-cr) in the caller's mode ([`Mathri/Log/F64/AnyMode/CrQuick.lean`](../Mathri/Log/F64/AnyMode/CrQuick.lean), `Mathri.Log.lcrQF_spec`, [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)): with a wider error interval, whose bounds count every operation as directed, it returns the rounded value or NaN, on fewer than 0.1% of the inputs but for those closest to 1. A power of two gives its exponent. What follows is about those.

Without FMA, `log2` runs the programs of the caller's mode of [`log`](log.md#directed-rounding-modes) in base 2: faithful `pN`, a first test for `cr`, and `_in`.

With FMA, every `pN` of `log2` runs [the program of the caller's mode of `log`](log.md#directed-rounding-modes) in base 2, where `s = kk + Lh[j]` and `lo = Ll[j]` take no product ([`CR/Base2.lean`](../Mathri/Log/F64/CR/Base2.lean)). A subnormal `x` goes to the program that `mathri_log2_p0` ran before on every input ([`Mathri/Log2/F64/AnyMode/`](../Mathri/Log2/F64/AnyMode/), `Mathri.Log2.l2mFn_spec`), now a cold function. It is `p0`'s slow path, shell and tables included, with every operation rounding in the caller's mode and the final `h + l` replaced by a correction (`Mathri.F64.fixDD`):

    y = h + l;  e = (h - y) + l;  result y + (e + e)

In a directed mode the reduction (`x·2^52`, `k - a`, `s0 = k + Lh`), both TwoProds (`Mathri.F64.twoProdM`), `wh = z·R - 1` and the first step of Fast2Sum, `s0 - RM(s0 + th)` (`Mathri.F64.f2s_first_onGrid`), stay exact; the last needs `|th| ≤ |s0|` or `s0 = 0`, which the kernel checks on the tables (`l2mLhOK`: every `Lh` is `0` or at least `0.006`, and `|th| ≤ 0.0057`). The other roundings at most double their error: `h + l` is within `(1.1·9·2^-58 + 2^-80)·|log2 x|` of `log2 x` (`l2mMainB_spec`), below the `2^-54 - 2^-60` under which `y + 2·RM(V - y)` is faithful in a directed mode (`Mathri.F64.fixR_faithful`).

In round-down, round-up and round-toward-zero, `mathri_log2_cr` and its SPMD versions return the end of `mathri_log2_in` that the mode selects (`Mathri.Dir64.isRound`, entry `log2` of `Mathri.Registry.dirs64`); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h), and without FMA they take the FMA-free interval version, in the caller's mode. The round-to-nearest path is unchanged. The theorem covers every finite `x > 0`: `mathri_log2_in` promises a strict enclosure (`Log2Spec64In`, `Mathri.F64.EnclX`). At the powers of two log2 x is an integer, and the program returns `[log2 x, log2 x]` (`l64Pow2_spec`); elsewhere `Mathri.Log2.log2_strict` ([`Mathri/Log2/F64/IN/Strict.lean`](../Mathri/Log2/F64/IN/Strict.lean)) makes the enclosure strict: the axiom `log2_in_tmd` keeps every binary64 away from log2 x, and |log2 x| ≥ |log x| ≥ 2<sup>-54</sup> (`Mathri.Log.abs_log_ge`).

`tools/check_c64.py` tests them in each mode against MPFR on random inputs and on CORE-MATH's hard cases with their neighbours (`tests/random_log2_64.c`), the SPMD versions against the scalar function (`tests/driver.c modes`), and the flags on sampled inputs.

On an AMD Ryzen 7 9700X (Zen 5, `-O2 -march=native`), with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, the scalar throughput in ns, the minimum of two alternating runs (on a busy machine: cells vary by up to 30%): `mathri_log2_cr` 7.4 in RN, 37–38 in RD, RU, RZ; `mathri_log2_in` 12.5 in RN, 25–30 in the others. That is about the cost of `mathri_log2_in` in the same mode, which pays the mode switch, plus `cr`'s own program.
