# `mathri_log2_*`: binary64 base-2 logarithm

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `log2` | 12.0 / 4.0 |
| `mathri_log2_cr` | 21.4 / 5.0 |
| `mathri_log2_cr_x2` | 23.5 / 3.6 |
| `mathri_log2_cr_x4` | 29.9 / 3.8 |
| `mathri_log2_cr_x8` | 34.6 / 3.2 |
| `mathri_log2_p0` | 14.3 / 3.2 |
| `mathri_log2_p0_x2` | 15.1 / 1.9 |
| `mathri_log2_p0_x4` | 21.8 / 2.0 |
| `mathri_log2_p0_x8` | 24.3 / 1.8 |

## Programs

Both functions share one reduction and its tables (`Mathri/Log2/F64/Fn.lean`); `mathri_log2_cr`'s fast path then evaluates a long polynomial in double-double, `mathri_log2_p0` a short one. A subnormal `x` is first scaled by 2<sup>52</sup>, exactly; then, on the positive normal `x' = 2^k·z`:

    u  = bits(x') + (2^62 - OFF)                 OFF = 0x3fe66aaaaaaaaaab, the word of ≈ 0.7
    k  = (u >> 52) - 1024,  j = (u >> 45) mod 128
    z  = value of bits(x') - (k + 1024)·2^52 + 2^62          z ∈ [0.7, 1.4)
    zr = z·R[j],  zl = fma(z, R[j], -zr),  wh = zr - 1       w = wh + zl = z·R[j] - 1 exactly
    s0 = k + Lh[j]                                            exact
    P1 = C1 + C2·w + w²·(C3 + … + C9·w^6)                     ≈ log2(1 + w)/w, C1 and C2 double-doubles
    th + tl ≈ w·P1                                            th = wh·p1h, its low part by an FMA
    h  = s0 + th,  l = ((s0 - h) + th + tl) + Ll[j]           Fast2Sum

The reduction is the one of `log2f` (`Mathri/Log2/Red.lean`): the 128 intervals of `z` are the binary64 words `OFF + j·2^45`, so `k`, `j` and `z` come off the word with integer operations only. `R[j]` is a multiple of 2<sup>-28</sup> near the reciprocal of the interval's midpoint, which makes `w` exact with one FMA; `Lh[j]` is a multiple of 2<sup>-42</sup> and `Lh[j] + Ll[j]` is within 2<sup>-96</sup> of `-log2 R[j]`, so `k + Lh[j]` is exact. The interval containing 1 has `R = 1` and `Lh = Ll = 0`, and there `h + l` is the polynomial alone: near `x = 1` the error stays relative to `log2 x`. `C1h + C1l` and `C2h + C2l` are double-doubles of `1/ln 2` and `-1/(2 ln 2)`, the other `Cᵢ` the binary64 values nearest to (-1)<sup>i+1</sup>/(i·ln 2).

[`tools/synth_log2.py`](../tools/synth_log2.py) writes the data to `Mathri/Log2/F64/Data.lean`, and the kernel checks them (`L64Inst`, with the table obligations shared with `log2f` in `Mathri/Log2/Table.lean`): every table entry against a series enclosure of `log`, the coefficients by a rational bound over the 128-bit enclosure of ln 2. The proof of the reduction takes the body after the table reads as a parameter (`l64KerB_spec` in `Mathri/Log2/F64/Spec.lean`): a body within `c·|w| + …` of `s0 + Ll[j] + log2(z·R[j])` gives `h + l` within `(1.1·c + 2^-80)·|log2 x|` of `log2 x`. For the body above, `h + l` is within 37·2<sup>-69</sup>·|log2 x| of `log2 x`, with `|l| ≤ 2^-12·|log2 x|` (`l64Main_spec`). A binary64 `x ≠ 1` has `|log2 x| ≥ 2^-54`, and at `x = 1` both `h` and `l` are 0.

The other inputs are fixed: `±0` give `-∞`, `x < 0` and `-∞` give NaN, `+∞` gives `+∞`, NaN gives NaN. All the range tests compare words.

### The faithful program

A faithful result only needs `h + l` within 2<sup>-54</sup>·|log2 x|. `mathri_log2_p0` (`Mathri/Log2/F64/P0`) keeps the reduction and the tables, and drops the double-double `P1`:

    th + t1 = wh·C1h                                  t1 = fma(wh, C1h, -th), exact
    q  = fma(w2, fma(w2, fma(wh, C7, C6), fma(wh, C5, C4)), fma(wh, C3, C2h))       w2 = wh·wh
    lo = fma(wh, C1l, zl·C1h) + (wh·(wh + 2zl))·q
    h  = s0 + th,  l = (((s0 - h) + th + t1) + lo) + Ll[j]
    p0:  h + l

The coefficients are the first seven of the fast path, without `C2l`; `q` (Estrin's scheme) runs beside the sum `h`. `l64PolyOK7` checks that `w·(C1 + w·(C2h + w·(C3 + …)))` is within 3·2<sup>-57</sup>·|w| of `log2(1 + w)` (`l64Approx7`), and the body's error, with every rounding, is within 2<sup>-55</sup>·|w| (`l64p_err`, `l64pBody_ok`): the terms not computed (`zl·C1l`, `zl²·…`) and the error of `q` are multiplied by `zl` or `w²`. So `h + l` is within 1.1·2<sup>-55</sup>·|log2 x|, and `mathri_log2_p0` is faithful with no axiom (`l64pFn_faithful`). The largest error measured is 0.503 ulp.

Both functions need an FMA (`zl` and the exact products); there is no FMA-free variant yet.

## Correct rounding

`mathri_log2_cr` runs the fast path with Ziv's test: with `e = h·2^-63`, if `h + (l - e)` and `h + (l + e)` round to the same binary64, that is `RN(log2 x)` (`Mathri.Sin.c64_ziv`, shared with `sin`). Otherwise it calls the accurate path on the word of `x'`, its sign bit set when `x` was scaled. That path is a straight-line integer program in 256-bit fixed point (`Mathri/Log2/F64/CR/Acc.lean`, `LinAcc.lean`), on the same reduction:

    Z = z·2^53,  P = Z·Rn[j] = z·R[j]·2^96              Rn[j] = R[j]·2^43, exact
    a = |w|·2^128 = |P - 2^96|·2^32,  neg = (w < 0)      exact, a ≤ 2^120
    q = c₁ ∓ a·(c₂ ∓ a·(… ∓ a·c₁₆))                     cᵢ ≈ 2^127/(i·ln 2), every product truncated
    M = 2·a·q ≈ |log2(1 + w)|·2^256
    S1 = (k + 2048)·2^256 + Λ[j] (+ M if w ≥ 0),  S2 = 2049·2^256 (+ M if w < 0)

with `Λ[j] ≈ (1 - log2 R[j])·2^256`, so that `S1 - S2 ≈ log2 x·2^256` within 2<sup>-120</sup>·|log2 x|·2<sup>256</sup> (`l64AccKer_err`); `-` gives the alternating series of `log2(1 + w)` and `+` that of `-log2(1 - |w|)`, all of whose terms have one sign. The output takes `T = |S1 - S2|` and its sign, and rounds `T/2^256` to nearest-even straight into the word of the result with the rounding of `sin` (`Mathri.Sin.c64Bits`, at bit 64 or 32 of `T` depending on `T ≥ 2^256`); `T = 0` (`x = 1`) gives `+0`. Its word program (`gAcc`: reduction, kernel, output) is printed as the cold function `log2_accurate`.

It rests on `Mathri.TMD.log2_tmd` in [`Mathri/Log2/F64/CR/TMD.lean`](../Mathri/Log2/F64/CR/TMD.lean): no finite binary64 `x > 0` has `log2 x` within 2<sup>-114</sup>·|log2 x| of a rounding boundary, unless `log2 x` is itself a binary64 number. CORE-MATH's hard cases of `log2` (`src/binary64/log2/log2.wc`) come no closer than 2<sup>-108.75</sup>·|log2 x|, the axiom keeps five bits of margin, and [`tools/tmd_log2.c`](../tools/tmd_log2.c) re-checks the list at every exponent with MPFR, along with 2<sup>21</sup> inputs around 1 and around 2<sup>-1022</sup>.
