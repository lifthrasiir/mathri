# `mathri_atan2f_*`: binary32 two-argument arctangent

## Timings

On an Apple M4, `|x|, |y| ≤ 1`, measured as in the [README](../README.md#functions) with the latency chained through `y`: latency is ns per call with each input depending on the previous result, throughput ns per element. The division `a / b` is on that chain, and the core is the binary64 one of `atanf`.

| Function | Latency / throughput (ns) |
|---|---|
| libm `atan2f` | 16.2 / 5.5 |
| `mathri_atan2f_cr` | 27.7 / 7.3 |
| `mathri_atan2f_cr_x4` | 27.2 / 3.2 |
| `mathri_atan2f_cr_x8` | 38.2 / 3.1 |
| `mathri_atan2f_cr_x16` | 51.0 / 2.9 |
| `mathri_atan2f_p0` | 26.3 / 6.9 |
| `mathri_atan2f_p0_x4` | 26.1 / 2.9 |
| `mathri_atan2f_p0_x8` | 35.0 / 2.8 |
| `mathri_atan2f_p0_x16` | 49.5 / 2.8 |

## Programs

`atan2f(y, x)` (`Mathri/Atan2/F32/Fn.lean`) works on the magnitude and puts the sign of `y` back at the end, as a xor on the word. With `a`, `b` the smaller and the larger of `|x|` and `|y|` (compared as words, `inv` when `|y| > |x|`), converted to binary64:

    q0 = a / b                       in binary64, within 2^-53 relatively of Q = a/b
    x > 0, |y| ≤ |x|, q0 < 2^-26  →  RN32(pred64(q0))
    otherwise                     →  q = q0 (0 below 2^-60), K = K(q),
                                     r = K, π/2 - K (x > 0) or π - K, π/2 + K (x < 0), by inv
                                     then the tail on r

`K(q) ≈ arctan q` is the binary64 core of [`atanf`](atanf.md) (`Mathri.Atan.atKF`), within `7·2^-53·arctan q` of it, and `r` is within `12·2^-53·G` of the magnitude `G` of the result (`a2fBody_cases` in `Mathri/Atan2/F32/Kernel.lean`). The `_p0` tail rounds `r` to binary32, which is faithful with no axiom (`Mathri/Atan2/F32/Spec.lean`).

The tiny branch is exact reasoning, not an error bound (`Mathri/Atan2/F32/Tiny.lean`). There `arctan Q` is `Q` less less than `Q³/3`, below `Q` by at most `2^-52·Q`. A quotient of two binary32 values is never a binary32 midpoint (its odd part would need 25 bits), and its distance from one is at least `min(Q, 2^(c-1))/2^24` relative, a multiple of the quotient's grid. So `arctan Q` and `Q` round the same way, and so does the binary64 just below `q0`, which lies in `[Q(1 - 2^-50), Q)`. The branch costs one subtraction on the word.

Below `2^-60` the core is skipped (the clamp): `K = 0`, `r` is `RN64(π/2)` or `RN64(π)`, and `arctan Q < 2^-60` keeps it within the same bound (`clamp_C`).

The special values follow C99 Annex F (`Mathri.Atan2.Atan2Ends32` in `Mathri/Atan2/Spec.lean`): NaN in gives NaN; `atan2(±0, x)` is `±0` for `x` with a clear sign bit (`+0` included) and `±RN(π)` otherwise; `atan2(±y, ±0)` is `±RN(π/2)`; `atan2(±∞, x)` is `±RN(π/2)`, `±RN(π/4)` or `±RN(3π/4)`; `atan2(±y, ±∞)` is `±0` or `±RN(π)`. Apple's libm returns `RD(π)` for `atan2f(±0, -x)`; glibc and CORE-MATH return `RN(π)`, as here.

The programs use no FMA, so each is its own FMA-free program and gives the same bits on every target.

## Correct rounding

`mathri_atan2f_cr` runs Ziv's test on `r` (`Mathri/Atan2/F32/CR/Fn.lean`, `Ziv.lean`): with `lo = RN32(r·(1 - 2^-47))` and `hi = RN32(r·(1 + 2^-47))`, the products rounded to binary64 lie below and above `G`, so `lo = hi` is `RN32(G)`. Otherwise it calls the cold function `atan2f_accurate(a, b, x < 0, inv)`, a straight-line program on 64-bit words (`Mathri/Atan2/F32/CR/Lin.lean`) that reuses the accurate path of the binary64 [`atan`](atan.md):

    X = M_b·2^138,  Y = M_a·2^(E_a + 1023 - E_b - 885)      Y/X = a/b exactly (a/b ≥ 2^-61)
    θ = arc_theta(X, Y)                                      within 2^-139·arctan(a/b)·F + 8, F = 2^190
    V = θ, PI2 - θ, PI2 + θ or 2·PI2 - θ                     within 2^-130·G·F of G·F
    RN32(V/F)                                                 from the top bits of V (arcOut32)

The clamp never reaches it: the instance decides that Ziv's test passes on `RN64(π/2)` and `RN64(π)` (`clamp_ziv` in `Mathri/Atan2/F32/Inst.lean`), and the tiny branch keeps `a/b ≥ 2^-26` for the first octant, where `θ`'s absolute error `8` needs `arctan(a/b) ≥ 2^-28`.

The axiom `Mathri.TMD.atan2f_tmd` in [`Mathri/Atan2/F32/CR/TMD.lean`](../Mathri/Atan2/F32/CR/TMD.lean) says that outside the tiny range, `atan2(y, x)` rounds as everything within `2^-90·|atan2(y, x)|` of it. The `2^64` pairs cannot be enumerated; [`tools/tmd_atan2f.c`](../tools/tmd_atan2f.c) enumerates the `2^30` rounding boundaries instead. Up to a power of two, `|y/x| = Y/X` with `2^23 ≤ Y, X < 2^24`, and a ratio whose arctangent comes within `2^-80·m` of a boundary `m` is within `2^-51.5 < 1/(2X²)` of `tan m` (scaled to `[1/2, 2)`), so by Legendre's theorem it is a convergent of the continued fraction of `tan m`. The tool checks every such convergent with MPFR (about 6.8·10<sup>9</sup> of them, 2 hours on 10 cores of an Apple M4) and finds two ratios within `2^-80·m`, both at `2^-89.15·m`: `y/x` near `1.5·2^-22`, where `z - z³/3` comes close to a midpoint. They are among the worst cases CORE-MATH lists in `src/binary32/atan2/atan2f.wc`, and `mathri_atan2f_cr` matches MPFR on all 4781 pairs of that list, in all four quadrants.

The test (`tests/random_atan2f.c`) checks both functions against MPFR, bit for bit for `_cr`, on random pairs, every quadrant, the tiny range and the clamp, subnormals, the special words, and pairs built from the convergents of `tan m` for random boundaries `m`, which fail Ziv's test and run the accurate path.
