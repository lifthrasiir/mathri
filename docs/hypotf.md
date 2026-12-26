# `mathri_hypotf_*`: binary32 Euclidean norm

`hypotf(x, y)` is `√(x² + y²)`, without overflow or underflow in between. The promise (`Mathri/Hypot/Spec.lean`): for finite `x` and `y`, `mathri_hypotf_cr` returns `RN(√(x² + y²))`, which is `+∞` from the overflow threshold `2^128 - 2^103` up; `mathri_hypotf_pN` returns a finite value within 2<sup>N</sup> ulp of the norm, or `+∞` where a value within that bound lies past the largest finite value. An infinity gives `+∞` even with a NaN, otherwise a NaN gives NaN, and two zeros give `+0`. `mathri_hypotf_in` returns a strict enclosure `[lo, hi]` of the norm (`HypotSpec32In`, `Mathri.F32.EnclX`): `lo = RD(h)` and `hi = RU(h)`, so `lo = hi` exactly when the norm is a binary32, and `[0x1.fffffep127, +∞]` above the largest finite value; the special cases give `[+∞, +∞]`, `[NaN, NaN]` and `[+0, +0]`.

## Timings

On an Apple M4, measured as in [timings.md](timings.md) with the latency chained through `x`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `hypotf` | [-1, 1]² | 30.3 / 3.0 | 30.3 / 3.0 | 30.3 / 3.0 | 30.3 / 3.0 |
| | All (log-uniform) | 30.3 / 3.0 | 30.3 / 3.0 | 30.3 / 3.0 | 30.3 / 3.0 |
| glibc `hypotf` | [-1, 1]² | 28.0 / 4.2 | 28.0 / 4.2 | 28.0 / 4.2 | 28.0 / 4.2 |
| | All (log-uniform) | 28.0 / 4.3 | 27.7 / 4.3 | 28.0 / 4.3 | 27.9 / 4.3 |
| musl `hypotf` | [-1, 1]² | 59.3 / 8.4 | 59.2 / 8.4 | 59.2 / 8.4 | 59.2 / 8.4 |
| | All (log-uniform) | 33.6 / 13.7 | 33.6 / 13.8 | 33.6 / 13.7 | 33.6 / 13.6 |
| LLVM-libc `hypotf` | [-1, 1]² | 31.0 / 4.0 | 31.0 / 4.0 | 31.0 / 4.0 | 31.0 / 4.0 |
| | All (log-uniform) | 46.6 / 16.8 | 46.3 / 16.6 | 31.0 / 4.0 | 46.4 / 16.5 |
| CORE-MATH `hypotf` | [-1, 1]² | 35.3 / 5.0 | 35.4 / 5.0 | 35.3 / 5.0 | 35.3 / 5.0 |
| | All (log-uniform) | 18.0 / 8.8 | 17.9 / 8.7 | 17.9 / 8.7 | 17.9 / 8.8 |
| `mathri_hypotf_cr` | [-1, 1]² | 28.0 / 4.0<br>(32.2 / 5.0) | 80.0 / 28.0<br>(80.0 / 28.0) | 79.8 / 28.0<br>(80.0 / 28.1) | 83.9 / 29.0<br>(83.9 / 29.0) |
| | All (log-uniform) | 28.0 / 4.0<br>(32.1 / 5.0) | 80.2 / 28.0<br>(80.0 / 28.0) | 79.8 / 28.0<br>(80.0 / 28.0) | 83.9 / 29.0<br>(83.8 / 29.0) |
| `mathri_hypotf_cr_x4` | [-1, 1]² | 41.2 / 3.1<br>(43.6 / 2.9) | 73.7 / 5.4<br>(71.5 / 5.1) | 76.9 / 5.4<br>(73.4 / 5.1) | 80.8 / 6.1<br>(77.4 / 5.6) |
| | All (log-uniform) | 41.2 / 3.1<br>(43.6 / 2.9) | 73.6 / 5.4<br>(71.6 / 5.1) | 76.9 / 5.4<br>(73.2 / 5.1) | 83.6 / 6.1<br>(77.2 / 5.6) |
| `mathri_hypotf_cr_x8` | [-1, 1]² | 66.1 / 3.2<br>(65.6 / 3.1) | 123 / 7.8<br>(124 / 7.6) | 126 / 7.9<br>(126 / 7.8) | 131 / 8.2<br>(132 / 8.2) |
| | All (log-uniform) | 65.8 / 3.2<br>(65.6 / 3.1) | 123 / 7.8<br>(124 / 7.6) | 126 / 7.9<br>(126 / 7.8) | 131 / 8.2<br>(132 / 8.2) |
| `mathri_hypotf_cr_x16` | [-1, 1]² | 80.2 / 4.3<br>(78.7 / 3.7) | 135 / 6.5<br>(135 / 6.6) | 138 / 6.6<br>(139 / 6.7) | 145 / 6.9<br>(148 / 7.0) |
| | All (log-uniform) | 80.3 / 4.3<br>(78.5 / 3.7) | 135 / 6.5<br>(134 / 6.6) | 138 / 6.6<br>(139 / 6.7) | 146 / 7.0<br>(148 / 7.1) |
| `mathri_hypotf_p1_x4` | [-1, 1]² | 35.1 / 1.7<br>(35.1 / 1.7) | 128 / 31.8<br>(128 / 31.8) | 128 / 31.8<br>(128 / 31.8) | 128 / 31.8<br>(128 / 31.8) |
| | All (log-uniform) | 35.4 / 1.8<br>(35.4 / 1.8) | 128 / 31.9<br>(128 / 31.9) | 128 / 31.8<br>(128 / 31.8) | 128 / 31.8<br>(128 / 31.8) |
| `mathri_hypotf_p1_x8` | [-1, 1]² | 57.5 / 1.9<br>(57.4 / 1.9) | 161 / 18.5<br>(161 / 18.5) | 161 / 18.5<br>(161 / 18.5) | 161 / 18.5<br>(161 / 18.5) |
| | All (log-uniform) | 57.6 / 1.9<br>(57.5 / 1.9) | 162 / 18.6<br>(162 / 18.6) | 162 / 18.6<br>(162 / 18.6) | 162 / 18.6<br>(162 / 18.6) |
| `mathri_hypotf_p1_x16` | [-1, 1]² | 61.7 / 1.9<br>(61.5 / 2.0) | 207 / 12.1<br>(206 / 12.1) | 204 / 11.9<br>(206 / 12.1) | 207 / 12.1<br>(207 / 12.1) |
| | All (log-uniform) | 63.1 / 2.1<br>(62.9 / 2.0) | 207 / 11.9<br>(208 / 12.2) | 208 / 12.2<br>(208 / 12.2) | 207 / 12.2<br>(208 / 12.2) |
| `mathri_hypotf_p20` | [-1, 1]² | 26.4 / 5.0<br>(27.2 / 5.0) | 111 / 110<br>(110 / 109) | 111 / 110<br>(110 / 109) | 111 / 110<br>(110 / 109) |
| | All (log-uniform) | 26.4 / 5.0<br>(27.2 / 5.0) | 111 / 110<br>(110 / 109) | 111 / 110<br>(110 / 109) | 110 / 110<br>(110 / 109) |
| `mathri_hypotf_p20_x4` | [-1, 1]² | 21.1 / 1.3<br>(21.2 / 1.3) | 104 / 25.8<br>(103 / 25.8) | 104 / 25.8<br>(104 / 25.8) | 104 / 25.8<br>(104 / 25.8) |
| | All (log-uniform) | 21.1 / 1.3<br>(21.1 / 1.3) | 104 / 25.8<br>(104 / 25.8) | 104 / 25.8<br>(104 / 25.8) | 104 / 25.8<br>(104 / 25.8) |
| `mathri_hypotf_p20_x8` | [-1, 1]² | 42.3 / 1.4<br>(42.3 / 1.4) | 139 / 15.4<br>(139 / 15.4) | 138 / 15.4<br>(139 / 15.4) | 138 / 15.4<br>(138 / 15.4) |
| | All (log-uniform) | 42.3 / 1.4<br>(42.3 / 1.4) | 138 / 15.4<br>(138 / 15.4) | 139 / 15.4<br>(139 / 15.4) | 138 / 15.4<br>(138 / 15.4) |
| `mathri_hypotf_p20_x16` | [-1, 1]² | 44.6 / 1.8<br>(44.5 / 1.8) | 156 / 9.4<br>(157 / 9.4) | 157 / 9.4<br>(157 / 9.4) | 157 / 9.4<br>(157 / 9.4) |
| | All (log-uniform) | 44.4 / 1.8<br>(44.5 / 1.8) | 156 / 9.4<br>(157 / 9.4) | 156 / 9.4<br>(156 / 9.4) | 157 / 9.4<br>(157 / 9.5) |
| `mathri_hypotf_in` | [-1, 1]² | 51.1 / 8.4<br>(58.4 / 7.0) | 58.4 / 7.6<br>(58.4 / 7.0) | 58.4 / 7.6<br>(58.3 / 7.0) | 58.4 / 7.6<br>(58.4 / 7.0) |
| | All (log-uniform) | 51.1 / 8.4<br>(58.4 / 7.0) | 58.4 / 7.6<br>(58.4 / 7.0) | 58.4 / 7.6<br>(58.4 / 7.0) | 58.4 / 7.6<br>(58.4 / 7.0) |
| `mathri_hypotf_in_x4` | [-1, 1]² | 46.3 / 4.6<br>(59.9 / 4.9) | 60.5 / 5.2<br>(59.9 / 4.9) | 60.5 / 5.2<br>(60.0 / 4.9) | 60.4 / 5.2<br>(59.9 / 4.9) |
| | All (log-uniform) | 46.3 / 4.6<br>(59.9 / 4.9) | 60.5 / 5.2<br>(59.9 / 4.9) | 60.4 / 5.2<br>(59.8 / 4.9) | 60.4 / 5.2<br>(59.9 / 4.9) |
| `mathri_hypotf_in_x8` | [-1, 1]² | 68.4 / 4.4<br>(83.9 / 4.9) | 84.2 / 5.0<br>(84.0 / 4.9) | 84.2 / 5.0<br>(83.8 / 4.9) | 84.2 / 5.0<br>(84.0 / 4.9) |
| | All (log-uniform) | 68.4 / 4.4<br>(83.9 / 4.9) | 84.2 / 5.0<br>(83.9 / 4.9) | 84.2 / 5.0<br>(83.8 / 4.9) | 84.1 / 5.0<br>(84.0 / 4.9) |
| `mathri_hypotf_in_x16` | [-1, 1]² | 78.0 / 4.0<br>(94.2 / 4.7) | 92.8 / 4.7<br>(93.5 / 4.8) | 92.8 / 4.7<br>(93.6 / 4.8) | 92.8 / 4.7<br>(93.6 / 4.8) |
| | All (log-uniform) | 78.3 / 4.1<br>(94.4 / 4.7) | 92.5 / 4.7<br>(93.7 / 4.7) | 92.5 / 4.7<br>(93.4 / 4.7) | 92.8 / 4.7<br>(93.4 / 4.7) |

The latency of `_in` is chained through `lo`, and its throughput includes storing both ends.

### On a cloud x86 machine

The present `mathri_hypotf_cr` with FMA beside the program before it (`mathri_hypotf_cr_sq`), in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` on the same inputs, `-O3 -march=native`, the minimum of six runs, which on this machine differ by up to 1.6 times in latency and 3 times in throughput, so small differences mean nothing.

| Function | GCC 13.3 | Clang 18.1 |
|---|---|---|
| CORE-MATH `hypotf` | 12.8 / 3.48 | 16.6 / 6.33 |
| `mathri_hypotf_cr_sq` | 12.4 / 3.12 | 13.3 / 2.57 |
| `mathri_hypotf_cr` | 10.1 / 2.62 | 12.2 / 2.28 |
| `mathri_hypotf_cr_sq_x4` | 15.5 / 1.71 | 17.1 / 1.05 |
| `mathri_hypotf_cr_x4` | 12.5 / 1.31 | 13.8 / 1.12 |
| `mathri_hypotf_cr_sq_x8` | 18.9 / 1.27 | 24.8 / 1.06 |
| `mathri_hypotf_cr_x8` | 16.4 / 0.94 | 21.0 / 1.11 |
| `mathri_hypotf_cr_sq_x16` | 28.5 / 1.03 | 34.2 / 1.06 |
| `mathri_hypotf_cr_x16` | 25.3 / 0.97 | 30.2 / 1.05 |

### The tiers and `_in` on a cloud x86 machine

The present programs beside those they replaced under the same names, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput, before → now: a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), `-O3 -march=native`, a loop like that of `tools/bench_table.sh` over `0 ≤ x, y ≤ 1`, the minimum of eight runs or more. Compare them with each other only.

| Function | Program before | GCC 13.3 | Clang 18.1 |
|---|---|---|---|
| `mathri_hypotf_p1_x4` | `_cr` | 10.8 / 0.82 → 11.4 / 0.87 | 10.8 / 0.83 → 7.95 / 0.66 |
| `mathri_hypotf_p1_x8` | `_cr` | 15.6 / 0.87 → 8.73 / 0.42 | 15.7 / 0.87 → 8.00 / 0.36 |
| `mathri_hypotf_p1_x16` | `_cr` | 22.5 / 0.83 → 12.2 / 0.30 | 22.5 / 0.83 → 11.6 / 0.27 |
| `mathri_hypotf_p20` | `_p20` in binary64 | 9.34 / 2.30 → 6.83 / 1.91 | 8.78 / 2.33 → 6.62 / 1.84 |
| `mathri_hypotf_p20_x4` | `_p20` in binary64 | 9.03 / 0.76 → 7.72 / 0.63 | 8.33 / 0.71 → 4.38 / 0.52 |
| `mathri_hypotf_p20_x8` | `_p20` in binary64 | 10.0 / 0.44 → 5.29 / 0.29 | 9.80 / 0.49 → 4.28 / 0.27 |
| `mathri_hypotf_p20_x16` | `_p20` in binary64 | 11.5 / 0.35 → 6.38 / 0.22 | 11.0 / 0.34 → 5.41 / 0.20 |
| `mathri_hypotf_in` | the exact test | 19.0 / 5.88 → 14.8 / 5.03 | 21.0 / 6.45 → 16.5 / 5.62 |
| `mathri_hypotf_in_x4` | the exact test | 18.1 / 1.89 → 17.2 / 1.88 | 20.0 / 1.66 → 15.7 / 1.42 |
| `mathri_hypotf_in_x8` | the exact test | 25.6 / 1.03 → 22.2 / 1.09 | 28.1 / 1.05 → 23.3 / 0.96 |
| `mathri_hypotf_in_x16` | the exact test | 35.8 / 1.09 → 28.0 / 0.86 | 39.2 / 1.15 → 30.4 / 0.91 |

## Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_hypotf_cr` and its SPMD versions return the end of `mathri_hypotf_in` that the mode selects (`Mathri.Dir32Of2.isRound`, `hypotf` in `Mathri.Registry.dirs32Of2`); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/prelude.h). As `mathri_hypotf_in` keeps its promise in every mode, the wrapper runs it in the caller's mode, with no write of the mode (`MATHRI_RM_DIRA2`, `MATHRI_RM_DIRVA2` in c/prelude.h): only the exception flags are saved and set back around it.

## Programs

Four programs (`Mathri.Registry.hypotf`):

| Names | Program | Theorem |
|---|---|---|
| `_cr`, `_p0` | `mathri_hypotf_cr` | `Mathri.Hypot.F32.hfFastFn_spec`; without FMA `Mathri.Hypot.F32.hypotfCR_spec` |
| `_p1` … `_p19` | `mathri_hypotf_cr`; SPMD `mathri_hypotf_p1` | `Mathri.Hypot.F32.p1Fn_spec` |
| `_p20` … `_p22` | `mathri_hypotf_p20` | `Mathri.Hypot.F32.hypotfP20_spec` |
| `_p20` … `_p22`, SPMD on x86 without FMA | `mathri_hypotf_p20_d` | `Mathri.Hypot.F32.P20.D.hypotfP20_spec` |

`mathri_hypotf_cr` has a variant with FMA (below) and one without, which give the same bits; the others use no FMA.

`mathri_hypotf_cr` and the two `p20` share one shell (`hShell` in `Mathri/Hypot/F32/Fn.lean`), which sends the finite pairs to a kernel and decides the rest from the words:

    wx = bits(x) & 0x7fffffff, wy = bits(y) & 0x7fffffff
    x, y finite         → the kernel (wx + 2^23 and wy + 2^23 both below 2^31)
    x = ±∞ or y = ±∞    → +∞
    otherwise           → NaN

### Correctly rounded

With FMA, `mathri_hypotf_cr` (`Mathri/Hypot/F32/CR/Fast.lean`) is the kernel below without its shell and its absolute values:

    s = X·X + RN(Y·Y)                one FMA, X = x and Y = y in binary64
    r = √s, t = bits(r)
    r < 2^-126 or r ≥ 2^128 - 2^103, or NaN      → the program without FMA, whole and called cold
    t mod 2^29 ∈ 2^28 + [-2, 2]                  → the cold path `hkSlow` below
    otherwise                                    → RN32(r)

`Y²` is exact, so the FMA rounds `X² + Y²` once, as `P + Q` does, and `r` is the same binary64. One comparison of words on `r` replaces the tests on the arguments: an infinity or a NaN among them makes `r` one too. So the program returns the same bits as the one without FMA on every pair (`hfFast_eq`), and its theorem follows.

Without FMA, `mathri_hypotf_cr` (`Mathri/Hypot/F32/CR/`; with FMA the work version `mathri_hypotf_cr_sq`) works in binary64 on `X = |x|` and `Y = |y|`, which are exact there:

    P = X·X, Q = Y·Y                 exact: 24-bit factors
    s = P + Q                        RN(X² + Y²)
    r = √s, t = bits(r)              within 1.5·2^-53·h of h = √(X² + Y²)
    t mod 2^29 ∉ 2^28 + [-2, 2]      → z = r
    otherwise (cold, `hkSlow`)       → below 2^-126: z = r;
                                       else the binary32 midpoint m nearest r, and the sign of
                                       X² + Y² - m², exactly: z = m nudged by one binary64 ulp
                                       toward h, or m itself on a tie
    result = RN32(z)

`r` is within 1.5 binary64 ulp of `h` (`rF_err` in `Mathri/Hypot/F32/Err.lean`). A binary32 midpoint at or above `2^-126` is a binary64 whose low 29 bits are `2^28`, so when the bits of `r` are more than two binary64 ulps from that pattern, no midpoint lies between `r` and `h`, and `r` rounds to binary32 as `h` does (`round_fast` in `CR/Round.lean`). Otherwise the cold path takes the midpoint `m` and decides on which side of it `h` lies from the sign of `X² + Y² - m²`, computed exactly: `sl = X² + Y² - s` by Fast2Sum on the larger and the smaller of `P` and `Q`, and `d = m² - s`, exact because `m²` has 50 bits and is within a factor 2 of `s` (`CR/Slow.lean`, `CR/Mid.lean`). Below `2^-126` the sum `X² + Y²` is a multiple of `2^-298` and its square root is never within the margin of a binary32 midpoint (`CR/Tiny.lean`), so `r` is kept. `hk_round` (`CR/Spec.lean`) puts the cases together: `RN32(z) = RN32(h)` for every finite pair.

The squares of binary32 inputs are integers times a fixed power of two, so the distance of `X² + Y²` to the square of a midpoint is bounded below by integer arithmetic (`int_gap`, `sq_small` in `CR/Core.lean`): the binary64 square root settles every case, and no table-maker's-dilemma axiom is needed. The theorem rests on Lean's three axioms only.

### Within 2 ulp

`mathri_hypotf_p1` (`Mathri/Hypot/F32/P1/Fn.lean`) takes the root in binary32 of a sum scaled by words, `h ≥ l` those of
`|x|` and `|y|`, with `2^E ≤ |h| < 2^(E+1)`:

    m = max(l, h - 24·2^23)                       the smaller, held to 2^-24 of the larger
    X = |h|·2^-(E+1),  Z = |m|·2^-(E+1)           one word added to both; X in [1/2, 1)
    √(X·X + Z·Z)·2^(E+1)                          the exponent added to the word of the root
    m subnormal, or the result not finite         → the program of _cr without FMA, called cold

The three roundings below the root move it by at most one ulp, the clamp by less than `2^-49`, and a real within one ulp
rounds to within two (`Mathri.F32.rn_two`). Every pair takes this one path but those with a subnormal `l` beside
`|h| < 2^-101` and the special ones: no square underflows, which x86 takes a hundred cycles for, and no lane waits for the
slow path of another. No conversion to binary64, so an SPMD version holds twice the lanes in a register. Scalar code gains
nothing from that, and `mathri_hypotf_cr` is as short, so the scalar names run `cr`. The unscaled `√(x·x + y·y)` is
faster on arguments near 1, but behind its test of the range much slower than `cr` on log-uniform ones.

### Interval version

With FMA and in round-to-nearest, `mathri_hypotf_in` (`Mathri/Hypot/F32/IN/Quick.lean`) computes the binary64
`r = √(X² + Y²)` of `mathri_hypotf_cr`, itself without FMA, on `X = max(|x|, |y|)` and `Y = max(min(|x|, |y|), 2^-13·X)`,
and rounds `r - w` and `r + w` to binary32, `w` half a binary32 unit of the binade of the norm less a `2^-25`th part. If
the two are neighbours in one binade, they enclose `√(X² + Y²)` strictly (`Mathri.F32.nbr_enclX32P`), and the norm with
it: where `2^-13·X` replaced the smaller argument, both lie between `X` and the next binary32 (`enclX_clamp`). Without
the clamp, a norm that close to `X` would fail the test. The same final test sends a zero argument, `X < 2^-125`, the
infinities and the NaN to the program below, called cold, as it does the norms that are a binary32 or as close to one and
about one other pair in `2^25`. At `(±MAX, ±0)` the fast path raises an overflow that is not due. An FMA-free build runs
the program below alone: GCC compares the lanes of 256-bit integer vectors one by one on an x86 without AVX2.

That program (`Mathri/Hypot/F32/IN/AnyGen.lean`), which also runs in the other modes, has the same shell with both ends (`hShellI`), around a kernel that returns the pair (`ikIRA` in `IN/AnyKer.lean`):

    P = X·X, Q = Y·Y, s = P + Q, r = √s            as for _cr
    c = rnd32(r), wc = bits(c), e = sl - d, d = ext(c)·ext(c) - s, sl = X² + Y² - s by Fast2Sum
      e = 0                                        → [c, c]
      e > 0                                        → [c, next(c)]     (word wc + 1)
      e < 0                                        → [prev(c), c]     (word wc - 1)
      without a branch: we = bits(e), nz = ((we & M) + M) >> 63, dn = (nz + (we >> 63)) >> 1,
      lo = word wc - dn, hi = word wc + (nz - dn)    (M = 2^63 - 1; `ikEnds_arith`)
    r > MAX ? [MAX, +∞] : [lo, hi]                 (MAX the largest finite binary32)

The overflow test is on `r`, applied to the ends last (a predictable branch in the scalar C, two selects in SPMD; a branch around the whole kernel cost 12% of SPMD throughput), and a test on the word of `c` would need the binary32 conversion past `MAX` in every mode. It is proved in every rounding mode (`hypotfInA_spec` in `IN/AnySpec.lean`, every operation rounding in the caller's mode), so the C has no rounding-mode guard (`Mathri.Registry.anyModesIn`):

- Every rounding is monotone and exact on its grid, and the square of a binary32 is a binary64. So a binary32 `z ≥ 0` with `z ≤ h` has `z² ≤ s`, `z ≤ r` and `z ≤ c`, and the same with `≥` (`sandwich`): no binary32 lies strictly between `c` and `h`, nor at `h` unless it is `c`, and `r > MAX` only when `h > MAX`. Up to `MAX`, `c` is finite in every mode.
- `s - big` is exact (Sterbenz, `big ≤ s ≤ 2·big`), so `sl` is the rounding of `X² + Y² - s` (`f2sM`); `d` is exact: by Sterbenz from `√s ≥ 2^-140`, below as a multiple of `2^-298` under `2^-245` (`d_exact`).
- The sign of `e` is that of `X² + Y² - c²` (`e_sign`): in the two nearest modes `sl` is exact, so `e` rounds `X² + Y² - c²`; rounding down `s ≤ X² + Y²` and `c² ≤ s`, so `sl ≥ 0 ≥ d`, and rounding up the reverse; each is zero only when exact. Every value is a multiple of `2^-298`, so a nonzero one rounds to a nonzero one of the same sign (`roundAtM_sign`).

This program has no fast path of its own: the exact test is a handful of operations, always run. The sign of `e` is as random as the inputs, so the ends are computed from it in integer arithmetic: with a three-way branch, the scalar throughput was 7.3 ns. No table-maker's-dilemma axiom.

### Within 2<sup>20</sup> ulp: α·max + β·min

`mathri_hypotf_p20` (`Mathri/Hypot/F32/P20/`) is the alpha-max-plus-beta-min approximation, in binary32:

    M = max(|x|, |y|), m = min(|x|, |y|)          comparison of words
    m = max(m, 2^-24·M)                           so that β·m is not subnormal, which x86 takes 100 cycles for
    z = α·M + β·m                                  α = 62943/65536, β = 3259/8192

`α` and `β` round the minimax pair `2cos(π/8)/(1 + cos(π/8))` and `2sin(π/8)/(1 + cos(π/8))`, which makes the relative error equal at `m = 0`, at `m = M` and at the tangent point in between. For `0 ≤ m ≤ M`, `α·M + β·m` is within `h/25` of `h` (`ab_real`; the worst case is 3.957%). The upper bound is a positive semidefinite quadratic form; the lower one splits `(αM + βm)² - (24/25)²(M² + m²)` into nonnegative terms on `0 ≤ m ≤ M`. The clamp moves `h` by less than `h/2^24` (`norm_clamp`), and the binary32 evaluation adds `h/2^21` and `2^-148` (`dot_spec` in `Mathri/Hypot/F32/Dot.lean`).

`coarse_spec` (`Mathri/Hypot/F32/Coarse.lean`) turns this into a bound of 2<sup>20</sup> ulp, since `2^24·(1/25 + 2^-20) + 2 < 2^20`, and handles the overflow: where the last addition gives `+∞`, `h` is near enough to the largest finite value for `+∞` to be within the bound.

`mathri_hypotf_p20_d` (`P20/DLine.lean`, `P20/DSpec.lean`) computes the same line in binary64 from comparisons of floats, for the SPMD versions on x86 without FMA, where the comparisons of words are slow (above).

### No program within 2<sup>16</sup> ulp

The four tangent lines of `mathri_hypot_p45` ([`hypot.md`](hypot.md#within-245-ulp-four-tangent-lines)) give a binary32 program within 2<sup>16</sup> ulp, but it is no faster than the square root of `mathri_hypotf_p1`.

## Tests

`tools/check_c.py` runs, for each program of `manifest2.txt`:
- `tests/random_hypotf.c` against MPFR (bit for bit for `_cr`), on these pairs:
  - random words and close exponents;
  - pairs aimed at binary32 midpoints: `y` near `√(m² - x²)`, exact midpoints from Pythagorean triples, and `y` much smaller than `x`;
  - near the overflow threshold and among subnormals;
  - every pair of special words.
- `tests/random_hypotf_in.c` for `mathri_hypotf_in`: `lo = RD(h)` and `hi = RU(h)` against MPFR, bit for bit, on the same kinds of pairs aimed at binary32 values instead of midpoints, and exact norms in the normal and the subnormal range.
- `tests/random_hypotf.c -DMATHRI_TEST_DIR` (built with `-frounding-math`) for `mathri_hypotf_cr` in each directed mode against MPFR's directed `hypot`, on the same pairs and the special words.
- `tests/vec2.c`: every SPMD version against the scalar function, bit for bit, with every layer (`-DMATHRI_TEST_IN`: both ends).
- `tests/rmode.c` (`-DMATHRI_TEST_ARGS2`) for the rounding-mode guard, and with `-DMATHRI_TEST_DIR` for `mathri_hypotf_cr`: its SPMD versions as the scalar function in each directed mode. `mathri_hypotf_in` has no guard: it is proved in every mode.
- The differential test `tests/diff2.c` against `tests/DiffEval2.lean`.
