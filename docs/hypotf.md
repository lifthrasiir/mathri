# `mathri_hypotf_*`: binary32 Euclidean norm

`hypotf(x, y)` is `√(x² + y²)`, without overflow or underflow in between. The promise (`Mathri/Hypot/Spec.lean`): for finite `x` and `y`, `mathri_hypotf_cr` returns `RN(√(x² + y²))`, which is `+∞` from the overflow threshold `2^128 - 2^103` up; `mathri_hypotf_pN` returns a finite value within 2<sup>N</sup> ulp of the norm, or `+∞` where a value within that bound lies past the largest finite value. An infinity gives `+∞` even with a NaN, otherwise a NaN gives NaN, and two zeros give `+0`. `mathri_hypotf_in` returns a strict enclosure `[lo, hi]` of the norm (`HypotSpec32In`, `Mathri.F32.EnclX`): `lo = RD(h)` and `hi = RU(h)`, so `lo = hi` exactly when the norm is a binary32, and `[0x1.fffffep127, +∞]` above the largest finite value; the special cases give `[+∞, +∞]`, `[NaN, NaN]` and `[+0, +0]`.

## Timings

On an Apple M4, `|x|, |y| ≤ 1`, measured as in [timings.md](timings.md) with the latency chained through `x`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). The `_cr` rows with FMA are of the program that `mathri_hypotf_cr_sq` runs now, before the present `mathri_hypotf_cr` (below), which has not been measured on the M4.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `hypotf` | 31.0 / 4.0 | 31.0 / 4.0 | 31.0 / 4.0 | 31.0 / 4.0 |
| glibc `hypotf` | 29.1 / 5.0 | 28.4 / 5.0 | 27.7 / 5.0 | 28.4 / 5.0 |
| CORE-MATH `hypotf` | 36.2 / 5.0 | 36.2 / 5.0 | 36.2 / 5.0 | 36.2 / 5.0 |
| `mathri_hypotf_cr` | 29.0 / 4.0<br>(33.1 / 5.0) | 81.1 / 28.1<br>(81.1 / 28.0) | 81.5 / 28.1<br>(81.3 / 28.0) | 85.0 / 29.1<br>(85.0 / 29.0) |
| `mathri_hypotf_cr_x4` | 42.3 / 3.1<br>(44.6 / 2.9) | 73.7 / 5.2<br>(72.4 / 5.1) | 75.7 / 5.1<br>(74.2 / 5.1) | 80.5 / 5.8<br>(78.2 / 5.6) |
| `mathri_hypotf_cr_x8` | 67.2 / 3.2<br>(66.8 / 3.2) | 124 / 7.6<br>(125 / 7.7) | 126 / 7.6<br>(127 / 7.8) | 132 / 8.1<br>(132 / 8.3) |
| `mathri_hypotf_cr_x16` | 81.3 / 4.2<br>(80.2 / 3.7) | 136 / 6.7<br>(137 / 6.6) | 139 / 6.7<br>(140 / 6.6) | 148 / 7.0<br>(148 / 6.9) |
| `mathri_hypotf_p20` | 23.0 / 4.0<br>(23.0 / 4.0) | 105 / 106<br>(106 / 105) | 106 / 106<br>(105 / 105) | 106 / 106<br>(105 / 105) |
| `mathri_hypotf_p20_x4` | 27.0 / 1.8<br>(26.8 / 1.8) | 110 / 27.3<br>(111 / 27.1) | 110 / 27.4<br>(111 / 27.3) | 111 / 27.3<br>(111 / 27.6) |
| `mathri_hypotf_p20_x8` | 48.0 / 1.8<br>(47.9 / 1.8) | 144 / 16.2<br>(144 / 16.2) | 143 / 16.1<br>(144 / 16.1) | 143 / 16.1<br>(144 / 16.1) |
| `mathri_hypotf_p20_x16` | 51.7 / 2.0<br>(51.6 / 2.0) | 158 / 9.4<br>(157 / 9.3) | 158 / 9.3<br>(158 / 9.3) | 158 / 9.4<br>(158 / 9.3) |
| `mathri_hypotf_in` | 59.4 / 7.0<br>(59.5 / 7.0) | 59.4 / 7.0<br>(59.5 / 7.0) | 59.4 / 7.0<br>(59.5 / 7.0) | 59.5 / 7.0<br>(59.5 / 7.0) |
| `mathri_hypotf_in_x4` | 61.2 / 4.9<br>(61.0 / 4.9) | 60.9 / 4.9<br>(60.9 / 4.9) | 60.9 / 4.9<br>(61.0 / 4.9) | 61.0 / 4.9<br>(60.9 / 4.9) |
| `mathri_hypotf_in_x8` | 85.3 / 4.9<br>(85.2 / 4.9) | 85.3 / 4.9<br>(85.3 / 4.9) | 85.4 / 4.9<br>(85.3 / 4.9) | 85.3 / 4.9<br>(85.3 / 4.8) |
| `mathri_hypotf_in_x16` | 95.3 / 4.7<br>(95.4 / 4.7) | 95.5 / 4.7<br>(95.4 / 4.7) | 95.3 / 4.7<br>(95.6 / 4.7) | 95.5 / 4.7<br>(95.5 / 4.7) |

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

## Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_hypotf_cr` and its SPMD versions return the end of `mathri_hypotf_in` that the mode selects (`Mathri.Dir32Of2.isRound`, `hypotf` in `Mathri.Registry.dirs32Of2`); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/prelude.h). As `mathri_hypotf_in` keeps its promise in every mode, the wrapper runs it in the caller's mode, with no write of the mode (`MATHRI_RM_DIRA2`, `MATHRI_RM_DIRVA2` in c/prelude.h): only the exception flags are saved and set back around it.

## Programs

Two programs (`Mathri.Registry.hypotf`):

| Names | Program | Theorem |
|---|---|---|
| `_cr`, `_p0` … `_p19` | `mathri_hypotf_cr` | `Mathri.Hypot.F32.hfFastFn_spec`; without FMA `Mathri.Hypot.F32.hypotfCR_spec` |
| `_p20` … `_p22` | `mathri_hypotf_p20` | `Mathri.Hypot.F32.hypotfP20_spec` |

`mathri_hypotf_cr` has a variant with FMA (below) and one without, which give the same bits; `mathri_hypotf_p20` uses no FMA.

Both share one shell (`hShell` in `Mathri/Hypot/F32/Fn.lean`), which sends the finite pairs to a kernel and decides the rest from the words:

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

### Interval version

`mathri_hypotf_in` (`Mathri/Hypot/F32/IN/AnyGen.lean`) runs the same shell with both ends (`hShellI`), around a kernel that returns the pair (`ikIRA` in `IN/AnyKer.lean`):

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

Unlike `_cr` there is no fast path: the exact test is a handful of operations, always run. The sign of `e` is as random as the inputs, so the ends are computed from it in integer arithmetic: with a three-way branch, the scalar throughput was 7.3 ns. No table-maker's-dilemma axiom.

### Within 2<sup>20</sup> ulp: α·max + β·min

`mathri_hypotf_p20` (`Mathri/Hypot/F32/P20/`) is the alpha-max-plus-beta-min approximation, in binary64:

    M = max(|x|, |y|), m = min(|x|, |y|)          binary32 comparison
    z = α·M + β·m                                  α = 62943/65536, β = 3259/8192
    result = RN32(z)

`α` and `β` round the minimax pair `2cos(π/8)/(1 + cos(π/8))` and `2sin(π/8)/(1 + cos(π/8))`, which makes the relative error equal at `m = 0`, at `m = M` and at the tangent point in between. For `0 ≤ m ≤ M`, `α·M + β·m` is within `h/25` of `h` (`ab_real`; the worst case is 3.957%). The upper bound is a positive semidefinite quadratic form; the lower one splits `(αM + βm)² - (24/25)²(M² + m²)` into nonnegative terms on `0 ≤ m ≤ M`. The binary64 evaluation adds `2^-48` relatively and `2^-90·M` (`dot_spec` in `Mathri/Hypot/F32/Dot.lean`).

`coarse_spec` (`Mathri/Hypot/F32/Coarse.lean`) turns any binary64 kernel within `ε·h` of `h` into a binary32 program within 2<sup>p</sup> ulp when `(1 + ε) + 2^24·ε + 1/2 ≤ 2^p`, and handles the overflow: where `RN32(z)` is `+∞`, `h` is near enough to the largest finite value for `+∞` to be within the bound. With `ε = 1/25 + 2^-40`, `p = 20`.

### No program within 2<sup>16</sup> ulp

The four tangent lines of `mathri_hypot_p45` ([`hypot.md`](hypot.md#within-245-ulp-four-tangent-lines)) give a binary32 program within 2<sup>16</sup> ulp, but it is no faster than `mathri_hypotf_cr`: 7.0 against 7.5 ns of latency, and twice the time per element in throughput (1.7 against 0.9 ns). `_p16` … `_p19` run `mathri_hypotf_cr`.

There is no faithful program of its own: `coarse_spec`'s bound is at least 1.5 ulp, and a binary64 square root rounded to binary32 costs as much as `mathri_hypotf_cr`, whose cold path is rare.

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
