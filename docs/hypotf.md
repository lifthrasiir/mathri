# `mathri_hypotf_*`: binary32 Euclidean norm

`hypotf(x, y)` is `√(x² + y²)`, without overflow or underflow in between. The promise (`Mathri/Hypot/Spec.lean`): for finite `x` and `y`, `mathri_hypotf_cr` returns `RN(√(x² + y²))`, which is `+∞` from the overflow threshold `2^128 - 2^103` up; `mathri_hypotf_pN` returns a finite value within 2<sup>N</sup> ulp of the norm, or `+∞` where a value within that bound lies past the largest finite value. An infinity gives `+∞` even with a NaN, otherwise a NaN gives NaN, and two zeros give `+0`.

## Timings

On an Apple M4, `|x|, |y| ≤ 1`, measured as in the [README](../README.md#functions) with the latency chained through `x`: latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `hypotf` | 7.0 / 1.0 |
| `mathri_hypotf_cr` | 7.9 / 1.0 |
| `mathri_hypotf_cr_x4` | 11.5 / 0.8 |
| `mathri_hypotf_cr_x8` | 17.1 / 0.9 |
| `mathri_hypotf_cr_x16` | 21.3 / 1.2 |
| `mathri_hypotf_p16` | 12.3 / 1.6 |
| `mathri_hypotf_p16_x4` | 9.7 / 0.9 |
| `mathri_hypotf_p16_x8` | 17.0 / 0.9 |
| `mathri_hypotf_p16_x16` | 21.3 / 0.9 |
| `mathri_hypotf_p20` | 5.7 / 1.0 |
| `mathri_hypotf_p20_x4` | 6.5 / 0.4 |
| `mathri_hypotf_p20_x8` | 11.7 / 0.4 |
| `mathri_hypotf_p20_x16` | 14.5 / 0.6 |

## Programs

Three programs (`Mathri.Registry.hypotf`):

| Names | Program | Theorem |
|---|---|---|
| `_cr`, `_p0` … `_p15` | `mathri_hypotf_cr` | `Mathri.Hypot.F32.hypotfCR_spec` |
| `_p16` … `_p19` | `mathri_hypotf_p16` | `Mathri.Hypot.F32.hypotfP16_spec` |
| `_p20` … `_p22` | `mathri_hypotf_p20` | `Mathri.Hypot.F32.hypotfP20_spec` |

None uses FMA, so each is its own FMA-free program and gives the same bits on every target.

All three share one shell (`hShell` in `Mathri/Hypot/F32/Fn.lean`), which sends the finite pairs to a kernel and decides the rest from the words:

    wx = bits(x) & 0x7fffffff, wy = bits(y) & 0x7fffffff
    x, y finite         → the kernel (wx + 2^23 and wy + 2^23 both below 2^31)
    x = ±∞ or y = ±∞    → +∞
    otherwise           → NaN

### Correctly rounded

`mathri_hypotf_cr` (`Mathri/Hypot/F32/CR/`) works in binary64 on `X = |x|` and `Y = |y|`, which are exact there:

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

### Within 2<sup>20</sup> ulp: α·max + β·min

`mathri_hypotf_p20` (`Mathri/Hypot/F32/P20/`) is the alpha-max-plus-beta-min approximation, in binary64:

    M = max(|x|, |y|), m = min(|x|, |y|)          binary32 comparison
    z = α·M + β·m                                  α = 62943/65536, β = 3259/8192
    result = RN32(z)

`α` and `β` round the minimax pair `2cos(π/8)/(1 + cos(π/8))` and `2sin(π/8)/(1 + cos(π/8))`, which makes the relative error equal at `m = 0`, at `m = M` and at the tangent point in between. For `0 ≤ m ≤ M`, `α·M + β·m` is within `h/25` of `h` (`ab_real`; the worst case is 3.957%). The upper bound is a positive semidefinite quadratic form; the lower one splits `(αM + βm)² - (24/25)²(M² + m²)` into nonnegative terms on `0 ≤ m ≤ M`. The binary64 evaluation adds `2^-48` relatively and `2^-90·M` (`dot_spec` in `Mathri/Hypot/F32/Dot.lean`).

`coarse_spec` (`Mathri/Hypot/F32/Coarse.lean`) turns any binary64 kernel within `ε·h` of `h` into a binary32 program within 2<sup>p</sup> ulp when `(1 + ε) + 2^24·ε + 1/2 ≤ 2^p`, and handles the overflow: where `RN32(z)` is `+∞`, `h` is near enough to the largest finite value for `+∞` to be within the bound. With `ε = 1/25 + 2^-40`, `p = 20`.

### Within 2<sup>16</sup> ulp: four tangent lines

`mathri_hypotf_p16` (`Mathri/Hypot/F32/P16/`) takes the largest of four lines, each a tangent of the unit circle scaled to balance the error:

    Lk = αk·M + βk·m      k = 0, …, 3; (αk, βk) = s·(cos θk, sin θk), θk = (2k + 1)π/32,
                          s = 2/(1 + cos(π/32)), rounded to multiples of 2^-20
    z = max(max(L0, L1), max(L2, L3))      binary64 comparisons (`lt64`)
    result = RN32(z)

No line exceeds `(1 + 1/400)·h`, since `αk² + βk² ≤ (401/400)²`, and on the sector of angles `θk ± π/32` line `k` is at least `(1 - 1/400)·h` (`k4_real`; the worst case is 0.2414%). The sectors are split at the slopes `199/1000`, `29/70` and `167/250`, near `tan(π/16)`, `tan(π/8)` and `tan(3π/16)`; on each, the quadratic form `Lk² - (399/400)²·(M² + m²)` is nonnegative because it is at both edges and its cross term is nonnegative (`cone_nonneg`). The comparisons are exact, so `z` is the largest of the computed lines. `coarse_spec` with `ε = 1/400 + 2^-40` gives `p = 16`.

There is no faithful program of its own: `coarse_spec`'s bound is at least 1.5 ulp, and a binary64 square root rounded to binary32 costs as much as `mathri_hypotf_cr`, whose cold path is rare.

## Tests

`tools/check_c.py` runs, for each program of `manifest2.txt`:
- `tests/random_hypotf.c` against MPFR (bit for bit for `_cr`), on these pairs:
  - random words and close exponents;
  - pairs aimed at binary32 midpoints: `y` near `√(m² - x²)`, exact midpoints from Pythagorean triples, and `y` much smaller than `x`;
  - near the overflow threshold and among subnormals;
  - every pair of special words.
- `tests/vec2.c`: every SPMD version against the scalar function, bit for bit, with every layer.
- `tests/rmode.c` (`-DMATHRI_TEST_ARGS2`) for the rounding-mode guard.
- The differential test `tests/diff2.c` against `tests/DiffEval2.lean`.
