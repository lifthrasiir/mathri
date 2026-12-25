# `mathri_hypot_*`: binary64 Euclidean norm

`hypot(x, y)` is `√(x² + y²)`, without overflow or underflow in between. The promise (`Mathri/Hypot/Spec.lean`): for finite `x` and `y`, `mathri_hypot_cr` returns `RN(√(x² + y²))`, which is `+∞` from the overflow threshold `2^1024 - 2^970` up; `mathri_hypot_pN` returns a finite value within 2<sup>N</sup> ulp of the norm, or `+∞` where a value within that bound lies past the largest finite value. An infinity gives `+∞` even with a NaN, otherwise a NaN gives NaN, and two zeros give `+0`. `mathri_hypot_in` returns an enclosure `[lo, hi]` of the norm with no finite binary64 strictly inside (`HypotSpec64In`): here always `lo = RD(h)` and `hi = RU(h)`, so `lo = hi` exactly when the norm is a binary64, and `[0x1.fffffffffffffp1023, +∞]` above the largest finite value; the special cases give `[+∞, +∞]`, `[NaN, NaN]` and `[+0, +0]`.

## Timings

On an Apple M4, `|x|, |y| ≤ 1`, measured as in [timings.md](timings.md) with the latency chained through `x`, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). The `_cr` rows with FMA are, in round-to-nearest, of the program that `mathri_hypot_cr_tab` runs now, before the present `mathri_hypot_cr` (below), which has not been measured on the M4.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| Apple `hypot` | 43.8 / 5.0 | 43.9 / 5.0 | 43.8 / 5.1 | 43.9 / 5.0 |
| glibc `hypot` | 44.0 / 21.8 | 44.1 / 21.9 | 44.1 / 21.9 | 44.1 / 22.1 |
| CORE-MATH `hypot` | 65.5 / 10.6 | 66.0 / 10.5 | 65.6 / 10.6 | 66.2 / 10.6 |
| `mathri_hypot_cr` | 36.8 / 7.1<br>(65.1 / 16.1) | 172 / 172<br>(190 / 191) | 173 / 173<br>(191 / 193) | 172 / 172<br>(189 / 191) |
| `mathri_hypot_cr_x2` | 33.9 / 6.8<br>(65.8 / 13.4) | 164 / 82.2<br>(175 / 88.8) | 164 / 82.2<br>(175 / 88.3) | 166 / 82.0<br>(177 / 89.3) |
| `mathri_hypot_cr_x4` | 60.0 / 6.7<br>(95.2 / 12.8) | 214 / 51.2<br>(227 / 54.7) | 216 / 51.6<br>(229 / 54.9) | 227 / 54.2<br>(238 / 57.2) |
| `mathri_hypot_cr_x8` | 69.4 / 6.7<br>(135 / 12.5) | 269 / 32.4<br>(298 / 35.7) | 271 / 33.2<br>(298 / 36.5) | 284 / 34.2<br>(308 / 37.7) |
| `mathri_hypot_in` | 65.7 / 12.8<br>(87.1 / 20.7) | 147 / 148<br>(166 / 168) | 147 / 147<br>(166 / 169) | 148 / 148<br>(166 / 169) |
| `mathri_hypot_in_x2` | 74.7 / 15.2<br>(86.3 / 19.3) | 162 / 81.4<br>(172 / 86.9) | 161 / 81.5<br>(173 / 86.8) | 161 / 81.5<br>(172 / 86.9) |
| `mathri_hypot_in_x4` | 107 / 14.7<br>(125 / 18.7) | 197 / 49.7<br>(219 / 53.8) | 196 / 49.6<br>(219 / 53.6) | 196 / 49.3<br>(219 / 53.6) |
| `mathri_hypot_in_x8` | 142 / 14.6<br>(164 / 17.7) | 252 / 30.9<br>(283 / 34.6) | 252 / 30.9<br>(282 / 34.5) | 252 / 30.9<br>(282 / 34.6) |
| `mathri_hypot_p0` | 40.2 / 5.3<br>(55.7 / 9.1) | 123 / 123<br>(134 / 134) | 121 / 121<br>(135 / 135) | 123 / 121<br>(136 / 134) |
| `mathri_hypot_p0_x2` | 42.8 / 4.4<br>(49.7 / 6.3) | 124 / 61.5<br>(134 / 66.7) | 124 / 61.5<br>(130 / 66.0) | 124 / 61.6<br>(133 / 66.6) |
| `mathri_hypot_p0_x4` | 62.7 / 4.0<br>(75.6 / 6.2) | 158 / 36.1<br>(168 / 38.6) | 158 / 36.1<br>(168 / 38.6) | 158 / 36.1<br>(168 / 38.6) |
| `mathri_hypot_p0_x8` | 71.9 / 4.5<br>(91.0 / 6.0) | 185 / 22.1<br>(195 / 23.2) | 184 / 21.9<br>(196 / 22.9) | 184 / 21.9<br>(196 / 23.2) |
| `mathri_hypot_p45` | 26.1 / 6.0<br>(26.3 / 6.0) | 110 / 107<br>(110 / 110) | 110 / 107<br>(108 / 108) | 107 / 107<br>(108 / 110) |
| `mathri_hypot_p45_x2` | 31.6 / 4.2<br>(31.7 / 4.2) | 114 / 56.6<br>(114 / 56.6) | 114 / 56.5<br>(114 / 56.6) | 114 / 56.6<br>(114 / 56.6) |
| `mathri_hypot_p45_x4` | 52.5 / 4.4<br>(52.4 / 4.4) | 146 / 32.8<br>(146 / 32.8) | 146 / 32.8<br>(146 / 32.8) | 146 / 32.8<br>(146 / 32.8) |
| `mathri_hypot_p45_x8` | 63.5 / 4.5<br>(63.4 / 4.6) | 170 / 19.9<br>(170 / 19.9) | 170 / 19.8<br>(170 / 19.9) | 170 / 19.9<br>(170 / 19.9) |
| `mathri_hypot_p49` | 18.5 / 5.0<br>(16.9 / 5.0) | 103 / 102<br>(101 / 100) | 102 / 101<br>(102 / 101) | 101 / 102<br>(100 / 100) |
| `mathri_hypot_p49_x2` | 18.8 / 2.1<br>(18.8 / 2.1) | 102 / 50.6<br>(102 / 50.6) | 103 / 51.0<br>(102 / 50.5) | 102 / 50.6<br>(102 / 50.5) |
| `mathri_hypot_p49_x4` | 39.8 / 2.5<br>(39.8 / 2.5) | 141 / 31.6<br>(139 / 31.1) | 141 / 31.6<br>(139 / 31.1) | 141 / 31.5<br>(139 / 31.1) |
| `mathri_hypot_p49_x8` | 41.3 / 2.8<br>(41.2 / 2.8) | 152 / 17.8<br>(150 / 17.7) | 151 / 17.7<br>(153 / 17.7) | 151 / 17.8<br>(153 / 17.7) |

**To be measured again**: with FMA, `_in` and its SPMD versions, and `_p0`; with and without FMA, `_p45` and its SPMD versions, whose names run `mathri_hypot_p1` on the M4 now. `_p1` has no row yet.

### On a cloud x86 machine

The present `mathri_hypot_cr` with FMA beside the program before it (`mathri_hypot_cr_tab`), in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` on the same inputs, `-O3 -march=native`, the minimum of six runs, which on this machine differ by up to 1.6 times in latency and 3 times in throughput, so small differences mean nothing.

| Function | GCC 13.3 | Clang 18.1 |
|---|---|---|
| CORE-MATH `hypot` | 17.8 / 6.72 | 22.1 / 8.25 |
| `mathri_hypot_cr_tab` | 17.7 / 6.45 | 17.5 / 5.28 |
| `mathri_hypot_cr` | 15.4 / 6.30 | 14.2 / 4.63 |
| `mathri_hypot_cr_tab_x2` | 23.5 / 5.21 | 19.6 / 4.01 |
| `mathri_hypot_cr_x2` | 14.3 / 5.19 | 14.1 / 2.72 |
| `mathri_hypot_cr_tab_x4` | 25.0 / 3.29 | 21.3 / 2.27 |
| `mathri_hypot_cr_x4` | 14.7 / 2.79 | 14.2 / 1.71 |
| `mathri_hypot_cr_tab_x8` | 33.8 / 2.65 | 31.2 / 1.74 |
| `mathri_hypot_cr_x8` | 21.6 / 2.03 | 21.2 / 1.37 |

### The tiers and `_in` on a cloud x86 machine

The present programs beside those they replaced under the same names, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput, before → now: a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), `-O3 -march=native`, a loop like that of `tools/bench_table.sh` over `0 ≤ x, y ≤ 1`, the minimum of eight runs or more. Compare them with each other only.

| Function | Program before | GCC 13.3 | Clang 18.1 |
|---|---|---|---|
| `mathri_hypot_p0` | `_p0` | 11.8 / 2.02 → 10.5 / 1.86 | 11.8 / 2.03 → 10.4 / 1.77 |
| `mathri_hypot_p0_x2` | `_p0` | 13.3 / 1.69 → 9.93 / 1.44 | 13.2 / 1.72 → 9.76 / 1.23 |
| `mathri_hypot_p0_x4` | `_p0` | 13.3 / 0.96 → 10.1 / 0.88 | 13.2 / 0.97 → 9.83 / 0.75 |
| `mathri_hypot_p0_x8` | `_p0` | 19.4 / 0.81 → 16.1 / 0.81 | 19.0 / 0.81 → 15.9 / 0.82 |
| `mathri_hypot_p1` | `_p0` | 11.8 / 2.30 → 7.85 / 1.67 | 14.2 / 2.45 → 10.0 / 1.82 |
| `mathri_hypot_p1_x2` | `_p0` | 12.3 / 1.89 → 6.76 / 1.32 | 14.7 / 2.08 → 8.40 / 1.29 |
| `mathri_hypot_p1_x4` | `_p0` | 12.4 / 1.06 → 7.00 / 0.84 | 14.8 / 1.17 → 8.46 / 0.91 |
| `mathri_hypot_p1_x8` | `_p0` | 17.1 / 0.89 → 11.8 / 0.82 | 21.0 / 1.00 → 14.8 / 1.00 |
| `mathri_hypot_in` | the table and the exact cases | 20.6 / 8.98 → 13.6 / 6.25 | 18.9 / 7.22 → 13.2 / 4.90 |
| `mathri_hypot_in_x2` | the table and the exact cases | 20.9 / 7.87 → 13.0 / 5.63 | 20.0 / 5.84 → 12.6 / 2.75 |
| `mathri_hypot_in_x4` | the table and the exact cases | 24.5 / 5.19 → 14.2 / 3.22 | 22.5 / 3.70 → 13.5 / 1.56 |
| `mathri_hypot_in_x8` | the table and the exact cases | 37.6 / 3.83 → 23.4 / 2.11 | 32.2 / 2.68 → 21.9 / 1.26 |

Away from those inputs the programs before could cost far more, one slow call for each lane, so the table below has
the same measurement (GCC, before → now, the minimum of eight runs) for words of `x` and `y` uniform over the finite binary64 (log-uniform), and for
`|x| ≤ 1000` with `|y|` down to `2^-63` (small `y`).

| Function | Log-uniform | Small `y` |
|---|---|---|
| `mathri_hypot_p0` | 13.1 / 11.6 → 14.1 / 9.83 | 11.7 / 2.07 → 10.8 / 2.00 |
| `mathri_hypot_p0_x2` | 28.8 / 12.7 → 23.7 / 10.5 | 12.2 / 1.74 → 9.20 / 1.44 |
| `mathri_hypot_p0_x4` | 59.1 / 14.1 → 46.9 / 11.2 | 12.4 / 0.96 → 9.41 / 0.88 |
| `mathri_hypot_p0_x8` | 133 / 16.1 → 100 / 12.0 | 17.5 / 0.82 → 15.1 / 0.81 |
| `mathri_hypot_p1` | 13.9 / 12.4 → 11.5 / 7.74 | 12.7 / 2.23 → 8.63 / 1.63 |
| `mathri_hypot_p1_x2` | 31.1 / 13.7 → 15.4 / 6.75 | 13.1 / 1.84 → 7.35 / 1.29 |
| `mathri_hypot_p1_x4` | 65.5 / 15.7 → 20.9 / 4.54 | 13.4 / 1.04 → 7.41 / 0.82 |
| `mathri_hypot_p1_x8` | 138 / 16.8 → 35.8 / 3.90 | 18.2 / 0.86 → 12.9 / 0.86 |
| `mathri_hypot_in` | 15.8 / 14.5 → 13.2 / 10.1 | 15.9 / 14.1 → 16.2 / 12.7 |
| `mathri_hypot_in_x2` | 38.5 / 16.9 → 23.0 / 10.0 | 38.3 / 16.4 → 19.1 / 6.24 |
| `mathri_hypot_in_x4` | 79.6 / 19.2 → 35.4 / 8.34 | 56.1 / 13.7 → 19.8 / 3.17 |
| `mathri_hypot_in_x8` | 191 / 23.1 → 63.6 / 7.33 | 96.4 / 11.9 → 26.3 / 2.00 |

## Programs

Five programs (`Mathri.Registry.hypot`), and the interval version `mathri_hypot_in` (`Mathri.Registry.inFams`, theorem `Mathri.Hypot.F64.inFastFn_spec`):

| Names | Program | Theorem |
|---|---|---|
| `_cr` | `mathri_hypot_cr` | `Mathri.Hypot.F64.nFastFn_spec`; without FMA `Mathri.Hypot.F64.crFastFn_spec` |
| `_p0` | `mathri_hypot_p0` | `Mathri.Hypot.F64.p0QFn_spec`; without FMA `Mathri.Hypot.F64.hypotP0_spec` |
| `_p1` … `_p48` | `mathri_hypot_p1` | `Mathri.Hypot.F64.p1Fn_spec` |
| `_p45` … `_p48` on x86 | `mathri_hypot_p45` | `Mathri.Hypot.F64.hypotP45_spec` |
| `_p49` … `_p51` | `mathri_hypot_p49` | `Mathri.Hypot.F64.hypotP49_spec` |

`mathri_hypot_cr` and `mathri_hypot_p0` use FMA; their FMA-free variants (`crNoFma` in `Mathri/Hypot/F64/CR/Gen.lean`, `p0NoFma` in `Mathri/Hypot/F64/P0/Gen.lean`) have the same names and promises. The other three use no FMA.

`mathri_hypot_cr` with FMA has a fast path of its own ([below](#with-fma-in-round-to-nearest)). So have `mathri_hypot_p0` and `mathri_hypot_in` with FMA and `mathri_hypot_p1` (in their sections). Without FMA, `mathri_hypot_cr` (with FMA the work version `mathri_hypot_cr_tab`), `mathri_hypot_p0` and `mathri_hypot_in` first try a fast path, in floating point only, on `2^-400 < Y ≤ X < 2^400` (`X`, `Y` the larger and smaller of `|x|`, `|y|`): `r = X² + Y²` and its error `e` exactly enough, then

* `p0` (`P0/Fn.lean`): `RN(√RN(r + e))`, within 1 ulp since `r + e` is within `S·2^-104` of `S = x² + y²` (`p0Ker_spec`);
* `cr` (`CR/Fast.lean`): `th = √r` and a correction `tl = (e - RN(th² - r))·y0`, with `y0 ≈ 1/(2√r)` from a 512-entry table (no division); when `th + (tl ∓ th·2^-61)` round to the same binary64, that is `RN(h)` (`rootFast_spec`, `pick_eq`);
* `in` (`IN/Fast.lean`): the same `c = RN(h)`, and the ends from the sign of `δ = (th - c) + tl` when `|δ| > c·2^-59` (`enclX_rn`).

Otherwise (for `in` about 0.8% of the inputs in that range, and every input outside it) they call the programs below cold: `hypot_cr_slow` (`p0` and `cr`), `hypot_in_slow`, or their FMA-free `…_nf_slow`.

All three share one shell (`hShell` in `Mathri/Hypot/F64/Fn.lean`), which sends the finite pairs to a kernel and decides the rest from the words:

    wx = bits(x) & 0x7fffffffffffffff, wy = bits(y) & 0x7fffffffffffffff
    x, y finite         → the kernel (wx + 2^52 and wy + 2^52 both below 2^63)
    x = ±∞ or y = ±∞    → +∞
    otherwise           → NaN

### With FMA, in round-to-nearest

`mathri_hypot_cr` with FMA (`Mathri/Hypot/F64/CR/FastN.lean`) squares the arguments in any order, with no table and no division.

    |x|, |y| < 2^499                             one comparison of words, so that no square overflows
    x2 = x·x, y2 = y·y, r = x2 + y2              2^-900 ≤ r < 2^1000 (another)
    th = √r
    e  = (small - (r - big)) + ((x² - x2) + (y² - y2))      big ≥ small: the two squares
    w  = ofBits(0x5fe6ec85e0000000 - bits(r)/2)             r·w² ∈ [0.932, 1.07]
    y0 = (w·k2)·(3 - (r·w)·w), k2 = (1 - 2^-17)/4           one Newton step
    d  = e - (th² - r)
    lo = th + d·y0, hi = th + d·(y0·(1 + 119/65536))        one FMA each
    lo = hi   → lo
    otherwise → the program below, called cold

The seed is that of `mathri_rsqrt_p43` ([rsqrt.md](rsqrt.md)). `h - th = (S - th²)/(h + th)` with `S = x² + y² = h²`, and `d` is within `2^-100·S` of `S - th²` (`nD_spec` in `CR/FastNErr.lean`). `y0` is below `1/(2√r)` by `7·10^-6` relatively at least, and `y0·(1 + 119/65536)` above it by as much (`nY_spec`). So `h` lies between the exact values of `lo` and `hi`, unless `|d| < 2^-82·S`, where `h`, `lo` and `hi` all round to `th` (`rn_real` in `CR/FastNSpec.lean`): where `lo = hi`, it is `RN(h)`. The width of the bracket is a constant part of the correction, not of `h`, so about one pair in 1100 with `|x|, |y| ≤ 1` takes the cold call.

### Correctly rounded

The program that `mathri_hypot_cr` calls cold, and runs without FMA after its fast path (`Mathri/Hypot/F64/CR/`), orders the words `wM ≥ wm` of `|x|` and `|y|`, with values `X ≥ Y` and exponent fields `fx ≥ fy`, and splits the range (`CR/Spec.lean`):

    wm = 0               → X
    wM < 2^52            → the subnormal path (both subnormal, `denK`, cold)
    fx - fy ≥ 27         → X
    fx > 1423            → hk(X·2^-600, Y·2^-600)·2^600, which may give +∞
    fx < 623             → Xs = X·2^600, Ys = Y·2^600; Xs if their fields are 27 or more apart,
                           else hk(Xs, Ys)·2^-600
    otherwise            → hk(X, Y)

When the fields are 27 apart, `Y < 2^-26·X` and `√(X² + Y²) < X + ulp(X)/2`, so `X` is the result (`clamp_rn` in `CR/Clamp.lean`). Scaling by `2^±600` is exact both ways and brings the kernel's inputs within `2^-480 ≤ Y ≤ X ≤ 2^424`, where no step overflows or underflows (`big_good`, `tiny_good` in `CR/Scaled.lean`); a scaled `Y` that is still tiny is caught by the clamp on the scaled fields.

The kernel `hk` (`CR/Sq.lean`, `CR/Root.lean`) computes `X² + Y²` as a double-word and its square root with a Newton correction, then brackets the result:

    x2 = X·X, y2 = Y·Y, dx2 = X² - x2, dy2 = Y² - y2      exact
    r2 = x2 + y2, e2 = (y2 - (r2 - x2)) + (dx2 + dy2)     r2 + e2 within 2^-104·S of S = X² + Y²
    th = √r2, rho = RN(th² - r2)
    tl = (e2 - rho) / (th + th), eps = th·2^-101
    lo = th + (tl - eps), hi = th + (tl + eps)

`lo` and `hi` are roundings of reals `lr ≤ h ≤ hr`, both within `45·2^-106·h` of `h = √S` (`root_err`, `lohi_err` in `CR/Err.lean`). If `lo = hi`, it is `RN(h)` (`pick_eq` in `CR/Pick.lean`). Otherwise (cold, `hypot_hard`), the only binary64 midpoint between them is `m = lo + ulp(lo)/2`, and the sign of `X² + Y² - m²` decides: `hi` above, `lo` below, and `RN(m)` on a tie (`pick_lt`). That sign is computed exactly in 64-bit integers from the words of `X`, `Y` and `lo` (`CR/Test.lean`):

    X² + Y² - m² = D·2^(2fy - 2152)
    D = (4xi² - ((2ci + 1)·2^(fc-fx))²)·4^(fx-fy) + 4yi²

where `xi`, `yi`, `ci` are the significands of `X`, `Y` and `lo`, hidden bit included, and `fc` is the field of `lo`. `|D| < 2^63`, because `m` lies between `lr` and `hr`, so that `|X² + Y² - m²| ≤ 362·2^-106·X²`, and the fields are at most 26 apart (`d_bound` in `CR/Hard.lean`): `D` modulo `2^64` gives its sign and its zero test. `hk_spec` (`CR/Kernel.lean`) puts this together: the kernel returns `RN(h)`.

When both inputs are subnormal (`CR/TinyRoot.lean`, `CR/Tiny.lean`), the result is a multiple of `2^-1074` and so is `H = √(a² + b²)` times `2^-1074`, for the integer words `a` and `b`: `th = √(A·A + B·B)` on their conversions is within 1.42 of `H`, `K` is the integer nearest `th`, and the signs of `4(a² + b²) - (2K ± 1)²`, exact modulo `2^64`, move `K` by one where needed. `4(a² + b²)` is even and `(2K ± 1)²` odd, so there are no ties.

The midpoint test decides every hard case exactly, so no table-maker's-dilemma axiom is needed. The theorem rests on Lean's three axioms only.

#### Without FMA

The FMA-free variant replaces the two FMAs of the kernel and nothing else (`nf` in `CR/Sq.lean` and `CR/Resid.lean`):

- the error `a² - a·a` of a square, by Dekker's product (`Mathri/F64/Dekker.lean`). The word of `a` is rounded to its top 26 bits, `ah = ((bits(a) + 2^26) >> 27) << 27`, and `al = a - ah`, exactly, at most `2^26` ulps. Then `e = ((ah·ah - a·a) + (ah + ah)·al) + al·al` is `a² - RN(a²)`, exactly, for `2^-484 ≤ a ≤ 2^500`: with `a = M·2^E`, every product and partial sum is an integer of at most 53 bits times a power of two (`dk_spec`). Rounding the split to nearest keeps `|al|` within 26 bits, so `al·al` is exact too, where truncation would leave 27.
- the residual `rho = RN(th² - r2)`, as `(th·th - r2) + e(th)`: `th·th - r2` is exact by Sterbenz's lemma, since `th·th` is within a factor 2 of `r2` (`rho_spec`).

Both give the same values as the FMAs, so the variant returns the same bits, and the kernel's proof is shared.

### Within one ulp, with FMA

`mathri_hypot_p0` with FMA (`Mathri/Hypot/F64/P0/Quick.lean`), in any order of the arguments, where
`|x|, |y| < 2^499` and `2^-900 ≤ r < 2^1000`:

    y2 = y·y, r = x·x + y2, th = √r                  one FMA for r
    d  = (y·y - y2) - (th·th - r)                    one FMA each
    w  = ofBits(0x5fd6ec85e0000000 - bits(r)/2)      ≈ 1/(2√r), within 4%: a bit trick, no division
    th + d·w                                         one FMA

`d` leaves out the rounding of `r`, which moves the norm by at most `0.354` ulp; the slope `w` misses 4% of at most
`1.6` ulp. So the sum is within `0.45` ulp before it is rounded. Elsewhere it calls the program of `mathri_hypot_cr`
without a fast path, cold.

### Within 2 ulp

`mathri_hypot_p1` (`Mathri/Hypot/F64/P1/Fn.lean`) is `√(x·x + y·y)` in the same range (`gateF` in `F64/Gate.lean`, a
test of words, so that no square overflows), without FMA. The three roundings below the root move it by at most one ulp
(`Mathri.Hypot.sqrt_sum_real`), and a real within one ulp rounds to within two, also across a power of two
(`Mathri.F64.rn_two`). Out of the range (`Mathri/Hypot/F64/Far.lean`, `farFn`), where one of `|x|`, `|y|` is above `2^27` times the other, that
one is the norm rounded, known from the words alone; the rest go to the program of `mathri_hypot_cr` without a fast path,
called cold.

It serves every name up to `_p48`, but for two on x86: the names from `_p45` on run `mathri_hypot_p45`, faster than eight
square roots of AVX-512, and up to 3 times faster than `mathri_hypot_p1` on log-uniform arguments (on arguments near 1 its
scalar and narrow versions are slower than `mathri_hypot_p1`); and without FMA `mathri_hypot_p0` serves the SPMD versions
of `_p1` to `_p44`, since without AVX2 GCC compares the lanes of two range tests one by one.

### Interval version

With FMA and in round-to-nearest, `mathri_hypot_in` (`Mathri/Hypot/F64/IN/Quick.lean`) runs the kernel of
`mathri_hypot_cr` ([above](#with-fma-in-round-to-nearest)) once, and rounds twice:

    th + d·y0                                     within 2^-8 ulp of the norm h
    w  = half a unit of the binade of th, less a 2^-7th part
    lo = th + (d·y0 - w),  hi = th + (d·y0 + w)   one FMA each before the sum
    lo and hi neighbours in one binade  → [lo, hi]
    otherwise, X = max(|x|, |y|) above 2^27·min(|x|, |y|)  → [X, X⁺], or [X, X] when the other is 0
    otherwise                           → the program below, called cold

Neighbours on the two sides of `h` enclose it strictly (`Mathri.F64.NbrS`). About 0.8% of the pairs fail the test, and
so do those whose norm is a binary64 or as close to one. Those with one argument far below the other, in the range or out of it, get
their ends from the words (`farInFn` in `Mathri/Hypot/F64/Far.lean`): the norm is above `X` by less than half its unit.

Out of the range it calls the part of that program without a fast path, which tells a NaN by its word: a comparison of
floats would raise invalid. The program, for the rest, for the other modes and without FMA:

`mathri_hypot_in` (`Mathri/Hypot/F64/IN/`) runs the cases of `mathri_hypot_cr`, each returning its result `c = RN(h)` together with a word `e` whose sign is that of `h - c` (`inCore` in `IN/Core.lean`), inside the same shell with both ends (`hShellI`):

    wm = 0               → c = X, e = 0
    wM < 2^52            → c = the subnormal path, e = 4wM² + 4wm² - 4wc² modulo 2^64
    clamps               → c = X, e = 1 (h > X)
    kernel paths         → (c, e) of the kernel on the scaled inputs; c scaled back

Then the ends (`endsF` in `Mathri/F64/Interval.lean`): `[c, c]` for `e = 0`, `[c, w + 1]` for a positive `e`, `[w - 1, c]` for a negative one, with `w` the word of `c` (which may step onto `+∞`), and `[largest finite, +∞]` for `c = +∞`. Since `c = RN(h)`, no binary64 lies strictly between `c` and `h`, so the neighbouring word is the other end (`ends_encl`). As in `mathri_hypotf_in`, the step is computed from the sign word in integer arithmetic, without a branch.

The kernel (`hkSgn` in `IN/Sign.lean`) shares its first steps with `hk` (`hkPre` in `CR/KernelFn.lean`) and reuses its `th` and `tl`:

    δ = (th - c) + tl              th - c exact (Sterbenz); th + tl within 10·2^-106·h of h
    |δ| > c·2^-100                 → e = bits(δ)
    otherwise (cold, hypot_sgn)    → e = D at c: (4xi² - (2ci·2^(fc-fx))²)·4^(fx-fy) + 4yi²

Past the threshold, `δ` has the sign of `h - c` (`fast_sign`). Below it, `|h - c| ≤ 75·2^-106·h` (`slow_close`), so `|X² + Y² - c²| ≤ 362·2^-106·X²` and the midpoint test's integer `D`, at `c` instead of the midpoint (`hardDk` with `k = 0` in `CR/Test.lean`), is again below `2^63` and exact. On the scaled paths `RN(h·2^k) = RN(h)·2^k`, so the scaled kernel's sign is the sign of `h - c` (`sign_scaled`). In the subnormal path `c = K·2^-1074` with `K` within 2 of `H`, and `4(a² + b²) - 4K² = 4(H - K)(H + K)` is below `2^57` (`den_sign`). `inCore_encl` puts the cases together, and `hypotIn_spec` (`IN/Spec.lean`) adds the shell. The FMA-free variant (`inNoFma`) swaps the same two FMAs as `mathri_hypot_cr`'s. No table-maker's-dilemma axiom.

### Directed rounding modes

In round-down, round-up and round-toward-zero, `mathri_hypot_cr` and its SPMD versions return the end of `mathri_hypot_in` that the mode selects (`Mathri.Dir64Of2.isRound`, entry `hypot` of `Mathri.Registry.dirs64Of2`, as `mathri_hypotf_cr` in binary32); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h), and without FMA they take the FMA-free interval version. The round-to-nearest path is unchanged. The theorem covers every pair of finite inputs: `HypotSpec64In` promises a strict enclosure (`Mathri.F64.EnclX`), with no axiom ([`Mathri/Hypot/F64/IN/Core.lean`](../Mathri/Hypot/F64/IN/Core.lean)). `c = RN(h)` and the sign word of `h - c` is exact, so `h` is a binary64 exactly when the word is zero, and the ends are then `[c, c]`; otherwise `h`, which rounds to nearest to another binary64, is none (`Mathri.F64.enclX_rn`). The norm is at least the larger of |x| and |y|, so a nonzero norm is at least 2<sup>-1074</sup> and neither end is a zero of the wrong sign; two zeros give `[+0, +0]`, and above the overflow threshold the norm is beyond the largest finite value.

`tests/random_hypot.c` with `-DMATHRI_TEST_DIR` (and `tests/dir64.h`) calls `cr` in each of the three modes on every pair against MPFR, specials and overflows included, with pairs aimed at binary64 values as well as midpoints; `tests/rmode.c` checks the SPMD versions against the scalar function in each mode. On an AMD Ryzen 7 9700X (`-O2 -march=native`, `tests/bench_table.c` with `-DMATHRI_BENCH_RM` and `-frounding-math`), the scalar throughput is 5.7 ns in RN and 39–53 ns in RD, RU and RZ (`mathri_hypot_in`: 9.6 and 44–45), the minimum of two alternating runs on a busy machine: the cost of `mathri_hypot_in` in the same mode, which pays the mode switch, plus `cr`'s own program.

### Within 2<sup>49</sup> ulp: α·max + β·min

`mathri_hypot_p49` (`Mathri/Hypot/F64/P49/`) is the alpha-max-plus-beta-min approximation of `mathri_hypotf_p20` ([`hypotf.md`](hypotf.md)) in binary64:

    M = max(|x|, |y|), m = min(|x|, |y|)
    result = α·M + β·m                             α = 62943/65536, β = 3259/8192

The line is within `h/25` of `h` (`ab_real`), and binary64 adds `h/2^50 + 2^-1073` (`dot_spec` in `Mathri/Hypot/F64/Dot.lean`). `coarse_spec` (`Mathri/Hypot/F64/Coarse.lean`) turns a kernel within `ε·h + K·2^-1074` into a program within 2<sup>p</sup> ulp when `2^53·ε + K ≤ 2^p`, and allows its `+∞` near the largest finite value: `2^53·(1/25 + 2^-50) + 2 < 2^49`.

### Within 2<sup>45</sup> ulp: four tangent lines

`mathri_hypot_p45` (`Mathri/Hypot/F64/P45/`) takes the largest of four lines, each a tangent of the unit circle scaled to balance the error:

    Lk = αk·M + βk·m      k = 0, …, 3; (αk, βk) = s·(cos θk, sin θk), θk = (2k + 1)π/32,
                          s = 2/(1 + cos(π/32)), rounded to multiples of 2^-20
    z = max(max(L0, L1), max(L2, L3))      binary64 comparisons (`lt64`)

No line exceeds `(1 + 1/400)·h`, since `αk² + βk² ≤ (401/400)²`, and on the sector of angles `θk ± π/32` line `k` is at least `(1 - 1/400)·h` (`k4_real` in `Mathri/Hypot/Lines.lean`; the worst case is 0.2414%). The sectors are split at the slopes `199/1000`, `29/70` and `167/250`, near `tan(π/16)`, `tan(π/8)` and `tan(3π/16)`; on each, the quadratic form `Lk² - (399/400)²·(M² + m²)` is nonnegative because it is at both edges and its cross term is nonnegative (`cone_nonneg`). The comparisons are exact, so `z` is the largest of the computed lines.

The lines run at half their coefficients, so that none overflows, and the largest is doubled at the end, which alone may give `+∞` (`k4h_core`, `double_spec` in `P45/Spec.lean`): within `(1/400 + 2^-49)·h + 5·2^-1074`, and `2^53·(1/400 + 2^-49) + 5 < 2^45`.

Each line passes through `opq64`, the identity, which the scalar C prints as an empty `asm`: otherwise Clang's SLP vectorizer packs the four lines into vectors, and the lane moves double the latency (12.0 against 5.8 ns).

## Tests

`tools/check_c64.py` runs, for each binary64 program of `manifest2.txt`:
- `tests/random_hypot.c` against MPFR (bit for bit for `_cr`, in each directed mode as well with `-DMATHRI_TEST_DIR`), on these pairs:
  - random words and close exponents;
  - pairs aimed at binary64 midpoints and values: `y` near `√(m² - x²)`, exact midpoints from Pythagorean triples, and `y` much smaller than `x`, aimed at `x + (k + 1/2)·ulp(x)` or `x + k·ulp(x)`;
  - near the overflow threshold, among subnormals, and around the clamp's exponent gaps;
  - every pair of special words.
- `tests/random_hypot_in.c` for `mathri_hypot_in`: `lo = RD(h)` and `hi = RU(h)` against MPFR, bit for bit, on the same kinds of pairs aimed at binary64 values as well as midpoints, and exact norms in the normal and the subnormal range.
- `tests/vec2.c` (`-DMATHRI_TEST_F64`): every SPMD version against the scalar function, bit for bit, with every layer.
- `tests/rmode.c` (`-DMATHRI_TEST_ARGS2 -DMATHRI_TEST_F64`) for the rounding-mode guard.
- The differential test `tests/diff2.c` (`-DMATHRI_TEST_F64`) against `tests/DiffEval2.lean`.

With `NOFMA=1` the same tests run on the FMA-free variant.
