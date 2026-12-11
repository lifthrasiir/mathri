# `mathri_hypot_*`: binary64 Euclidean norm

`hypot(x, y)` is `√(x² + y²)`, without overflow or underflow in between. The promise (`Mathri/Hypot/Spec.lean`): for finite `x` and `y`, `mathri_hypot_cr` returns `RN(√(x² + y²))`, which is `+∞` from the overflow threshold `2^1024 - 2^970` up; `mathri_hypot_pN` returns a finite value within 2<sup>N</sup> ulp of the norm, or `+∞` where a value within that bound lies past the largest finite value. An infinity gives `+∞` even with a NaN, otherwise a NaN gives NaN, and two zeros give `+0`. `mathri_hypot_in` returns an enclosure `[lo, hi]` of the norm with no finite binary64 strictly inside (`HypotSpec64In`): here always `lo = RD(h)` and `hi = RU(h)`, so `lo = hi` exactly when the norm is a binary64, and `[0x1.fffffffffffffp1023, +∞]` above the largest finite value; the special cases give `[+∞, +∞]`, `[NaN, NaN]` and `[+0, +0]`.

## Timings

On an Apple M4, `|x|, |y| ≤ 1`, measured as in the [README](../README.md#functions) with the latency chained through `x`: latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `hypot` | 9.9 / 1.2 |
| `mathri_hypot_cr` | 13.6 / 1.8 |
| `mathri_hypot_cr_x2` | 15.8 / 2.7 |
| `mathri_hypot_cr_x4` | 25.1 / 2.7 |
| `mathri_hypot_cr_x8` | 32.1 / 3.4 |
| `mathri_hypot_in` | 18.0 / 2.9 |
| `mathri_hypot_in_x2` | 19.9 / 4.1 |
| `mathri_hypot_in_x4` | 33.7 / 4.6 |
| `mathri_hypot_in_x8` | 39.3 / 4.8 |
| `mathri_hypot_p45` | 6.1 / 1.6 |
| `mathri_hypot_p45_x2` | 7.1 / 1.0 |
| `mathri_hypot_p45_x4` | 12.1 / 1.1 |
| `mathri_hypot_p45_x8` | 15.7 / 1.2 |
| `mathri_hypot_p49` | 4.0 / 0.95 |
| `mathri_hypot_p49_x2` | 4.2 / 0.72 |
| `mathri_hypot_p49_x4` | 9.8 / 0.63 |
| `mathri_hypot_p49_x8` | 10.2 / 0.70 |

Without FMA (`-DMATHRI_NO_FMA`), `mathri_hypot_cr` takes 18.9 / 3.1 ns, and its vector versions 19.4 / 3.7 (`_x2`), 29.0 / 3.7 (`_x4`) and 40.5 / 4.5 (`_x8`); `mathri_hypot_in` takes 25.4 / 4.1 ns, and its vector versions 24.4 / 5.0 (`_x2`), 33.6 / 5.1 (`_x4`) and 50.4 / 6.1 (`_x8`); the other two are unchanged.

## Programs

Three programs (`Mathri.Registry.hypot`), and the interval version `mathri_hypot_in` (`Mathri.Registry.inFams`, theorem `Mathri.Hypot.F64.hypotIn_spec`):

| Names | Program | Theorem |
|---|---|---|
| `_cr`, `_p0` … `_p44` | `mathri_hypot_cr` | `Mathri.Hypot.F64.hypotCR_spec` |
| `_p45` … `_p48` | `mathri_hypot_p45` | `Mathri.Hypot.F64.hypotP45_spec` |
| `_p49` … `_p51` | `mathri_hypot_p49` | `Mathri.Hypot.F64.hypotP49_spec` |

`mathri_hypot_cr` uses FMA; its FMA-free variant (`crNoFma` in `Mathri/Hypot/F64/CR/Gen.lean`) has the same name and theorem and gives the same bits. The other two use no FMA.

All three share one shell (`hShell` in `Mathri/Hypot/F64/Fn.lean`), which sends the finite pairs to a kernel and decides the rest from the words:

    wx = bits(x) & 0x7fffffffffffffff, wy = bits(y) & 0x7fffffffffffffff
    x, y finite         → the kernel (wx + 2^52 and wy + 2^52 both below 2^63)
    x = ±∞ or y = ±∞    → +∞
    otherwise           → NaN

### Correctly rounded

`mathri_hypot_cr` (`Mathri/Hypot/F64/CR/`) orders the words `wM ≥ wm` of `|x|` and `|y|`, with values `X ≥ Y` and exponent fields `fx ≥ fy`, and splits the range (`CR/Spec.lean`):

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

### Interval version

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
- `tests/random_hypot.c` against MPFR (bit for bit for `_cr`), on these pairs:
  - random words and close exponents;
  - pairs aimed at binary64 midpoints: `y` near `√(m² - x²)`, exact midpoints from Pythagorean triples, and `y` much smaller than `x`, aimed at `x + (k + 1/2)·ulp(x)`;
  - near the overflow threshold, among subnormals, and around the clamp's exponent gaps;
  - every pair of special words.
- `tests/random_hypot_in.c` for `mathri_hypot_in`: `lo = RD(h)` and `hi = RU(h)` against MPFR, bit for bit, on the same kinds of pairs aimed at binary64 values as well as midpoints, and exact norms in the normal and the subnormal range.
- `tests/vec2.c` (`-DMATHRI_TEST_F64`): every SPMD version against the scalar function, bit for bit, with every layer.
- `tests/rmode.c` (`-DMATHRI_TEST_ARGS2 -DMATHRI_TEST_F64`) for the rounding-mode guard.
- The differential test `tests/diff2.c` (`-DMATHRI_TEST_F64`) against `tests/DiffEval2.lean`.

With `NOFMA=1` the same tests run on the FMA-free variant.
