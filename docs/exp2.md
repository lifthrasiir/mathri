# `mathri_exp2_*`: binary64 base-2 exponential

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `exp2` | 10.1 / 1.5 |
| `mathri_exp2_cr` | 11.7 / 3.1 |
| `mathri_exp2_cr_x2` | 13.2 / 2.5 |
| `mathri_exp2_cr_x4` | 19.5 / 2.4 |
| `mathri_exp2_cr_x8` | 24.2 / 2.4 |
| `mathri_exp2_p0` | 12.1 / 2.5 |
| `mathri_exp2_p0_x2` | 13.0 / 1.8 |
| `mathri_exp2_p0_x4` | 18.6 / 1.8 |
| `mathri_exp2_p0_x8` | 22.5 / 1.8 |
| `mathri_exp2_p1` | 6.6 / 1.5 |
| `mathri_exp2_p1_x2` | 7.0 / 0.74 |
| `mathri_exp2_p1_x4` | 12.3 / 0.92 |
| `mathri_exp2_p1_x8` | 17.0 / 0.99 |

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

So `mathri_exp2_p0` is faithful with no axiom. Both functions need an FMA (`tl`); see [Without FMA](#without-fma).

## `p1`

`mathri_exp2_p1` replaces the double-double tables with one table where `|x| < 1012`, and is `mathri_exp2_p0` elsewhere (`Mathri/Exp2/F64/P1/Fn.lean`):

    s = x + 1.5·2^44;  r = x - (s - 1.5·2^44)       n = round(256x), r = x - n/256 exactly, |r| ≤ 2^-9
    t = ofBits(bits(T[n mod 256]) + ⌊n/256⌋·2^52)    = 2^⌊n/256⌋·T[n mod 256], read from the word of s
    q = fma(r, fma(r, fma(r, C4, C3), C2), C1)        (2^r - 1)/r, Horner
    y = fma(t, r·q, t)

`T[j]` is the binary64 nearest to 2<sup>j/256</sup>, written by [`tools/synth_exp2_p1.py`](../tools/synth_exp2_p1.py) to `Mathri/Exp2/F64/P1/Data.lean` and checked by the kernel against 256th powers; `Cᵢ` are `mathri_exp2_p0`'s coefficients, the binary64 values nearest to (ln 2)<sup>i</sup>/i!. The bound below 1012 keeps `t` and `t·r·q` normal. The table's rounding costs up to 1 ulp (none at `j = 0`, where `T[0] = 1`), the final rounding 1/2 and the polynomial, dominated by its missing degree-5 term, 3/8: within 15/8 ulp of 2<sup>x</sup> (`e64p1Fn_spec`), so `p1`. The random tests find at most 1.33 ulp.

It uses FMA; without it, `mathri_exp2_p1` is served as described in [Without FMA](#without-fma).

## Correct rounding

`mathri_exp2_cr` runs the fast path with Ziv's test: with `e = th·2^-63`, if `th + (fl - e)` and `th + (fl + e)` round to the same binary64, that is the correctly rounded `2^(x - ie)`, and scaling is exact. Otherwise, and for every subnormal result, it calls the accurate path, a straight-line integer program (`Mathri/Exp2/F64/CR/Acc.lean`, `LinAcc.lean`):

    Y  = (x + 2048)·2^128                               exact, from the word of x
    x  = ie + i0/64 + u,  u < 2^-6                      the fields of Y
    p  ≈ (2^u - 1)·2^128                                degree 13 in u, truncated 128-bit products
    R  = A[i0] + p + A[i0]·p/2^128 ≈ (2^(x - ie) - 1)·2^128,  A[i] = ⌊(2^(i/64) - 1)·2^128⌋

and rounds `2^128 + R` half up at bit 53 (or at the subnormal bit), straight into the word of the result. Every approximation is from below, within about 2<sup>-124</sup> relatively.

It rests on `Mathri.TMD.exp2_tmd` in [`Mathri/Exp2/F64/CR/TMD.lean`](../Mathri/Exp2/F64/CR/TMD.lean): no binary64 `x` in `(-1075, 1024)` with `|x| ≥ 2^-56` has `2^x` within 2<sup>-118</sup>·2<sup>x</sup> of a rounding boundary. CORE-MATH's hard cases of `exp2` (`src/binary64/exp2/exp2.wc`) come no closer than 2<sup>-112.54</sup>·2<sup>x</sup>, the axiom keeps five bits of margin, and [`tools/tmd_exp2.c`](../tools/tmd_exp2.c) re-checks the list with MPFR along with 2<sup>20</sup> inputs on each side of 0.

## Interval version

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

## Without FMA

Only the low part `tl` of the table product needs an FMA. Without it, `mathri_exp2_p0` and `mathri_exp2_cr` run the same programs with the product split as in `log2` ([log2.md](log2.md#without-fma), `Mathri.NoFma.nf_prod2`), then summed by Fast2Sum (`e64nTT` in `Mathri/Exp2/F64/NoFma/Kernel.lean`):

    p  = hi(t0h, 27)·hi(t1h, 26)                                    exact
    u  = (hi(t0h, 27)·(t1h - hi(t1h, 26)) + (t0h - hi(t0h, 27))·t1h) + (t0h·t1l + t0l·t1h)
    th = p + u,  tl = (p - th) + u                                  exact: p and th are multiples of 2^-53

`th + tl` is within 2<sup>-71</sup> of the product of the double-doubles (`e64nTT_spec`), in place of 2<sup>-100</sup>. The rest of the kernel's proof takes up to 2<sup>-70</sup> (`e64Fl`), so the kernel keeps the bound `37·2^-69` (`e64nKer_spec`), and the proofs of `p0` and `cr`, which take any kernel that meets it (`e64FG_spec`, `e64CRFG_spec`), apply unchanged (`Mathri/Exp2/F64/NoFma.lean`). The largest error measured for `p0` is 0.750 ulp, on subnormal results, as with FMA. They take 15.3 / 3.0 ns (`p0`) and 14.8 / 3.6 ns (`cr`), against 12.2 / 2.5 and 11.9 / 3.3 with FMA on the same machine. `mathri_exp2_p1`'s polynomial is a chain of FMAs; without FMA, `p0` serves it.
