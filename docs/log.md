# `mathri_log_*`: binary64 natural logarithm

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `log` | 11.8 / 3.4 |
| `mathri_log_cr` | 21.6 / 5.3 |
| `mathri_log_cr_x2` | 23.9 / 4.1 |
| `mathri_log_cr_x4` | 32.2 / 4.0 |
| `mathri_log_cr_x8` | 36.5 / 3.4 |
| `mathri_log_p0` | 15.1 / 3.3 |
| `mathri_log_p0_x2` | 15.3 / 2.2 |
| `mathri_log_p0_x4` | 22.1 / 2.2 |
| `mathri_log_p0_x8` | 25.1 / 1.9 |
| `mathri_log_p1` | 9.5 / 2.5 |
| `mathri_log_p1_x2` | 12.1 / 1.3 |
| `mathri_log_p1_x4` | 16.8 / 1.4 |
| `mathri_log_p1_x8` | 19.2 / 1.4 |

Against `mathri_log2_p0` and `_cr` the product by `log 2` costs about 1 ns of latency; `mathri_log_p1` runs the same program as `mathri_log2_p1`, with other constants.

## Programs

Both functions run a kernel of the binary64 `log2` ([log2.md](log2.md)) up to its result `h + l ≈ log2 x`, and multiply it by `log 2` as a double-double `LH + LL` (`Mathri/Log/F64/Fn.lean`):

    rh = h·LH                                    LH = RN(log 2) = 0x3fe62e42fefa39ef
    t  = fma(h, LL, fma(h, LH, -rh))             LL = 0x3c7abc9e3b39803f; the inner FMA is exact
    p0:  rh + fma(l, LH, t)

`LH + LL` is within 2<sup>-108</sup> of `log 2` and the inner FMA gives `h·LH - rh` exactly (`mul_err_onGrid`). For a kernel within `K·|log2 x|` whose `|l|` is at most `Lr·|log2 x|`, `rh + l·LH + t` is within `(K + 1.45·Lr·2^-55 + 2^-100)·|log x|` of `log x` (`ln_sumG` in `Mathri/Log/F64/Err.lean`), the last FMA rounds `l·LH + t` once and the last addition half an ulp: the result is faithful when `K + Lr·2^-52 + 2^-99 ≤ 2^-54` (`lnP0` in `Mathri/Log/F64/Spec.lean`).

`mathri_log_p0` runs the kernel of `mathri_log2_p0` (`Mathri/Log/F64/P0/Fn.lean`): `K = 1.1·2^-55 + 2^-80`, and `Lr = 0.006`, since its `l` carries `w²·q`. It is faithful with no axiom (`lnpFn_faithful`); the largest error measured is 0.511 ulp. `mathri_log_cr` runs `cr`'s kernel of `log2`, within 37·2<sup>-69</sup>·|log2 x| with `|l| ≤ 2^-12·|log2 x|` (`Mathri.Log2.l64Main_spec`), and `rh + l·LH + t` is within 43·2<sup>-69</sup>·|log x| of `log x` (`ln_sum`): 37 from the kernel, 6 from `l·(LH - log 2)`, the rest below 2<sup>-100</sup>. At `x = 1` every value is 0. The special inputs are `log2`'s, in its shell (`l64Shell`): `±0` give `-∞`, `x < 0` and `-∞` give NaN, `+∞` gives `+∞`, NaN gives NaN.

`mathri_log_p1` is `mathri_log2_p1`'s program in base `e` ([log2.md](log2.md#within-2-ulp)), with its own tables and coefficients (`PE` in `Mathri/Log2/F64/P1/Data.lean`): `CH` the multiple of 2<sup>-42</sup> nearest to `log 2`, so that `k·CH + Lh[j]` stays exact, `CL = RN(log 2 - CH)`, and `C0 = 1`. Off the positive normal numbers it runs `mathri_log_p0`. It is within 2 ulp with no axiom (`Mathri.Log.lq64F_log`); the largest error measured is 0.62 ulp. It skips the product by `log 2` and the double-double of `p0`.

`p0` and `cr` need an FMA, as `log2`'s. Without FMA, `mathri_log_cr` runs its accurate path alone in `log2`'s shell (`lnAccOnlyFn_spec` in `Mathri/Log/F64/CR/NoFma.lean`): correctly rounded under the same axiom, but slow (126 / 111 ns). `mathri_log_p0` runs the FMA-free kernel of `mathri_log2_p0` ([log2.md](log2.md#without-fma)), then the product by `log 2` without FMA (`Mathri/Log/F64/P0/NoFma.lean`):

    h1 = hi(h, 27),  c = hi(LH, 30) = 5814539·2^-23,  cr = RN((LH - c) + LL)
    p0:  h1·c + (l·LH + (h·cr + (h - h1)·c))

`h1·c` and `(h - h1)·c` are exact (`l64n_th`), and `c + cr` is within 2<sup>-70</sup> of `LH + LL`. The sum is within `(K + Lr·2^-51 + 2^-65)·|log x|` of `log x` (`ln_sumN` in `Mathri/Log/F64/P0/NoFma/Err.lean`), and faithful when that is at most 2<sup>-54</sup> (`lnP0N`), which the kernel meets with room: faithful with no axiom (`lnnFn_faithful`). The largest error measured is 0.511 ulp, and it takes 18.9 / 4.7 ns. `mathri_log_p1` runs `mathri_log2_p1`'s FMA-free program in base `e` ([log2.md](log2.md#without-fma)), within 2 ulp with no axiom (`Mathri.Log.lq64nFn_log`); the largest error measured is 0.62 ulp, and it takes 17.6 / 3.5 ns.

## Correct rounding

`mathri_log_cr` runs Ziv's test on the same values, with `e = RN(rh·2^-63)`:

    lb = rh + fma(l, LH, t - e),  ub = rh + fma(l, LH, t + e)

If `lb` and `ub` are the same word, `lb` is `RN(log x)` (`lnZiv`): `rh + d₋ ≤ log x ≤ rh + d₊` for `rh > 0` and the reverse for `rh < 0` (`ln_ziv_real`), since 43 + 16.2 < 63.9 in units of 2<sup>-69</sup>·|log x|, and rounding is monotone. Rounding `l·LH + t` with the test (one rounding for both) is what keeps it within `e`: rounded separately it would cost 16 more units, past `e`. `log2`'s own test (`Mathri.Sin.c64_ziv`, which needs 37) does not apply.

Otherwise it calls the accurate path on the word `log2`'s would get (that of `x'`, its sign bit set when `x` was scaled). It is `log2`'s accurate path up to `T = |S1 - S2| ≈ |log2 x|·2^256` and its sign (`Mathri.Log2.gDiff`), within 2<sup>-120</sup>·|log2 x|·2<sup>256</sup>; then

    T' = ⌊T·C/2^256⌋                         C = ⌊log 2·2^256⌋ (8 limbs, within 2 units)

with the full product by `mulLimbs` and its 8 low limbs dropped, and `log2`'s output rounds `T'/2^256` to nearest-even with the sign (`Mathri.Log2.gOutT`). `±T'` is within (2<sup>-120</sup> + 2<sup>-180</sup>)·|log x|·2<sup>256</sup> of `log x·2^256` (`lnT_err` in `Mathri/Log/F64/CR/Acc.lean`), and the output is `RN(v)` for a `v` within 2<sup>-119</sup>·|log x| of `log x` (`Mathri.Log2.l64OutT_spec`). `C` comes from FloatLib's enclosure of `log 2`, checked by the kernel at 256 bits (`Mathri.Real.ln2_256`). The word program (`gLnAcc`) is printed as the cold function `log_accurate`.

It rests on `Mathri.TMD.log_tmd` in [`Mathri/Log/F64/CR/TMD.lean`](../Mathri/Log/F64/CR/TMD.lean): no finite binary64 `x > 0` has `log x` within 2<sup>-119</sup>·|log x| of a rounding boundary. CORE-MATH's hard cases of `log` (`src/binary64/log/log.wc`) come no closer than 2<sup>-115.02</sup>·|log x| (at `0x1.fd15daa6ce332p+732`), the axiom keeps four bits of margin, and [`tools/tmd_log.c`](../tools/tmd_log.c) re-checks the list with MPFR, along with 2<sup>21</sup> inputs around 1 and around 2<sup>-1022</sup>.

## Interval version

`mathri_log_in` (`Mathri/Log/F64/IN/`, theorem `Mathri.Log.F64.IN.Gen.certified`) returns an enclosure `[lo, hi]` of log x with no finite binary64 strictly inside (`LogSpec64In`). It runs the main path and the accurate path of `mathri_log_cr` without their last rounding, in the shell of `mathri_log2_in` ([log2.md](log2.md#interval-version)): each returns a binary64 `c` and a word `e` whose sign is that of log x - `c`, and the ends are `endsSF(c, e)`.

    x = 1                                  → [+0, +0]
    l' = fma(l, LH, t);  y = rh + l';  d = (rh - y) + l'
    |d| > |y|·2^-62                        → endsSF(y, d)
    else the accurate path, truncated: c = RZ(log x), e = bits(c)

`x = 1` is the only exact result. `rh + l'` is within 60·2<sup>-69</sup>·|log x| of log x: the 43 of `ln_sum` and the rounding of `l·LH + t` into `l'`; past the test, log x is nearer to `rh + l'` than `y` is, so no binary64 lies between them, with no axiom (`lnInFast_encl`, through `log2_in`'s `l64InFast_encl`). The accurate path rounds `T'/2^256` toward zero with `log2_in`'s output (`lnAccIn`, `Mathri/Log/F64/IN/AccOut.lean`) and is printed as the cold function `log_accurate_in`; the truncation is `RZ(log x)` when no binary64 lies within 2<sup>-119</sup>·|log x| of log x.

That is `Mathri.TMD.log_in_tmd` in [`Mathri/Log/F64/IN/TMD.lean`](../Mathri/Log/F64/IN/TMD.lean): `log_tmd` with binary64 numbers in place of midpoints, off `x = 1`. CORE-MATH's list holds the cases of every rounding mode; the closest is `0x1.62a88613629b6p+678`, at 2<sup>-118.03</sup>·|log x|, one bit inside the bound, and `tools/tmd_log.c in` re-checks the list.

Without FMA, `mathri_log_in` runs the accurate path on every input but `1`, as `mathri_log_cr` does.
