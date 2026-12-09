# `mathri_log_*`: binary64 natural logarithm

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `log` | 12.2 / 3.4 |
| `mathri_log_cr` | 22.0 / 5.4 |
| `mathri_log_cr_x2` | 24.3 / 3.9 |
| `mathri_log_cr_x4` | 30.8 / 3.9 |
| `mathri_log_cr_x8` | 35.6 / 3.3 |
| `mathri_log_p0` | 15.3 / 3.3 |
| `mathri_log_p0_x2` | 15.9 / 2.1 |
| `mathri_log_p0_x4` | 22.5 / 2.2 |
| `mathri_log_p0_x8` | 25.6 / 1.9 |

Against `mathri_log2_*` the product by `log 2` costs about 1 ns of latency.

## Programs

Both functions run a kernel of the binary64 `log2` ([log2.md](log2.md)) up to its result `h + l ≈ log2 x`, and multiply it by `log 2` as a double-double `LH + LL` (`Mathri/Log/F64/Fn.lean`):

    rh = h·LH                                    LH = RN(log 2) = 0x3fe62e42fefa39ef
    t  = fma(h, LL, fma(h, LH, -rh))             LL = 0x3c7abc9e3b39803f; the inner FMA is exact
    p0:  rh + fma(l, LH, t)

`LH + LL` is within 2<sup>-108</sup> of `log 2` and the inner FMA gives `h·LH - rh` exactly (`mul_err_onGrid`). For a kernel within `K·|log2 x|` whose `|l|` is at most `Lr·|log2 x|`, `rh + l·LH + t` is within `(K + 1.45·Lr·2^-55 + 2^-100)·|log x|` of `log x` (`ln_sumG` in `Mathri/Log/F64/Err.lean`), the last FMA rounds `l·LH + t` once and the last addition half an ulp: the result is faithful when `K + Lr·2^-52 + 2^-99 ≤ 2^-54` (`lnP0` in `Mathri/Log/F64/Spec.lean`).

`mathri_log_p0` runs the kernel of `mathri_log2_p0` (`Mathri/Log/F64/P0/Fn.lean`): `K = 1.1·2^-55 + 2^-80`, and `Lr = 0.006`, since its `l` carries `w²·q`. It is faithful with no axiom (`lnpFn_faithful`); the largest error measured is 0.511 ulp. `mathri_log_cr` runs `cr`'s kernel of `log2`, within 37·2<sup>-69</sup>·|log2 x| with `|l| ≤ 2^-12·|log2 x|` (`Mathri.Log2.l64Main_spec`), and `rh + l·LH + t` is within 43·2<sup>-69</sup>·|log x| of `log x` (`ln_sum`): 37 from the kernel, 6 from `l·(LH - log 2)`, the rest below 2<sup>-100</sup>. At `x = 1` every value is 0. The special inputs are `log2`'s, in its shell (`l64Shell`): `±0` give `-∞`, `x < 0` and `-∞` give NaN, `+∞` gives `+∞`, NaN gives NaN.

Both functions need an FMA, as `log2`'s; there is no FMA-free variant yet.

## Correct rounding

`mathri_log_cr` runs Ziv's test on the same values, with `e = RN(rh·2^-63)`:

    lb = rh + fma(l, LH, t - e),  ub = rh + fma(l, LH, t + e)

If `lb` and `ub` are the same word, `lb` is `RN(log x)` (`lnZiv`): `rh + d₋ ≤ log x ≤ rh + d₊` for `rh > 0` and the reverse for `rh < 0` (`ln_ziv_real`), since 43 + 16.2 < 63.9 in units of 2<sup>-69</sup>·|log x|, and rounding is monotone. Rounding `l·LH + t` with the test (one rounding for both) is what keeps it within `e`: rounded separately it would cost 16 more units, past `e`. `log2`'s own test (`Mathri.Sin.c64_ziv`, which needs 37) does not apply.

Otherwise it calls the accurate path on the word `log2`'s would get (that of `x'`, its sign bit set when `x` was scaled). It is `log2`'s accurate path up to `T = |S1 - S2| ≈ |log2 x|·2^256` and its sign (`Mathri.Log2.gDiff`), within 2<sup>-120</sup>·|log2 x|·2<sup>256</sup>; then

    T' = ⌊T·C/2^256⌋                         C = ⌊log 2·2^256⌋ (8 limbs, within 2 units)

with the full product by `mulLimbs` and its 8 low limbs dropped, and `log2`'s output rounds `T'/2^256` to nearest-even with the sign (`Mathri.Log2.gOutT`). `±T'` is within (2<sup>-120</sup> + 2<sup>-180</sup>)·|log x|·2<sup>256</sup> of `log x·2^256` (`lnT_err` in `Mathri/Log/F64/CR/Acc.lean`), and the output is `RN(v)` for a `v` within 2<sup>-119</sup>·|log x| of `log x` (`Mathri.Log2.l64OutT_spec`). `C` comes from FloatLib's enclosure of `log 2`, checked by the kernel at 256 bits (`Mathri.Real.ln2_256`). The word program (`gLnAcc`) is printed as the cold function `log_accurate`.

It rests on `Mathri.TMD.log_tmd` in [`Mathri/Log/F64/CR/TMD.lean`](../Mathri/Log/F64/CR/TMD.lean): no finite binary64 `x > 0` has `log x` within 2<sup>-119</sup>·|log x| of a rounding boundary. CORE-MATH's hard cases of `log` (`src/binary64/log/log.wc`) come no closer than 2<sup>-115.02</sup>·|log x| (at `0x1.fd15daa6ce332p+732`), the axiom keeps four bits of margin, and [`tools/tmd_log.c`](../tools/tmd_log.c) re-checks the list with MPFR, along with 2<sup>21</sup> inputs around 1 and around 2<sup>-1022</sup>.
