# `mathri_exp_*`: binary64 exponential

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is ns per call with each input depending on the previous result, throughput ns per element.

| Function | Latency / throughput (ns) |
|---|---|
| libm `exp` | 15.4 / 3.6 |
| `mathri_exp_cr` | 13.6 / 3.2 |
| `mathri_exp_cr_x2` | 14.9 / 2.5 |
| `mathri_exp_cr_x4` | 20.5 / 2.5 |
| `mathri_exp_cr_x8` | 25.9 / 2.5 |
| `mathri_exp_p0` | 13.4 / 2.9 |
| `mathri_exp_p0_x2` | 14.5 / 1.8 |
| `mathri_exp_p0_x4` | 20.8 / 1.8 |
| `mathri_exp_p0_x8` | 23.1 / 1.8 |
| `mathri_exp_p1` | 8.0 / 1.5 |
| `mathri_exp_p1_x2` | 8.4 / 0.86 |
| `mathri_exp_p1_x4` | 13.6 / 0.97 |
| `mathri_exp_p1_x8` | 16.3 / 0.97 |

Against `mathri_exp2_*` the reduction takes five operations (a multiplication, an addition, a subtraction and two FMAs) where `exp2`'s takes three.

## Programs

Both functions evaluate `e^x` as `2^(x/log 2)` on one fast path (`Mathri/Exp/F64/Fn.lean`). Its kernel reduces `x` by multiples of `log 2/4096` (Cody–Waite), then runs the binary64 `exp2`'s table product and the rest of its main path ([exp2.md](exp2.md)) on `x/log 2`:

    s  = x·INV + 1.5·2^52;  k = s - 1.5·2^52           k = round(4096x/log 2), INV ≈ 4096/log 2
    zh = fma(-k, L2H, x)                               exact
    z  = fma(-k, L2L, zh)                              z ≈ x - k·log 2/4096, |z| ≤ 0.7·2^-13
    th + tl ≈ T0[i0]·T1[i1]                            exp2's tables, k = 4096·ie + 64·i0 + i1
    q  = z·(C2 + z·(C3 + z·C4))                        (e^z - 1 - z)/z
    fl = fma(th·z, q, th·z) + tl,  y = th + fl         ≈ e^z·2^(i0/64 + i1/4096) = 2^(x/log 2 - ie)

The word of `s` ends in `k` as that of `exp2`'s `s` does, so the indices and `ie` are read off it the same way. `zh` is exact: `L2H` is a multiple of 2<sup>-65</sup>, and `x` one of 2<sup>-66</sup> unless `k = 0`. `INV`, `L2H`, `L2L` and the coefficients (`1/2` and the binary64 values nearest to `1/6` and `1/24`) come from [`tools/synth_exp.py`](../tools/synth_exp.py), and the kernel checks them against both ends of the 128-bit enclosure of log 2 (`Ef64Inst` in `Mathri/Exp/F64/Kernel.lean`). `th + fl` is within 44·2<sup>-69</sup> of 2<sup>x/log 2 - ie</sup>, relatively (`efKer64_spec`): the reduction adds about 2<sup>-67</sup> to the error of `exp2`'s kernel, and the main paths of `exp2` were proved for any kernel within that bound.

The ends of the range are irrational, and the program tests `x` against the binary64 values around them: `x ≥ 0x1.62e42fefa39fp9` (the least binary64 above 1024·log 2) and `+∞` give `+∞`; `x ≤ -0x1.74910d52d3052p9` (the greatest binary64 below −1075·log 2) and `-∞` give `+0`; `|x| < 2^-56` gives `1`; NaN gives NaN. The results below 2<sup>-1022</sup> (`x < -0x1.6232bdd7abcd2p9`, about −1022·log 2) are rounded once onto the subnormal grid, as in `exp2`.

So `mathri_exp_p0` is faithful with no axiom. Both functions need an FMA (`zh`, `z`, `tl` and `fl`); see [Without FMA](#without-fma).

## `p1`

`mathri_exp_p1` runs the reduction above with multiples of `log 2/256` where `|x| < 700`, then `exp2`'s `p1` table and last step ([exp2.md](exp2.md#p1)), and is `mathri_exp_p0` elsewhere (`Mathri/Exp/F64/P1/Fn.lean`):

    s  = fma(x, INV, 1.5·2^52);  n = s - 1.5·2^52       n = round(256x/log 2), INV ≈ 256/log 2
    zh = fma(-n, L2H, x);  z = fma(-n, L2L, zh)         z ≈ x - n·log 2/256, |z| ≤ 1.355·2^-10
    t  = 2^⌊n/256⌋·T[n mod 256]                         read from the word of s
    q  = fma(z, fma(z, fma(z, C4, C3), C2), 1)          (e^z - 1)/z, Horner
    y  = fma(t, z·q, t)

`INV`, `L2H` and `L2L` are `mathri_exp_p0`'s divided by 16, and `C2 … C4` its coefficients. `p = z·q` is within 46·2<sup>-60</sup> of `e^zt - 1`, `zt` the exact `x - n·log 2/256`: 44 for the polynomial (its missing degree-5 term), 1 for the roundings, 1 for `z - zt`. The last step of `exp2_p1` then gives 15/8 ulp (`efP1Fn_spec`): `p1`. The random tests find at most 1.33 ulp.

It uses FMA; without it, `mathri_exp_p1` is served as described in [Without FMA](#without-fma).

## Correct rounding

`mathri_exp_cr` runs the fast path with `exp2`'s Ziv test, and otherwise, and for every subnormal result, an accurate path: a straight-line integer program, `exp2`'s accurate path after a reduction of its own (`Mathri/Exp/F64/CR/AccRed.lean`, `LinRed.lean`):

    A  = m·2^(E-967)                                    the significand and exponent of |x|, A < 2^118
    P  = ⌊A·I/2^128⌋,  I = ⌊2^148/log 2⌋                 ≈ |x|/log 2·2^128, I from the 192-bit enclosure
    Y  = 2^139 + P  or  2^139 - 2 - P                   ≈ (x/log 2 + 2048)·2^128, from below

`Y` lies at most 2 units below `(x/log 2 + 2048)·2^128` (`ae64Red_spec`), and `exp2`'s accurate path was proved for any such `Y` (`a64AccY_spec`): it splits `Y` into `ie + i0/64 + u` and computes `2^(x/log 2)` from below, within about 2<sup>-124</sup> relatively, then rounds half up straight into the word of the result. The input sits 2<sup>-127</sup> at most below `x/log 2`, which moves `2^(x/log 2)` by less than 2<sup>-126</sup> relatively, inside the same budget. `ie` stays in range: the binary64 values above −1075·log 2 are at least 2<sup>-100</sup>·log 2 above it (`exp_lo_margin`).

It rests on `Mathri.TMD.exp_tmd` in [`Mathri/Exp/F64/CR/TMD.lean`](../Mathri/Exp/F64/CR/TMD.lean): no binary64 `x` in `(-1075·log 2, 1024·log 2)` with `|x| ≥ 2^-56` has `e^x` within 2<sup>-118</sup>·e<sup>x</sup> of a rounding boundary. CORE-MATH's hard cases of `exp` (`src/binary64/exp/exp.wc`) come no closer than 2<sup>-111.69</sup>·e<sup>x</sup>, and [`tools/tmd_exp.c`](../tools/tmd_exp.c) re-checks the list with MPFR, along with the inputs around the two crossings of tiny inputs with a midpoint and around both ends of the range.

## Without FMA

Without FMA, `mathri_exp_p0` and `mathri_exp_cr` run the same programs with three changes to the kernel (`efnKer64` in `Mathri/Exp/F64/NoFma/Kernel.lean`):

* The reduction splits `log 2/4096` as `L2H + L2L` with a 30-bit `L2H = N/2^42`, so `kd·L2H` is exact (`|k| < 2^23`) and `zh = x - kd·L2H` is exact as with FMA; `z = zh - RN(kd·L2L)` is within 2<sup>-67</sup> + 2<sup>-72</sup> of `x - k·log 2/4096` (`ef64n_z` in `Red.lean`). The kernel checks `L2H + L2L` against the enclosure of `log 2` (`Ef64nRedInst`).
* The table product is `exp2`'s without FMA ([exp2.md](exp2.md#without-fma)), within 2<sup>-70</sup>.
* `m = tz + RN(tz·q)` replaces `fma(tz, q, tz)`: `tz·q` is below 2<sup>-26</sup>, so its rounding adds under 2<sup>-79</sup> (`ef64nFl`).

`ef64Main_real` takes all three and still gives `44·2^-69`, so the proofs of `p0` and `cr`, which take any kernel that meets it (`efFG_spec`, `efCRFG_spec`), apply unchanged (`Mathri/Exp/F64/NoFma.lean`). The largest error measured for `p0` is 0.750 ulp, on subnormal results, as with FMA. They take 16.2 / 3.1 ns (`p0`) and 19.0 / 4.1 ns (`cr`), against 13.1 / 3.0 and 13.3 / 3.2 with FMA on the same machine. `mathri_exp_p1` keeps FMA in its polynomial; without FMA, `p0` serves it.
