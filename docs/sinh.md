# `mathri_sinh_*`, `mathri_cosh_*`, `mathri_tanh_*`: binary64 hyperbolic functions

Each function has its public names: `mathri_<f>_p0` (faithful, no axiom) and `mathri_<f>_cr` (correctly rounded under `Mathri.TMD.<f>_tmd`), the ladders in [`Mathri/Registry.lean`](../Mathri/Registry.lean). The programs use FMA; without it each runs its own FMA-free program ([Without FMA](#without-fma)).

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions). Latency is ns per call with each input depending on the previous result, throughput ns per element. The first column runs the programs with FMA, the second the FMA-free ones (`-DMATHRI_NO_FMA`).

| Function | With FMA (ns) | Without FMA (ns) |
|---|---|---|
| libm `sinh` | 13.3 / 3.2 | |
| `mathri_sinh_cr` | 17.4 / 5.9 | 20.0 / 7.2 |
| `mathri_sinh_cr_x2` | 23.5 / 5.6 | 26.4 / 6.4 |
| `mathri_sinh_cr_x4` | 35.9 / 5.6 | 39.8 / 6.3 |
| `mathri_sinh_cr_x8` | 51.2 / 5.4 | 57.2 / 6.0 |
| `mathri_sinh_p0` | 14.9 / 3.9 | 17.3 / 4.8 |
| `mathri_sinh_p0_x2` | 17.4 / 3.7 | 20.3 / 4.5 |
| `mathri_sinh_p0_x4` | 27.8 / 3.6 | 30.9 / 4.3 |
| `mathri_sinh_p0_x8` | 37.1 / 3.4 | 43.2 / 4.1 |
| libm `cosh` | 12.8 / 3.2 | |
| `mathri_cosh_cr` | 37.3 / 27.4 | 40.0 / 29.1 |
| `mathri_cosh_cr_x2` | 64.4 / 27.2 | 65.7 / 27.3 |
| `mathri_cosh_cr_x4` | 113.3 / 25.8 | 114.8 / 26.5 |
| `mathri_cosh_cr_x8` | 216.7 / 26.1 | 217.6 / 27.0 |
| `mathri_cosh_p0` | 13.1 / 3.5 | 16.4 / 4.6 |
| `mathri_cosh_p0_x2` | 13.8 / 2.9 | 17.0 / 3.7 |
| `mathri_cosh_p0_x4` | 22.5 / 2.9 | 25.7 / 3.7 |
| `mathri_cosh_p0_x8` | 35.3 / 3.1 | 38.7 / 3.8 |
| libm `tanh` | 13.1 / 3.1 | |
| `mathri_tanh_cr` | 59.2 / 42.5 | 65.7 / 44.7 |
| `mathri_tanh_cr_x2` | 97.6 / 41.2 | 98.7 / 41.0 |
| `mathri_tanh_cr_x4` | 166.7 / 40.2 | 169.9 / 39.4 |
| `mathri_tanh_cr_x8` | 312.9 / 38.4 | 324.5 / 39.6 |
| `mathri_tanh_p0` | 21.0 / 3.7 | 28.7 / 5.5 |
| `mathri_tanh_p0_x2` | 22.2 / 3.0 | 26.5 / 4.1 |
| `mathri_tanh_p0_x4` | 28.5 / 3.0 | 33.5 / 4.0 |
| `mathri_tanh_p0_x8` | 34.5 / 2.9 | 40.6 / 3.7 |

## Programs

The three functions work on `a = |x|` from its word `ax = bits(x) & 0x7fff…`, with the sign of `x` put back at the end for `sinh` and `tanh` (`Mathri.Atan.a64Sgn`), and run the kernel of the binary64 `exp` (`efKer64`, [exp.md](exp.md)): `(th, fl, sb)` with `th + fl` within `44·2^-69` of `2^(x/log 2 - ie)`, relatively, and `ie` in the word `sb`. Its output scaled by `q = 2^(ie - 1)` costs nothing: `q` is the word of 0.5 plus `ie·2^52`, and `th·q` is exact. The promises are `SinhSpec64`, `CoshSpec64` and `TanhSpec64` of [`Mathri/Sinh/Spec.lean`](../Mathri/Sinh/Spec.lean), with `p = 0`.

### `cosh`

`Mathri/Sinh/F64/Fn.lean`, `Kernel.lean` and `Spec.lean`:

    a < 26:   kernels on a and -a, (th⁺, fl⁺, sb⁺) and (th⁻, fl⁻, sb⁻)
              P = th⁺·q⁺,  N = th⁻·q⁻                         exact (|ie±| ≤ 38)
              s = P + N,  e = P + N - s                        Fast2Sum, the larger of P and N first
              y = s + (e + (fl⁺·q⁺ + fl⁻·q⁻))                 ≈ (e^a + e^-a)/2
    a ≥ 26:   kernel on h = a·0.5 (exact):  (th, fl, sb)
              hi = th·th,  lo = fma(th, th, -hi)               exact
              z  = hi + (lo + fl·((th + th) + fl))             ≈ (th + fl)² ≈ 2^(a/log 2 - 2·ie)
              y  = z·2^(2·ie - 1)                              by adding (2·ie - 1)·2^52 to the word of z

The big path drops `e^-a`, at most `2^-74·e^a`, and squares `e^(a/2)`, since `e^a` itself may lie past the kernel's range (`a < 1024·log 2`). The middle path rounds to within `c·2^-59` of `c = (e^a + e^-a)/2` before its last addition, which is then faithful (`chMid_spec`, with `chMid_real`; the Fast2Sum is exact by `chErr_spec`); on the big path `hi + t` is within `2^-58` of `T²`, `T = 2^(a/(2·log 2) - ie)` (`chBig_spec`, `chSq_real`), and `T² = 2^(X - 2·ie)` is `c/2^(2·ie - 1)` up to `2^-74` relatively, so the rounding is within an ulp, and the word adds `2·ie - 1` to the exponent exactly (`scale_word`) below `2^1024` (`chFinal`).

The ends of the range are on the words: `ax ≥ 0x408633ce8fb9f87e` (`≥ 1025·log 2`, where `cosh x ≥ 2^1024`) gives `+∞`, and so does `±∞`; the kernel of `exp` takes `x < 1024·log 2`, and `cosh` is finite up to `0x408633ce8fb9f87d`, about `1025·log 2`, which is why the big path squares `e^(a/2)` (`a/2` is exact, and there `a/log 2 ≤ 1025 - 2^-44`). NaN gives NaN. `coshF64_spec` and `coshFn64_spec` in `Spec.lean`; the program is `Mathri.Sinh.F64.Inst.cosh_p0`. The largest error measured by the random tests is 0.5003 ulp.

### `sinh`

`Mathri/Sinh/F64/SinhFn.lean`, `SinhPoly.lean`, `SinhKernel.lean` and `SinhSpec.lean`:

    a < 2^-26:   x                                   (±0 and subnormals included)
    a < 1/8:     y = a + a·a²·(S3 + a²·(S5 + a²·(S7 + a²·S9)))
    a < 26:      kernels on a and -a as for cosh, P > N
                 s = P - N,  e = (P - s) - N                    Fast2Sum
                 y = s + (e + (fl⁺·q⁺ - fl⁻·q⁻))                ≈ (e^a - e^-a)/2
    a ≥ 26:      cosh's big path (below 0x408633ce8fb9f87e)

`S3 … S9` are the binary64 values nearest to `1/6`, `1/120`, `1/5040` and `1/362880`, with no FMA in the polynomial; `shPoly64_spec` checks them against rational bounds. Before its last rounding, `a + n` is within `2^-54·sinh a` of `sinh a` (`sh_outer64`): the truncation after `a^9` is below `2^-55·a`, and the roundings of `n ≈ a³/6` cost `u·a³ ≤ 2^-59·a`. The Horner part is that of the binary32 `sinh` ([sinhf.md](sinhf.md), `sh_horner`). Below `2^-26`, `x` is within `2^-54` of `sinh x` relatively (`sinh_tiny`). On the middle path `P > N`, so the Fast2Sum of the difference is exact (`shErr_spec`); `e^2a ≥ 5/4` from `a = 1/8` up, so `A + B ≤ 9·(A - B)` for `A = e^a/2` and `B = e^-a/2`, and the rest is within `(A + B)·2^-59` of `A - B` before the last addition (`shMid_real`, `shMid_spec`). On the big path `e^-a/2` is below `2^-74·sinh a`, so `cosh`'s path serves, with `c/2^(2·ie - 1)` now within `2^-74` below `T²` instead of above (`shFinal`, `shBig_spec`).

`ax ≥ 0x408633ce8fb9f87e` gives `±∞` (there `a/log 2 ≥ 1025 + 2^-46`, so `sinh a ≥ 2^1024`: `sinh_ge_of_word`), and so does `±∞`; NaN gives NaN, `±0` give `±0`. `sinhF64_spec` and `sinhFn64_spec` in `SinhSpec.lean`; the program is `Mathri.Sinh.F64.Inst.sinh_p0`. The largest error measured is 0.6968 ulp.

### `tanh`

`Mathri/Sinh/F64/P0/TanhFn.lean`, `TanhPoly.lean`, `TanhDiv.lean` and `TanhSpec.lean`, on the shell, the exp path and the real facts of `Mathri/Sinh/F64/TanhFn.lean`, `TanhKernel.lean` and `TanhSpec.lean`:

    a < 2^-27:   x
    a < 1/8:     z = a·a,  az = a·z,  z2 = z·z
                 h = fma(z2·z2, fma(z2, C15, fma(z, C13, C11)), fma(z2, fma(z, C9, C7), fma(z, C5, C3)))
                 y = fma(az, h, a)
    a < 19.06…:  the exp path below                       (word 0x40330fc1931f09ca)
    otherwise:   ±1                                       (±∞ included)

`C3 … C15` are the binary64 Taylor coefficients of `tanh` (`-1/3, 2/15, -17/315, …`, rounded). On the polynomial path Estrin's scheme puts `h` within `2^-52` of `P(s)`, `s = a²` (`th_estrin` in `P0/TanhPoly.lean`, each step's error listed in the file's header), and `az·h` within `a·s·2^-50` of `a·s·P(s)` (`th_azh`), so `a + az·h` is within `a·2^-56` of `a·(1 + s·P(s))`, itself within `a·2^-58` of `tanh a` (`tanh_poly` in `Mathri/Real/Tanh.lean`, from Taylor's polynomials of `e^±a` to degree 13), and the last FMA rounds faithfully (`thPolyE_spec`). Below `2^-27`, `x` is within `|x|³/2` of `tanh x` (`tanh_tiny`), so within `2^-53` relatively.

The exp path runs the kernel at `-2a = -(a + a)` (exact): `(th, fl, sb)`, `th + fl ≈ 2^(-2a/log 2 - ie)`, and `tanh a = (1/2 - A)/(1/2 + A)` with `A = e^(-2a)/2` (`tanh_exp`):

    q  = 2^(ie - 1) from the word;  P = th·q  (exact),  F = fl·q
    Ph = P + F,  Pl = F - (Ph - P)                          Fast2Sum, exact
    nh = 0.5 - Ph,  nl = ((0.5 - nh) - Ph) - Pl             (0.5 - nh) - Ph exact
    dh = 0.5 + Ph,  dl = (Ph - (dh - 0.5)) + Pl             Ph - (dh - 0.5) exact
    inv = 1/dh,  q0 = nh·inv
    y  = fma(fma(-q0, dh, nh) + fma(-q0, dl, nl), inv, q0)  ≈ (nh + nl)/(dh + dl)

`Ph + Pl` is within `60·2^-69·A + 2^-200` of `A` (`th_V`), so `nh + nl` and `dh + dl` are within `2^-64` of `1/2 - A` and `1/2 + A` and their quotient within `2^-61` of `tanh a` (`th_ratio`). The quotient takes one division: with `D = dh + dl`, `Q = (nh + nl)/D` and `|inv·D - 1| ≤ e`, the sum `s` of the two FMA remainders is `D·(Q - q0)` up to its rounding, and `s·inv + q0 - Q = (s - R)·inv + (Q - q0)·(inv·D - 1)`, so the result before the last rounding is within `|Q|·e·(e + 2^-52) + 2^-71` of `Q` (`thDiv1_real` in `P0/TanhDiv.lean`). `inv = RN(1/dh)` gives `e = 2^-49`, and the last FMA rounds faithfully (`thDiv1F_good`): `tanh a ≥ 1/9` there, so half an ulp is at least `2^-57.2`. From `a = 19` up, `tanh a` is within `2^-53` below 1 (`tanh_big`), so `1` is within an ulp. `0x40330fc1931f09ca` is the least word with `RN(tanh a) = 1`. `±∞` give `±1`, NaN gives NaN, `±0` give `±0`. `tanhP0Fn64_spec` in `P0/TanhSpec.lean`; the program is `Mathri.Sinh.F64.P0.GenTanh.tanh_p0`. The largest error measured is 0.5254 ulp.

### `cosh`: correct rounding

`mathri_cosh_cr` (`Mathri.Sinh.F64.CR.Inst`) runs `p0`'s shell with one more branch, `|x| < 2^-26` giving `1` (`roundAt_cosh_tiny`), and on `a = |x|` a fast path, Ziv's test, and on failure an accurate path on integers (`Mathri/Sinh/F64/CR/`).

The fast paths are `p0`'s middle and big paths with their last addition left out, a pair `(h, l)` within `3·2^-64·cosh a` with `|l| ≤ (2^-12 + 2^-20)·cosh a` (middle, `chMid_real62`, `chMidCR_spec`), or within `(0.85·2^-61 + 2^-74)·cosh a` with `|l| ≤ (2^-11 + 2^-18)·cosh a` (big, `chSq_real61`, `chBigCR_spec`, the word scaling `chScaleRN`). Ziv's test is `exp2`'s with the width `κ = 2^-62` (middle) or `2^-61` (big) (`ch_zivG` in `Ziv.lean`): `e = RN(h·κ)`, and when the words of `RN(h + RN(l - e))` and `RN(h + RN(l + e))` agree they are `RN(cosh a)`, as long as the error, plus `2^-53·|l|` for the roundings of `l ± e`, stays below `(1 - 2^-9)·κ·cosh a`. The accurate path then runs on about 0.25% of `|x| ≤ π/2` and 0.56% of `[26, 700]`, against 14–19% with the earlier `2^-56`.

The accurate path (`Acc.lean`, the straight-line word program `LinAcc.lean`, the cold C function `cosh_accurate`) runs `exp`'s integer reduction on `a` and on `-a`, `Y± ≈ (±a/log 2 + 2048)·2^128` from below (`ae64Red_spec_abs`), and `exp2`'s integer kernel on both, `N± = 2^128 + R± ≈ 2^(±X - ie±)·2^128`. With `d = ie⁺ - ie⁻`,

    T = R⁺ + ⌊N⁻·2^(160 - d)/2^160⌋          2^128 + T ≈ (e^a + e^-a)·2^(128 - ie⁺)

and `exp2`'s output rounds `2^128 + T` (halved when it reaches `2^129`) straight to the word of the result. It is within `2^-123·cosh a` of `cosh a` (`chAcc_spec`; `AccKer.lean`, `AccT.lean`, `AccSpec.lean`), so by the axiom it is `RN(cosh a)` (`chAccPathF_spec`).

`Mathri.TMD.cosh_tmd` ([`Mathri/Sinh/F64/CR/TMD.lean`](../Mathri/Sinh/F64/CR/TMD.lean)): for a finite `x` with `|x| ≥ 2^-26` and `cosh x < 2^1024`, every real within `2^-118·cosh x` of `cosh x` rounds to nearest as `cosh x`. [`tools/tmd_hyp64.c`](../tools/tmd_hyp64.c) recomputes CORE-MATH's list of hard cases (`src/binary64/cosh/cosh.wc`) with MPFR, and the `2^20` words on each side of the branch points: the closest is `0x1.ea5f2f2e4b0c5p+1`, at `2^-110.65·cosh x`. The theorem is `coshCRFn64_spec` (`FastSpec.lean`).

### `sinh`: correct rounding

`mathri_sinh_cr` (`Mathri.Sinh.F64.CR.Inst`, the files `Mathri/Sinh/F64/CR/Sinh*.lean`) returns `x` below `2^-26` (`roundAt_sinh_tiny`) and otherwise runs `p0`'s paths with their last addition left out and Ziv's test: the polynomial now below `1/16` (`shPolyCR_spec`), the difference of the two `exp` kernels below `26` (`shMidCR_spec`) and `cosh`'s big path, with its width `2^-61` and `ch_zivG`, up to the overflow word (`shBigCR_spec`). The shell takes the three paths' specifications (`sinhCRG_spec`).

On the first two paths the error does not follow `sinh a`, so neither does the width of the test, `e` in `RN(h + RN(l ± e))` (`ziv_e` in `Ziv.lean`: the words agree only on `RN(y)` when `e` covers the error and `2^-53·(|l| + e)`):

* the polynomial's error is that of `n ≈ a³/6`, within `(2^-53 + 2^-57)·a³` (`shCR_outer`), so `e = RN(n·2^-50)`, about `2^-52.6·a²·sinh a`;
* the middle path's error is `3·2^-64·(A + B)` with `A = e^a/2` and `B = e^-a/2` (`shMidCR_real`), which does not shrink with `A - B`, so `e = RN(P·2^-61)` with `P ≈ A`, about `2^-61/(1 - e^(-2a))·sinh a`: `2^-57.9` at `a = 1/16`, `2^-60.8` at `a = 1`.

The accurate path then runs on 0.92% of `|x| ≤ π/2` (0.03% of `[2^-26, 1/16]` log-uniform, 3.4% of `[1/16, 1/8]`, 0.65% of `[1/2, 2]`), against about 18% with the earlier width `h·2^-56`.

On failure it runs one of two accurate paths on integers, both cold C functions:

* `sinh_accurate_small`, on `[2^-26, 1/16)`: the odd series of `sinh` to eight terms by Horner's scheme in `atan`'s fixed point `2^190`, rounded by `atan`'s output (`SinhAccS.lean`, `SinhLinAccS.lean`): within `2^-120·sinh a` (`shAccSV_real`). There `e^a - e^-a` would lose the bits that the series keeps.
* `sinh_accurate`, from `1/16` up: as `cosh`'s accurate path, `exp`'s integer reduction on `a` and `-a` and `exp2`'s integer kernel on both, but the difference `D = N⁺ - ⌊N⁻/2^d⌋` in `[2^124, 2^129)`, rounded by `atan`'s output on `D·2^61` with `ie⁺` added to the exponent field (`SinhAccB.lean`, `SinhLinAccB.lean`): within `2^-118·sinh a` (`shBD_real`, `shAccB_spec`).

`Mathri.TMD.sinh_tmd` ([`Mathri/Sinh/F64/CR/SinhTMD.lean`](../Mathri/Sinh/F64/CR/SinhTMD.lean)): for a finite `x` with `|x| ≥ 2^-26` and `|sinh x| < 2^1024`, every real within `2^-118·|sinh x|` of `sinh x` rounds to nearest as `sinh x`. [`tools/tmd_hyp64.c`](../tools/tmd_hyp64.c) finds CORE-MATH's list (`src/binary64/sinh/sinh.wc`) no closer than `2^-110.09`, at `0x1.897374d74de2ap-13`. The theorem is `sinhCRFn64_spec` (`SinhFastSpec.lean`).

### `tanh`: correct rounding

`mathri_tanh_cr` (`Mathri.Sinh.F64.CR.Inst`, the files `Mathri/Sinh/F64/CR/Tanh*.lean`) keeps `p0`'s shell and thresholds: `x` below `2^-27` (`thCR_tiny`) and `±1` from `0x40330fc1931f09ca` up (`thCR_one`). Both fast paths, the polynomial below `1/8` and the quotient of `exp` kernels above, keep their pairs before the last rounding and run Ziv's test (`thCR_ziv`, `thPolyCR_spec`, `thExpCR_spec`). On failure both call one cold C function, `tanh_accurate`, on the word of `a` (polynomial range) or of `-2a` (`exp` range), which works in `atan`'s fixed point `2^190`:

* the listed hard word returns its listed result;
* a positive word: the series of `sinh` and of `cosh` and their quotient (`TanhAccSer.lean`, `TanhLinSer.lean`);
* a negative word: `P ≈ e^(-2a)·2^197` from `exp`'s integer reduction and `exp2`'s integer kernel, and `(2^197 - P)/(2^197 + P)` (`TanhAccExp.lean`, `TanhLinExp.lean`);

each quotient by a Newton reciprocal (`TanhLinDiv.lean`) and rounded by `atan`'s output, within about `2^-121·tanh a` (`thCRDiv_spec`, `thAccPoly_spec`, `thAccExp_spec`).

`Mathri.TMD.tanh_tmd` ([`TanhTMD.lean`](../Mathri/Sinh/F64/CR/TanhTMD.lean)): for a finite `x` from `2^-26` to below `0x40330fc1931f09ca`, every real within `2^-118·tanh x` of `tanh x` rounds to nearest as `tanh x`, except `0x1.e0000000000e1p-22`, whose rounding is listed (`0x3e9dfffffffffeaf`): it comes within `2^-132.43` of a midpoint. [`tools/tmd_hyp64.c`](../tools/tmd_hyp64.c) finds no other input of CORE-MATH's list (`src/binary64/tanh/tanh.wc`) or around the branch points within `2^-118`. On `[2^-27, 2^-26)` the bracket is proved, not assumed (`thCR_b27`). The theorem is `tanhCRFn64_spec` (`TanhSpec.lean`).

### Faithful, with no axiom

Every branch is within `2^-54` of its function relatively before the last rounding, or is `x` or `±1` within `2^-53`, so `sinh_p0`, `cosh_p0` and `tanh_p0` are faithful with no axiom (`sinhFn64_spec`, `coshFn64_spec` and `tanhP0Fn64_spec`: the programs `Mathri.Sinh.F64.Inst` and `Mathri.Sinh.F64.P0.GenTanh`). The FMA is used by the kernel of `exp` and, outside it, by `lo` of `cosh`'s big path, and by `tanh`'s polynomial and quotient.

### Without FMA

Without FMA, all six run the same programs with three changes (`Mathri/Sinh/F64/NoFma.lean`, the paths in `Mathri/Sinh/F64/NoFma/Fn.lean` and `Mathri/Sinh/F64/CR/NoFma/Fn.lean`):

* The kernel of `exp` is its FMA-free one ([exp.md](exp.md#without-fma), `efnKer64`), which meets the same `44·2^-69`. The proofs of the paths take any kernel that meets it (`ChKerGood`), so they apply unchanged.
* `lo` of the big path of `cosh` and `sinh`, `th² - RN(th²)`, is Dekker's product, exact as the FMA's was (`SqGood dkE`).
* `tanh`'s polynomial is Horner's scheme without FMA (`nfThPoly_spec`, `nfThPolyCR_spec`), and the remainder `nh - q0·dh` comes from split products, within `2^-68` instead of exact (`nfThDivF_good`, `nfThDivCRF_good`, in `Mathri/Sinh/F64/NoFma/{Poly,Div}.lean`). Both stay within the faithful margin and within the `T/2^57` of Ziv's test.

On random inputs against MPFR the largest errors without FMA are 0.5002 (`cosh_p0`), 0.6884 (`sinh_p0`) and 0.5257 ulp (`tanh_p0`), and the `cr` programs round every CORE-MATH hard case correctly.

### Tests

`tests/random_hyp64.c`, run by `tools/check_c64.py`, checks each function against MPFR at 256 bits, with the error in ulps of the true value compared in MPFR: on every finite `x` where the result is finite, the result must be finite and within `2^p` ulp (`p = 0` here). Its input classes are random words, `2^[-30, 60]` log-uniform, `[-30, 30]`, `1 + [-2^-10, 2^-10]`, `|x| < 2^-20`, subnormals, a thousand words either side of the branch points (`1/8`, `26`, the overflow threshold, the word where `tanh` rounds to 1, `2^28`, `2^-26`, `1/2`, `1`, `2`, both signs), and fixed cases: `±0`, the extremes, `±∞` and NaNs, and the words around each threshold. The special inputs are checked to the bit (`±∞`, `±0`, the overflow of `sinh` and `cosh`). The largest errors measured are 0.6968 ulp for `sinh`, 0.5003 for `cosh` and 0.5254 for `tanh`. `mathri_cosh_cr` gives `RN(cosh x)` on every random input and on all 73,372 inputs of CORE-MATH's list (both signs), run by `tests/hard_sin64.c` with `-DMATHRI_TEST_COSH` when `COSH_WC` names the file; `mathri_sinh_cr` on all 581,078 of the list of `sinh` (`SINH_WC`), and `mathri_tanh_cr` on all 62,888 of that of `tanh` (`TANH_WC`).
