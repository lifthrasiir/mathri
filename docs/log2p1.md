# `mathri_log2p1_*`: binary64 `log2(1 + x)`

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. The system libm has no `log2p1`.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_log2p1_cr` | 83.7 / 20.3<br>(103 / 32.1) | 198 / 199<br>(212 / 214) | 199 / 200<br>(213 / 214) | 199 / 200<br>(213 / 215) |
| `mathri_log2p1_cr_x2` | 91.7 / 17.7<br>(101 / 23.5) | 191 / 98.4<br>(204 / 105) | 192 / 98.2<br>(204 / 105) | 194 / 98.4<br>(207 / 105) |
| `mathri_log2p1_cr_x4` | 122 / 17.0<br>(140 / 22.1) | 260 / 62.7<br>(270 / 64.5) | 264 / 63.5<br>(270 / 64.8) | 274 / 65.5<br>(281 / 67.3) |
| `mathri_log2p1_cr_x8` | 169 / 16.5<br>(206 / 21.2) | 306 / 37.6<br>(348 / 42.5) | 307 / 36.8<br>(349 / 42.1) | 327 / 38.5<br>(362 / 43.5) |
| `mathri_log2p1_p0` | 70.0 / 12.5<br>(81.3 / 18.5) | 149 / 150<br>(160 / 162) | 149 / 149<br>(160 / 162) | 149 / 149<br>(160 / 163) |
| `mathri_log2p1_p0_x2` | 68.9 / 10.7<br>(77.2 / 13.7) | 152 / 77.2<br>(160 / 82.8) | 151 / 77.4<br>(160 / 82.3) | 151 / 77.1<br>(160 / 82.4) |
| `mathri_log2p1_p0_x4` | 94.0 / 10.9<br>(104 / 13.5) | 187 / 44.6<br>(198 / 47.2) | 187 / 45.0<br>(198 / 47.3) | 187 / 45.1<br>(198 / 47.2) |
| `mathri_log2p1_p0_x8` | 117 / 10.2<br>(133 / 12.7) | 219 / 26.3<br>(236 / 28.1) | 219 / 26.2<br>(235 / 28.0) | 220 / 26.2<br>(235 / 28.1) |
| `mathri_log2p1_in` | 101 / 21.9<br>(120 / 33.7) | 183 / 185<br>(197 / 203) | 183 / 185<br>(196 / 203) | 183 / 185<br>(197 / 203) |
| `mathri_log2p1_in_x2` | 101 / 23.1<br>(111 / 29.6) | 193 / 98.4<br>(205 / 105) | 193 / 98.3<br>(205 / 105) | 193 / 98.5<br>(205 / 105) |
| `mathri_log2p1_in_x4` | 160 / 23.1<br>(162 / 28.8) | 242 / 60.6<br>(250 / 61.9) | 242 / 60.8<br>(249 / 62.0) | 242 / 60.7<br>(250 / 62.1) |
| `mathri_log2p1_in_x8` | 187 / 21.4<br>(230 / 26.3) | 299 / 36.8<br>(339 / 41.4) | 298 / 36.7<br>(338 / 41.4) | 299 / 36.8<br>(338 / 41.5) |

An earlier scratch run in round-to-nearest, in ns on `x` uniform in `[-0.75, 4)`, put CORE-MATH's `cr_log2p1` at 28.1 / 5.9 against `mathri_log2p1_p0` at 23.4 / 4.4 (27.6 / 6.6).

## Programs

### `mathri_log2p1_p28` (FMA) and its FMA-free variant

The program of `mathri_log1p_p28` ([log1p.md](log1p.md), `Mathri/Log1p/F64/PnFn.lean`) around the
kernel of `mathri_log2_p26`, in round-to-nearest (the C carries the rounding-mode guard):

    2^-20 ≤ |x| < 2^1022, x > -1 (one test):
                        the fast path of mathri_log2_p26 on X = RN(1 + x)
    otherwise:          mathri_log2p1_p0

* `log2_p26`'s fast path (`Mathri.Log2.F64.PnFn`, data `P2`, `Q2` of `Mathri.Log2.F64.P26.Data`;
  without FMA `Mathri.Log2.F64.P26.NoFma.Fn`) is within `2^26` ulp of `log2 X`. Dropping `T`
  (`X + T = 1 + x`) moves `log2 X` by at most `2^-51/ln 2 ≤ 2^-50`, while `|log2(1 + x)| ≥ 2^-21`;
  with `ulp(log2 X) ≤ 2^-52·|log2 X|`, the result is within `2^-25·|log2(1 + x)| ≤ 2^28·ulp`
  (`Mathri.Log2p1.l2p1_64_fast`, `l2p1_64F_spec`, `Mathri/Log2p1/F64/PnSpec.lean`).
* Faster than `p0`: no division `T/X`, and the short kernel in place of `log2_p0`'s double-double.
* `Mathri.Log2p1.F64.P28.Gen.p28` and `p28NoFma`: `Log2p1Spec64 fn.run 28`, with no axiom.

### `mathri_log2p1_p5` (FMA) and its FMA-free variant

`Mathri/Log2p1/F64/P5/Fn.lean`, in round-to-nearest (the C carries the rounding-mode guard):

    2^-20 ≤ |x| < 2^1022, x > -1 (the test of p28):
                        X + T = 1 + x exactly           Mathri.Log1p.log1pT, as p0
                        c = T/X
                        fma(c, K, L(X))                 L: the fast path of mathri_log2_p3
    otherwise:          mathri_log2p1_p0

* `K = RN(1/log 2)`. Without FMA, `L` is the FMA-free fast path of `mathri_log2_p3`
  (`Mathri.Log2.lr3nFast`) and the end is `RN(RN(c·K) + L(X))`.
* Error (`Mathri/Log2p1/F64/P5/Spec.lean`): `log2(1 + x) = log2 X + log2(1 + T/X)`, and with
  `|T/X| ≤ 2^-52` the second term is `c·K` up to `2^-100` (`l2p5_pre`). `L` is within
  `2^3·ulp(log2 X) ≤ 2^-49·|log2 X|`; with `|log2(1 + x)| ≥ 2^-21` and the last rounding the
  result is within `2^-48·|log2(1 + x)| ≤ 2^5·ulp` (`l2p5_post`). The shell is p28's
  (`Mathri.Log2p1.l2p1_64Shell_spec`).
* Faster than `p0`: `log2_p3`'s kernel (one table, a degree-6 polynomial, no double-double) instead
  of `log2_p0`'s, at the cost of `p0`'s Fast2Sum, the division and one FMA.
* `Mathri.Log2p1.F64.P5.Gen.p5` and `p5NoFma`: `Log2p1Spec64 fn.run 5`, with no axiom.

### `mathri_log2p1_p0`

`mathri_log2p1_p0`, faithful with no axiom, with FMA (`Mathri.Log2p1.F64.P0.Gen.certified`) and its
FMA-free variant under the same name (`noFma`), a program of its own. Both run in
round-to-nearest, behind the rounding-mode guard of `mathri_log2_p0` (in another mode the program
reruns in round-to-nearest and restores the mode): faithful in every mode.

The shell (`Mathri/Log2p1/F64/Shell.lean`), on the word `ux` of `x` and `ax`, that of `|x|`:

    ax < 2^-56                         x·K                        K = RN(1/ln 2); ±0 give ±0
    ax < 2^-40                         p + (e + x·(Kl + x·K2))    p = RN(x·K), e = x·K - p exactly
    ux < 0xbff0… (x > -1, +∞, +NaN):
      finite                           h + (l + c·K)              c = RN(T/X)
      +∞                               +∞
      +NaN                             NaN
    x = -1                             -∞                         divide-by-zero
    otherwise (x < -1, -∞, -NaN)       NaN                        invalid

`K + Kl` is a double-double of `1/ln 2`, `K2 = -K/2`; `e` is an FMA, or Dekker's product without
FMA (`Mathri.F64.fmsN`). The domain test `-1 < x < +∞` is one comparison on the word: the branch
`ux < 0xbff0…` after the small arms, then `ax < 0x7ff0…`.

The main arm writes `1 + x = X + T` exactly (`Mathri.Log1p.log1pT`, shared with
`mathri_log1p_p0`), `|T| ≤ 2^-52·X`, and takes `(h, l)`, `h + l ≈ log2 X`, from the kernel of
`mathri_log2_p0` (`Mathri.Log2.l64pKer`, without FMA `l64nKer`) on `X`, which is normal: no scaling.
Then `log2(1 + x) = log2 X + log2(1 + T/X)`, and the second term is `c·K` up to `2^-102`. From
`|x| ≥ 2^1022` on, `T/X` would underflow and raise a spurious underflow: the program takes `c = 0`
there (`T` replaced by `+0`), off by `2^-1022` at most.

#### Proof (`Mathri/Log2p1/F64/P0/`)

* `Err.lean`: `|x| < 2^-56` (`tiny_spec`): `x·K` is within `2^-54.4·|log2(1 + x)|` of it before its
  rounding. `|x| < 2^-40` (`small_spec`): the series to degree 2 (`Mathri.Log2p1.log_one_add_taylor2`),
  and every rounding, within `2^-79·|x|` before the last rounding.
* `Main.lean` (`main_spec`): the kernel's bound `(1.1·2^-55 + 2^-80)·|log2 X|`
  (`Mathri.Log2.l64MainB_spec`), `|l| ≤ 2^-7·|log2 X|`, and `|log2(1 + x)| ≥ 2^-41` for
  `|x| ≥ 2^-40`: within `0.57·2^-54·|log2(1 + x)|` before the last rounding.
* `Spec.lean` (`lp0F_faithful`): the shell's special inputs (`lpShell64_ends`) and the arms on a
  finite nonzero `x > -1` (`lpShell64_dom`); a value within `|y|/2^54` of `y` rounds to a faithful
  result (`lp_faith`).

The constants `K`, `Kl`, `K2` are checked against the 300-bit enclosure of `ln 2` of the binary64
`log2` (`Mathri.Log2p1.kConsts`).

#### Flags

Against CORE-MATH's `cr_log2p1` (scalar, 10^6 inputs: specials, `2^k - 1`, subnormal, tiny,
below 1, any word): the same flags except the missing inexact at `x = ±2^k` below `2^-56`, where
`x·K` is exact (as `mathri_log1p_p0` returns `x` there, exact).

## Correct rounding

`mathri_log2p1_cr`, correctly rounded in round-to-nearest under the axiom
`Mathri.TMD.log2p1_tmd` (`Mathri/Log2p1/F64/CR/TMD.lean`), with FMA
(`Mathri.Log2p1.F64.CR.Gen.certified`) and its FMA-free variant under the same name (`noFma`). Both
run on the data of the binary64 `log2` (`Mathri.Log2.F64.Data`, `Mathri.Log2.F64.Inst`): its
kernel, its accurate path's table and polynomial. The directed modes come from the interval
version `mathri_log2p1_in` (below).

The TMD axioms are audited: `tools/tmd_log2p1.c` recomputes with MPFR every input of CORE-MATH's
`log2p1.wc` and its two neighbours, and `2^17` inputs around `0`, `-1/2`, `±2^-1022` and `2^13`
around each `2^n - 1`, `n ∈ [-53, 54]` (6,509,888 inputs): the closest to a midpoint is
`-0x1.005fba61a5614p-85`, at `2^-114.60·|log2(1 + x)|`; to a binary64,
`0x1.bde76c2db52fbp+91`, at `2^-112.37·|log2(1 + x)|`. Both axioms take `2^-118`.

### Program (`Mathri/Log2p1/F64/CR/Fn.lean`)

The shell of `p0` (`lpShell64`), with the arms

    ax < 2^-60     the small accurate path (a cold call), its result flagged for underflow
    ax < 2^-25     h = RN(x·K), l = RN(e + x·(Kl + x·(K2 + x·K3))), e = x·K - h exactly
    otherwise      X + T = 1 + x (`log1pT`), c = RN(T/X) (0 from 2^1022),
                   (h, l) = the kernel of `mathri_log2_cr` on X (`Mathri.Log2.l64KerN`),
                   l = RN(l + RN(c·K))

`K3 = RN(1/(3 ln 2))`. Both arms end with Ziv's test with `e = RN(h·2^-62)`: when
`RN(h + RN(l - e))` and `RN(h + RN(l + e))` have the same word, that is the result
(`Mathri.Log2p1.lp_ziv`, twice the margin of `log2`'s `2^-63`: the main arm rounds `l + c·K` once
more, `2^-65·|y|`). Otherwise the accurate path runs, as cold C functions on words:

* `log2p1_accurate_small(ux)`, for `|x| < 2^-8` (`accSIR`, `Mathri/Log2p1/F64/CR/{AccSmall,
  LinSmall,LinAccS}.lean`): `log2(1 + x) = x·P(x)` with `log2`'s 128-bit Horner (`l64Hor`) on
  `⌊|x|·2^128⌋` (an integer shift of the significand by the exponent), the product with the
  significand, and `c64Bits` plus the exponent of `x`; for subnormal `x`, `RN(x·C1/2^127)` on the
  words (`lpSub`), `C1 ≈ 2^127/ln 2`.
* `log2p1_accurate(T, X)`, from `2^-8` (`accMIR`, `Mathri/Log2p1/F64/CR/{AccMain,LinW,LinMain,
  LinAccM}.lean`): `log2`'s reduction of `X` (`l64AccRed`: `k`, the cell `j`, `Z`) applied to
  `X + T`: `w = (Z + T'')·R_j/2^128 - 1`, `T'' = T·R_j·2^(...)` truncated (`lpTq`, `lpW64`), so `w` is
  within `2^-120` of the reduced argument, then `log2`'s Horner, product, table sum and output
  (`l64M_spec`, `l64OutT_spec`). `lpTabOK` checks once more (by `decide +kernel`) that the cells
  of `log2`'s table keep `|z·R_j/2^43 - 1| ≤ 2^-8 - 2^-16` (the `T` term adds `2^-52`).

### Proof

* `FastSmall.lean` (`small_fast`): the series to degree 3 and every rounding, within about
  `2^-74·|x|`, against `|y| ≥ 1.44·|x|`.
* `FastMain.lean` (`main_fast`): the kernel's `37·2^-69·|log2 X|` (`Mathri.Log2.L64MainOK`), the
  rounding of `l + c·K` (`|l| ≤ 2^-12·|log2 X|`), and below `2^-100` from `c`: within
  `2^-63·|y|`, `|l| ≤ 2^-11·|y|`.
* `AccSmall.lean` (`lpAccS_spec`), `AccMain.lean` (`lpAccM_spec`): the accurate paths within
  `0.6·2^-119·|y|` (the main one's reduction in `AccRed.lean`, its error `lpAccM_err` in
  `AccErr.lean`), rounded by `round_eq_of_tmd64` under the axiom; `LinAccS.lean`,
  `LinAccM.lean`: the word programs compute them (`accSIR_spec`, `accMIR_spec`).
* `Spec.lean` (`lpCRF_cr`): the shell's special inputs and arms, Ziv's test on each arm; `±0` give
  `±0` through the small accurate path (`accSF_zero`).

Every module compiles within 10 s (`AccErr.lean` is the slowest, about 7 s).

### Tests and flags

Bit-exact against CORE-MATH's `cr_log2p1` in round-to-nearest, scalar and SPMD (x2, x4, x8), FMA
and FMA-free: every input of `log2p1.wc` (1,263,804) and `10^8` random inputs (any word, around
`0`, `-1`, `2^-60`, `2^-25`, `2^-8`, `2^n - 1`, subnormal, big): no difference. Flags against
CORE-MATH (10^6 inputs, as for `p0`): the same in round-to-nearest except an extra inexact at the
exact `x = 2^k - 1`, `k ∈ [-53, 52]` (allowed by Annex F as the README states).

Rough timings (scalar, round-to-nearest, ns per call, `x` uniform in `[-0.75, 4)`): `mathri_log2p1_cr` throughput 6.6 ns, latency 28.1 ns; its
FMA-free variant 9.3 and 29.3; CORE-MATH's `cr_log2p1` 4.6 and 21.7.

## Interval version

`mathri_log2p1_in`, `[lo, hi]` around `log2(1 + x)` with no binary64 strictly between
(`Log2p1Spec64In`) under the axiom `Mathri.TMD.log2p1_in_tmd`, with FMA
(`Mathri.Log2p1.F64.IN.Gen.certified`) and its FMA-free variant under the same name (`noFma`): the
directed modes of `mathri_log2p1_cr`. It runs in round-to-nearest, on the data of `cr`.

### Program (`Mathri/Log2p1/F64/IN/Fn.lean`)

`cr`'s shell (`lpShell64`) on each end, around arms that give `(c, e)`: `c` a binary64, `e` the
sign word of `log2(1 + x) - c`, turned into `[lo, hi]` by `endsSF(c, e)` (`Mathri.F64.EndsS`, as
`log2_in`):

    ax < 2^-60     c = the small accurate path, truncating (`log2p1_accurate_small_in`), e = bits(c)
    ax < 2^-25     cr's small arm (h, l); y = RN(h + l), d = (h - y) + l:
                   |y|·2^-62 < |d| → (y, bits(d)), else the small accurate path
    otherwise      X + T = 1 + x; X without fraction bits and T = ±0 (x = 2^n - 1):
                   c = (cvt(bits(X) >> 52) + 1) - 1024 = n, e = 0 → [n, n];
                   else cr's main arm (h, l') with the same test, else the small accurate path
                   below 2^-8 and `log2p1_accurate_in(T, X)` from there

`±0` give `[±0, ±0]` through the small accurate path; `-1` gives `[-∞, -∞]` (divide-by-zero),
`+∞` `[+∞, +∞]`, `x < -1`, `-∞` and NaN `[NaN, NaN]` (invalid). The test is `log2_in`'s: past
it `y` and `d` have the sign word of `log2(1 + x) - y` (`lpInFast_encl`). The accurate paths are
`cr`'s word programs with truncating outputs: the main one ends with `log2_in`'s `gFinZ`
(`lpAccMZ`), the small one with `log2_in`'s `gOutZ` and, for subnormal `x`, `⌊m·C1/2^128⌋` with
the sign (`lpAccSZ`); both are strict truncations (`Mathri.F64.TruncOK`), from which
`endsSF(c, bits(c))` is `[RZ, the next away from zero]`.

### Proof (`Mathri/Log2p1/F64/IN/`)

* `Fast.lean` (`lpInFast_encl`): `log2_in`'s test on `h + l` within `2^-63·|y|`, `|l| ≤ 2^-11·|y|`,
  `2^-61 ≤ |y| ≤ 2048` (`small_fast`, `main_fast` of `cr`).
* `Exact.lean`: `lp_exact` (`X` a power of two and `T = 0`: `log2`'s exact result on `X`,
  `Mathri.Log2.l64Pow2_spec`), `lp_notExact` (at `x = 2^n - 1` the test holds: below `2^53`,
  `X = RN(2^n)`, `T = 0`; from `2^53` every binary64 is even).
* `AccS.lean` (`lpAccSZ_spec`), `AccM.lean` (`lpAccMZ_spec`): `cr`'s bounds
  (`lpNormCoreZ`, without `cr`'s axiom; `LpMOK`) and the axiom give strict truncations
  (`ZOut.lean`: `Sin`'s truncated output for `N ∈ [2^180, 2^225)`); `LinS.lean`, `LinM.lean`: the
  word programs (`gAccSZ_spec`, `gAccMZ_spec`, `accSZF_spec`, `accMZF_spec`).
* `Spec.lean` (`lpInF_spec`, `lpInFn_spec`): the shell's special inputs and arms; past the test the
  ends are strict (`lp_strict`: the axiom off `2^n - 1`, `|y| ≥ 2^-61`); `log2p1In_strict` adds
  `±0` for `Mathri.Dir64`.

`#print axioms Mathri.Log2p1.F64.IN.Gen.certified` (and `noFma`): `propext`, `Classical.choice`,
`Quot.sound`, `Mathri.TMD.log2p1_in_tmd`. Every module compiles within 8 s.

Generic lemmas that could move out of the family: `lpInFast_encl` (`log2_in`'s
`l64InFast_encl` for `|y| ≥ 2^-61`), `ZOut.lean` (`Sin`'s truncated output for a wider `N`),
`truncOK_grid` (`AccS.lean`, a truncation on the subnormal grid).

### Tests

`~/scratch/c23/log2p1/in64` (the C printed from `Gen`, its guard dropped): every input of
`log2p1.wc`, both signs (2,527,602), the branch ends, `2^n - 1` and neighbours for `n ∈ [-53,
1023]`, and `10^8` random inputs (any word, tiny, the small arm, near `-1`, around `2^-8`, big,
subnormal, integers times powers of two): `lo` equals CORE-MATH's `cr_log2p1` in `FE_DOWNWARD`,
`hi` in `FE_UPWARD`, the end `MATHRI_RM_DIR` picks for round-toward-zero equals it in
`FE_TOWARDZERO`; MPFR on a mismatch (none); x2, x4, x8 equal to scalar; FMA and FMA-free: no
difference.

Rough timings (`bench.c`, scalar, no guard, ns per call, minimum of 300 passes over 4096 inputs,
two runs; U: uniform in `[-0.75, 4)`, W: `|x|` log-uniform in `[2^-30, 2^60]`, either sign):

| | U throughput | U latency | W throughput | W latency |
|---|---|---|---|---|
| `log2p1_in` (FMA) | 8.5 | 39.3 | 9.5 | 37.6 |
| `log2p1_in` (FMA-free) | 11.2 | 41.0 | 12.0 | 39.1 |
| CORE-MATH `cr_log2p1`, RD then RU | 99.9 | 99.1 | 95.2 | 94.5 |
