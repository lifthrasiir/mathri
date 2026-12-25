# `mathri_atanpi_*`: binary64 `atanpi`

`atanpi(x) = arctan(x)/π` (C23 7.12.4.11, F.10.1.11): `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `atanpi` | 121 / 38.7 | 121 / 38.7 | 121 / 38.8 | 121 / 38.8 |
| `mathri_atanpi_cr` | 72.4 / 10.0<br>(144 / 33.9) | 248 / 249<br>(259 / 259) | 249 / 250<br>(260 / 259) | 258 / 256<br>(270 / 269) |
| `mathri_atanpi_cr_x2` | 152 / 31.0<br>(154 / 32.2) | 248 / 126<br>(250 / 127) | 248 / 126<br>(250 / 127) | 251 / 126<br>(253 / 127) |
| `mathri_atanpi_cr_x4` | 182 / 25.4<br>(186 / 27.5) | 318 / 77.0<br>(324 / 78.5) | 321 / 77.0<br>(326 / 78.8) | 330 / 79.5<br>(336 / 80.7) |
| `mathri_atanpi_cr_x8` | 222 / 22.8<br>(234 / 23.9) | 440 / 54.1<br>(444 / 54.4) | 443 / 54.1<br>(444 / 54.3) | 451 / 54.4<br>(461 / 54.9) |
| `mathri_atanpi_p0` | 105 / 18.9<br>(108 / 20.5) | 177 / 175<br>(181 / 180) | 176 / 175<br>(181 / 180) | 177 / 175<br>(180 / 180) |
| `mathri_atanpi_p0_x2` | 110 / 21.4<br>(111 / 23.1) | 194 / 97.7<br>(194 / 97.7) | 194 / 97.5<br>(194 / 97.7) | 194 / 97.7<br>(194 / 97.6) |
| `mathri_atanpi_p0_x4` | 144 / 20.5<br>(150 / 22.2) | 240 / 58.5<br>(246 / 59.2) | 240 / 58.5<br>(246 / 59.1) | 241 / 58.4<br>(247 / 59.4) |
| `mathri_atanpi_p0_x8` | 197 / 20.8<br>(213 / 22.2) | 303 / 36.5<br>(314 / 38.3) | 303 / 36.7<br>(314 / 38.4) | 306 / 36.7<br>(313 / 38.4) |
| `mathri_atanpi_p4` | 69.7 / 13.0<br>(—) | 146 / 147<br>(—) | 146 / 147<br>(—) | 146 / 147<br>(—) |
| `mathri_atanpi_p4_x2` | 65.5 / 9.6<br>(—) | 153 / 76.6<br>(—) | 153 / 76.6<br>(—) | 153 / 76.6<br>(—) |
| `mathri_atanpi_p4_x4` | 90.1 / 11.9<br>(—) | 198 / 47.2<br>(—) | 198 / 47.1<br>(—) | 198 / 47.1<br>(—) |
| `mathri_atanpi_p4_x8` | 104 / 11.0<br>(—) | 232 / 27.9<br>(—) | 232 / 27.7<br>(—) | 233 / 27.8<br>(—) |
| `mathri_atanpi_p13` | 62.4 / 10.0<br>(71.2 / 14.8) | 137 / 138<br>(147 / 150) | 137 / 137<br>(147 / 150) | 137 / 138<br>(147 / 150) |
| `mathri_atanpi_p13_x2` | 58.7 / 7.7<br>(70.0 / 9.9) | 148 / 75.1<br>(158 / 79.2) | 146 / 75.0<br>(158 / 78.9) | 146 / 74.7<br>(155 / 79.1) |
| `mathri_atanpi_p13_x4` | 86.8 / 8.7<br>(95.2 / 11.1) | 175 / 40.9<br>(190 / 45.7) | 175 / 40.9<br>(188 / 44.6) | 175 / 40.9<br>(190 / 45.7) |
| `mathri_atanpi_p13_x8` | 102 / 10.0<br>(112 / 11.5) | 223 / 27.1<br>(237 / 28.9) | 222 / 27.0<br>(237 / 28.9) | 222 / 27.0<br>(237 / 28.9) |
| `mathri_atanpi_p28` | 60.2 / 8.7<br>(66.2 / 11.1) | 139 / 143<br>(145 / 147) | 141 / 142<br>(143 / 147) | 139 / 143<br>(145 / 147) |
| `mathri_atanpi_p28_x2` | 56.6 / 7.0<br>(62.2 / 8.4) | 145 / 73.4<br>(149 / 76.2) | 144 / 72.2<br>(150 / 75.8) | 144 / 72.1<br>(149 / 76.1) |
| `mathri_atanpi_p28_x4` | 81.2 / 7.8<br>(90.0 / 8.9) | 172 / 40.8<br>(181 / 42.9) | 172 / 40.8<br>(181 / 43.0) | 172 / 40.8<br>(182 / 42.9) |
| `mathri_atanpi_p28_x8` | 90.6 / 7.4<br>(98.2 / 9.2) | 198 / 23.5<br>(215 / 25.9) | 198 / 23.5<br>(215 / 25.9) | 197 / 23.6<br>(215 / 25.9) |
| `mathri_atanpi_in` | 152 / 36.3<br>(163 / 39.5) | 232 / 232<br>(244 / 245) | 232 / 232<br>(244 / 245) | 232 / 232<br>(245 / 245) |
| `mathri_atanpi_in_x2` | 155 / 38.6<br>(157 / 39.9) | 246 / 125<br>(247 / 126) | 246 / 125<br>(248 / 126) | 247 / 125<br>(247 / 126) |
| `mathri_atanpi_in_x4` | 211 / 38.0<br>(216 / 39.3) | 298 / 73.9<br>(306 / 76.1) | 298 / 74.0<br>(306 / 75.7) | 298 / 74.0<br>(306 / 76.2) |
| `mathri_atanpi_in_x8` | 311 / 35.8<br>(313 / 36.5) | 419 / 52.1<br>(424 / 53.1) | 418 / 51.9<br>(424 / 53.1) | 418 / 52.0<br>(424 / 53.1) |

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `atanpi` | 35.6 / 32.7 | 35.7 / 16.3 | 17.0 / 5.7 |

The SPMD versions of `_cr` run the program before, at its speed.

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0`, before | 16.4 / 4.79 | 28.9 / 6.57 | 31.7 / 3.81 | 54.1 / 3.47 |
| `_p0` | 15.4 / 3.05 | 14.7 / 1.79 | 14.9 / 1.08 | 20.0 / 0.83 |
| `_p28`, before | 16.9 / 3.88 | 17.7 / 2.67 | 18.9 / 1.39 | 25.8 / 1.23 |
| `_p27` | 15.6 / 3.22 | 15.3 / 1.64 | 16.6 / 0.94 | 20.4 / 0.70 |
| `_in`, before | 37.0 / 18.40 | 41.8 / 12.78 | 44.0 / 7.99 | 76.9 / 7.09 |
| `_in` | 17.0 / 7.07 | 18.4 / 4.31 | 20.6 / 2.59 | 29.1 / 2.11 |

The programs without FMA beside those before them, on the same machine, `-march=x86-64-v2` (SSE4.1, the minimum of 24 runs), nanoseconds, latency / throughput per element:

| Function | scalar | `_x2` |
|---|---|---|
| `_p0`, before | 25.7 / 8.25 | 32.0 / 9.30 |
| `_p13`, before | 18.8 / 6.60 | 20.4 / 4.53 |
| `_p28`, before | 16.2 / 4.81 | 17.6 / 3.71 |
| `_p0` | 17.2 / 3.92 | 18.1 / 3.12 |

The M4 cells above of `_p0`, `_p13` and `_p28`, and those with FMA of `_p4` and `_in`, are of the programs before the present ones and wait to be measured again.

## `mathri_atanpi_p0`

`mathri_atanpi_p0` is one table step in plain binary64, on the table of `mathri_atanpi_cr`'s first stage (`Th + Tl ≈ arctan(t)/π`), with `K = RN(1/π)`. Every operation it needs is on the way: no input takes another program, which in SPMD code would run once per lane.

With FMA (`Mathri/Atanpi/F64/P0/ZFn.lean`, `ZGen.lean`), on `2^-80 ≤ a = |x| < 2^54`:

    below the table:  fma(a, K, fma(a·S, P(S), a·Kl)),   S = a·a
    a < 255:          z = (a - t)/fma(a, t, 1),  Th[j] + fma(z, Q(z²), Tl[j])
    a ≥ 255:          z = -1/a,                  1/2 + z·Q(z²)
    a < 2^-80:  x/RN(π);   a ≥ 2^54, ±∞:  ±1/2;   NaN

`z` is at most `2^-6.9·arctan a`, so only the last rounding counts and the result is faithful (`ap64W_ok`, `ap64U_ok` in `P0/ZKerF.lean`, no axiom). The scalar program branches for the first range (`p0`); the SPMD one chooses the three by selects and divides once (`p0V`).

Without FMA (`Mathri/Atanpi/F64/P0/NoFma/AtanFn.lean`, `AtanKer.lean`), on `2^-60 ≤ a < 2^54`, one path with selects for scalar and SPMD code:

    t the point of the table next to a, t = 254 (its last) from 255 on, t = 0 below the table
    z = (a - t)/(a·t + 1)
    y = h + (l + z·(k + z²·(C3 + z²·C5 + z⁴·C7)))

On the table `h + l` is its entry and `k = K`. Below it `k = 1/π - Kn`, `Kn` the 27 leading bits of `1/π`, and `h = ah·Kn`, `l = (a - ah)·Kn`, `ah` the 26 leading bits of `a`: the head product is exact, and `y` is rounded once. The theorem is `Mathri.Atanpi.atanN_ok`. It replaces the FMA-free `_p13` and `_p28` too.

## `mathri_atanpi_p27`

Within 2<sup>27</sup> ulp, with FMA: one division, one polynomial and no table (`Mathri/Atanpi/F64/P27/Fold.lean`, `Gen.lean`), on `2^-60 ≤ a < 2^54`:

    a ≤ 1:  z = a,     C = 0
    a > 1:  z = -1/a,  C = 1/2
    fma(z, F(z²), C)

`-1/a` is computed for every `a` and then chosen or not, so the division does not wait for the comparison. `_p0` in scalar code is as fast on the inputs of the tables but not where `a` is as often below its table as on it: there its branch is mispredicted, and `_p27` has none.

`F` is the polynomial of `atan_p27` with `1/π` in the coefficients, written by [`tools/gen_asinpi64_poly.py`](../tools/gen_asinpi64_poly.py) (`foldK_ok`, no axiom). The `_p4`, `_p13` and `_p28` with FMA before it, `atan`'s cores times `RN(1/π)` (`Mathri/Atanpi/F64/PnFn.lean`, `PnMul.lean`, `tools/gen_atanpi64_pn.py`), are work versions: `_p0` is faster than the first two in every cell.

## `mathri_atanpi_cr`

`mathri_atanpi_cr` (`Mathri/Atanpi/F64/CR/Fn.lean`) is correctly rounded under the axiom `Mathri.TMD.atanpi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 119`):

    |x| < 2^-27:          x/π by a double-double and Ziv's test on 2^-1018 ≤ |x| < 2^-32,
                          else the accurate path (cold function atanpi_accurate)
    2^-27 ≤ |x| < 2^54:   (p, s) = ap64MulZ(K'(a)), K' the fast pair of atan_cr;
                          ±RN(p + s) when p + (s ∓ p·2^-62) agree, else the accurate path
    |x| ≥ 2^54, ±∞:       ±1/2
    NaN:                  NaN

The fast pair `(H, L)` of `atan_cr` (`Mathri.Atan.a64AtanF`, within `37·2^-69` of `arctan a`) is first made canonical (`a64F2S`), then multiplied by `1/π` (`ap64MulS`); `Mathri.Atanpi.mulZ_ziv` (`Mathri/Atanpi/F64/MulZ.lean`) bounds the pair within `37·2^-68` of `atanpi a`, and Ziv's test at `2^-62` (`Mathri.Atanpi.ziv62`) then gives `RN(atanpi a)`.

The scalar program with FMA runs the first stage of `atan_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) before these, on `2^-27 ≤ |x| < 255`, with `1/π` folded into the table and the coefficients. Only the quotient still needs a product by `1/π ≈ K + Kl`:

    ph = zh·K,  pl = fma(zh, K, -ph),  (s, e) = Fast2Sum(Th[j], ph)
    L = fma(zh·S, P(S), fma(R·K, res, fma(zh, Kl, Tl[j]) + pl)) + e

The error bounds and the constants of the test are `atan`'s, and so is the share of the inputs that fail it (0.012%). [`tools/gen_atanpi64_z.py`](../tools/gen_atanpi64_z.py) writes the table, which Lean checks against `atan`'s times a rational within `2^-128` of `1/π` (`Mathri/Atanpi/F64/CR/ZTab.lean`). The theorem is `Mathri.Atanpi.F64.CR.ZGen.cr`; the SPMD versions run the program above.

Nearly half of the binary64 numbers are tiny, and in SPMD code the accurate path is called lane by lane. So for `2^-1018 ≤ |x| < 2^-32` `x/π` comes first (`Mathri/Atanpi/F64/TnFn.lean`, `TnSpec.lean`), in the branch of the tiny inputs alone:

    X = x·2^K, 1 ≤ |X| < 2, by the word;   h = RN(X·K0),  l = (X·K0 - h) + X·K1,   K0 + K1 ≈ 1/π
    RN(h + l) by Ziv's test, else the accurate path;   times 2^-K by the word

`atanpi x` is `x/π` within `2^-65`, relatively. Nothing underflows, as `X` is near 1, and the last step is exact, as the results are normal. `asinpi_cr` runs the same steps, and so do the FMA-free programs, with an exact product by splitting. The interval versions with FMA take the neighbour test for Ziv's (`Mathri.Atanpi.tnSlowF`). On tiny inputs SPMD code takes a third of its former time or less.

The accurate path (`Mathri/Atanpi/F64/LinAcc.lean`, a straight-line word program) has two parts:

- From `2^-60`: `atan`'s accurate value `V` (within `2^-138·arctan|x|·2^190 + 10`), times `IP = ⌊2^192/π⌋` and shifted, gives `N` within `2^-124` relative of `atanpi|x|·2^224`. `c64Bits` rounds it to nearest (`Mathri.Atanpi.pi_out_round`, `Mathri/Atanpi/F64/AccSpec.lean`), inside the axiom's `2^-119`.
- Below `2^-60` (`Mathri/Atanpi/F64/LinTiny.lean`, `TinySpec.lean`): `atanpi x` is within `2^-121` relative of `x/π`. The program computes the index of the cell of the 54-bit grid (binary64 numbers and midpoints, `Mathri.F64.g54`) that holds `K·IP`, `K` the integer significand of `x`. `x/π` lies strictly inside that cell, and so, by the axiom, does `atanpi x`; the word of the cell's rounding is the result (`Mathri.Atanpi.tiny_rn`). This covers the subnormal results, and sets the underflow flag.

## `mathri_atanpi_in`

With FMA the fast path (`Mathri/Atanpi/F64/IN/Quick.lean`, `ZGen.lean`) is the first stage of `mathri_atanpi_cr`, `s + L`, and one test, on `2^-122 ≤ |x| < 2^54/π`. From `|x| = 255` on, beyond the table, it takes the same steps on `-1/|x|` over `1/2` (`ap64KY`, `ZWideFn.lean`, `ZWideSpec.lean`), chosen by selects. With `w` a little less than half an ulp of `s`, `lo = s + (L - w)` and `hi = s + (L + w)`: when they are neighbours in one binade, `atanpi x` is strictly between them (`Mathri/F64/NbrS.lean`). From `2^54/π` on the ends are `[1/2 - 2^-54, 1/2]` (`Const.lean`, `ConstSpec.lean`). About 0.1% of the inputs fail the test and take the program below, called cold, which alone needs the axiom and is the one without FMA. An `x` below `2^-122` tries [`x/π`](#mathri_atanpi_cr) before it.


`mathri_atanpi_in` (`Mathri/Atanpi/F64/IN/Fn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.atanpi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-118·|atanpi x|`). In the directed modes `mathri_atanpi_cr` returns the end the mode selects (the `dirs64` entry `"atanpi"`).

    0 < |x| < 4·2^-1074:  [+0, 2^-1074] or [-2^-1074, -0];  ±0: [x, x]
    4·2^-1074 ≤ |x| < 2^-27:  the truncating accurate path (atanpi_accurate_in), ends from c and bits(c)
    |x| = 1:              [±1/4, ±1/4]
    2^-27 ≤ |x| < 2^54:   atan_in's selection on the pair of cr (l64InFast_encl), else the accurate path
    |x| ≥ 2^54:           [1/2 - 2^-54, 1/2], negated for x < 0;  ±∞: [±1/2, ±1/2]

The accurate path is `cr`'s with truncating outputs: `Mathri.Log2.gOutZ` on `N` (`Mathri.Atanpi.pi_out_trunc`), and the cell index rounded down on the tiny path (`Mathri.Atanpi.tiny_in`). Strictness (`Mathri.Atanpi.atanpi_strict`, `Mathri/Atanpi/F64/IN/Ends.lean`) comes from the axiom below `2^60` and, above, from `atanpi x` lying strictly between `1/2 - 2^-54` and `1/2`.
