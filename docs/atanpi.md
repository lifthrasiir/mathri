# `mathri_atanpi_*`: binary64 `atanpi`

`atanpi(x) = arctan(x)/π` (C23 7.12.4.11, F.10.1.11): `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `atanpi` | 121 / 38.7 | 121 / 38.7 | 121 / 38.8 | 121 / 38.8 |
| `mathri_atanpi_cr` | 72.4 / 10.1<br>(145 / 34.8) | 248 / 251<br>(259 / 260) | 249 / 251<br>(260 / 261) | 260 / 259<br>(270 / 270) |
| `mathri_atanpi_cr_x2` | 153 / 31.6<br>(155 / 32.9) | 251 / 127<br>(252 / 128) | 250 / 127<br>(252 / 127) | 253 / 127<br>(255 / 127) |
| `mathri_atanpi_cr_x4` | 184 / 26.1<br>(188 / 28.1) | 319 / 77.4<br>(327 / 78.8) | 321 / 77.9<br>(328 / 79.1) | 332 / 80.1<br>(338 / 81.5) |
| `mathri_atanpi_cr_x8` | 226 / 23.2<br>(238 / 24.3) | 445 / 54.4<br>(446 / 54.6) | 445 / 54.5<br>(448 / 54.6) | 456 / 55.0<br>(458 / 55.1) |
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
| `mathri_atanpi_in` | 152 / 37.0<br>(163 / 40.0) | 232 / 234<br>(244 / 245) | 233 / 234<br>(244 / 245) | 232 / 235<br>(244 / 244) |
| `mathri_atanpi_in_x2` | 157 / 39.4<br>(159 / 40.3) | 248 / 126<br>(249 / 126) | 248 / 126<br>(249 / 126) | 249 / 126<br>(250 / 126) |
| `mathri_atanpi_in_x4` | 213 / 38.7<br>(218 / 39.8) | 301 / 74.6<br>(307 / 76.4) | 299 / 74.3<br>(308 / 76.1) | 300 / 74.3<br>(308 / 76.3) |
| `mathri_atanpi_in_x8` | 314 / 36.2<br>(316 / 36.8) | 422 / 52.5<br>(422 / 53.4) | 423 / 52.5<br>(420 / 53.4) | 424 / 52.8<br>(422 / 53.4) |

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `atanpi` | 35.6 / 32.7 | 35.7 / 16.3 | 17.0 / 5.7 |

The SPMD versions of `_cr` run the program before, at its speed.

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0`, before | 25.4 / 7.11 | 30.7 / 6.94 | 33.2 / 3.98 | 57.3 / 3.79 |
| `_p4`, before | 19.3 / 5.80 | 20.0 / 3.85 | 21.4 / 1.98 | 29.1 / 1.49 |
| `_p13`, before | 17.6 / 4.79 | 18.2 / 3.02 | 19.4 / 1.55 | 26.8 / 1.34 |
| `_p28`, before | 17.1 / 3.85 | 17.5 / 2.70 | 18.5 / 1.37 | 25.6 / 1.23 |
| `_p0` | 14.1 / 2.44 | 14.4 / 1.76 | 15.9 / 1.05 | 21.7 / 0.80 |
| `_in`, before | 38.9 / 19.28 | 43.4 / 13.49 | 45.5 / 8.14 | 78.4 / 7.44 |
| `_in` | 18.2 / 7.01 | 19.1 / 4.32 | 21.3 / 2.53 | 34.6 / 4.20 |

The M4 cells above with FMA of `_p0`, `_p4`, `_p13`, `_p28` and `_in` are of the programs before the present ones and wait to be measured again.

## `mathri_atanpi_p0`

With FMA, `mathri_atanpi_p0` (`Mathri/Atanpi/F64/P0/ZFn.lean`, `ZGen.lean`) is one table step in plain binary64 on `2^-27 ≤ |x| < 255`, on the table of `mathri_atanpi_cr`'s first stage (`Th + Tl ≈ arctan(t)/π`), with `K = RN(1/π)`:

    z = (a - t)/fma(a, t, 1),  S = z·z,  Q = fma(S, fma(S, C5, C3), K)
    Th[j] + fma(z, Q, Tl[j])
    below the table, S = a·a:  fma(a, K, fma(a·S, P(S), a·Kl))

`z` is at most `2^-6.9·arctan a`, so only the last rounding counts and the result is faithful (`Mathri.Atanpi.ap64Q_ok`, no axiom). The program below runs elsewhere, called cold, and in the build without FMA. It is faster than the `_p4`, `_p13` and `_p28` with FMA in every cell on x86, so with FMA their names run `_p0` too, and they are work versions (`Mathri.Registry.atanpi`).

Without FMA:


`mathri_atanpi_p0` (`Mathri/Atanpi/F64/Fn.lean`) runs the double-double kernel of `mathri_atan_p0` ([atan.md](atan.md)) on `a = |x|` and then multiplies by `1/π` as a double-double:

    |x| < 2^-28:          x / RN(π)
    2^-28 ≤ |x| < 2^54:   ±RN(p + s),  (p, s) = (H + L)·(IPh + IPl)
                            (H, L) = K(a)                  a ≤ 1
                            (H, L) = π/2 - K(1/a)          a > 1, as a double-double (ap64Comb)
    |x| ≥ 2^54, ±∞:       ±1/2
    NaN:                  NaN

`K` is the core of `atan_p0` (`Mathri.Atan.A64KerOK`: `H + L` within `2^-56` relative of `arctan Q`). `1/a` is `a64DivS`, within `2^-65` relative. `π/2 - K(1/a)` keeps the low word: `ap64Comb` computes the steps of `atan`'s `a64CombSub` but not its last rounding (`Mathri.Atanpi.ap64Comb_spec`, `Mathri/Atanpi/F64/Ker.lean`). The product `ap64Mul` is `H·IPh` exactly (an FMA, or Dekker's product without FMA), plus `L·IPh + H·IPl`. `IPh + IPl` is within `2^-66` of `1/π` (`Mathri/Atanpi/F64/Mul.lean`, `MulReal.lean`).

The error is proved, with no axiom, by `Mathri.Atanpi.atp64F_faithful` (`Mathri/Atanpi/F64/P0/Spec.lean`). Before the last rounding, `p + s` is within `2^-54` relative of `atanpi a`:

- `a ≤ 1`: the kernel contributes `18·2^-60`. The product contributes `30·2^-60`: the roundings of `L·IPh`, of the two sums and of the dropped `L·IPl`, with `|L| ≤ arctan a/16`.
- `a > 1`: `π/2 - K(1/a)` is within `26·2^-60·arctan a`, since `arctan(1/a) ≤ π/4 ≤ arctan a`. The product adds the same `30·2^-60`.

The last rounding is then faithful (`Mathri.Atan.sp64_faith`).

Below `2^-28`, `x/RN(π)` is within `0.703·2^-54` of `x/π`, and `x/π` is within `2^-56·17/16` relative of `atanpi x`. The division is one IEEE operation, so the result is faithful down to the subnormals. From `2^54` on, `atanpi a` lies in `(1/2 - 2^-54/π, 1/2]`, within an ulp of `1/2`.

The program is the same with FMA and without it (`Mathri.Atanpi.F64.P0.Gen.p0` and `p0NoFma`); only `a64ProdF` changes.

## `mathri_atanpi_p4`, `_p13`, `_p28`

Within 2<sup>4</sup>, 2<sup>13</sup> and 2<sup>28</sup> ulp, with FMA: the core of `atan_p3`, `atan_p12` and `atan_p27` ([atan.md](atan.md); the polynomial `Mathri.Atan.F64.P<N>.AtanPoly`) on `a = |x|`, times `RN(1/π)` (`Mathri/Atanpi/F64/PnFn.lean`, `PnAtanShell.lean`). The core is within `2^p` ulp of `T = arctan a` and `T ≤ π/2 < 4`. Since `ulp T ≤ 4·ulp(T/π)`, a product within `2^p` ulp of `T` times `RN(1/π)` is within `2^(p+1)` ulp of `T/π`, which `pn_mulpi` (`PnMul.lean`) proves for `2 ≤ p ≤ 40` (the rounding of the product and the error `2^-55` of `RN(1/π)` take a fraction of an ulp). So `p3` gives `p4` and so on. The shell is that of `atan_p3`: below `2^-27` the result is `x/RN(π)`, from `2^54` on it is `1/2`. The modules `Mathri.Atanpi.F64.P4.Gen`, `P13.Gen` and `P28.Gen` are written by `tools/gen_atanpi64_pn.py`. Without FMA, `p13` and `p28` have programs of their own (`p13NoFma`, `p28NoFma`) on the FMA-free polynomial (`AtanPolyNf`) and tail of `atan_p12` and `atan_p27` ([atan.md](atan.md)), at the same proved bounds; the names `_p4` to `_p12` run `p0` (the shifted polynomial of `atan_p3` has no FMA-free form).

## `mathri_atanpi_cr`

`mathri_atanpi_cr` (`Mathri/Atanpi/F64/CR/Fn.lean`) is correctly rounded under the axiom `Mathri.TMD.atanpi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 119`):

    |x| < 2^-27:          the accurate path (cold function atanpi_accurate)
    2^-27 ≤ |x| < 2^54:   (p, s) = ap64MulZ(K'(a)), K' the fast pair of atan_cr;
                          ±RN(p + s) when p + (s ∓ p·2^-62) agree, else the accurate path
    |x| ≥ 2^54, ±∞:       ±1/2
    NaN:                  NaN

The fast pair `(H, L)` of `atan_cr` (`Mathri.Atan.a64AtanF`, within `37·2^-69` of `arctan a`) is first made canonical (`a64F2S`), then multiplied by `1/π` (`ap64MulS`); `Mathri.Atanpi.mulZ_ziv` (`Mathri/Atanpi/F64/MulZ.lean`) bounds the pair within `37·2^-68` of `atanpi a`, and Ziv's test at `2^-62` (`Mathri.Atanpi.ziv62`) then gives `RN(atanpi a)`.

The scalar program with FMA runs the first stage of `atan_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) before these, on `2^-27 ≤ |x| < 255`, with `1/π` folded into the table and the coefficients. Only the quotient still needs a product by `1/π ≈ K + Kl`:

    ph = zh·K,  pl = fma(zh, K, -ph),  (s, e) = Fast2Sum(Th[j], ph)
    L = fma(zh·S, P(S), fma(R·K, res, fma(zh, Kl, Tl[j]) + pl)) + e

The error bounds and the constants of the test are `atan`'s, and so is the share of the inputs that fail it (0.012%). [`tools/gen_atanpi64_z.py`](../tools/gen_atanpi64_z.py) writes the table, which Lean checks against `atan`'s times a rational within `2^-128` of `1/π` (`Mathri/Atanpi/F64/CR/ZTab.lean`). The theorem is `Mathri.Atanpi.F64.CR.ZGen.cr`; the SPMD versions run the program above.

The accurate path (`Mathri/Atanpi/F64/LinAcc.lean`, a straight-line word program) has two parts:

- From `2^-60`: `atan`'s accurate value `V` (within `2^-138·arctan|x|·2^190 + 10`), times `IP = ⌊2^192/π⌋` and shifted, gives `N` within `2^-124` relative of `atanpi|x|·2^224`. `c64Bits` rounds it to nearest (`Mathri.Atanpi.pi_out_round`, `Mathri/Atanpi/F64/AccSpec.lean`), inside the axiom's `2^-119`.
- Below `2^-60` (`Mathri/Atanpi/F64/LinTiny.lean`, `TinySpec.lean`): `atanpi x` is within `2^-121` relative of `x/π`. The program computes the index of the cell of the 54-bit grid (binary64 numbers and midpoints, `Mathri.F64.g54`) that holds `K·IP`, `K` the integer significand of `x`. `x/π` lies strictly inside that cell, and so, by the axiom, does `atanpi x`; the word of the cell's rounding is the result (`Mathri.Atanpi.tiny_rn`). This covers the subnormal results, and sets the underflow flag.

## `mathri_atanpi_in`

With FMA the fast path (`Mathri/Atanpi/F64/IN/Quick.lean`, `ZGen.lean`) is the first stage of `mathri_atanpi_cr`, `s + L`, on `2^-27 ≤ |x| < 255`, and one test. With `w` a little less than half an ulp of `s`, `lo = s + (L - w)` and `hi = s + (L + w)`: when they are neighbours in one binade, `atanpi x` is strictly between them (`Mathri/F64/NbrS.lean`). About 0.1% of the inputs fail and take the program below, called cold, which alone needs the axiom.


`mathri_atanpi_in` (`Mathri/Atanpi/F64/IN/Fn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.atanpi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-118·|atanpi x|`). In the directed modes `mathri_atanpi_cr` returns the end the mode selects (the `dirs64` entry `"atanpi"`).

    0 < |x| < 4·2^-1074:  [+0, 2^-1074] or [-2^-1074, -0];  ±0: [x, x]
    4·2^-1074 ≤ |x| < 2^-27:  the truncating accurate path (atanpi_accurate_in), ends from c and bits(c)
    |x| = 1:              [±1/4, ±1/4]
    2^-27 ≤ |x| < 2^54:   atan_in's selection on the pair of cr (l64InFast_encl), else the accurate path
    |x| ≥ 2^54:           [1/2 - 2^-54, 1/2], negated for x < 0;  ±∞: [±1/2, ±1/2]

The accurate path is `cr`'s with truncating outputs: `Mathri.Log2.gOutZ` on `N` (`Mathri.Atanpi.pi_out_trunc`), and the cell index rounded down on the tiny path (`Mathri.Atanpi.tiny_in`). Strictness (`Mathri.Atanpi.atanpi_strict`, `Mathri/Atanpi/F64/IN/Ends.lean`) comes from the axiom below `2^60` and, above, from `atanpi x` lying strictly between `1/2 - 2^-54` and `1/2`.
