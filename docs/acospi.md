# `mathri_acospi_*`: binary64 `acospi`

`acospi(x) = arccos(x)/π` (C23 7.12.4.7, F.10.1.7), on `[-1, 1]`: `1` gives `+0`, `-1` gives `1`, every other input off `[-1, 1]` (and NaN) gives NaN.

## Timings

On an Apple M4, `|x| ≤ 1`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ), where `_p0` runs in round-to-nearest behind the rounding-mode guard and `_cr` returns the end of `_in` that the mode selects.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `acospi` | 79.3 / 30.3 | 79.4 / 30.0 | 79.3 / 30.1 | 79.5 / 30.0 |
| `mathri_acospi_p0` | 76.8 / 30.9<br>(104 / 57.9) | 155 / 160<br>(182 / 187) | 155 / 161<br>(182 / 188) | 155 / 161<br>(180 / 187) |
| `mathri_acospi_p0_x2` | 80.4 / 17.6<br>(101 / 30.8) | 159 / 82.6<br>(181 / 93.6) | 159 / 82.6<br>(181 / 94.9) | 159 / 82.5<br>(181 / 94.5) |
| `mathri_acospi_p0_x4` | 116 / 17.6<br>(164 / 30.7) | 207 / 50.1<br>(260 / 61.9) | 207 / 50.2<br>(260 / 61.9) | 207 / 50.1<br>(260 / 62.0) |
| `mathri_acospi_p0_x8` | 168 / 16.6<br>(271 / 29.9) | 276 / 32.8<br>(379 / 46.5) | 277 / 32.8<br>(379 / 46.5) | 276 / 32.8<br>(379 / 46.5) |
| `mathri_acospi_cr` | 91.4 / 38.7<br>(127 / 66.5) | 204 / 209<br>(241 / 248) | 205 / 210<br>(241 / 249) | 207 / 210<br>(242 / 249) |
| `mathri_acospi_cr_x2` | 106 / 25.5<br>(127 / 38.7) | 205 / 105<br>(224 / 116) | 204 / 105<br>(222 / 115) | 209 / 105<br>(226 / 116) |
| `mathri_acospi_cr_x4` | 154 / 26.5<br>(201 / 38.8) | 270 / 64.7<br>(319 / 77.4) | 270 / 64.7<br>(318 / 77.4) | 281 / 67.0<br>(331 / 80.4) |
| `mathri_acospi_cr_x8` | 227 / 24.2<br>(333 / 37.2) | 365 / 44.6<br>(465 / 57.3) | 364 / 44.5<br>(463 / 57.0) | 383 / 45.5<br>(481 / 58.6) |
| `mathri_acospi_p3` | 54.5 / 12.1<br>(54.6 / 15.4) | 134 / 135<br>(133 / 133) | 134 / 134<br>(133 / 131) | 134 / 134<br>(133 / 133) |
| `mathri_acospi_p3_x2` | 57.9 / 7.0<br>(57.5 / 8.7) | 139 / 70.3<br>(140 / 69.6) | 139 / 70.7<br>(140 / 69.6) | 139 / 70.5<br>(140 / 69.7) |
| `mathri_acospi_p3_x4` | 81.8 / 8.1<br>(83.3 / 9.2) | 173 / 41.0<br>(172 / 40.9) | 173 / 41.1<br>(172 / 40.9) | 174 / 41.2<br>(173 / 40.9) |
| `mathri_acospi_p3_x8` | 98.9 / 8.1<br>(101 / 9.0) | 195 / 23.3<br>(206 / 25.0) | 195 / 23.3<br>(207 / 25.0) | 195 / 23.3<br>(205 / 25.1) |
| `mathri_acospi_p27` | 54.9 / 9.8<br>(53.5 / 11.4) | 136 / 136<br>(133 / 135) | 134 / 135<br>(133 / 135) | 136 / 136<br>(133 / 135) |
| `mathri_acospi_p27_x2` | 57.7 / 6.1<br>(56.5 / 6.7) | 138 / 69.7<br>(139 / 69.6) | 138 / 69.8<br>(139 / 69.7) | 138 / 69.8<br>(139 / 69.7) |
| `mathri_acospi_p27_x4` | 80.5 / 6.6<br>(79.8 / 7.5) | 173 / 40.7<br>(172 / 41.0) | 173 / 40.8<br>(172 / 41.0) | 173 / 41.0<br>(172 / 40.8) |
| `mathri_acospi_p27_x8` | 86.0 / 6.8<br>(93.3 / 7.3) | 182 / 21.6<br>(191 / 22.9) | 183 / 21.7<br>(191 / 22.9) | 182 / 21.7<br>(191 / 23.0) |
| `mathri_acospi_in` | 108 / 39.2<br>(145 / 67.3) | 190 / 193<br>(226 / 233) | 190 / 193<br>(224 / 233) | 189 / 194<br>(225 / 233) |
| `mathri_acospi_in_x2` | 112 / 28.4<br>(134 / 42.3) | 201 / 103<br>(220 / 115) | 202 / 103<br>(220 / 115) | 201 / 103<br>(221 / 115) |
| `mathri_acospi_in_x4` | 163 / 30.0<br>(210 / 41.2) | 246 / 61.6<br>(297 / 74.2) | 244 / 61.6<br>(295 / 74.0) | 246 / 61.6<br>(297 / 74.0) |
| `mathri_acospi_in_x8` | 243 / 26.8<br>(349 / 39.7) | 352 / 43.5<br>(457 / 56.9) | 349 / 43.5<br>(454 / 56.9) | 352 / 43.4<br>(457 / 56.9) |

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. The M4 table above still shows the program before. `tools/bench_table.sh` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `acospi` | 22.7 / 11.0 | 30.5 / 20.4 | 20.3 / 9.9 |

The SPMD versions run the program before, at its speed.

## `mathri_acospi_p0`

`mathri_acospi_p0` (`Mathri/Atanpi/F64/AsinFn.lean`) runs the fast path of `mathri_acos_cr` on the square-root reduction ([atan.md](atan.md)) on `a = |x|` and the sign of `x`, which keeps `arccos x` as a double-double, and multiplies it by `1/π` as a double-double:

    |x| < 2^-55:          1/2
    2^-55 ≤ |x| < 1:      RN(p + s),  (p, s) = (H + L)·(IPh + IPl),  (H, L) = sqAcosCRF(a, x < 0)
    x = 1, x = -1:        +0, 1
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

`(H, L)` is within `37·2^-69` relative of `arccos x`, with `|L| ≤ 2^-12·arccos x` (`Mathri.Atan.sqAcosCRF_ziv`). The product is that of [asinpi.md](asinpi.md) (`ap64MulS`, which takes `H` up to `π`). It needs `arccos x ≥ 2^-60` to bound its absolute error terms: below `1`, `x ≤ 1 - 2^-53`, and `cos t ≥ 1 - t²/2` gives `arccos x ≥ 2^-27`. Below `2^-55`, `acospi x = 1/2 - arcsin(x)/π` is within `2^-55` of `1/2`, below its ulp.

The proof, with no axiom, is `Mathri.Atanpi.acp64F_faithful` (`Mathri/Atanpi/F64/P0/AcosSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.P0.AcosGen.p0` and `p0NoFma`. 
## `mathri_acospi_p3`, `_p27`

Within 2<sup>3</sup> and 2<sup>27</sup> ulp, with FMA: the core of `acos_p2` and `_p26` ([atan.md](atan.md)) times `RN(1/π)` (`Mathri/Atanpi/F64/PnArcFn.lean`, `PnAcosShell.lean`). As for `atanpi_p4`, the product by `RN(1/π)` costs one power of two (`pn_mulpi`), and the shell is that of `acospi_p0` (tiny arguments, `±1`, `|x| > 1` as NaN). Written by `tools/gen_atanpi64_pn.py` (`Mathri.Atanpi.F64.P<N>.AcosGen`). Without FMA (`p<N>NoFma`) the same tiers run on the FMA-free polynomial (`AsinPolyNf`) and tail ([atan.md](atan.md)), at the same proved bounds. A `p11` tier on `acos_p10` was built and dropped: it gained 1–8% on `p3` (M4 and Zen 5).

## `mathri_acospi_cr`

`mathri_acospi_cr` (`Mathri/Atanpi/F64/CR/AsinFn.lean`) is correctly rounded under the axiom `Mathri.TMD.acospi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 120`):

    |x| < 2^-55:          1/2
    2^-55 ≤ |x| < 1:      (p, s) = ap64MulZ(sqAcosCRF(a, x < 0));
                          RN(p + s) when p + (s ∓ p·2^-62) agree, else the accurate path (acospi_accurate)
    x = 1, x = -1:        +0, 1
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

Below `2^-55`, `acospi x` is within `2^-55` of `1/2`, so it rounds to `1/2` with no axiom (`Mathri.Atanpi.rn_acospi_tiny`). The fast path is `asinpi_cr`'s ([asinpi.md](asinpi.md)) on `acos`'s pair (`Mathri.Atan.sqAcosCRF_ziv`), which needs `arccos x ≥ 2^-59`: below `1`, `arccos x ≥ 2^-27` (`Mathri.Atanpi.arccos_low27`). The accurate path multiplies `acos`'s accurate value `V` (within `2^-130·arccos x·2^190 + 10`) by `IP = ⌊2^192/π⌋` as `asinpi`'s does; `Mathri.Atanpi.pi_out_N130` takes `φ` up to `16/5`, past `π`.

The scalar program with FMA runs the first stage of `acos_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) before these, on `2^-55 ≤ |x| < 1`. Its rows hold the coefficients of `arcsin(√w)/√w` over `π`, and the constants `π/2` and `π` become `1/2` and `1`, so no product by `1/π` is left: it runs the operations of `acos`, with the same constants of the test, which 0.68% of the inputs fail. The theorem is `Mathri.Atanpi.F64.CR.RowGen.acospi_cr`; the SPMD versions run the program above.

The proof is `Mathri.Atanpi.acospi64CRF_spec` (`Mathri/Atanpi/F64/CR/AcosSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.CR.AcosGen.cr` and `crNoFma`. The fast path has no branch, so the SPMD versions run the same program.

## `mathri_acospi_in`

`mathri_acospi_in` (`Mathri/Atanpi/F64/IN/AsinFn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.acospi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-119·acospi x` for `2^-60 ≤ |x| < 1`). In the directed modes `mathri_acospi_cr` returns the end the mode selects (the `dirs64` entry `"acospi"`).

    x = ±0:               [1/2, 1/2]
    0 < x < 2^-55:        [1/2 - 2^-54, 1/2]
    -2^-55 < x < 0:       [1/2, 1/2 + 2^-53]
    2^-55 ≤ |x| < 1:      atan_in's selection on the pair of cr, else the truncating accurate path (acospi_accurate_in)
    x = 1, x = -1:        [+0, +0], [1, 1]
    |x| > 1, NaN:         [NaN, NaN]

Below `2^-55` the ends are strict with no axiom: `acospi x` lies strictly between them and no binary64 does. The proof is `Mathri.Atanpi.acospi64InF_spec` (`Mathri/Atanpi/F64/IN/AcosSpec.lean`).
