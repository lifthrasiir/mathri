# `mathri_atan2_*`: binary64 two-argument arctangent

## Timings

On an Apple M4, `|x|, |y| ≤ 1`, measured as in the [README](../README.md#functions) with the latency chained through `y`. Latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`; — where that build has no such program), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `atan2` | 119 / 79.0 | 119 / 78.8 | 119 / 78.8 | 119 / 78.8 |
| `mathri_atan2_cr` | 135 / 42.0<br>(145 / 42.5) | 222 / 225<br>(232 / 236) | 222 / 225<br>(233 / 236) | 222 / 225<br>(233 / 236) |
| `mathri_atan2_cr_x2` | 152 / 44.1<br>(153 / 44.5) | 236 / 120<br>(238 / 121) | 235 / 119<br>(238 / 121) | 235 / 120<br>(238 / 120) |
| `mathri_atan2_cr_x4` | 217 / 37.8<br>(220 / 39.1) | 323 / 77.8<br>(324 / 78.2) | 324 / 78.1<br>(324 / 78.2) | 325 / 78.0<br>(325 / 78.2) |
| `mathri_atan2_cr_x8` | 292 / 33.5<br>(294 / 34.3) | 424 / 52.7<br>(430 / 53.3) | 426 / 52.7<br>(432 / 53.2) | 426 / 52.7<br>(432 / 53.3) |
| `mathri_atan2_p0` | 110 / 36.3<br>(121 / 36.9) | 196 / 198<br>(209 / 210) | 196 / 198<br>(209 / 210) | 196 / 198<br>(209 / 210) |
| `mathri_atan2_p0_x2` | 127 / 37.4<br>(128 / 37.4) | 210 / 106<br>(212 / 106) | 210 / 106<br>(212 / 106) | 210 / 106<br>(212 / 106) |
| `mathri_atan2_p0_x4` | 179 / 29.9<br>(181 / 30.6) | 271 / 65.0<br>(276 / 65.8) | 271 / 65.0<br>(276 / 65.9) | 272 / 65.2<br>(276 / 65.9) |
| `mathri_atan2_p0_x8` | 229 / 26.0<br>(237 / 26.4) | 360 / 44.1<br>(366 / 44.9) | 360 / 44.0<br>(366 / 44.9) | 359 / 44.1<br>(366 / 44.9) |

## Programs

`atan2(y, x)` (`Mathri/Atan2/F64/Fn.lean`) works on the magnitude and puts the sign of `y` back at the end, as a mask on the word. The special values follow C99 Annex F as for [`atan2f`](atan2f.md) (`Mathri.Atan2.Atan2Ends64` in `Mathri/Atan2/Spec.lean`, `atan2G_ends`).

On finite nonzero `x`, `y`, the general case (`a2Gen`) takes `a ≤ b`, the smaller and the larger of `|x|` and `|y|` (`inv` when `|y| > |x|`, compared as words), both multiplied by `2^968` when `b < 2^-967` (exact, and then both are normal). With `Q = a/b`:

    word(b) - word(a) ≥ 55·2^52 (Q ≤ 2^-55)
        x > 0, |y| ≤ |x|  →  the tiny branch on a, b
        otherwise         →  RN(π/2) or RN(π), the clamp
    otherwise             →  the tail on A, B: a, b with b's exponent replaced by that of 1/2,
                             B ∈ [1/2, 1), A/B = Q > 2^-55

The magnitude of `atan2(y, x)` is `arctan Q`, `π/2 - arctan Q`, `π/2 + arctan Q` or `π - arctan Q`, by `x > 0` and `inv` (`a2G`). The clamp is right for both accuracies: for `t ≤ 2^-55`, `π/2 ± t` and `π - t` round to nearest as `π/2` and `π` (`a2Clamp_rn` in `Mathri/Atan2/F64/CR/Spec.lean`). `Mathri.Atan2.a2Gen_cases` (`Mathri/Atan2/F64/Gen.lean`) states the three cases for any tiny branch and tail, so the two accuracies share the shell, the case split and its proof.

`mathri_atan2_p0` is faithful with no axiom (`Mathri/Atan2/F64/P0/Spec.lean`). Its tiny branch returns `RN(a/b)`, within `2^-54` relatively of `arctan Q`. Its tail runs the reduction and the core of the binary64 [`atan`](atan.md) (`a64DivS`, `a64Ker`) on `A/B` and combines the result `K` with `π/2` or `π`, rounding once.

`mathri_atan2_p3`, `mathri_atan2_p12` and `mathri_atan2_p27` (`Mathri/Atan2/F64/P{3,12,27}/Inst.lean`) are within `2^3`, `2^12` and `2^27` ulp with no axiom. They share the p0 shell and tiny branch. Their tail (`a2TailPn` in `Mathri/Atan2/F64/PnTail.lean`) runs on one path with selects, which the SPMD versions run too:

    q = RN(A/B), ku = ±q, (ch, cl) = 0, π/2 or π     by x > 0 and inv
    r ≈ ch + cl + ku + ku·w·P(w), w = RN(ku·ku)      the tail of the binary64 atan pN
    x > 0, |y| ≤ |x|, q < 2^-27  →  q
    otherwise                    →  r

`P` is the polynomial of the binary64 [`atan`](atan.md) pN of the same tier (`Mathri.Atan.F64.P{3,12,27}.AtanPoly`). There is no division by a reduced argument and no table. `Mathri.Atan2.atan2G_pn` (`Mathri/Atan2/F64/PnSpec.lean`) proves the bound from the tier's kernel bound `D`:

- the case `arctan Q` is relative, since `arctan Q ≥ (100/135)·Q` on `[0, 1]` (`atan_ge_lin`);
- the cases `π/2 ± arctan Q` and `π - arctan Q` are absolute, with the result at least `1/2`.

Below `q = 2^-27`, `q` itself is within 2 ulp of `arctan Q`. Without FMA, each name runs the faithful FMA-free `mathri_atan2_p0`.

## Correct rounding

`mathri_atan2_cr` (`Mathri/Atan2/F64/CR/Fn.lean`, proved in `Spec.lean`, instances in `Inst.lean`):

* **The tiny branch** (`Tiny.lean`, `TinyRound.lean`) is exact reasoning, not an error bound. `arctan Q` lies in `[Q - Q/2^109, Q)`, and no rounding boundary falls in that interval unless `Q` is one. At or above `2^-1022` it never is: the odd part of the midpoint's integer would divide `a`'s significand. Below `2^-1022` it can be the subnormal midpoint `(2k-1)·2^-1075`, which `RN(a/b)` rounds up to `k·2^-1074` while `arctan Q` rounds down. The branch tests for it with one 64-bit multiplication and one binary64 product, and returns the word `k - 1` there, `RN(a/b)` otherwise.
* **The fast path** (`Fast.lean`) is the double-double path of `atan_cr`: the quotient `A/B` as a double-double (`a64DivS`), the core `K2` (`a64K2`), and `K`, `π/2 ∓ K` or `π - K` as one exact Fast2Sum. Ziv's test then rounds it, or calls the accurate path.
* **The accurate path** (`Acc*.lean`) is the cold function `atan2_accurate(|y|, x, code, B, A)`. It runs a straight-line program on 64-bit words (`LinAcc.lean`, compiled by `Mathri.IR.Lin`) in fixed point `F = 2^254`, reusing the seeds and table of the accurate binary64 `atan`:

      X = M_b·2^202,  Y = M_a·2^(202-d)                       Y/X = Q
      j ≈ 128·Y/X,  X1 = 128·X + j·Y,  Y1 = 128·Y - j·X        arctan Q = arctan(j/128) + arctan(Y1/X1)
      R ≈ F²/X1 by five Newton steps,  r = Y1·R,  u = r²
      θ' = T[j]·2^d + r·h(u),  h a polynomial to degree 35     every product truncated
      N = θ', PI2 - θ, PI2 + θ or 2·PI2 - θ                    within 2^24 units, N ∈ [2^252, 2^256)

  It rounds `N` from its bits (`a2Out`), or returns the word `0` when `N` is within `2^27` units of a midpoint. Then the function fails (`Mathri.IR.Exp.fail`, with `|y|` and `x`) rather than return a result. A run that does not fail is correctly rounded with no axiom (`a2Out_round`, `atan2CR_exact`).

The axiom `Mathri.TMD.atan2_tmd` in [`Mathri/Atan2/F64/CR/TMD.lean`](../Mathri/Atan2/F64/CR/TMD.lean) says that outside the tiny range (`min/max ≥ 2^-55`), `atan2(y, x)` rounds as everything within `2^-224·|atan2(y, x)|` of it. It is used only to prove that no run fails (`atan2CR_noFail`, from `a2Out_tmd`): the accurate path fails only within about `2^-227` relative of a midpoint. The `2^128` pairs cannot be enumerated. The axiom rests on the published searches, whose worst cases CORE-MATH lists in `src/binary64/atan2/atan2.wc`, and on a search of the family that gives the closest of them: `x` near a power of two and `y` near `2^-e` or `1.5·2^-e`, where the terms of `y/x - (y/x)³/3` cancel. [`tools/tmd_atan2_64.c`](../tools/tmd_atan2_64.c) checks with MPFR the 222488 inputs of the list in the domain and 61062440 of the family, in about 8 minutes. The closest is `atan2(0x1.8000000000003p-51, 0x1.0000000000003p+0)`, at `2^-205.15·|atan2(y, x)|`, which leaves 19 bits.

The FMA-free variants (`…NoFma`, for both accuracies) differ only in the quotient `a64DivS`, whose remainder they compute by Dekker's product instead of an FMA.

The test (`tests/random_atan2.c`) checks both functions against MPFR, bit for bit for `_cr`: on random pairs, close exponents, every quadrant near the axes and diagonals, ratios from `2^-120` to `1` across the tiny range and the clamp, subnormal midpoints aimed at the tiny branch's tie, pairs built from the convergents of `tan m` for random midpoints `m`, which fail Ziv's test and run the accurate path, subnormals, pairs that need the prescaling, and the special words.
