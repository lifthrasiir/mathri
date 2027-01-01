# `mathri_atan2_*`: binary64 two-argument arctangent

## Timings

Measured as in [timings.md](timings.md) with the latency chained through `y`. Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#atan2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atan2.ryzen-9700x.svg" alt="atan2 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#atan2"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atan2.apple-m4.svg" alt="atan2 on Apple M4" width="49%"></a>
</p>

### On a cloud x86 machine

The first two-stage scalar `_cr` with FMA (the present one is as fast, below) beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench/bench_table.py` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `atan2` | 25.0 / 18.1 | 38.5 / 22.5 | 23.4 / 11.5 |

On x86-64 with AVX-512 (Xeon at 2.1 GHz, clang 18, `-O3 -march=native`; ticks of the 2.1 GHz time-stamp counter, latency/throughput, the public names), the programs before → the present ones, for `|x|, |y| ≤ 1`:

| | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0` | 60.1/21.8 → 46.3/12.6 | 66.1/15.1 → 52.2/10.4 | 66.0/8.1 → 59.7/5.8 | 88.4/5.7 → 81.3/4.3 |
| `_p3` | 53.7/20.3 → 38.1/10.0 | 59.0/13.2 → 44.2/8.1 | 58.9/6.9 → 53.2/4.3 | 71.2/4.7 → 64.7/3.0 |
| `_p6` | 53.7/20.4 → 35.1/9.7 | 59.0/13.2 → 42.0/7.9 | 58.9/6.9 → 50.9/4.1 | 71.3/4.8 → 62.2/3.0 |
| `_p12` | 50.4/17.7 → 35.1/9.7 | 53.6/12.6 → 42.0/7.9 | 53.4/6.4 → 51.0/4.1 | 65.8/4.3 → 62.1/3.0 |
| `_p27` | 49.5/14.9 → 35.1/9.7 | 52.8/11.9 → 42.0/7.9 | 52.7/6.1 → 50.9/4.2 | 66.2/4.1 → 62.1/3.0 |
| `_in` | 100.2/58.1 → 58.0/32.6 | 138.0/54.7 → 82.4/27.2 | 172.3/36.8 → 119.7/20.2 | 278.6/30.6 → 180.1/17.0 |
| `_cr` | 54.2/24.7 → 55.3/25.9 | 108.0/33.5 → 69.4/21.2 | 123.4/20.7 → 97.8/14.9 | 194.7/17.2 → 155.8/13.9 |
| `_cr` in RD | 118.6/81.4 → 69.3/57.4 | 159.0/60.8 → 96.1/31.7 | 198.5/41.0 → 137.1/22.9 | 283.1/31.0 → 197.6/19.2 |

Without FMA, on the same machine with `-O3 -march=x86-64-v2`, before → present:

| | scalar | `_x2` |
|---|---|---|
| `_p0` | 73.3/28.5 → 51.4/20.2 | 95.0/30.0 → 62.2/15.9 |
| `_p3` | 72.2/28.5 → 51.4/20.2 | 100.5/30.9 → 63.4/16.4 |
| `_p6` | 72.0/28.5 → 44.1/11.7 | 100.7/31.2 → 53.0/12.5 |
| `_p12` | 71.1/27.9 → 42.9/12.1 | 95.2/30.7 → 52.2/11.9 |
| `_p27` | 73.3/28.7 → 42.8/11.4 | 97.8/30.6 → 53.8/12.2 |
| `_cr` | 94.7/52.9 → 67.5/35.3 | 123.1/45.7 → 77.0/26.6 |
| `_in` | 113.3/67.1 → 76.1/43.3 | 178.0/76.8 → 94.9/35.8 |

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `atan2`: [`atan2_tmd`](../Mathri/Atan2/F64/CR/TMD.lean#L43)

## Programs

`atan2(y, x)` (`Mathri/Atan2/F64/Fn.lean`) works on the magnitude and puts the sign of `y` back at the end, as a mask on the word. The special values follow C99 Annex F as for [`atan2f`](atan2f.md) (`Mathri.Atan2.Atan2Ends64` in `Mathri/Atan2/Spec.lean`, `atan2G_ends`).

On finite nonzero `x`, `y`, the general case (`a2Gen`) takes `a ≤ b`, the smaller and the larger of `|x|` and `|y|` (`inv` when `|y| > |x|`, compared as words), both multiplied by `2^968` when `b < 2^-967` (exact, and then both are normal). With `Q = a/b`:

    word(b) - word(a) ≥ 55·2^52 (Q ≤ 2^-55)
        x > 0, |y| ≤ |x|  →  the tiny branch on a, b
        otherwise         →  RN(π/2) or RN(π), the clamp
    otherwise             →  the tail on A, B: a, b with b's exponent replaced by that of 1/2,
                             B ∈ [1/2, 1), A/B = Q > 2^-55

The magnitude of `atan2(y, x)` is `arctan Q`, `π/2 - arctan Q`, `π/2 + arctan Q` or `π - arctan Q`, by `x > 0` and `inv` (`a2G`). The clamp is right for both accuracies: for `t ≤ 2^-55`, `π/2 ± t` and `π - t` round to nearest as `π/2` and `π` (`a2Clamp_rn` in `Mathri/Atan2/F64/CR/Spec.lean`). `Mathri.Atan2.a2Gen_cases` (`Mathri/Atan2/F64/Gen.lean`) states the three cases for any tiny branch and tail, so the two accuracies share the shell, the case split and its proof.

The first `mathri_atan2_p0` (`Mathri.Atan2.F64.P0.Inst`) is faithful with no axiom (`Mathri/Atan2/F64/P0/Spec.lean`). Its tiny branch returns `RN(a/b)`, within `2^-54` relatively of `arctan Q`. Its tail runs the reduction and the core of the binary64 [`atan`](atan.md) (`a64DivS`, `a64Ker`) on `A/B` and combines the result `K` with `π/2` or `π`, rounding once.

The present `mathri_atan2_p0`, with FMA and without, scalar and SPMD (`Mathri/Atan2/F64/P0/Row.lean`), is faithful with one division. It runs in the [frame](#the-frame) on the [rows](atan2f.md#rows) of `mathri_atan2f_cr`, as `_p3` and `_p6` below, but keeps what each step loses (`P0/RowFn.lean`):

    c, t, C, g = the rows of the quotient and of the signs
    nh = RN(a - c·b),  D = g·RN(c·a + b),  R = 1/D
    z = nh·R,  r = nh - z·D                               the remainder of the division
    fh = g·t + C,  fl = C·kl + (g·t + (C - fh))           C·(1 + kl) = 0, ±π/2 or ±π to 2^-90
    s = fh + z,  e = (fh - s) + z                         exact
    s + (z³·q(z²) + (R·r + fl) + e)                       q of degree 3

`s` and the terms after it are within `0.49·2^-53` of the result, relatively (`kc_sum` in `P0/RowReal.lean`), which leaves the last rounding its half ulp. Two facts make one rounding of `nh` and of `D` enough. Where the centre is 0 both are exact, and the quotient is the whole result; elsewhere the quotient is at most 0.136 of it, so the `2.52·2^-53` that they cost count for `0.35·2^-53` (`kc_red` in `P0/RowRed.lean`). And the angle of a centre is within `2^-60` of its table word, as the generator chooses the centres for it ([Rows](atan2f.md#rows)). Without FMA the products by `c`, of 24 bits, are exact on an operand split by clearing the low 27 bits of its word, so `nh` is still rounded once, and the remainder splits `z` and `D` the same way (`Mathri/Atan2/F64/CR/ZOps.lean`, `ZRemN.lean`).

Its far quotients are those of the programs that it replaced: without FMA the one above, with FMA `Mathri.Atan2.F64.P0.XInst.atan2_p0`. That is the shell above with the tail `a2TailX` in `Mathri/Atan2/F64/P0/XFn.lean`, which uses the reduction of the binary64 `atan_p0` on the extended table ([atan.md](atan.md#atan-one-division-up-to-255)), applied to the quotient. It starts from `q0 = RN(A/B)`:

    q0 < 2^-8·(1 + 2^-7):  K = a64Ker(a64DivS(A, B)), as before
    otherwise:             t = q0 rounded to 7 significant bits, j its index from 2^-8
                           z = fma(-B, t, A)/fma(A, t, B)          = (Q - t)/(1 + Q·t), Q = A/B
                           K = (Th[j], Tl[j] + (z + z·(S·(C3 + S·(C5 + S·C7))))),  S = z·z
    K, π/2 - K, π/2 + K, π - K: all four computed, one chosen by selects on x > 0 and inv

Two divisions in a row, `q0` and `z`, replace three: the double-double `A/B` (two) and `h`. The selects replace the branch on `x > 0` and `inv`, which is unpredictable. The bound has two parts. First, `t` is within `(2^-7 + 2^-50)·Q` of `Q`, as `q0` is within `2^-53·Q` of `Q`. Second, `z` is within `6·2^-53·|H| + 2^-197` of `H = (Q − t)/(1 + Q·t)`, as each FMA rounds once (`a2X_Qt` and `a2X_red`, then `a2XB_real`, in `XKerR.lean`). Together they put `K` within 2<sup>-56</sup>·arctan Q of `arctan Q` (`a2KX_near` in `XSpec.lean`), as the old core. The proof of the shell carries over (`atan2G_p0X`).

`mathri_atan2_p3` and `mathri_atan2_p6` with FMA (`Mathri/Atan2/F64/P3/Row.lean`, `P6/Row.lean`) are within `2^3` and `2^6` ulp with no axiom. They are the [rows](atan2f.md#rows) of `mathri_atan2f_cr`, the same table of 401 centres and one division, on binary64 operands (`Mathri.Atan2.Row.rowFn64`):

    a ≤ b = |x|, |y|, scaled by the frame to b in [1/2, 1)                |y/x| within about 2^±55
    c, t, C, g = the rows of the quotient (from the difference of the words) and of the signs
    h = fma(-c, b, a)/fma(c, a, b),  s = h·h                              |h| ≤ 0.0387
    v = fma(g·h, p(s), fma(g, t, C))                                      p of degree 4 (_p3) or 3 (_p6)

The bound (`Mathri.Atan2.Row.kerP_close`) takes two cases. In the row of the centre 0, for `|y/x| ≤ 1/32` and `x > 0`, `h` is `RN(a/b)`, and `v` has two roundings besides those of `p`: `4.2·2^-53` in all for `_p3`. Elsewhere `|h|` is at most 0.136 of the result, and the table and the constant dominate: `7.1·2^-53`. A quotient below the rows takes the row of the centre 0 (`Mathri.Atan2.Row.rowArg0`). The far quotients of both are those of the former `mathri_atan2_p3`, below. `_p6` runs the names from `_p6` on, `_p12` and `_p27` included: it is faster than the programs those had, which are now work versions (`Mathri.Registry.atan2`).

### The frame

`_p0`, the `_pN` on the rows, `_in` and `_cr`, and those of `atan2pi`, share the frame `Mathri.Atan2.flatIR` (`Mathri/Atan2/F64/Flat.lean`):

    lo, hi = the words of the smaller and the larger magnitude
    56·2^52 ≤ hi < 2047·2^52 and hi - lo ≤ 55·2^52:   the kernel, on the words less k,
                                                      k = the exponent of hi less that of 1/2
    otherwise:                                        rest

Subtracting `k` from the words scales both operands by the same power of two, exactly, and leaves the angle alone (`flat_near`), so the kernels never see a large or a small operand. `rest` is inline, but in the scalar `_cr` with FMA: the constant of the quadrant or the tiny branch when the larger operand is at least `2^-967` (`farIR`, `Far.lean`; `farInIR` for `_in`), and the whole former program for what is left. It is proved to compute what the former program computes there (`farIR_atan2`), so its proof is that program's. The frame matters for operands spread over the whole format, whose quotients are mostly far: a cold call instead, which SPMD code makes once for each lane, is much slower there (`atan2_cr_x4` took 2.3 times as long with one). For a scalar the call costs little, and saves the registers that the inlined program makes the function keep on the way to the kernel: in the scalar `_cr` with FMA it is worth a tenth of the throughput, elsewhere nothing. One branch decides between the two, on whether `x > 0` and `|y| ≤ |x|` (`far_need` in `Far.lean`): a branch on each sign and on the order would mispredict on half of the random arguments.

The former `mathri_atan2_p3`, and `mathri_atan2_p12` and `mathri_atan2_p27` (`Mathri/Atan2/F64/P{3,12,27}/Inst.lean`), are within `2^3`, `2^12` and `2^27` ulp with no axiom. They share the p0 shell and tiny branch. Their tail (`a2TailPn` in `Mathri/Atan2/F64/PnTail.lean`) runs on one path with selects, which the SPMD versions run too:

    q = RN(A/B), ku = ±q, (ch, cl) = 0, π/2 or π     by x > 0 and inv
    r ≈ ch + cl + ku + ku·w·P(w), w = RN(ku·ku)      the tail of the binary64 atan pN
    x > 0, |y| ≤ |x|, q < 2^-27  →  q
    otherwise                    →  r

`P` is the polynomial of the binary64 [`atan`](atan.md) pN of the same tier (`Mathri.Atan.F64.P{3,12,27}.AtanPoly`). There is no division by a reduced argument and no table. `Mathri.Atan2.atan2G_pn` (`Mathri/Atan2/F64/PnSpec.lean`) proves the bound from the tier's kernel bound `D`:

- the case `arctan Q` is relative, since `arctan Q ≥ (100/135)·Q` on `[0, 1]` (`atan_ge_lin`);
- the cases `π/2 ± arctan Q` and `π - arctan Q` are absolute, with the result at least `1/2`.

Below `q = 2^-27`, `q` itself is within 2 ulp of `arctan Q`.

Without FMA the rows serve too: `mathri_atan2_p4`, with the polynomial of `_p3`, and `mathri_atan2_p6` (`P4/NoFma/Row.lean`, `P6/NoFma/Row.lean`), with `a - c·b`, `c·a + b` and each step of the polynomial in two roundings. The bound of `Mathri.Atan2.Row.kerP_close` counts both cases. `_p3` runs `_p0` there.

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

### The two-stage program

`mathri_atan2_cr`, scalar and SPMD, with FMA and without (`Mathri.Atan2.F64.CR.ZInst`), puts a first stage with the test of `atan_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) in front of this program, in [the frame](#the-frame) (`Mathri.Atan2.z2CrFn`, `CR/ZFrame.lean`). An input that fails the test takes a cold function: the far quotients of the frame, and the program above for the rest. Outside the frame the scalar version with FMA (`atan2_cr`) calls the same function; the SPMD versions (`atan2_crV`) and those without FMA (`atan2_crNoFma`) have it inline.

The table point comes from the words of the operands, so the only divisions are two by the same denominator, side by side (`ZLog.lean`):

    lg w = w/2^42 + corr[w/2^45 mod 128]                    ≈ 1024·(log2 + 1023), within 3
    j = min((lg B - lg A + 16)/32, 225),  t ≈ 2^(-j/32)

The frame has `A`, the smaller of `|x|` and `|y|`, and `B`, the larger, as words, so no absolute value and no second selection is needed. With `Q = A/B`, `|Q - t| ≤ t/65`; the kernel checks `corr` on 1024th powers of the 1024 leading parts of a significand. Row 225 holds `t = 0`, for `Q ≤ 1/128`. The reduction then works on the operands (`ZRed.lean`, `ZQuot.lean`):

    arctan Q = arctan t + arctan h,   h = (A - t·B)/(B + t·A)

The sign of the angle in the result is folded into `A`, `B` and the row's words, and the constant of the quadrant (`0`, `±π/2`, `±π`) comes from a table of 8, so neither the quadrant nor the octant is a branch. `s + L` is within `1.9·2^-64·|f|` of the result (`atan2ZK_spec` in `ZKerF.lean`); the test takes `c = 1 + 2^-9`, and 0.2% of the pairs with `|x|, |y| ≤ 1` fail it. Nearly all of that bound comes from `t = 0` with `x > |y|`; everywhere else the error is far smaller, so a constant per row would let fewer pairs fail.

[`tools/gen/atrig/gen_atan2_64_z.py`](../tools/gen/atrig/gen_atan2_64_z.py) writes the rows, which the kernel checks against FloatLib's enclosure of the arctangent. Each `t` is a multiple of `2^-24`, so that without FMA its products by the parts of a split operand are exact (`ZOps.lean`): `A - t·B` is rounded once as with FMA, the low parts and the remainder of `h` are off by about `2^-77` (`ZRedN.lean`, `ZRemN.lean`), and the bound of `s + L` is the same. The rounding test, `RN(r·c + y) = y` for the exact residual `r`, rounds `r·c` first there (`ZTestN.lean`).

As before, the program can fail only in the accurate path, and `exact` (a run that does not fail is correctly rounded) rests on no axiom.

### The axiom

The axiom `Mathri.TMD.atan2_tmd` in [`Mathri/Atan2/F64/CR/TMD.lean`](../Mathri/Atan2/F64/CR/TMD.lean) says that outside the tiny range (`min/max ≥ 2^-55`), `atan2(y, x)` rounds as everything within `2^-224·|atan2(y, x)|` of it. It is used only to prove that no run fails (`atan2CR_noFail`, from `a2Out_tmd`): the accurate path fails only within about `2^-227` relative of a midpoint. The `2^128` pairs cannot be enumerated. The axiom rests on the published searches, whose worst cases CORE-MATH lists in `src/binary64/atan2/atan2.wc`, and on a search of the family that gives the closest of them: `x` near a power of two and `y` near `2^-e` or `1.5·2^-e`, where the terms of `y/x - (y/x)³/3` cancel. [`tools/tmd/tmd_atan2_64.c`](../tools/tmd/tmd_atan2_64.c) checks with MPFR the 222488 inputs of the list in the domain and 61062440 of the family, in about 8 minutes. The closest is `atan2(0x1.8000000000003p-51, 0x1.0000000000003p+0)`, at `2^-205.15·|atan2(y, x)|`, which leaves 19 bits.

The FMA-free variants (`…NoFma`, for both accuracies) differ only in the quotient `a64DivS`, whose remainder they compute by Dekker's product instead of an FMA.

The test (`tests/random_atan2.c`) checks both functions against MPFR, bit for bit for `_cr`: on random pairs, close exponents, every quadrant near the axes and diagonals, ratios from `2^-120` to `1` across the tiny range and the clamp, subnormal midpoints aimed at the tiny branch's tie, pairs built from the convergents of `tan m` for random midpoints `m`, which fail Ziv's test and run the accurate path, subnormals, pairs that need the prescaling, and the special words.

### Interval version

`mathri_atan2_in` and its SPMD versions, with FMA and without, run the first stage of [`mathri_atan2_cr`](#the-two-stage-program) with the neighbour test ([optimizing.md](optimizing.md#the-neighbour-test-in)) in place of its rounding test: `lo = s + (L - w)`, `hi = s + (L + w)`, `w` a little less than half a unit of `s` (`Mathri.Atan2.z2InFn`, `Mathri/Atan2/F64/CR/ZEnd.lean`, `IN/Z.lean`). About 1% of the inputs fail it and call the program below, cold, which alone needs the axiom. It runs in [the frame](#the-frame), with the far quotients of the program below.

That program (`Mathri/Atan2/F64/IN/`, instances in `Inst.lean`) runs the shell and the case split of `mathri_atan2_cr` with ends in place of values (`atan2GIn` and `a2GenIn` in `IN/Fn.lean`). The constants `RN(π/2)`, `RN(π)`, `RN(π/4)` and `RN(3π/4)` all lie below their values, so each one's ends are its word `w` and `w + 1` (`a2Up`). The magnitude's ends `[lo, hi]` take the sign of `y` as `[-hi, -lo]` (`a2Neg`, `enclX_neg64`).

    special words      → as atan2, with [w, w⁺] for each RN constant and [±0, ±0] for a zero
    the clamps         → [w, w⁺], w = RN(π/2) or RN(π): π/2 ± t and π - t, t ≤ 2^-55, lie inside
    the tiny branch    → q = RN(a/b): [+0, 2^-1074] for q = 0, [q, q⁺] for a > q·b, [q⁻, q] otherwise
    the tail           → the fast path's pair when Ziv's test passes, else the accurate path's RZ

* **The tiny branch** (`IN/Tiny.lean`, lemmas in `IN/TinyGrid.lean`) is exact, with no axiom. `arctan Q` lies in `[Q - Q/2^109, Q)`, and no binary64 lies in that interval (`tinyIn_grid_gap`: `a - g·b` would be a nonzero multiple of a lattice step larger than it), so the ends are the binary64 just below `Q` and its successor. The test `a > q·b` is one expression on 64-bit words, `A·2^s - 4·K·B` modulo `2^64` on the significands (`tinyIn_test_iff`).
* **The tail** runs `cr`'s fast path (`a2Fast`) and the selection of the binary64 interval programs (`Mathri.Atan.arc64InSel`, as in [`atan`](atan.md)). That is the fast path's rounding `y` with the sign word of `d = (h - y) + l` when `|d| > 2^-62·|y|`. Otherwise it is the cold `atan2_in_accurate`, which runs `cr`'s straight-line program (`LinAcc.lean`, parameterised by its output: `gA2XG`) with the truncating output `a2OutZ` (`IN/AccOut.lean`, `IN/LinOut.lean`), `c = RZ(N/2^(254+e))`, and its own sign word. The ends are `endsSF` of the pair.

The axiom `Mathri.TMD.atan2_in_tmd` in [`Mathri/Atan2/F64/IN/TMD.lean`](../Mathri/Atan2/F64/IN/TMD.lean) is `atan2_tmd` with binary64 values in place of the midpoints. Outside the tiny range, no finite binary64 lies within `2^-224·|atan2(y, x)|` of `atan2(y, x)`. It lets the accurate path's truncation decide the ends (`a2OutZ_encl`, through `Mathri.Log2.trunc_encl`) and makes the enclosure strict (`a2TailIn_enclX`). `tools/tmd/tmd_atan2_64.c in` checks it with MPFR on the 222504 inputs of `atan2.wc` in the domain and on 105533384 inputs of two families. The closest is `atan2(0x1.8000000000006p-51, 0x1.0000000000006p-1)`, at `2^-201.15·|atan2(y, x)|`, which leaves 22 bits. `atan2GIn_spec` (`IN/Spec.lean`) puts the three cases and the shell together.

### Directed rounding modes

With FMA, `atan2` first runs another program in the caller's mode ([`Mathri/Atan2/F64/AnyMode/`](../Mathri/Atan2/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)).

The `pN` run one on [the rows](atan2f.md#rows) in [the frame](#the-frame), with one division (`arFn`, [`RowFn.lean`](../Mathri/Atan2/F64/AnyMode/RowFn.lean); the kernel is [`Mathri/Atan2/Row/KerM.lean`](../Mathri/Atan2/Row/KerM.lean)). It is the kernel of `_p0` but for what a rounding in a directed mode, twice as far off, makes necessary:

    p + e = c·b,  nh = a - p,  dh + dl = c·a + b           nh - e = a - c·b exactly
    z = nh·(1/(g·dh)),  r = ((nh - z·g·dh) - e) - z·g·dl   the quotient, up to 2^-95

and the sum ends with a nudge in place of a correction: a quarter of a unit, against the direction of the mode, added to its small terms. The exact sum is then beyond the value, by less than half a unit, and rounds to a neighbour of it ([`Mathri/F64/Nudge.lean`](../Mathri/F64/Nudge.lean)). The nudge costs no latency. Outside about `2^±55` the result is `|y|/|x|` or the constant of the quadrant, chosen without a branch (`farMIR`); the quotient, rounded in the mode, is within an ulp of its arctangent however small it is, as no binary64 lies between the two (`div_atan_faithful`). Undecided are only the special values and two operands below `2^-967`.

The scalar `cr` runs the first stage of [the two-stage program](#the-two-stage-program) with one division (`zmCRFn`, [`ZFn.lean`](../Mathri/Atan2/F64/AnyMode/ZFn.lean)): `s + L` is within `0.0011·2^-52` of the result, relatively, in every mode (`zmK_near`), and a rounding test of width `3·2^-63` follows. Outside the frame, near `±π/2` and `±π`, the result is one step off the constant in the mode. The other far quotients take the program below, which the SPMD versions run for every input (`Mathri.TryDirSplit`): lanes on both sides of the frame would pay for both.

That program of `cr` runs the quotient of the smaller and larger of `|x|` and `|y|` as a double-double, the kernel that [`atan`](atan.md#directed-rounding-modes) has for these modes, and the constant of the octant, and returns the rounded sum if its test decides, which fails on about 0.4% of the inputs. It covers finite nonzero `y` and `x`, but not `x > 0` with `|y/x| < 2^-890`. What follows is about the other arguments of `cr`.

Without FMA, `atan2` likewise runs first in the caller's mode ([`Mathri/Atan2/F64/AnyMode/NoFma/`](../Mathri/Atan2/F64/AnyMode/NoFma/)), on finite nonzero `y` and `x`: the quotient on Dekker's product and the FMA-free kernel of `atan`, `h + l` within 11·2<sup>-66</sup>. The `pN` return it faithfully rounded, behind the mode switch where it does not decide, and `cr` first tries its rounding test; `_in` takes its ends from it, with its integer accurate path otherwise.

The no-FMA kernel shared with `atan2pi` skips the arctangent polynomial when the exponent gap exceeds 64. Then the ratio `t` of the smaller magnitude to the larger is at most `2^-64`. Near π/2 or π, the omitted angle and the split constant's error sum to at most `2^-64 + 2^-90`, within the same relative bound. Near zero, `|atan t - t| ≤ t³` gives a relative error on the scale of `t` of at most `2^-128`. The scaled double-double quotient keeps the low part for the rounding test.

In round-down, round-up and round-toward-zero, `mathri_atan2_cr` and its SPMD versions return the end of `mathri_atan2_in` that the mode selects (`Mathri.Dir64Of2.isRound`, entry `atan2` of `Mathri.Registry.dirs64Of2`). Without FMA they take the FMA-free interval version, in the caller's mode. The round-to-nearest path is unchanged.

The theorem covers every pair of finite nonzero inputs, where `Atan2Spec64In` promises a strict enclosure (`Mathri.F64.EnclX`) under `atan2_in_tmd`. On the other inputs, `Atan2Spec64In` gives the ends word for word: a zero or NaN where `atan2` is one, and otherwise `[w, w⁺]` around one of the RN constants above (`[-w⁺, -w]` for a negative `y`), whose selection is the constant rounded in the mode.

`tests/random_atan2.c` calls `cr` in each of the three modes on every pair against MPFR, specials included, with pairs aimed at binary64 values as well as at midpoints. Given CORE-MATH's `src/binary64/atan2/atan2.wc` as a second argument, it also checks those worst cases in all four modes. On an AMD Ryzen 7 9700X (`-O2 -march=native`, `tests/bench_table.c` with `-DMATHRI_BENCH_RM` and `-frounding-math`), `mathri_atan2_cr` takes 29 ns latency and 17 ns throughput in RN, and 40 ns and 32–37 ns in RD, RU and RZ. `mathri_atan2_in` takes 37 and 20 ns in RN, and the system `atan2` takes 43 and 36–39 ns. These are the minimum of two alternating runs on a busy machine, and runs of a cell differ by up to 25%. The directed modes cost about `mathri_atan2_in` plus the mode switch.
