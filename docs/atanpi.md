# `mathri_atanpi_*`: binary64 `atanpi`

`atanpi(x) = arctan(x)/π` (C23 7.12.4.11, F.10.1.11): `±0` give `±0`, `±∞` give `±1/2`, NaN gives NaN.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#atanpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atanpi.ryzen-9700x.svg" alt="atanpi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#atanpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atanpi.apple-m4.svg" alt="atanpi on Apple M4" width="49%"></a>
</p>

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench/bench_table.py` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `atanpi` | 35.6 / 32.7 | 35.7 / 16.3 | 17.0 / 5.7 |

The SPMD versions of `_cr` with FMA run the new program as well.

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

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `atanpi`: [`atanpi_tmd`](../Mathri/Atanpi/F64/CR/TMD.lean#L72), [`atanpi_in_tmd`](../Mathri/Atanpi/F64/IN/TMD.lean#L58)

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

`F` is the polynomial of `atan_p27` with `1/π` in the coefficients, written by [`tools/gen/atrig/gen_asinpi64_poly.py`](../tools/gen/atrig/gen_asinpi64_poly.py) (`foldK_ok`, no axiom). The `_p4`, `_p13` and `_p28` with FMA before it, `atan`'s cores times `RN(1/π)` (`Mathri/Atanpi/F64/PnFn.lean`, `PnMul.lean`, `tools/gen/atrig/gen_atanpi64_pn.py`), are work versions: `_p0` is faster than the first two in every cell.

## `mathri_atanpi_cr`

`mathri_atanpi_cr` (`Mathri/Atanpi/F64/CR/Fn.lean`) is correctly rounded under the axiom `Mathri.TMD.atanpi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 119`):

    |x| < 2^-27:          x/π by a double-double and Ziv's test on 2^-1018 ≤ |x| < 2^-32,
                          else the accurate path (cold function atanpi_accurate)
    2^-27 ≤ |x| < 2^54:   (p, s) = ap64MulZ(K'(a)), K' the fast pair of atan_cr;
                          ±RN(p + s) when p + (s ∓ p·40·2^-69) agree, else the accurate path
    |x| ≥ 2^54, ±∞:       ±1/2
    NaN:                  NaN

The fast pair `(H, L)` of `atan_cr` (`Mathri.Atan.a64AtanF`, within `37·2^-69` of `arctan a`) is first made canonical (`a64F2S`), then multiplied by `1/π` (`ap64MulS`); `Mathri.Atanpi.mulZ_ziv` (`Mathri/Atanpi/F64/MulZ.lean`) bounds the pair within `38·2^-69` of `atanpi a`, and Ziv's test at `40·2^-69` (`Mathri.Atanpi.zivPi`) then gives `RN(atanpi a)`. The margin can be this close to the error because the low part of the product is below `2^-18` of the result, so the rounding of `s ∓ e` costs next to nothing. In `asinpi_cr` and `acospi_cr`, where this test comes second, a margin of `2^-62` sent 0.28% of the inputs to the accurate path, where they took a fifth of the time of all of them; now 0.09% go there.

The scalar program with FMA runs the first stage of `atan_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)) before these, on `2^-27 ≤ |x| < 255`, with `1/π` folded into the table and the coefficients. Only the quotient still needs a product by `1/π ≈ K + Kl`:

    ph = zh·K,  pl = fma(zh, K, -ph),  (s, e) = Fast2Sum(Th[j], ph)
    L = fma(zh·S, P(S), fma(R·K, res, fma(zh, Kl, Tl[j]) + pl)) + e

The error bounds and the constants of the test are `atan`'s, and so is the share of the inputs that fail it (0.012%). [`tools/gen/atrig/gen_atanpi64_z.py`](../tools/gen/atrig/gen_atanpi64_z.py) writes the table, which Lean checks against `atan`'s times a rational within `2^-128` of `1/π` (`Mathri/Atanpi/F64/CR/ZTab.lean`). The theorem is `Mathri.Atanpi.F64.CR.ZGen.cr`. The public scalar program is that one with `x/π` for `2^-950 ≤ |x| < 2^-32`, by a rounding test, and `±1/2` for `|x| ≥ 2^54` in front of the slow path (`Mathri/Atanpi/F64/CR/Trivial.lean`, `Mathri.Atanpi.F64.CR.QuickInst.atanpi_cr`; [optimizing.md](optimizing.md#inputs-of-every-magnitude)). The SPMD versions run the program without this block; the lanes outside its range run the program above together, as a vector function out of line (`Mathri.Emit.Vec.vecRest`), not one by one.

Nearly half of the binary64 numbers are tiny, and in SPMD code the accurate path is called lane by lane. So for `2^-1018 ≤ |x| < 2^-32` `x/π` comes first (`Mathri/Atanpi/F64/TnFn.lean`, `TnSpec.lean`), in the branch of the tiny inputs alone:

    X = x·2^K, 1 ≤ |X| < 2, by the word;   h = RN(X·K0),  l = (X·K0 - h) + X·K1,   K0 + K1 ≈ 1/π
    RN(h + l) by Ziv's test, else the accurate path;   times 2^-K by the word

`atanpi x` is `x/π` within `2^-65`, relatively. Nothing underflows, as `X` is near 1, and the last step is exact, as the results are normal. `asinpi_cr` runs the same steps, and so do the FMA-free programs, with an exact product by splitting. The interval versions with FMA take the neighbour test for Ziv's (`Mathri.Atanpi.tnSlowF`). On tiny inputs SPMD code takes a third of its former time or less.

The accurate path (`Mathri/Atanpi/F64/LinAcc.lean`, a straight-line word program) has two parts:

- From `2^-60`: `atan`'s accurate value `V` (within `2^-138·arctan|x|·2^190 + 10`), times `IP = ⌊2^192/π⌋` and shifted, gives `N` within `2^-124` relative of `atanpi|x|·2^224`. `c64Bits` rounds it to nearest (`Mathri.Atanpi.pi_out_round`, `Mathri/Atanpi/F64/AccSpec.lean`), inside the axiom's `2^-119`.
- Below `2^-60` (`Mathri/Atanpi/F64/LinTiny.lean`, `TinySpec.lean`): `atanpi x` is within `2^-121` relative of `x/π`. The program computes the index of the cell of the 54-bit grid (binary64 numbers and midpoints, `Mathri.F64.g54`) that holds `K·IP`, `K` the integer significand of `x`. `x/π` lies strictly inside that cell, and so, by the axiom, does `atanpi x`; the word of the cell's rounding is the result (`Mathri.Atanpi.tiny_rn`). This covers the subnormal results, and sets the underflow flag.

## Directed rounding modes

With FMA, `atanpi` runs another program in the caller's mode for every finite `x` ([`Mathri/Atanpi/F64/AnyMode/`](../Mathri/Atanpi/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)).

Most exponents lie at the two ends, where the result is next to `x/π` or to `±1/2`, on no predictable side. So one comparison, which is predictable, separates the ends from the range between them, both ends are computed, and a select takes one ([`FlatFn.lean`](../Mathri/Atanpi/F64/AnyMode/FlatFn.lean)). From `2^61` on the result is `±1/2` less the least subnormal. Below `2^-27` (`pN`) or `2^-32` (`cr`) it is the truncated product or the word product of the programs without FMA, below.

Between the ends:

* the `pN` ([`TabFn.lean`](../Mathri/Atanpi/F64/AnyMode/TabFn.lean)) run the table step of [`mathri_atanpi_p0`](#mathri_atanpi_p0), and from 255 on its form with `z = -1/a`, without the last addition: `(h, l) = (Th[j], fma(z, Q(z²), Tl[j]))`. `l` is at most `h/4` and its errors are small against an ulp of `h`, in any mode: `h + l` is within `2^-55` of the result, relatively (`zq_real`, `zq_big`, shared with the proof of `p0`), which is enough for `fixDD` to be faithful. Below the table they take the product of `cr`;
* `cr` takes the double-double that [`atan`](atan.md#directed-rounding-modes) has there, times `1/π`, and returns the rounded value if its test decides, which fails on about 0.4% of the inputs. These and the `x` below 2<sup>-1019</sup> take the end of the interval version that the mode selects, in round-to-nearest.

`_in` takes its ends from the double-double of `cr` by the same test, on the shell of the program without FMA ([`In.lean`](../Mathri/Atanpi/F64/AnyMode/In.lean)); on x86 only the scalar version does, as the lanes of a vector share the cost of the change of mode.

Without FMA, outside round-to-nearest, `atanpi` runs in the caller's mode ([`Mathri/Atanpi/F64/AnyMode/NoFma/`](../Mathri/Atanpi/F64/AnyMode/NoFma/)): the FMA-free double-double of [`atan`](atan.md#directed-rounding-modes) times `1/π`, within 122·2<sup>-69</sup> of the result. The `pN` return the faithful product, `cr` first tries its rounding test, and `_in` takes its ends from it, and its integer accurate path where that does not decide.

For the FMA-free `pN` below `|x| = 2^-27`, put `a = |x|` and `c = RN(1/π)`. The exact product `a·c` lies between `atan(a)/π` and that value plus one ulp. Truncating the product and restoring the sign of `x` gives a faithful result, even for subnormal results. [`TruncMul.lean`](../Mathri/F64/TruncMul.lean) gets the truncation in all three directed modes by taking the smaller of the rounded `a·c` and the negation of the rounded `a·(-c)`. The sign flip follows the rounding. On `2^-32 ≤ |x| < 2^-27`, `cr` uses the cubic correction `-x³/3` in the double-double product.

On `2^-1018 ≤ |x| < 2^-32`, write `|x| = M·U` with a 53-bit integer `M`. Take the high word `p` of `(M << 11)·ceil(2^65/π)`. In units of `U/4096`, the positive result lies strictly between `p − 1` and `p + 2`. If the low ten bits are neither all zero nor all one, discarding ten or eleven bits according to the top bit of `p` gives a strict truncation. Add the least subnormal, with the sign of the input, to the signed truncation to round in the caller's mode. The other residues and smaller inputs take the interval fallback ([`WordRound.lean`](../Mathri/Atanpi/F64/AnyMode/NoFma/WordRound.lean)).

## `mathri_atanpi_in`

The FMA-free kernels of `atanpi_in` and `asinpi_in` share a [high-product test](../Mathri/Atanpi/F64/AnyMode/NoFma/WordTiny.lean) on `2^-1018 ≤ |x| < 2^-32`. Write `|x| = M·U` with `2^52 ≤ M < 2^53`. Let `p` be the high word of `(M << 11)·ceil(2^65/π)`. In units of `U/4096`, both positive results lie strictly between `p − 1` and `p + 2`. The truncated high product loses less than one unit, rounding up the constant contributes less than half a unit and the nonlinear part costs less than half a unit. The FMA build also uses this path for both functions: in every version on the Apple M4, in the scalar and x2 versions elsewhere.

The spacing is 1024 or 2048 of those units. When `1 ≤ p mod 1024 ≤ 1022`, dropping the low ten or eleven bits gives a strict truncation. The sign and the next word away from zero give both ends. The other two remainders use the existing integer accurate path.

With FMA the fast path (`Mathri/Atanpi/F64/IN/Quick.lean`, `ZGen.lean`) is the first stage of `mathri_atanpi_cr`, `s + L`, and one test, on `2^-122 ≤ |x| < 2^54/π`. From `|x| = 255` on, beyond the table, it takes the same steps on `-1/|x|` over `1/2` (`ap64KY`, `ZWideFn.lean`, `ZWideSpec.lean`), chosen by selects. With `w` a little less than half an ulp of `s`, `lo = s + (L - w)` and `hi = s + (L + w)`: when they are neighbours in one binade, `atanpi x` is strictly between them (`Mathri/F64/NbrS.lean`). From `2^54/π` on the ends are `[1/2 - 2^-54, 1/2]` (`Const.lean`, `ConstSpec.lean`). About 0.1% of the inputs fail the test and take the program below, called cold, which alone needs the axiom and is the one without FMA. An `x` below `2^-122` tries [`x/π`](#mathri_atanpi_cr) before it.


`mathri_atanpi_in` (`Mathri/Atanpi/F64/IN/Fn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.atanpi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-118·|atanpi x|`). In the directed modes `mathri_atanpi_cr` returns the end the mode selects (the `dirs64` entry `"atanpi"`).

    0 < |x| < 4·2^-1074:  [+0, 2^-1074] or [-2^-1074, -0];  ±0: [x, x]
    4·2^-1074 ≤ |x| < 2^-27:  the truncating accurate path (atanpi_accurate_in), ends from c and bits(c)
    |x| = 1:              [±1/4, ±1/4]
    2^-27 ≤ |x| < 2^54:   atan_in's selection on the pair of cr (l64InFast_encl), else the accurate path
    |x| ≥ 2^54:           [1/2 - 2^-54, 1/2], negated for x < 0;  ±∞: [±1/2, ±1/2]

The accurate path is `cr`'s with truncating outputs: `Mathri.Log2.gOutZ` on `N` (`Mathri.Atanpi.pi_out_trunc`), and the cell index rounded down on the tiny path (`Mathri.Atanpi.tiny_in`). Strictness (`Mathri.Atanpi.atanpi_strict`, `Mathri/Atanpi/F64/IN/Ends.lean`) comes from the axiom below `2^60` and, above, from `atanpi x` lying strictly between `1/2 - 2^-54` and `1/2`.
