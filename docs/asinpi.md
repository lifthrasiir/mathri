# `mathri_asinpi_*`: binary64 `asinpi`

`asinpi(x) = arcsin(x)/π` (C23 7.12.4.9, F.10.1.9): odd on `[-1, 1]`, `±0` give `±0`, `±1` give `±1/2`, every other input (and NaN) gives NaN.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode (see [Directed rounding modes](#directed-rounding-modes)), with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#asinpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asinpi.ryzen-9700x.svg" alt="asinpi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#asinpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asinpi.apple-m4.svg" alt="asinpi on Apple M4" width="49%"></a>
</p>

### On a cloud x86 machine

The present scalar `_cr` with FMA beside the program before it, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.3 GHz, no cycle counter), not of the M4: compare them with each other only. `tools/bench/bench_table.py` with its inputs, Clang 18.1, `-O3 -march=native`, the minimum of five runs, which on this machine differ by up to 2.2 times.

| Function | CORE-MATH | `_cr`, before | `_cr` |
|---|---|---|---|
| `asinpi` | 30.6 / 18.1 | 30.7 / 20.2 | 20.1 / 8.8 |

The SPMD versions of `_cr` with FMA run the new program as well.

The programs with FMA beside those before them, in round-to-nearest, **nanoseconds**, latency / throughput per element, on another such machine (Intel Xeon at 2.3 GHz, Clang, `-O3 -march=native`, the minimum of 30 to 40 runs, repeated once):

| Function | scalar | `_x2` | `_x4` | `_x8` |
|---|---|---|---|---|
| `_p0`, before | 19.0 / 8.20 | 22.6 / 6.29 | 23.2 / 3.18 | 36.2 / 2.57 |
| `_p0` | 17.6 / 5.57 | 17.4 / 2.91 | 17.8 / 1.52 | 26.4 / 1.45 |
| `_p3`, before | 15.9 / 4.46 | 15.8 / 2.42 | 15.8 / 1.32 | 24.8 / 1.44 |
| `_p2` | 13.6 / 3.98 | 13.4 / 2.09 | 14.6 / 1.18 | 18.7 / 0.88 |
| `_p27`, before | 15.8 / 3.45 | 15.9 / 2.02 | 15.9 / 1.31 | 24.9 / 1.43 |
| `_p26` | 12.4 / 2.72 | 11.9 / 1.55 | 11.8 / 0.85 | 17.6 / 0.86 |
| `_in`, before | 30.7 / 18.28 | 32.4 / 10.31 | 36.3 / 6.20 | 59.4 / 5.28 |
| `_in` | 19.4 / 9.56 | 27.4 / 8.06 | 34.7 / 5.74 | 55.2 / 5.43 |

The programs without FMA beside those before them, on the same machine, `-march=x86-64-v2` (SSE4.1, the minimum of 24 runs), nanoseconds, latency / throughput per element:

| Function | scalar | `_x2` |
|---|---|---|
| `_p0`, before | 29.4 / 21.03 | 27.4 / 11.14 |
| `_p0` | 21.2 / 8.02 | 20.7 / 5.01 |

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `asinpi`: [`asinpi_tmd`](../Mathri/Atanpi/F64/CR/TMD.lean#L75), [`asinpi_in_tmd`](../Mathri/Atanpi/F64/IN/TMD.lean#L63)

## `mathri_asinpi_p0`, `_p2`, `_p26`

With FMA `_p0`, `_p2` and `_p26` share one shape (`Mathri/Atanpi/F64/ArcFn.lean`, `ArcKer.lean`, `ArcSpec.lean`), for scalar and SPMD code alike, on `2^-26 ≤ |x| < 1`. The two arcs are chosen by selects, `1/π` is in the coefficients, and `g`, `F` are polynomials of `asin_p0` and `asin_p26` over `π` (`tools/gen/atrig/gen_asinpi64_poly.py`):

    a < 1/2:  w = a·a,        m = a,  C = 0      (the sign of x at the end)
    a ≥ 1/2:  w = (1 - a)/2,  m = -√(2(1 - a)),  C = 1/2
    _p26:  fma(m, F(w), C)
    _p2:   fma(m, g(w), fma(m, K, C))                 K = RN(1/π)
    _p0:   the same with the error of m·K + C and that of the square root added

They are within 2<sup>26</sup>, 2<sup>2</sup> and 1 ulp, with no axiom (`Mathri.Atanpi.F64.P<N>.AsinGen`, `P0.AsinArcGen`). Elsewhere the program gives `x/RN(π)`, `±1/2` or NaN itself (`asinpiOutIR`), without a call, which in SPMD code would run once per lane. The `_p3` and `_p27` with FMA before them are work versions.

### Without FMA

`mathri_asinpi_p0` without FMA (`Mathri/Atanpi/F64/P0/NoFma/ArcFn.lean`, `ArcKer.lean`) has the same reduction and shell, with exact products by bits: `Kn` the 27 leading bits of `1/π`, `mh` the 26 leading bits of `m`, `g(w) ≈ S(w) - Kn` for `S(w) = arcsin(√w)/(π·√w)`,

    p = mh·Kn,  s = C + p
    s + (((C - s) + p) + ((m - mh) + ml)·Kn + m·g(w))

`ml` corrects the square root `m0` of `q = 2(1 - a)`: `((q - h·h) - (m0 - h)·(m0 + h))/(2·m0)`, `h` the 26 leading bits of `m0`, within `2^-73` relative (`sqOK_nofma`). All but the last sum is of terms below `|m|/60`, so the result is faithful (`akN_ok`, `p0n_gok`, no axiom).

## `mathri_asinpi_p3`, `_p27`

Within 2<sup>3</sup> and 2<sup>27</sup> ulp, with FMA: the core of `asin_p2` and `_p26` ([atan.md](atan.md)) times `RN(1/π)` (`Mathri/Atanpi/F64/PnArcFn.lean`, `PnAsinShell.lean`). As for `atanpi_p4`, the product by `RN(1/π)` costs one power of two (`pn_mulpi`), and the shell is one of its own (tiny arguments, `±1`, `|x| > 1` as NaN). Written by `tools/gen/atrig/gen_atanpi64_pn.py` (`Mathri.Atanpi.F64.P<N>.AsinGen`). Without FMA (`p<N>NoFma`) the same tiers run on the FMA-free polynomial (`AsinPolyNf`) and tail ([atan.md](atan.md)), at the same proved bounds. A `p11` tier on `asin_p10` was built and dropped: it gained 1–8% on `p3` (M4 and Zen 5).

## `mathri_asinpi_cr`

`mathri_asinpi_cr` (`Mathri/Atanpi/F64/CR/AsinFn.lean`) is correctly rounded under the axiom `Mathri.TMD.asinpi_tmd` (`Mathri/Atanpi/F64/CR/TMD.lean`, `k = 118`):

    |x| < 2^-26:          x/π as in atanpi_cr on 2^-1018 ≤ |x| < 2^-32,
                          else the accurate path (cold function asinpi_accurate)
    2^-26 ≤ |x| < 1:      (p, s) = ap64MulZ(sqAsinCRF(a));
                          ±RN(p + s) when p + (s ∓ p·40·2^-69) agree, else the accurate path
    |x| = 1:              ±1/2
    |x| > 1, NaN:         NaN (invalid raised for a finite |x| > 1)

The fast path is `atanpi_cr`'s ([atanpi.md](atanpi.md)) on `asin`'s pair: `Mathri.Atanpi.mulZ_ziv` takes `(H, L)` within `37·2^-69` of `arcsin a` (`Mathri.Atan.sqAsinCRF_ziv`) to a pair within `38·2^-69` of `asinpi a`, and Ziv's test at `40·2^-69` ([atanpi.md](atanpi.md#mathri_atanpi_cr)) gives `RN(asinpi a)`. The fast path has no branch, so the SPMD versions run the same program.

The program with FMA, scalar and SPMD (`Mathri.Atanpi.F64.CR.AsinQuick.asinpi_cr`), has three parts in front of these, and only an input that one of their rounding tests rejects calls the program above, with `2^-1021 ≤ |x| < 2^-1010` and `|x| ≥ 1`:

* `2^-32 ≤ |x| < 1`: the first stage of `asin_cr` ([atan.md](atan.md#the-two-stage-programs-with-fma)). Its rows hold the coefficients of `arcsin(√w)/√w` over `π`, and the constants `π/2` and `π` become `1/2` and `1`, so no product by `1/π` is left: it runs the operations of `asin`, with the same constants of the test, which 1.6% of the inputs fail.
* `2^-1010 ≤ |x| < 2^-32`: `x/π`. Two `fma`s give the roundings of a lower and an upper bound of it, `2^-64·|x|` away, and the result if they are equal ([optimizing.md](optimizing.md#inputs-of-every-magnitude)). The bounds leave room for the products that end in the subnormal range.
* `|x| < 2^-1021`: the result is a multiple of `2^-1074`. With `X = 2^600·|x|` and `B = 2^-422`, whose last place is `2^600·2^-1074`, `fma(c, X, B)` rounds `B + c·X` at the last place of the result. It does so for the two binary64 neighbours `c` of `1/π`; if the two agree, the result's word is theirs less `B`'s. One rounding, so no double rounding; the two differ for about `|x|·2^1020` of the inputs at `|x|`, which is 0.1% of this range on a logarithmic scale. No operation of it underflows, so the underflow flag that Annex F asks for is raised apart (an IR `flag`).

The blocks for the tiny inputs are `Mathri/Atanpi/F64/CR/AsinTinyFn.lean`, proved in `AsinTinySpec.lean`. The rejected lanes of an SPMD version run the program above together, as a vector function out of line (`Mathri.Emit.Vec.vecRest`), not one by one.

The square root's correction `(q - m0²)·m0·(1/2)/q` keeps its division: with a reciprocal square root by the word of `q` and one Newton step in its place the program was no faster, on the M4 or by the estimate for Zen 5.

The accurate path (`Mathri/Atanpi/F64/LinAsin.lean`, a straight-line word program) has two parts:

- From `2^-60`: `asin`'s accurate value `V` (`Mathri.Atan.F64.CR.LinAsin`, within `2^-130·arcsin|x|·2^190 + 10`), times `IP = ⌊2^192/π⌋` and shifted, gives `N` within `2^-120` relative of `asinpi|x|·2^224` (`Mathri.Atanpi.pi_out_N130`, `Mathri/Atanpi/F64/AccSpecSin.lean`), which `c64Bits` rounds to nearest. `asin`'s own accurate path starts at `2^-26`; its bounds hold down to `2^-60` (`Mathri.Atanpi.arcPreSin_of60`, `Mathri/Atanpi/F64/AccSin.lean`).
- Below `2^-60`: the tiny path of `atanpi_cr` (`Mathri.Atanpi.tiny_rn`), since `asinpi x` is within `2^-121` relative of `x/π` there (`Mathri.Atanpi.asinpi_tiny`).

The proof is `Mathri.Atanpi.asinpi64CRF_spec` (`Mathri/Atanpi/F64/CR/AsinSpec.lean`); the programs with FMA and without are `Mathri.Atanpi.F64.CR.AsinGen.cr` and `crNoFma`.

## Directed rounding modes

In the FMA-free SPMD versions of `asinpi_cr`, inputs with `2^-1019 ≤ |x| < 2^-500` share the double-double product and rounding test with the other small inputs. They use `h = x·2^256` and a zero low part. The relative effect of replacing the arc by its argument is at most `2^-120`. If the test decides, the result times `2^-256` is the directed rounding of `asinpi x`. Both products by a power of two are exact and the target stays normal ([`Scaled.lean`](../Mathri/Atanpi/F64/AnyMode/NoFma/Scaled.lean)).

The scalar FMA-free program uses one high product on `2^-1018 ≤ |x| < 2^-32`. If `|x| = M·U` with a 53-bit integer `M`, let `p` be the high word of `(M << 11)·ceil(2^65/π)`. In units of `U/4096`, the positive result is strictly between `p − 1` and `p + 2`. Unless the low ten bits are all zero or all one, the high bits give a strict truncation. Adding a signed minimum subnormal to that truncation rounds it in the caller's mode. The two uncertain residues and smaller inputs use the interval fallback ([`WordRound.lean`](../Mathri/Atanpi/F64/AnyMode/NoFma/WordRound.lean)).

With FMA, `asinpi_cr` runs the first stage of its program for round-to-nearest in the caller's mode for `2^-32 ≤ |x| < 1` ([`RowFn.lean`](../Mathri/Atanpi/F64/AnyMode/RowFn.lean), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)), on the same table, with two changes:

- The row: adding `1.5·2^45` would round `w = u·v` to a multiple of `1/128` in the direction of the mode, up to a whole row away. Instead the leading bits of `fma(u, v, 1 + 1/256)` are the row, within `2^-52` of the nearest one in every mode. So `t = w - j/128` may pass the end of the interval on which the rows were checked, `2^-8`, and [`RowWide.lean`](../Mathri/Atanpi/F64/AnyMode/RowWide.lean) checks them up to `2^-8 + 2^-45`.
- The sign: the modes are not symmetric, so `m` and the constant get the sign of `x` before the sum, not the result after it.

The kernel is within `0.76·2^-61·|m|` of the result ([`RowKer.lean`](../Mathri/Atanpi/F64/AnyMode/RowKer.lean)), with `m = x` below `1/2` and `∓√(2(1 - |x|))` from there. The test returns `h + l` if moving it by `15/16·2^-61·|m|` either way does not change its rounding; about 1.6% of the inputs fail. Below `2^-32` the two blocks of the program for round-to-nearest run in the caller's mode ([`RowTinyFn.lean`](../Mathri/Atanpi/F64/AnyMode/RowTinyFn.lean)): two roundings of bounds of `x/π` from `2^-1009` on, and below `2^-1021` one rounding of `B + X/π` with `B` of the sign of `x`, as a sum of the other sign would turn the mode around. The inputs that none covers, 1.5% on a logarithmic scale, and `±0` take the end of the interval version that the mode selects, in round-to-nearest.

`_p0`, `_p2` and `_p26` with FMA run the FMA-free faithful program of the next paragraph there, scalar and SPMD: it is faster than the double-double with FMA, and than a change of the mode.

Without FMA, outside round-to-nearest, `asinpi` runs in the caller's mode ([`Mathri/Atanpi/F64/AnyMode/NoFma/`](../Mathri/Atanpi/F64/AnyMode/NoFma/)): the FMA-free double-double of [`asin`](atan.md#directed-rounding-modes) times `1/π`, within 122·2<sup>-69</sup> of the result. The `pN` of `asinpi` are those of `asin` times `1/π`, faithful (`p0`, `p3`) or within 2<sup>20</sup> ulp (`p27`), `cr` first tries its rounding test, and `_in` takes its ends from it, with a double-double of its own for `2^-1018 ≤ |x| < 2^-32`, where `asinpi x` is `x/π` to 2<sup>-65</sup>, and its integer accurate path where that does not decide.

For `|x| < 2^-27`, the FMA-free `p0` and `p3` take the product of `|x|` and `RN(1/π)` toward zero, restoring the input sign. The exact product overestimates `asin(|x|)/π` by at most one ulp ([`Small.lean`](../Mathri/Atanpi/F64/AnyMode/NoFma/Small.lean)). The `p27` program uses one product in the caller's mode, within eight ulps on this range.

## `mathri_asinpi_in`

With FMA the fast path (`Mathri/Atanpi/F64/IN/RowKer.lean`, `RowNear.lean`, `AsinRowGen.lean`) is the first stage of `mathri_asinpi_cr`, `s + L`, on `2^-32 ≤ |x| < 1`, and one test: with `w = h·(1 - 2^-12) - c·|m|`, `h` half an ulp of `s` and `m` the argument of the row (`|x|` below `1/2`, `√(2(1 - |x|))` from there), `lo = s + (L - w)` and `hi = s + (L + w)` enclose strictly when they are neighbours in one binade. The margin is a multiple of `|m|`, as the kernel's error is: a constant one sent 2 to 3% of the inputs to the slow path. That is the program below, called cold, which alone needs the axiom; for a tiny `x` [`x/π`](atanpi.md#mathri_atanpi_cr) comes before it, and below `2^-1021` one rounding of `±B + X/π` at the last place of the result with the sign of what it lacks (`Mathri/Atanpi/F64/IN/SubFn.lean`).


In the directed modes the program with FMA runs in the caller's mode too ([`RowInFn.lean`](../Mathri/Atanpi/F64/AnyMode/RowInFn.lean)): the sum `h + l` of `mathri_asinpi_cr` there, moved down and up by its width `w = 15/16·2^-61·|m|`. If both round to one binary64 `c`, no binary64 is strictly between `c` and the result in any mode, and if `(h - c) + l` is larger than `w`, its sign tells on which side of `c` the other end is. The inputs that fail, about 2%, and those off the range of the kernel take the FMA-free program of the caller's mode, whose double-double is good to `2^-62`. The theorem is `Mathri.Atanpi.F64.AnyMode.asnRowIn_spec`.

`mathri_asinpi_in` (`Mathri/Atanpi/F64/IN/AsinFn.lean`) gives a strict enclosure, under the axiom `Mathri.TMD.asinpi_in_tmd` (`Mathri/Atanpi/F64/IN/TMD.lean`, no binary64 within `2^-117·|asinpi x|`). In the directed modes `mathri_asinpi_cr` returns the end the mode selects (the `dirs64` entry `"asinpi"`).

    0 < |x| < 4·2^-1074:      [+0, 2^-1074] or [-2^-1074, -0];  ±0: [x, x]
    4·2^-1074 ≤ |x| < 2^-26:  the truncating accurate path (asinpi_accurate_in), ends from c and bits(c)
    2^-26 ≤ |x| < 1:          atan_in's selection on the pair of cr with the sign of x, else the accurate path
    |x| = 1:                  [±1/2, ±1/2]
    |x| > 1, NaN:             [NaN, NaN]

The truncating accurate path is `cr`'s with `Mathri.Log2.gOutZ` on `N` (`Mathri.Atanpi.asinpiAccIn_spec`) and `Mathri.Atanpi.tiny_in` below `2^-60`; strictness is `Mathri.Atanpi.asinpi_strict` (`Mathri/Atanpi/F64/IN/AsinSpec.lean`).
