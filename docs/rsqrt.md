# `mathri_rsqrt_*`: binary64 `rsqrt`

`rsqrt(x) = 1/√x` (C23 7.12.7.9, F.10.4.9): `±0` give `±∞` (division by zero), `+∞` gives `+0`,
every `x < 0` (`-∞` included) and NaN give NaN (invalid). No input overflows or underflows:
`2^-512 < 1/√x ≤ 2^537` on the finite positive binary64.

## Timings

On an Apple M4, measured as in [timings.md](timings.md) on `|x|` for the `|x| ≤ π/2` inputs of the other functions, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). The `_cr` rows with FMA are of the program that `mathri_rsqrt_cr_int` runs now, before the present `mathri_rsqrt_cr` (below), which has not been measured on the M4. **To be measured again**: with FMA, `_in` and its SPMD versions; without FMA, `_cr`, `_in` and their SPMD versions; with FMA and without, the scalar `_p2` in round-to-nearest.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `rsqrt` | 38.8 / 5.1 | 38.8 / 5.1 | 38.8 / 5.1 | 38.8 / 5.1 |
| `mathri_rsqrt_cr` | 33.1 / 5.4<br>(79.3 / 13.7) | 79.8 / 15.4<br>(79.3 / 13.7) | 79.8 / 15.4<br>(79.3 / 13.7) | 80.4 / 15.4<br>(79.3 / 13.7) |
| `mathri_rsqrt_cr_x2` | 41.4 / 4.8<br>(129 / 21.6) | 134 / 24.7<br>(129 / 21.4) | 134 / 24.8<br>(129 / 21.5) | 134 / 24.8<br>(130 / 21.5) |
| `mathri_rsqrt_cr_x4` | 63.9 / 4.8<br>(160 / 20.8) | 164 / 22.8<br>(160 / 20.8) | 164 / 22.8<br>(160 / 20.8) | 164 / 22.9<br>(160 / 20.7) |
| `mathri_rsqrt_cr_x8` | 68.2 / 4.4<br>(185 / 17.5) | 201 / 21.3<br>(185 / 17.6) | 201 / 21.3<br>(185 / 17.5) | 202 / 21.3<br>(185 / 17.6) |
| `mathri_rsqrt_p2` | 29.0 / 3.2<br>(29.0 / 3.2) | 79.9 / 14.7<br>(80.2 / 14.7) | 80.0 / 14.7<br>(80.2 / 14.7) | 80.1 / 14.6<br>(80.5 / 14.7) |
| `mathri_rsqrt_p2_x2` | 29.0 / 2.5<br>(29.0 / 2.5) | 129 / 21.6<br>(130 / 21.5) | 129 / 21.6<br>(130 / 21.6) | 129 / 21.5<br>(130 / 21.6) |
| `mathri_rsqrt_p2_x4` | 49.7 / 2.2<br>(49.3 / 2.2) | 167 / 21.2<br>(167 / 21.2) | 166 / 21.2<br>(167 / 21.2) | 167 / 21.2<br>(167 / 21.4) |
| `mathri_rsqrt_p2_x8` | 50.7 / 2.4<br>(50.6 / 2.4) | 193 / 18.1<br>(193 / 18.1) | 193 / 18.1<br>(193 / 18.1) | 193 / 18.1<br>(193 / 18.1) |
| `mathri_rsqrt_in` | 73.9 / 12.9<br>(73.5 / 12.9) | 73.6 / 12.9<br>(73.4 / 12.9) | 73.6 / 12.9<br>(73.5 / 12.9) | 73.3 / 12.9<br>(73.5 / 13.0) |
| `mathri_rsqrt_in_x2` | 134 / 24.4<br>(134 / 24.3) | 134 / 24.4<br>(134 / 24.5) | 134 / 24.4<br>(134 / 24.5) | 134 / 24.4<br>(134 / 24.5) |
| `mathri_rsqrt_in_x4` | 170 / 22.7<br>(170 / 22.7) | 170 / 22.7<br>(170 / 22.6) | 170 / 22.6<br>(170 / 22.8) | 170 / 22.8<br>(170 / 22.7) |
| `mathri_rsqrt_in_x8` | 193 / 18.4<br>(192 / 18.4) | 193 / 18.3<br>(193 / 18.3) | 193 / 18.4<br>(192 / 18.4) | 193 / 18.3<br>(193 / 18.4) |

### On a cloud x86 machine

The present `mathri_rsqrt_cr` with FMA beside the program before it (`mathri_rsqrt_cr_int`), in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), not of the M4: compare them with each other only. `tools/bench_table.sh` on the same inputs, `-O3 -march=native`, the minimum of six runs, which on this machine differ by up to 1.6 times in latency and 3 times in throughput, so small differences mean nothing.

| Function | GCC 13.3 | Clang 18.1 |
|---|---|---|
| CORE-MATH `rsqrt` | 14.8 / 4.02 | 12.4 / 3.99 |
| `mathri_rsqrt_cr_int` | 26.3 / 9.29 | 20.8 / 8.81 |
| `mathri_rsqrt_cr` | 13.9 / 3.53 | 11.5 / 3.27 |
| `mathri_rsqrt_cr_int_x2` | 43.3 / 11.8 | 33.4 / 11.2 |
| `mathri_rsqrt_cr_x2` | 16.9 / 2.32 | 12.4 / 2.51 |
| `mathri_rsqrt_cr_int_x4` | 45.5 / 6.41 | 34.9 / 5.99 |
| `mathri_rsqrt_cr_x4` | 18.9 / 1.91 | 14.0 / 1.82 |
| `mathri_rsqrt_cr_int_x8` | 60.7 / 4.49 | 49.1 / 4.45 |
| `mathri_rsqrt_cr_x8` | 29.1 / 1.80 | 20.8 / 1.69 |

### The tiers and `_in` on a cloud x86 machine

The present programs beside those they replaced under the same names, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput, before → now: a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), `-O3 -march=native`, a loop like that of `tools/bench_table.sh` over `0 < x ≤ π/2`, the minimum of eight runs or more. Compare them with each other only.

| Function | Program before | GCC 13.3 | Clang 18.1 |
|---|---|---|---|
| `mathri_rsqrt_p2` | `1/√x` | 10.0 / 2.50 → 8.17 / 2.61 | 10.2 / 2.50 → 7.50 / 2.59 |
| `mathri_rsqrt_in` | the integer program | 20.0 / 7.14 → 15.7 / 4.74 | 20.2 / 7.11 → 15.1 / 4.74 |
| `mathri_rsqrt_in_x2` | the integer program | 36.4 / 10.5 → 13.8 / 4.22 | 35.7 / 10.5 → 13.7 / 2.39 |
| `mathri_rsqrt_in_x4` | the integer program | 38.4 / 6.17 → 16.4 / 2.19 | 38.5 / 5.45 → 15.6 / 1.41 |
| `mathri_rsqrt_in_x8` | the integer program | 47.4 / 3.59 → 25.3 / 1.48 | 47.4 / 3.49 → 24.7 / 1.47 |

### Without FMA on a cloud x86 machine

The FMA-free `_cr` and `_in` beside the integer program they ran before, as above but with `-march=sandybridge` (AVX, no FMA), the minimum of six runs.

| Function | Program before | GCC 13.3 | Clang 18.1 |
|---|---|---|---|
| `mathri_rsqrt_cr` | the integer program | 23.4 / 8.70 → 20.8 / 6.42 | 22.9 / 7.80 → 19.6 / 5.78 |
| `mathri_rsqrt_cr_x2` | the integer program | 42.7 / 17.7 → 17.5 / 4.58 | 40.6 / 16.0 → 17.5 / 3.74 |
| `mathri_rsqrt_cr_x4` | the integer program | 87.1 / 20.6 → 36.2 / 7.58 | 79.2 / 18.4 → 23.5 / 3.40 |
| `mathri_rsqrt_in` | the integer program | 22.8 / 8.24 → 22.2 / 8.40 | 21.0 / 8.22 → 20.7 / 8.57 |
| `mathri_rsqrt_in_x2` | the integer program | 45.0 / 19.5 → 20.3 / 5.44 | 43.2 / 19.4 → 18.6 / 4.65 |
| `mathri_rsqrt_in_x4` | the integer program | 90.5 / 21.9 → 34.2 / 8.31 | 90.4 / 21.8 → 23.9 / 4.01 |

With `-march=x86-64` (SSE2) the ratios are nearly the same, and so are they on `x` log-uniform over every finite positive binary64: the scalar `_in` gains nothing, `_x2` takes less than half the time.

## `mathri_rsqrt_cr` with FMA

With FMA and in round-to-nearest, `mathri_rsqrt_cr` (`Mathri/Rsqrt/F64/CR/Fast.lean`) takes the
reciprocal and the root separately on `2^-900 ≤ x < 2^1000` (one comparison of words), and the
error of each exactly by one FMA:

    t  = 1/x                 ta = t·x - 1       the division and the root run side by side
    s  = √x                  sg = s² - x
    p  = s·t                 pe = s·t - p
    q  = sg·(t/2) + ta       tl = pe - p·q
    (bits(tl) + 1024) mod 2^49 < 2048   → the integer program below, called cold
    otherwise                           → p + tl

`p + tl` is within `2^-101/√x` of `1/√x`, and `|tl| ≤ 3.2·2^-53/√x` (`fast_err` in
`CR/FastErr.lean`). The test reads the word of `tl` alone (`CR/Mant.lean`): the binary64 values and
midpoints near `p` lie at `p` plus multiples of a quarter ulp of `p`, and a `tl` that close to one of
them has a word within 1024 of a multiple of `2^49` (`mant_round`). So away from those words `p + tl` and
`1/√x` round alike, and the last addition gives `RN(1/√x)` (`fast_rn`). About one input in `2^38` takes the
cold call, and so do the exact results (`x = 4^k`, `tl = 0`) and the other `x`. The directed modes run the
integer program too, but not by a cold call, so that an SPMD version runs it on all its lanes at once.

## `mathri_rsqrt_cr` without FMA

Without FMA (`Mathri/Rsqrt/F64/CR/NoFma/Fast.lean`) the fast path scales first, on every positive normal `x`
(`Mathri/Rsqrt/F64/Scale.lean`): `y = x·4^-i` in `[1/2, 2)` comes from the word of `x`, and `-i` is added to
the exponent of the result. The kernel (`Mathri/Rsqrt/F64/NoFma/Ker.lean`) has two residuals in the place of three:

    t  = 1/y,  s = √y,  p = s·t
    sg = s² - y                          exact
    dl = RN(s·p - 1)                     the error of the whole of p, taken with the computed root
    tl = p·(sg·(t/2) - dl)

Each is a product by Dekker's halves, `((ah·bh - c) + (ah·bl + al·bh)) + al·bl` with `ah` the word of `a` rounded to 26
bits. For a `c` near `ab` every step but the last sum is exact (`Mathri.F64.dkP_resid`). Only `s` and `p` are split. `p + tl`
keeps the bounds of the kernel with FMA (`nfma_err` in `NoFma/KerErr.lean`), so the test on `tl` is the same
(`rn_of_err`), and `RN(1/√y)` scales exactly (`addExp_rn`). A subnormal `x` takes the cold call.

## The integer program

`Mathri.Rsqrt.F64.fn` (`Mathri/Rsqrt/F64/CR/Fn.lean`), the cold path of both and the
work version `mathri_rsqrt_cr_int`, works on the word of `x`, a subnormal `x` scaled by `2^54` first
(exactly). With `x = m·4^k`, `m = M·2^-52 ∈ [1, 4)` (`M` of 53 or 54 bits) and
`f = 1/√m ∈ (1/2, 1]`:

    r0 = (1/m)·√m                        three binary64 operations, within 13·2^-54·f of f
    R0 = r0·2^54                         an integer below 2^55
    (hi, lo) = M·R0·R0 - 2^160 mod 2^128           (mul128_mrr: low and high words of 64-bit products, `umulhi`)
    Wk = -⌊(R0 >> 23)·⌊hi/2^16⌋ / 2^28⌋            ≈ (f·2^54 - R0)·2^30: one Newton step
    n = ⌊Wk/2^30⌉,  fr = Wk - n·2^30,  b = R0 + n   B = f·2^54 within 1 of b
    side = sign(fr); when |fr| < 256 (cold path), the sign of 1 - M·b²·2^-160, exactly (mul128_mrr on b)
    result = round(2·⌊b/2⌋·u + ((b mod 2)·2 + side)·u/2)    u = 2^-54·2^-k: one rounded addition

The point `b·2^-54` and the side of `f` (below `b`, at `b`, above `b`) fix the cell of `f` in the
54-bit grid (binary64 values and midpoints, `Mathri.F64.Cell`): the last addition, of the exact
binary64 `2·⌊b/2⌋·u` and the small term, gives `(b + side/2)·u` rounded once, which rounds as
`1/√x = B·u` does in every mode. The Newton step is `B - R0 ≈ R0·(2^160 - M·R0²)/2^161` with `|R0 - B| ≤ 13·2^-54·B`;
its error is below `32·2^-30` (`Mathri.Rsqrt.F64.wK_near`, `CR/Newton.lean`), so `fr` decides the
side wherever `|fr| ≥ 256`. No table, no FMA, no `__int128`.

## `mathri_rsqrt_p2`: a square root and a division

On `2^-900 ≤ x < 2^1000`, `mathri_rsqrt_p2` (`Mathri/Rsqrt/F64/P2/Quick.lean`) is `√x·(1/x)`: the root and
the division run side by side, where in `1/√x` the division waits for the root. Its three roundings leave it within
`3.2·2^-53/√x` (`fast_err`), below 4 ulp. On the other `x` it calls `1.0/sqrt(x)` cold. The
SPMD versions run `1.0/sqrt(x)` on every `x` instead, as `mathri_rsqrt_p2_div` (`P2/GenDiv.lean`): the divider of a
vector takes the root and the division one after the other, and the cold calls cost much on log-uniform `x`.

That program (`Mathri/Rsqrt/F64/P2/Fn.lean`, proof `Spec.lean`) is written for every finite
positive `x`, inside the shell of `Mathri/Rsqrt/F64/Shell.lean` (the ends of `_cr`). The square
root and the quotient each are within `u = 2^-53` relatively, so the result is within `4u/√x` of
`1/√x` (`Mathri.Rsqrt.chain_err`, shared with `rsqrtf_p2`), that is within `2^2` ulp, since
`ulp(v) ≥ u·|v|`. No range problem arises (`2^-512 ≤ 1/√x ≤ 2^537`). It uses no FMA, so one program
serves both ladders. Outside round-to-nearest the name runs `mathri_rsqrt_cr` on every finite
input (`Mathri.AltMode64`, `Mathri/Rsqrt/F64/CR/Any.lean`: a correctly rounded result is within one
ulp in every mode), which keeps the cost of the directed modes near `_cr`'s.

## `mathri_rsqrt_p43`: a bit-trick seed and one Newton step

`mathri_rsqrt_p43` (`Mathri/Rsqrt/F64/P43/Fn.lean`, proofs `Core.lean`, `Spec.lean`) is within `2^43`
ulp of `1/√x`, the binary64 twin of `mathri_rsqrtf_p14` (docs/rsqrtf.md): the seed
`ofBits(0x5fe6ec85e0000000 - bits(x)/2)` (the same seed theorem, `Mathri.Rsqrt.seed_u0`, with the
fraction width 52 and bias 1023), then `y0·(c1 - (x/2·y0)·y0)` with the same `c1 = 3/2 + 7408/2^23`
and the same real analysis (`Mathri.Rsqrt.g_bound`, `step_err`), whose `0.00093` is below
`2^43·2^-53 = 0.000977`. Below `2^-1000` (every subnormal) `x` is scaled by `2^108` and the result by
`2^54`. No FMA. The program is proved (`Mathri.Rsqrt.F64.P43.Gen.p43`, with `alt` for the directed
modes) and runs only on x86 (`Registry.rsqrtX86`), in the SPMD versions of `mathri_rsqrt_p43` and
above: on a Zen 5 these take 0.79–0.86 of `p2`'s latency and 0.68–0.91 of its cycles per element. The
scalar names run `p2`, whose latency is lower with AVX2 or AVX-512, and on Apple M4 `p2` is faster in
every version.

## Correct rounding in every mode, with no axiom

`Mathri.Rsqrt.F64.fn_spec` (`CR/Spec.lean`), for the integer program, `fastFn_spec`
(`CR/FastSpec.lean`), for the one with FMA, and `fastNFn_spec` (`CR/NoFma/Spec.lean`), for the one without, give `IsRound m (1/√x) (mathri_rsqrt_cr x)` for every finite
`x > 0` in each of the six modes, and the ends; `fn_cr`, `fastFn_cr` and `fastNFn_cr` the family's promise `cr` in
round-to-nearest. The proofs use no table-maker's-dilemma axiom. That of the integer program:

- `CR/Ker.lean`: the error of `r0`;
- `CR/Newton.lean`: the Newton step on integers, its error, and the exact side from `M·b² - 2^160`;
- `CR/Word.lean`: the 64-bit words compute those integers (`Mathri.F64.Mul128` for the 128-bit
  product modulo `2^128`, and an arithmetic shift right by an offset);
- `CR/Dec.lean`: the decomposition of `x`'s word; `Mathri.F64.CellRound`: the last addition
  rounds in the cell.

`Mathri.Rsqrt.F64.CR.Gen` holds the certified functions, listed in `Mathri.Registry.crModes64` and
`crModes64NoFma`, so the C runs without the rounding-mode guard in every mode. Names from
`mathri_rsqrt_p0` to `_p1` run `cr` (`Mathri.Registry.rsqrt`).

## `mathri_rsqrt_in`

In round-to-nearest, on every positive normal `x`, `mathri_rsqrt_in` (`Mathri/Rsqrt/F64/IN/Quick.lean`) makes
`y = x·4^-i` in `[1/2, 2)` from the word of `x`, runs the kernel of `mathri_rsqrt_cr` on `y`, down to `p` and `tl`, and
rounds twice: `p + (tl - w)` and `p + (tl + w)`, `w` half a unit of the binade of `p` less a `2^-43`rd part. With `-i` added
to their exponents they are `lo` and `hi`. If the two are neighbours in one binade, they enclose `1/√x` strictly, since
`p + tl` is within `2^-101/√y` of `1/√y` (`Mathri.F64.NbrS`, `enclX_scale`). Otherwise, on the exact results (`x = 4^k`) and
about one other input in `2^42`, and on the other `x`, it calls the program below cold. Without the scaling, one in fourteen of the
log-uniform `x` would be out of the range of the residuals, and a vector with one such lane would run both programs.

Without FMA (`IN/NoFma/Quick.lean`) the kernel is that of `cr` without FMA, and the rest is the same.

The cold program, which also runs in the other modes (`Mathri/Rsqrt/F64/IN/Fn.lean`), is the integer
program of `mathri_rsqrt_cr` up to the point `b`, the
side and the scale, and replaces the last rounded addition by the end words of the cell of the
54-bit grid that holds `1/√x` (`Mathri.F64.cellPtIn`, shared with `mathri_cbrt_in`,
[cbrt.md](cbrt.md)); side `0` gives `[v, v]`. `+0` gives `[+∞, +∞]`, `-0` `[-∞, -∞]`, `+∞`
`[+0, +0]`, `x < 0` and NaN `[NaN, NaN]`. No axiom; `Mathri.Rsqrt.F64.IN.Gen.spec` proves the
enclosure in every mode (listed in `Mathri.Registry.anyModesIn`, no rounding-mode guard).
