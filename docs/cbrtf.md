# `mathri_cbrtf_*`: binary32 `cbrt`

`cbrt(x) = ∛x` (C99 7.12.7.1, F.10.4.1): `±0` give `±0`, `±∞` give `±∞`, NaN gives NaN. No input
overflows or underflows: `2^-50 ≤ |∛x| ≤ 2^43` on the finite nonzero binary32.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude. Apple's `cbrtf` is not correctly rounded.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cbrtf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cbrtf.ryzen-9700x.svg" alt="cbrtf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cbrtf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cbrtf.apple-m4.svg" alt="cbrtf on Apple M4" width="49%"></a>
</p>

### On a cloud x86 machine

The present `mathri_cbrtf_cr` with FMA beside the program before it (`mathri_cbrtf_cr_d5`), in round-to-nearest, **nanoseconds** (not cycles), latency / throughput. These are of a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), not of the M4: compare them with each other only. `tools/bench/bench_table.py` on the same inputs, `-O3 -march=native`, the minimum of six runs, which on this machine differ by up to 1.6 times in latency and 3 times in throughput, so small differences mean nothing.

| Function | GCC 13.3 | Clang 18.1 |
|---|---|---|
| CORE-MATH `cbrtf` | 12.5 / 4.39 | 13.9 / 4.71 |
| `mathri_cbrtf_cr_d5` | 16.4 / 5.12 | 16.7 / 5.14 |
| `mathri_cbrtf_cr` | 12.7 / 3.63 | 12.2 / 3.38 |
| `mathri_cbrtf_cr_d5_x4` | 29.7 / 3.31 | 28.5 / 2.38 |
| `mathri_cbrtf_cr_x4` | 23.4 / 3.60 | 23.4 / 1.78 |
| `mathri_cbrtf_cr_d5_x8` | 38.7 / 2.79 | 34.8 / 1.61 |
| `mathri_cbrtf_cr_x8` | 30.7 / 2.87 | 29.3 / 1.35 |
| `mathri_cbrtf_cr_d5_x16` | 52.2 / 2.65 | 44.3 / 1.53 |
| `mathri_cbrtf_cr_x16` | 45.1 / 2.25 | 35.1 / 1.23 |

### The tiers and `_in` on a cloud x86 machine

The present programs beside those they replaced under the same names, in round-to-nearest, **nanoseconds** (not cycles), latency / throughput, before → now: a shared virtual machine (Intel Xeon at 2.10 GHz with AVX-512, no cycle counter), `-O3 -march=native`, a loop like that of `tools/bench/bench_table.py` over `0 < x ≤ π/2`, the minimum of 21 runs. Compare them with each other only.

| Function | Program before | GCC 13.3 | Clang 18.1 |
|---|---|---|---|
| `mathri_cbrtf_p2` | `_cr` | 10.2 / 2.78 → 10.1 / 2.39 | 10.2 / 2.76 → 10.4 / 2.30 |
| `mathri_cbrtf_p2_x4` | `_cr` | 18.0 / 1.85 → 16.9 / 1.46 | 17.9 / 1.84 → 18.5 / 1.21 |
| `mathri_cbrtf_p2_x8` | `_cr` | 23.2 / 1.70 → 23.9 / 1.50 | 23.4 / 1.66 → 22.8 / 0.79 |
| `mathri_cbrtf_p2_x16` | `_cr` | 33.6 / 1.60 → 32.0 / 1.31 | 34.3 / 1.59 → 24.2 / 0.73 |
| `mathri_cbrtf_in` | the program without FMA | 17.3 / 5.82 → 11.8 / 4.46 | 17.0 / 5.83 → 12.0 / 4.50 |
| `mathri_cbrtf_in_x4` | the program without FMA | 28.0 / 3.09 → 19.1 / 2.45 | 27.7 / 3.06 → 20.7 / 1.97 |
| `mathri_cbrtf_in_x8` | the program without FMA | 34.4 / 2.43 → 27.2 / 1.91 | 34.4 / 2.41 → 25.9 / 1.21 |
| `mathri_cbrtf_in_x16` | the program without FMA | 47.1 / 2.11 → 36.8 / 1.78 | 47.1 / 2.13 → 27.6 / 1.05 |

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `cbrtf`: none

## `mathri_cbrtf_cr` with FMA

With FMA, `mathri_cbrtf_cr` (`Mathri/Cbrt/F32/CR/FastD3.lean`) reduces a normal `x` on its binary32 word
and evaluates a cubic, every operation in the caller's rounding mode. With `a` the word of `|x|`:

    N = (a >> 23) + 2, k = ⌊N/3⌋ = (N·21846) >> 16, i = N - 3k, j = (a >> 16) & 127
    t = M·R[j] - 1                    one FMA; M the significand of x, |t| ≤ 299/65536
    P = t²·(d3·t + d2) + (d1·t + d0)  ≈ ∛(1 + t) - 1
    g = ±G[128i + j]·2^(k - 43)       through the word
    y = g + g·P                       one FMA
    if the low 28 bits of y's word are within 2^15 of a multiple of 2^28:   the cold path below
    else return round(y)

`|(1 + P(t))³ - (1 + t)| ≤ 7.45·2^-40` (`CR/D3Data.lean`, written by
[`tools/gen/pow/gen_cbrtf.py`](../tools/gen/pow/gen_cbrtf.py), by `interval`), so `y` is within `3·2^-40·|∛x|` of `∛x` in
every mode (`d3_err` in `CR/D3Err.lean`), less than `2^15` words, and one input in 4096 takes the cold path.
That path is the one of the program without FMA: `fast_cellE` and `hard_cellE`
(`CR/Round.lean`, `CR/HardRound.lean`) hold for any such window up to `2^15` words. Subnormals, `±0`, `±∞`
and NaN take the whole program without FMA, called cold.

## Without FMA

Without FMA, `mathri_cbrtf_cr` (`Mathri/Cbrt/F32/Fn.lean`; with FMA the work version
`mathri_cbrtf_cr_d5`) works in binary64 on `d = x` (exact), every operation in the caller's rounding
mode:

    if 0 < |x| < ∞                      (bits(x) & 0x7fffffff) - 1 < 0x7f7fffff, unsigned
      E = exponent field of d, n = E - 573, q = ⌊n/3⌋ = (n·21846) >> 16, i = n - 3q
      j = top 7 bits of the fraction of d, m ∈ [1, 2) its significand
      t = m·R[j] - 1                    |t| ≤ 299/65536
      Q = ((1 + c1·t) + c2·t²) + t³·((c3 + c4·t) + c5·t²)        ≈ ∛(1 + t)
      y = ±G[128i + j]·2^(q - 150) · Q  G[k] = RN(∛(2^i/R[j])), scaled and signed through the word
      if the low 28 bits of y's word are within 32 of a multiple of 2^28:   cold path
      else return round(y)
    otherwise (±0, ±∞, NaN): x + x

`R[j]` is `1/(1 + (2j + 1)/256)` rounded to 9 bits, so that `m·R[j]` is exact; `Q` is a degree-5
fit of `∛(1 + t)` with `Q(0) = 1`, checked on cubes: `|Q(t)³ - (1 + t)| ≤ 2^-53` on
`|t| ≤ 300/65536` (`Mathri/Cbrt/Data.lean`, written by [`tools/gen/pow/gen_cbrtf.py`](../tools/gen/pow/gen_cbrtf.py),
with the table checks by `decide +kernel` and the polynomial by `interval`). One table lookup, one
product for `t`, eight operations for `Q` and one product: no division, no square root, no FMA.

`y` is within `2^-49·|∛x|` of `∛x` in every mode (`Mathri.Cbrt.F32.ker_err`, `F32/Ker.lean`): `t`
within `2^-51`, `Q` within `2^-50` of `Q(t)`, `G` within `2^-53` relative (`Mathri/Cbrt/Err.lean`,
`Poly.lean`, shared with the binary64 `cbrt` like the tables and `Kernel.lean`), the product
rounded once, all normal.

**The cold path** (`cbHard`). A binary32 value or a midpoint between two (at least `2^-126` in
magnitude, which every `∛x` is) is a binary64 whose low 28 bits are zero: a point of the 25-bit grid.
When `y`'s word is 32 words or more away from every grid point, `∛x` lies strictly inside the same
cell of the grid as `y` and rounds as `y` in every mode (`Mathri.Cbrt.F32.fast_round`, `CR/Round.lean`).
Otherwise the cold path takes the nearest grid point `b = B·2^e` (word `cb·2^28`, `B` of 25 bits) and
decides the sign of `|x| - b³` exactly with 64-bit integers:

    D = X·2^s - B³   (mod 2^64)       X the 24-bit significand of x, s = E - 3·Eb + 2095 < 64

`|x|` and `b³` agree to within `49` binary64 ulp of `b` relatively, so both lie within `2^62` of each
other and `D` read as a signed 64-bit integer is their difference (`int_rel`, `CR/Hard.lean`). Then
`z = b` when `D = 0` (`|x| = b³`: the result is exact), else `b` nudged by one binary64 ulp toward
`∛x`, which puts `z` in the cell that holds `∛x`; the program returns `round(±z)`
(`Mathri.Cbrt.F32.hard_round`, `CR/HardRound.lean`). `cbrt` being algebraic, `∛x` is never a
midpoint, and it is a grid point only when `x` is the cube of a binary32 value.

## Correct rounding in every mode, with no axiom

`Mathri.Cbrt.F32.d3Fn_spec` (`CR/D3Spec.lean`), for the program with FMA, and `fn_spec` (`CR/Spec.lean`),
for the one without, give `IsRound m (∛x) (mathri_cbrtf_cr x)` for every finite nonzero `x` in each of the
six modes, and the ISO C ends; `d3Fn_cr` and `fn_cr` the family's promise `cr` in round-to-nearest. The
proofs use no table-maker's-dilemma axiom: the exact integer test replaces the hard-case list.
`Mathri.Cbrt.F32.CR.Gen` holds the certified functions; they are listed in `Mathri.Registry.crModes32` and
`crModes32NoFma`, so the C runs without the rounding-mode guard in every mode.

## `mathri_cbrtf_p2`: the table and a shorter polynomial

`Mathri/Cbrt/F32/P2/Fn.lean` (`q2Fn`), on a normal `x`, with `t` and `g` of `mathri_cbrtf_cr` with FMA (above):

    round(g + g·(t·(c2·t + c1)))

in the caller's rounding mode, with FMA or, as another program, without (`Mathri.F64.maM`). Before the last rounding
it is within `2^-28` relatively: the reduction `Mathri.Cbrt.F32.u_red` and the check `TabPoly.cube2` that the
binary64 tiers use too ([cbrt.md](cbrt.md)). The rounding in a directed mode adds at most two ulp, across a power of
two, hence `p2`; measured on every binary32, 0.525 ulp in round-to-nearest and 1.025 in the others. It is proved in
every mode (`P2.Gen.any`), so the C has no guard. The other `x` run the program without FMA of `cr`, called cold.

It serves the scalar names with FMA from `_p2` to `_p5`, on the M4 from `_p2` up, and without FMA every SPMD version and the
scalar `_p2` to `_p10`.

## `mathri_cbrtf_p16`, `_p11`, `_p6`, `_p3`: a bit-trick seed

`Mathri/Cbrt/F32/Magic.lean` (`mgFn`): the guard of `cr`, then `(float)core(x)` with `core` of
`Mathri/Cbrt/Magic/Core.lean` on `(double)x`, which is exact (a binary32 subnormal is a normal binary64):
`p16` is `k = 1` (`P` of degree 1), `p11` `k = 2`, `p6` `k = 3`, `p3` `k = 4`. They are proved in every rounding
mode (`Gen.any`, in `Mathri.Registry.anyModes32`), so the C runs without the guard in every mode. The bound is
`ρ·2^24 + 2` ulp, `ρ` the relative error of the core: `ρ = 33/15625`, `321/4000000`, `3149/10^9`,
`12581/10^11` for `k = 1..4`. With FMA they serve the SPMD versions, `p16` and `p3`
(`p6` gained only 6–8% on `p3` there, on the M4 and Zen 5), and, but on the M4, the scalar names, `p16` and `p6`, for their throughput on x86. Without FMA
`p16` and `p11` serve the scalar names; these variants (`…NoFma`) differ in the rounding-error bound `Es` only.

With FMA `p6` takes its cubic in `u` itself, by Estrin's scheme (`Mathri/Cbrt/Magic/Direct.lean`, `mgCoreD`):
`u²·(w3·u + w2) + (w1·u + w0)`, the cubic of `Data.ws3` in `u - mid` multiplied out. That leaves out the subtraction below and one FMA of the
longest chain. The terms cancel to about an eighth, which does not matter at `2^-18`.

The seed is a bit trick: with `ib` the word of `|x|` (as a binary64), `r = bits(0x553c71c71c71c71c -
⌊ib/3⌋)` is a binary64 near `|x|^(-1/3)`, so that `u = |x|·r³ ∈
[0.6663, 0.7903]` (`Mathri.Cbrt.Magic.seed`, `Magic/Seed.lean`, an exact computation on the fields of the word, no
sampling; `⌊ib/3⌋` is `umulhi(ib, 0x5555555555555556)`, no division). With `d = u - 0.7283` (exact:
Sterbenz) and a polynomial `P(d) ≈ u^(-2/3)`, `∛x = x·r²·u^(-2/3)`, and the core is `((x·r)·r)·P(d)`: no
table, no division, no Newton step. The degree `k` of `P` sets the accuracy; the coefficients are
minimax fits (`tools/gen/pow/gen_cbrt_magic.py`).

The fit is certified, not sampled: `F(t) = P(δt)³·(mid + δt)² - 1` is written in Chebyshev form
(`Mathri.Real.Cheb.cheb_bound`, `Mathri/Real/ChebBound.lean`) and `Σ|φ_j| ≤ ψ` is checked by
`decide +kernel` on rationals (`Magic/Data.lean`, generated; `Magic/Fit.lean`). The rounding errors of the
Horner scheme, with or without FMA, are bounded by a recursion over the coefficients (`Magic/Horn.lean`,
`Es`), those of the three products and `u` by `Magic/Err.lean`, and `Magic/Real.lean` combines them in
`|y - ∛x| ≤ (ψ·0.34 + Es + 8·2^-52)·|∛x|`. `Magic/Tier.lean` (`core_tier`) states it from a Boolean check
`tierOK` of the data. No axiom.

## `mathri_cbrtf_in`

With FMA and in round-to-nearest, `mathri_cbrtf_in` (`Mathri/Cbrt/F32/IN/Quick.lean`) computes the binary64 `y` of
`mathri_cbrtf_cr` with FMA and rounds `y - w` and `y + w` to binary32, `w` half a binary32 unit of the binade of `g`
less a `2^-13`th part. If the two are neighbours in one binade, they enclose `∛x` strictly (`Mathri.F32.nbr_enclX32S`,
`d3InFn_spec`); otherwise, for about one input in `2^13`, those within 0.2% of a power of two on one side of it, and the cubes of
binary32 values, it calls the program below cold.

That program, which also runs in the other modes and without FMA (`Mathri/Cbrt/F32/IN/Fn.lean`), is the one of
`mathri_cbrtf_cr` without FMA and takes, in place of its
last rounding, the two binary32 ends of the same binary64: of `y` on the fast path by one
comparison and two selects (`Mathri.F32.tail2IR`), since `y` and `∛x` lie strictly inside one cell
of the 25-bit grid (`fast_cell`); of `z` on the cold path by `Mathri.F32.tail3IR`, since `z` lies
strictly inside the cell of `∛x` or is `∛x` itself (`hard_cell`), and then a binary32: `b³ = |x|`
makes the 25-bit significand of `b` even, so the result is `[v, v]`. `±0`, `±∞` and NaN give
`[x + x, x + x]`. No axiom; `Mathri.Cbrt.F32.inFn_spec` proves the enclosure in every mode (listed
in `Mathri.Registry.anyModesIn`, no rounding-mode guard). The cell facts shared with `rsqrtf_in` are
in `Mathri/Cbrt/F32/CellOf.lean`.
