# `mathri_sin_*`: binary64 sine

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sin"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sin.ryzen-9700x.svg" alt="sin on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sin"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sin.apple-m4.svg" alt="sin on Apple M4" width="49%"></a>
</p>

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `sin`: [`sin_tmd`](../Mathri/Sin/F64/CR/TMD.lean#L43)

## Programs

With FMA the `pN` run one short program each [below 2<sup>20</sup>](#the-pn-programs). Without FMA they do [below 2<sup>11</sup>](#pn-without-fma). The programs behind them (`mathri_sin_pN_full`, `mathri_sin_pN_nf_full`) and the second stage of `cr` share:

* the table;
* a three-part Cody–Waite reduction below 2<sup>30</sup>;
* a 1152-bit Payne–Hanek reduction above it. The product with the 192-bit window of `1/π` uses three 64-bit words in scalar code (`phRule`) and six 32-bit limbs in the SPMD versions (`phVecRule`). Both rewrites are proved in [`Mathri/Emit/Lower/PayneHanek.lean`](../Mathri/Emit/Lower/PayneHanek.lean).

Each SPMD lane reads six overlapping pairs of limbs, starting at positions
`q` through `q + 5`, from the same table that scalar code uses. Shifting each
pair gives one limb of the window. Write the significand as `a + 2^32·b`.
For each window limb `w[i]`, form `t[i] = a·w[i]` and `u[i] = b·w[i]`.
The low limb of the product is the low half of `t[0]`. Successive columns add
the high half of `t[i-1]`, all of `u[i-1]`, the low half of `t[i]` and
the incoming carry. Since `b < 2^21`, the column fits in 64 bits. One carry
chain suffices. The rewrite preserves the three output words, including for
lanes masked off by the caller.

`mathri_sin_cr` with FMA has two stages. Its first stage, on `2^-26 ≤ |x| < 2^30`, is described [below](#the-first-stage-of-cr). Outside that range a [far stage](#the-far-stage-of-cr) takes over. On the 0.5% of the inputs where a test of either fails, the program calls the second stage out of line: the whole program `mathri_sin_cr_dd` (a work version), which runs a double-double kernel with Ziv's test, then an accurate path, an integer reduction and kernel, only on rare inputs. The vector versions run the second stage lane by lane.

### The first stage of `cr`

The program is `Mathri.Sin.qkFn` ([`Mathri/Sin/F64/CR/QuickFn.lean`](../Mathri/Sin/F64/CR/QuickFn.lean)). The same kernel (`trig64_quick`) serves `cos`, `sinpi` and `cospi`, and `tan` and `tanpi` run it at two rows. With the row `S + Sl ≈ sin(Kπ/128)`, `C + Cl ≈ cos(Kπ/128)` of the table:

    k  = RN(x·128/π);  rh = fma(-k, P1, x)              exact
    rl = -k·P2;  r = rh + rl                            no third part of π/128
    r2 = r·r;  r3 = r·r2;  r4 = r2·r2
    v  = fma(r3, fma(r2, fma(r2, S7, S5), S3), rl)      sin(rh + rl) - rh
    c  = r2·fma(r4, C6, fma(r2, C4, -1/2))              cos(rh + rl) - 1
    p  = C·rh;  pe = fma(C, rh, -p)                     exact
    h  = S + p;  he = (S - h) + p                       exact
    l  = fma(C, v, fma(S, c, (he + Sl) + fma(Cl, rh, pe)))
    y  = h + l                                          the result

Only `S + C·rh` is a double-double. All that follows is below `2^-13.6` of the result, so its roundings in binary64 stay near `2^-64`. `C4` and `C6` are moved from Taylor's coefficients to spread the missing `r⁸/40320` over the cell.

* **The error**: `h + l` is within `168·2^-69 ≈ 2^-61.6` of `sin x`, relatively (`qk_rel`, from `qk_real` on real numbers). The largest error found on random and targeted inputs is `2^-63.8`.
* **The test**: `RN(h + RN(l - e·h)) = RN(h + RN(l + e·h))` with `e = 1.5·2^-62`. Rounding is monotone, so then `y` is `RN(sin x)` (`qk_ends`, `qk_test`). It is not on the path of the result: it only feeds a predicted branch.
* **The gate**: the reduction errs by up to `1.4·2^-106·|x|`, an absolute error, too much next to a multiple of π. The first stage returns only when the words of `|x|` and `|y|` differ by less than `37·2^52`, i.e. `|x|` is below about `2^37·|y|` (`qk_gate`). Among inputs with `|x| ≤ π/2` it practically never fails.

Neither needs an axiom; `cr` rests on that of the second stage.

Its effect together with that of the [second stage's narrower test](#the-test-of-the-second-stage), on a cloud virtual machine with an Intel Xeon at 2.1 GHz (AVX-512; clang, `-O2 -march=native`), not comparable with the M4 timings above. In ticks of the time stamp counter, as the machine gives no cycle counter; `|x| ≤ π/2`, latency / throughput; `x8` is a call of the 8-lane version / its cost per element. The programs of a run alternate in one process, and each cell is the minimum of its runs in two link orders: four for the columns `before`, eight for the others. Whole runs were up to 25% slower than others (the clock). `before` is the program with one double-double kernel and a test `2^-63` (`tan`: `5·2^-65`) wide; its runs were earlier, and CORE-MATH's times were the same within 1% in both sessions:

| Function | CORE-MATH | `cr`, before | `cr` | `cr_x8`, before | `cr_x8` |
| --- | ---: | ---: | ---: | ---: | ---: |
| `sin` | 35.8 / 12.9 | 36.6 / 19.1 | 25.2 / 10.2 | 67.0 / 4.7 | 50.0 / 3.1 |
| `cos` | 34.8 / 12.3 | 35.7 / 19.8 | 25.3 / 10.3 | 66.9 / 5.0 | 50.5 / 3.1 |
| `sinpi` | 39.6 / 36.0 | 33.6 / 18.3 | 24.0 / 9.2 | 65.3 / 4.9 | 51.5 / 3.1 |
| `cospi` | 41.0 / 18.2 | 33.6 / 18.3 | 24.0 / 9.2 | 69.1 / 5.2 | 52.7 / 3.4 |
| `tan` | 69.4 / 54.2 | 59.3 / 30.2 | 34.5 / 15.8 | 108.4 / 9.2 | 66.4 / 5.0 |
| `tanpi` | 50.6 / 41.5 | 57.7 / 29.8 | 32.7 / 14.7 | 102.7 / 8.3 | 67.6 / 4.8 |

### The far stage of `cr`

`farFn` ([`Mathri/Sin/F64/CR/Far.lean`](../Mathri/Sin/F64/CR/Far.lean)): below the first stage's range the result is `x`, or `1` for `cos`. From `2^30` up it is `h + l` of the [Payne–Hanek reduction and the kernel for any rounding mode](#directed-rounding-modes), with a test `408·2^-69` wide for an error of `371·2^-69`. It is a call of its own, not cold, so a vector runs it once on its lanes there.

### The test of the second stage

The double-double kernel is about `2^-79` accurate, but `c64_fast_rel` proves only `37·2^-69`, and until now its test was `2^-63` wide. It failed on 0.15% of all inputs, and those are the inputs that also fail the first stage's test, so nearly every one of them reached the accurate path, hundreds of cycles each.

The gap comes from one term. The reduction leaves `|rl|` below `2^-51·|rh|` and an absolute part `t`, and the kernel's roundings on `rl` err by about `2^-49·t` (`c64FKN_specT`). With `t = 2^-76` for every input, this is `2^-64` of the smallest `|sin x|`, `2^-61`. But `t` is far smaller where `|sin x|` is:

* **Cody–Waite**: `t` is about `2^-112·|k|` (`d1CW_spec`), in proportion to `|x|`, and `|sin x·cos x| ≥ 19/32·2^-83·|x|` for `1 ≤ |x| < 2^30` (`sc_lower_rel`, [`Mathri/Sin/F64/RelLower.lean`](../Mathri/Sin/F64/RelLower.lean), from the rows of `Mathri/F64/PiDistHCert.lean`, one bound per binade). So `t ≤ 2^-22·|sin x·cos x|` (`c64CWT_ok`).
* **Payne–Hanek** and the reduction of `sinpi`: `t = 2^-84` (`d1PH_specT`, `Mathri.Pi.ppDD_specT`).

On such a reduction the kernel is within `2^-70·|sin x|` (`c64FKPT_ok`) and its test is `2^-69` wide (`c64FKer_ok`), for `sin`, `cos`, `sinpi` and `cospi`. About 0.002% of the inputs then reach the accurate path. `tan` and `tanpi` gain [the same way](tan.md#correct-rounding).

### The `pN` programs

With FMA, `mathri_sin_p0`, `p2`, `p9` and `p26` run one shell for `2^-26 ≤ |x| < 2^20` ([`Mathri/Sin/F64/Short.lean`](../Mathri/Sin/F64/Short.lean)): one comparison, one table index, no quadrant and no sign to put back.

    kf0 = fma(x, 128/π, 1.5·2^52);  k = kf0 - 1.5·2^52
    rh  = fma(-k, P1, x)                             exact
    y   = kernel(row k mod 256, k, rh)

Each kernel finishes the reduction as far as its accuracy needs, on 256 rows of `sin(kπ/128)` and `cos(kπ/128)`:

| | after `rh` | table | terms of `sin r`, `cos r` | largest error found (ulps) |
|---|---|---|---|---|
| `p0` | `r = rh - k·P2` and what it rounds off | the low parts too | r<sup>5</sup>, r<sup>6</sup> | 0.771 |
| `p2` | two FMAs | high parts | r<sup>5</sup>, r<sup>4</sup> | 1.81 |
| `p9` | two FMAs, for the linear term alone | high parts | r<sup>5</sup>, r<sup>4</sup> | 64.5 |
| `p26` | one FMA, for the linear term alone | high parts | r<sup>3</sup>, r<sup>2</sup> | 1.2·10<sup>7</sup> |

The errors are against MPFR, on 1.12 million inputs in each of nine classes. `p9` and `p26` take the higher terms from an earlier step of the reduction, `rh - k·P2` in one FMA and `rh` itself, which hides the latency of the last FMAs ([`ShortLow.lean`](../Mathri/Sin/F64/ShortLow.lean)). The reduction errs in proportion to `k`; next to a multiple of π, where that counts, `|sin x|` is not small enough for it to matter: `|k| ≤ 2^80·|sin x·cos x|` in the whole range (`sc_lower_rel20`, [`RelLower.lean`](../Mathri/Sin/F64/RelLower.lean)). No axiom is used.

Every other input goes to the former program of the same tier (`mathri_sin_p0_full` and so on, theorems `Mathri.Sin.F64.P0.GenFull.certified` …). The call is not cold, so a vector runs that program once, on its lanes there.

The times below are on a cloud virtual machine with an Intel Xeon at 2.3 GHz (AVX-512; clang 18, `-O3 -march=native`), in ticks of the time stamp counter, latency / throughput per element, before and now, the two alternating in one process, the minimum of their runs (not comparable with the M4 timings above, which are those of the former programs for `pN` and `in` with FMA). For `|x| ≤ π/2`:

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_sin_p0` | 29.8 / 8.97 → 29.0 / 6.85 | 38.3 / 8.24 → 32.0 / 6.18 | 46.0 / 4.43 → 39.7 / 3.51 | 58.4 / 3.23 → 48.4 / 2.62 |
| `mathri_sin_p2` | 34.6 / 7.58 → 27.0 / 6.21 | 36.7 / 7.38 → 27.5 / 4.89 | 40.5 / 4.16 → 31.9 / 2.91 | 50.3 / 2.93 → 39.2 / 2.19 |
| `mathri_sin_p9` | 29.5 / 6.57 → 24.3 / 5.82 | 31.7 / 5.80 → 24.4 / 4.04 | 36.4 / 3.22 → 28.6 / 2.59 | 45.0 / 2.23 → 34.6 / 1.84 |
| `mathri_sin_p26` | 29.1 / 5.33 → 20.3 / 4.94 | 32.0 / 4.97 → 20.9 / 3.73 | 32.3 / 2.84 → 29.3 / 2.25 | 39.8 / 1.96 → 36.3 / 1.58 |
| `mathri_sin_in` | 58.0 / 30.72 → 37.0 / 14.04 | 66.7 / 21.02 → 43.0 / 11.01 | 78.5 / 12.97 → 51.9 / 6.41 | 111.5 / 9.88 → 75.4 / 4.98 |

Up to `|x| = 2^20` the times are the same.

On exponents drawn uniformly from the whole range, half of them below 2<sup>-26</sup> and most others above 2<sup>20</sup>, the throughput of the `pN` is up to 10% worse than before in scalar code and 7% in vectors, for the extra comparison; their latencies stay within 4%.

### Payne–Hanek in binary64

The reduction on integers takes some 110 instructions on a vector of two, as it has no 64-bit products. The SPMD versions of `tan`, `cot` and `cosm1` take one in binary64 instead ([`PHVec.lean`](../Mathri/Sin/F64/AnyMode/PHVec.lean), [`PHVecSpec.lean`](../Mathri/Sin/F64/AnyMode/PHVecSpec.lean)). With `j` the exponent's upper seven bits, `|x| = xr·2^(16j - 1008)` and `2^-15 ≤ xr < 2`; `xr` is a multiple of 2<sup>-67</sup>, so only `128/π·2^(16j - 1008)` modulo 2<sup>75</sup> matters modulo 256. The table `sin_inv_pi_rows` has it, plus 2<sup>75</sup>, as four doubles:

* `xr·c0 = p0 + e0`, `xr·c1 = p1 + e1` and `xr·c2 = p2 + e2`, exactly, with one `fma` each. `p0 ≥ 2^60` is a multiple of 256 and drops out;
* each `c` but the last is one unit short of its truncation, so that the next is never small, and the lowest bits of `p1` and `p2` are known;
* hence the integers can be taken out of `e0` and `p1`, and the multiples of 2<sup>-51</sup> out of `e1` and `p2`, by adding and subtracting a constant, and every sum is exact: an integer, `h`, a multiple of 2<sup>-51</sup>, and `l`, a multiple of 2<sup>-97</sup>, in any rounding mode (`phfCore_spec`).

`h + l + (e2 + xr·c3)` is within 2<sup>-128</sup> of the fraction of `x·128/π`, against 2<sup>-56</sup> for the smallest it can be. The rows are checked against `⌊2^1162/π⌋` by evaluation (`phfT_ok`).

## Correct rounding

`mathri_sin_cr` rests on `Mathri.TMD.sin_tmd` in [`Mathri/Sin/F64/CR/TMD.lean`](../Mathri/Sin/F64/CR/TMD.lean). It states that no `sin x`, for finite `|x| ≥ 2^-26`, is within `2^-120·|sin x|` of a rounding boundary. The statement is taken from CORE-MATH's list of hard-to-round inputs, with about 5 bits of margin.

## Interval version

`mathri_sin_in` (`Mathri/Sin/F64/IN/`, theorem `Mathri.Sin.F64.IN.Gen.certified`) returns a strict enclosure `[lo, hi]` of `sin x` (`SinSpec64In`, `Mathri.F64.EnclX`: `lo = hi` exactly when `sin x` is a binary64, only at `±0`), so that `lo` and `hi` are its directed roundings. With FMA it has [a first stage](#the-first-stage-of-in); its second stage, `Gen.full`, is the whole former program. There every path yields `z = RZ(sin x)`, a binary64 strictly closer to zero than `sin x` with none between them (`Mathri.F64.TruncOK`), and the ends are `z` and its neighbour away from zero (`endsSF(z, bits z)`, `Mathri/F64/EndsZ.lean`):

    |x| < 2^-26        → [x, the neighbour of x toward zero]     RN(sin x) = x; [x, x] at ±0
    otherwise:
      (h, l) = the kernel of mathri_sin_cr_dd before its test
      y = h + l;  d = (h - y) + l                    h - y exact (Sterbenz), d = RN(h + l - y)
      |d| > |h·2^-69|, on magnitude words  →  z = y, or its neighbour toward zero when d and y differ in sign
    else z = the accurate path of mathri_sin_cr, truncated where it rounds

The test is as narrow as that of [the second stage of `cr`](#the-test-of-the-second-stage) ([`Tight.lean`](../Mathri/Sin/F64/IN/Tight.lean); it was `2^-62` wide), so about 0.004% of the inputs reach the accurate path. It needs no axiom: past it, `sin x` is nearer to `h + l` than `y` is (`Mathri.Sin.z_near`, `Mathri/Sin/F64/IN/Near.lean`), so `d` gives the side of `sin x` from `y`. The accurate path computes the same `±N/2^224` as `cr`'s and keeps its top 53 bits (`c64BitsZ`, `Mathri/Sin/F64/IN/AccOut.lean`), which is `RZ(sin x)` when no binary64 lies within 2<sup>-124</sup>·|sin x| of `sin x`.

That is `Mathri.TMD.sin_in_tmd` in [`Mathri/Sin/F64/IN/TMD.lean`](../Mathri/Sin/F64/IN/TMD.lean): `sin_tmd` with binary64 numbers in place of midpoints, for `|x| ≥ 2^-26`, except at 6 inputs listed with the binary64 numbers on either side of `sin x`. The cold accurate path (`c64_sin_in_accurate`) checks them first, keyed by the word of `|x|`. CORE-MATH's list holds the cases of every rounding mode; off the exceptions the closest is `0x1.504cac51f1eafp+131`, at 2<sup>-118.86</sup>·|sin x|, and `tools/tmd/tmd_sin.c in` re-checks the list.

### The first stage of `in`

For `2^-26 ≤ |x| < 2^30`, `mathri_sin_in` with FMA runs [the first stage of `cr`](#the-first-stage-of-cr) up to its `h + l` and tests that value in another way ([`Quick.lean`](../Mathri/Sin/F64/IN/Quick.lean), [`Mathri/F64/NbrS.lean`](../Mathri/F64/NbrS.lean)). With `w` a little less than half a unit of `y = h + l`, taken from its exponent,

    lo = h + (l - w);  hi = h + (l + w)

are the ends when they are neighbours in one binade: `sin x` then lies strictly between them, with no axiom. About 1% of the inputs fail and go to the second stage. The gate of `cr` on `|x|` against `|y|` applies as there.

## Directed rounding modes

With FMA, `sin` has another program for round-down, round-up and round-toward-zero, run in the caller's mode on every finite `x` ([`Mathri/Sin/F64/AnyMode/`](../Mathri/Sin/F64/AnyMode/), from [`Full.lean`](../Mathri/Sin/F64/AnyMode/Full.lean); why, and the general scheme, in [DEVELOPING.md](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)):

* below 2<sup>-27</sup> the result is `x` for a `pN`, and for `cr` one step off `x` toward zero, as the mode rounds;
* for `|x| < 2^29`, `k` is the integer nearest to `x·128/π`, taken from the word of `x·128/π + 1.5·2^36`, where the last bits hold the fraction, plus one half: the nearest within 2<sup>-16</sup> in every mode, where the usual shift by `1.5·2^52` would round in the direction of the mode. `x - k·π/128` takes three parts of `π/128`, the first two products exact, and is `rh + rl`;
* from 2<sup>29</sup> on, `rh + rl` comes from the Payne–Hanek reduction of round-to-nearest, which is in integers but for its last steps, and those hold in every mode ([`PHF.lean`](../Mathri/Sin/F64/AnyMode/PHF.lean));
* the table row `k mod 256` and short polynomials give `h + l`. The polynomials take `rh` alone ([`Head.lean`](../Mathri/Sin/F64/AnyMode/Head.lean)) and are ready before `rl` is, which enters the last sums only. That leaves out about `sin a·rh·rl` (`ah_turn`), and `h + l` is within 305·2<sup>-69</sup> of `sin x`, relatively, in every mode below 2<sup>29</sup> (`ahHL_low`), and within 371·2<sup>-69</sup> above (`ahHL_high`), where `rl` may be twice as large;
* `p0` returns `fixDD h l`, which is faithful (`ahSin_spec`); `p2`, `p9` and `p26` return the sum `h + l`, within 4 ulps in any mode (`ahSin_sum`); `cr` returns `h + l` if the interval of the error rounds to one value in the mode (`ahSinCR_spec`), and below 2<sup>-27</sup> `x - 2^-60·x` by one FMA; its vectors run the same function with one test for the lanes in `[2^-27, 2^29)` (`ahCRVFn`, [`FullV.lean`](../Mathri/Sin/F64/AnyMode/FullV.lean)); and `_in` takes its ends from `h + l` with its own test (`Inst.inFn_spec`);
* where that does not decide, on about one input in 100, `_in` runs a second kernel on the same table, in a cold function ([`Mid.lean`](../Mathri/Sin/F64/AnyMode/Mid.lean), [`MidFn.lean`](../Mathri/Sin/F64/AnyMode/MidFn.lean)). There the quadratic term `-sin a·rh²/2` is an exact sum of two doubles, as `cos a·rh` is, and the terms in `rl` are complete, so `h + l` is within 70·2<sup>-69</sup> (`midRow_near`). The same test leaves about one input in 500 to the integer accurate path. `cos_in` and `mathri_sincos_cr` share that function.

About 0.5% of the inputs of `cr` fail that test. They take the end of `mathri_sin_in` that the mode selects (`Mathri.Dir64.isRound`), which runs in round-to-nearest. The exception flags of `cr` come from the ends and the arguments there, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h). Without FMA, `mathri_sin_in` (`inNoFma`) runs the kernels of `mathri_sin_cr` without FMA with its own tests ([below](#without-fma)). `tools/check_c64.py` tests them in each mode against MPFR on random inputs and on CORE-MATH's hard cases with their neighbours (`tests/random_sin64.c`), the SPMD versions against the scalar function (`tests/driver.c modes`), and the flags on sampled inputs (`tests/driver.c flags`).

Without FMA, outside round-to-nearest, `sin` runs programs of its own in the caller's mode on every finite `x` ([`Mathri/Sin/F64/AnyMode/NoFma/`](../Mathri/Sin/F64/AnyMode/NoFma/)): Cody–Waite below 64 and Payne–Hanek above, and `h + l` within 336·2<sup>-69</sup> of `sin x`, relatively. Every `pN` returns it faithfully rounded, `cr` first tries its rounding test, and `_in` takes its ends from it, with the second kernel and then its integer accurate path where that does not decide ([`Mid.lean`](../Mathri/Sin/F64/AnyMode/NoFma/Mid.lean)).

## Without FMA

* `mathri_sin_p0`, `p2`, `p9` and `p26` run [short programs](#pn-without-fma) below 2<sup>11</sup>. Any other input goes to whole programs, which reduce by Cody–Waite without FMA below 64 and by Payne–Hanek above.
* `mathri_sin_cr` takes the reductions of the latter (`nfCRFastC`) and a kernel with a wider Ziv test (`3·2^-60`), which fails on 3.5% of the inputs. There a second kernel runs, out of line (`sin_nf_retry`, `Mathri.NoFma.nfRetry`, in [`Mathri/Sin/F64/CR/NoFma/Retry.lean`](../Mathri/Sin/F64/CR/NoFma/Retry.lean)): the more accurate pair kernel of `tan` without FMA, within `51·2^-69`, with a test `11·2^-66` wide. About 0.2% of the inputs reach the integer accurate path, instead of 3.5%; that path took half of the time. `cos`, `sinpi` and `cospi` without FMA share both kernels. It is correctly rounded under the same axiom. On the cloud machine of [the first stage's timings](#the-first-stage-of-cr), before and now (the two alternating in one process, the minimum of four runs): `sin` 57.7 / 43.5 and 32.1 / 17.7, `cos` 58.8 / 44.9 and 31.9 / 18.0, `sinpi` 61.5 / 46.4 and 35.5 / 19.7, `cospi` 63.9 / 48.5 and 35.7 / 20.1.
* `mathri_sin_in` runs, for `2^-26 ≤ |x|`, one signed reduction (`nfRed`, [`Mathri/Sin/F64/NoFma/Red.lean`](../Mathri/Sin/F64/NoFma/Red.lean): the same two, the index and the remainder of Payne–Hanek negated for a negative `x`), the first kernel of `cr` up to its two parts, within 41·2<sup>-64</sup>·|sin x|, and [the neighbour test](#the-first-stage-of-in), a comparison of words that needs no FMA ([`Mathri/Sin/F64/IN/NoFma/`](../Mathri/Sin/F64/IN/NoFma/)). The 4% of the inputs that fail it run a whole program on the second kernel of `cr`, with the test of `sin_in` at `e = 11·2^-66`, which leaves about 0.2% to the accurate path. `mathri_cos_in` and `mathri_tan_in` have the same stages. Before, Payne–Hanek and the first kernel ran on every input, and 3.5% of them reached the accurate path. In the setting of [the `pN`](#the-pn-programs), before and now (the M4 timings above are those of the former program):

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_sin_in` | 117.0 / 83.21 → 46.7 / 25.28 | 162.4 / 68.16 → 58.3 / 19.85 | 247.8 / 54.69 → 82.6 / 14.55 | 452.6 / 52.80 → 147.0 / 14.68 |

The code is in [`Mathri/Sin/F64/NoFma/`](../Mathri/Sin/F64/NoFma/) and [`Mathri/Sin/F64/CR/NoFma/`](../Mathri/Sin/F64/CR/NoFma/). The graphs of [Timings](#timings) link to their timings.

### `pN` without FMA

Without FMA, `mathri_sin_p0`, `p2`, `p9` and `p26` (theorems `Mathri.Sin.F64.P0.NoFma.certified` and so on) run one shell for `2^-26 ≤ |x| < 2^11`, like [that with FMA](#the-pn-programs) ([`Mathri/Sin/F64/NoFma/Short.lean`](../Mathri/Sin/F64/NoFma/Short.lean)). `π/128` is `M1 + M2 + M3` within 2<sup>-136</sup>, with 36 bits in `M1` and `M2`, so that their products with `k`, of 17 bits, are exact:

    kf0 = x·(128/π) + 1.5·2^52;  k = kf0 - 1.5·2^52
    r1  = x - k·M1                                 exact
    r   = r1 - k·M2                                one rounding
    y   = kernel(row k mod 256, k, r)

The kernels take the higher terms from `r`, and add `k·M3` to the linear term alone. The largest errors found are against MPFR, on 1.12 million inputs in each of nine classes:

| | linear term | table | terms of `sin r`, `cos r` | largest error found (ulps) |
|---|---|---|---|---|
| `p0` | `r`, and `((r1 - r) - k·M2) - k·M3` beside it | the low parts too | r<sup>5</sup>, r<sup>6</sup> | 0.683 |
| `p2` | `r - k·M3` | the low part of the sine too | r<sup>5</sup>, r<sup>6</sup> | 2.29 |
| `p9` | `r - k·M3` | high parts | r<sup>5</sup>, r<sup>4</sup> | 64.8 |
| `p26` | `r - k·M3` | high parts | r<sup>3</sup>, r<sup>2</sup> | 1.2·10<sup>7</sup> |

`p0` must add `sin a + cos a·r` without FMA, `a = kπ/128`, and round only once at the size of the result ([`P0/NoFma/Short.lean`](../Mathri/Sin/F64/P0/NoFma/Short.lean)). It does not split a product: `c0`, the table's `c` rounded to an integer by adding and subtracting 1.5·2<sup>52</sup>, is 0 or ±1, so that `c0·r` is exact, and `h = s + c0·r` has an exact error. The rest, `(c - c0)·r`, is small against the result: `|c - c0|` is at most 1/2, and at most about `s^2` where `s` is small. The sum is within 4.8·10<sup>-17</sup>·|sin x| before its last rounding, below half an ulp. The errors in proportion to `k` are bounded by `|k| ≤ 2^78·|sin x·cos x|`, from the distance of `2x` to the multiples of π. No axiom is used.

In the setting of [the `pN` with FMA](#the-pn-programs), built with `-DMATHRI_NO_FMA`, before and now, for `|x| ≤ π/2` (the M4 timings above are those of the former programs):

| Function | scalar | x2 | x4 | x8 |
|---|---|---|---|---|
| `mathri_sin_p0` | 31.7 / 12.93 → 29.4 / 11.07 | 35.5 / 9.83 → 33.7 / 8.63 | 42.5 / 5.32 → 41.5 / 4.64 | 61.4 / 3.60 → 57.1 / 3.15 |
| `mathri_sin_p2` | 33.2 / 9.98 → 28.7 / 7.89 | 35.6 / 8.51 → 30.3 / 6.27 | 38.8 / 4.59 → 33.2 / 3.43 | 56.6 / 3.27 → 45.8 / 2.49 |
| `mathri_sin_p9` | 28.4 / 7.17 → 26.7 / 7.02 | 30.3 / 5.94 → 27.0 / 5.11 | 34.7 / 3.30 → 30.1 / 2.91 | 47.5 / 2.37 → 39.1 / 2.11 |
| `mathri_sin_p26` | 25.7 / 5.79 → 24.5 / 5.95 | 28.0 / 5.42 → 24.7 / 4.61 | 31.5 / 3.02 → 29.6 / 2.68 | 44.1 / 2.14 → 40.4 / 1.88 |

Up to `|x| = 2^11` the times are the same, where the former programs took Payne–Hanek above 64, at more than twice the time. Past 2<sup>11</sup>, and below 2<sup>-26</sup>, the call costs up to 10% of the throughput.

Any other input goes to the former program of the same tier (`mathri_sin_p0_nf_full` and so on, theorems `Mathri.Sin.F64.P0.NoFma.full` …, [`Mathri/Sin/F64/NoFma/FnCW.lean`](../Mathri/Sin/F64/NoFma/FnCW.lean)): a Cody–Waite reduction without FMA below 64, Payne–Hanek without FMA above, and for `p0` the faithful kernel `nfKer`, whose products are split by clearing bits, for `p2`, `p9` and `p26` the kernels of [`mathri_sinpi_pN` without FMA](pi.md#pn-without-fma): `d2nKer`, `d3nKer` and `d5nKer`. The `cr` programs and `mathri_tan_p0` share the reduction.

The reduction ([`Mathri/Sin/F64/NoFma/CW.lean`](../Mathri/Sin/F64/NoFma/CW.lean)) splits `π/128` into `C1 + C2 + C3`, within 2<sup>-147</sup>. `C1` and `C2` have 40 bits, so that for `|x| < 128`, where `|k| ≤ 5216`, the products `k·C1` and `k·C2` are exact:

    k  = RN(RN(x·128/π) + 1.5·2^52) - 1.5·2^52      within 1/2 + 2^-40 of x·128/π
    r1 = x - k·C1                                  exact (a multiple of 2^-59 below 2^-6)
    w  = k·C2                                      exact
    rh = r1 - w;  rl = ((r1 - rh) - w) - k·C3      Fast2Sum

`rh + rl` is within 2<sup>-103</sup>·|r| + 2<sup>-126</sup> of `r = x - kπ/128` (`Mathri.NoFma.nfCW_ok`), which `p0` and `p2` take. `p9` and `p26` take `rl = -k·C3`, within 2<sup>-52</sup>·|r| + 2<sup>-126</sup> (`nfCW5_ok`). The correctly rounded kernels and the faithful `tan` kernel also ask `|rl| ≤ 2^-51·|rh| + 2^-76`, as Payne–Hanek gives. `C1 + C2` is the nearest multiple of 2<sup>-86</sup> to `π/128`, so `|C3|` is 2<sup>-88.1</sup> at best, and `|k·C3|` reaches 2<sup>-75.8</sup> below 128. Below 64, `|k| ≤ 2609` and `|k·C3| ≤ 0.6·2^-76` (`nfCW_oks`): hence the threshold 64 for every program. Before, without FMA, `p0` and `cr` ran Payne–Hanek on every input, the costlier part of their programs.

On 3.2 million inputs per class against MPFR `cr` is correctly rounded on each. Three classes of `tests/random_sin64.c` aim at the Cody–Waite reduction: `|x|` in [2<sup>-27</sup>, 64), [32, 128) and words up to 2<sup>44</sup> ulps either side of 64, and words as far from the double nearest `kπ/2`, `k` from 1 to 40. `mathri_sin_cr`, `mathri_cos_cr` and `mathri_tan_cr` give `RN(f(x))` on all 9.6 million of them, and the directed roundings in RD, RU and RZ, with and without FMA, and the same bits as the Lean semantics of their programs on the sample of `tests/DiffEval64.lean`.

`cr` without FMA, before (Payne–Hanek on every input) and now, on an AMD Zen 5 (Windows, GCC 15, `-O2 -march=native -DMATHRI_NO_FMA`), `|x| ≤ π/2`, in ns, latency / throughput, the minimum of three alternating runs on a shared machine (the cells marked * differ by more than 15% between runs). In that session `cr` with FMA ran at 15.1 / 8.88:

| Function | without FMA, before | without FMA, now |
|---|---|---|
| `mathri_sin_cr` | 42.5 / 32.6* | 30.2 / 23.7 |
| `mathri_sin_cr_x8` | 203.8 / 24.7* | 180.9 / 21.3 |

