# `mathri_log1p_*`: binary64 `log(1 + x)`

C23 also names it `logp1`: every `mathri_log1p_<a>` is also exported as `mathri_logp1_<a>`, the same program (`MathriEmit.aliases`).

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`), the system libm's once: in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| libm `log1p` | 55.6 / 17.8 | 55.6 / 17.7 | 55.6 / 17.7 | 55.6 / 17.7 |
| `mathri_log1p_cr` | 82.6 / 20.7<br>(111 / 36.5) | 213 / 214<br>(236 / 240) | 215 / 216<br>(242 / 243) | 216 / 217<br>(241 / 244) |
| `mathri_log1p_cr_x2` | 89.0 / 17.4<br>(112 / 26.7) | 203 / 103<br>(222 / 113) | 204 / 103<br>(222 / 113) | 205 / 102<br>(224 / 113) |
| `mathri_log1p_cr_x4` | 120 / 16.8<br>(155 / 25.9) | 254 / 60.9<br>(284 / 67.7) | 255 / 61.3<br>(285 / 67.9) | 266 / 63.5<br>(295 / 70.3) |
| `mathri_log1p_cr_x8` | 172 / 16.5<br>(237 / 24.5) | 309 / 37.7<br>(367 / 44.9) | 309 / 37.6<br>(368 / 44.7) | 325 / 38.7<br>(384 / 46.0) |
| `mathri_log1p_p0` | 71.7 / 13.3<br>(103 / 30.3) | 152 / 155<br>(182 / 188) | 152 / 154<br>(182 / 186) | 152 / 155<br>(182 / 187) |
| `mathri_log1p_p0_x2` | 69.9 / 10.9<br>(92.6 / 19.3) | 151 / 77.2<br>(173 / 88.9) | 150 / 76.9<br>(173 / 89.6) | 151 / 77.6<br>(173 / 88.9) |
| `mathri_log1p_p0_x4` | 94.8 / 11.6<br>(128 / 18.5) | 189 / 44.8<br>(221 / 52.6) | 190 / 44.9<br>(222 / 52.7) | 190 / 44.8<br>(221 / 52.7) |
| `mathri_log1p_p0_x8` | 118 / 10.8<br>(174 / 17.6) | 219 / 26.2<br>(281 / 33.7) | 220 / 26.1<br>(281 / 33.8) | 220 / 26.1<br>(281 / 33.7) |
| `mathri_log1p_in` | 118 / 25.4<br>(142 / 39.8) | 202 / 203<br>(222 / 227) | 203 / 205<br>(225 / 227) | 203 / 204<br>(223 / 227) |
| `mathri_log1p_in_x2` | 108 / 23.5<br>(127 / 32.2) | 201 / 101<br>(219 / 112) | 201 / 101<br>(219 / 112) | 201 / 101<br>(219 / 112) |
| `mathri_log1p_in_x4` | 150 / 21.2<br>(179 / 31.1) | 233 / 58.1<br>(259 / 63.5) | 233 / 58.1<br>(259 / 63.4) | 233 / 58.3<br>(259 / 63.4) |
| `mathri_log1p_in_x8` | 194 / 20.1<br>(250 / 27.5) | 302 / 37.4<br>(359 / 44.3) | 301 / 37.4<br>(358 / 44.4) | 302 / 37.4<br>(359 / 44.4) |

## Programs

### `mathri_log1p_p28` (FMA) and its FMA-free variant

`Mathri/Log1p/F64/PnFn.lean`, in round-to-nearest (the C carries the rounding-mode guard):

    2^-20 ≤ |x| < 2^1022, x > -1 (one test):
                        the fast path of mathri_log_p26 on X = RN(1 + x)
    otherwise:          mathri_log1p_p0

* `log_p26`'s fast path (`Mathri.Log2.F64.PnFn`, data `Mathri.Log2.F64.P26.Data`; without FMA
  `Mathri.Log2.F64.P26.NoFma.Fn`) is within `2^26` ulp of `log X`. Dropping `T` (`X + T = 1 + x`)
  moves `log X` by at most `2^-51`, while `|log(1 + x)| ≥ 2^-21`; with
  `ulp(log X) ≤ 2^-52·|log X|`, the result is within `2^-25·|log(1 + x)| ≤ 2^28·ulp`
  (`Mathri.Log1p.l1p64_fast`, `Mathri/Log1p/F64/PnSpec.lean`). No division: that and the shorter
  kernel are what `p0` pays for.

### `mathri_log1p_p0` (FMA) and its FMA-free variant

`Mathri/Log1p/F64/P0/Fn.lean`, in round-to-nearest (the C carries the rounding-mode guard):

    |x| < 2^-53:        x
    |x| < 2^-45:        x - (x·x)·0.5
    -1 < x < ∞:         K(X, T/X),  X + T = 1 + x exactly
    +∞: +∞;  -1: -∞ (divide-by-zero);  x < -1, -∞: NaN (invalid);  NaN: NaN

* `X + T = 1 + x` comes from Fast2Sum on `(1, x)` (ordered by magnitude) for `|x| < 2^53`, and
  `(x, 1)` beyond (`log1pT`, `Mathri/Log1p/F64/P0/Red.lean`).
* `K(X, c) ≈ log X + c` is the kernel:
  - with FMA, `lnAddP` (`Mathri/Log1p/F64/P0/LnAddP.lean`): the kernel of `log2_p0`
    (`Mathri.Log2.l64pKer`), its product by `log 2` as a head and a tail (`Mathri.Log.lnHead`), then
    `c` added to the tail, as the binary64 `asinh`'s kernel (`Mathri.Asinh.lnAddF`) does on `log2_cr`'s;
  - without FMA, `lnAddD` (`Mathri/Log1p/F64/P0/Kernel.lean`): `log2`'s Dekker kernel
    (`Mathri.Log2.l64dKer`), its product by `log 2` as a head and a tail (`Mathri.Log.lnHeadD`),
    then `c` added to the tail.
* `c = RN(T/X)` is the correction `log(1 + T/X) ≈ T/X`.

**Error** (`P0/Spec.lean`, `log1p64F_faithful`):

* `x` itself is within `|log(1 + x)|/2^53` below `2^-53` (`tiny_rel`).
* The small path is within `2^-88·|x|` before its last rounding (`small_spec`).
* On the main path `|log(1 + x)| ≥ 2^-46`, and both kernels keep
  `|v - (log X + c)| ≤ 1.14·2^-55·|log X| + 1.01·2^-52·|c| + 2^-1000` (`LnAddOK`). So before the last
  rounding the result is within `|log(1 + x)|/2^54` (`log1pK_spec`), which makes it faithful.

### `mathri_log1p_cr` (FMA) and its FMA-free variant

`Mathri.Log1p.F64.CR.Inst` (the files `Mathri/Log1p/F64/CR/`), in round-to-nearest:

    |x| < 2^-54:            x                      RN(log1p x) = x (`lpCR_tiny`, no axiom)
    2^-54 ≤ |x| < 2^-26:    the series path        (`log1p_accurate_small`)
    |x| ≥ 2^-26, x > -1:    Ziv's test on log X + c, X + T = 1 + x exactly, c = RN(T/X)
                            (c = 0 from 2^1022 up, where T/X would underflow)
        ends equal → it;  else x > 0: `log1p_accurate`;  x < 0: `log1p_accurate_neg`
    +∞: +∞;  -1: -∞ (divide-by-zero);  x < -1, -∞: NaN (invalid);  NaN: NaN

* **Fast path** (`Fn.lean`, `FastArg.lean`): `log1p_p0`'s `X + T` (`log1pT`), then Ziv's test of
  `asinh_cr` (`Mathri.Asinh.asZivN`: the kernel of `log2_cr` times `log 2`, the ends `RN` of
  `v ∓ 2^-63·v`). `ℓ = log(1 + x)` has the sign of `x`, `2^-27 ≤ |ℓ| ≤ 711`, and
  `|log X + c - ℓ| ≤ 2^-102 ≤ 2^-68·|ℓ|` (`lpArgC_spec`). For `x > 0` the test is `asinh`'s
  (`asZivN_spec`); for `x < 0` its mirror image, on `-ℓ` (`asZivNNeg_spec`, `ZivNeg.lean`). Without
  FMA the test runs on Dekker's products (`asnZiv`).
* **Accurate path, `x ≥ 2^-26`** (`Acc.lean`, `AccV.lean`, `LinAcc.lean`): `asinh_cr`'s integer
  `log2` kernel (`asLogV`) on `V = (1 + x)·2^(376 - K)`, `K = E - min(E, 1024)` (`E` the exponent
  field): `v = V/2^376 ∈ [1 + 2^-26, 2)` below `1`, `[2, 5)` above, exact up to `K = 376` and within
  `2^-376` of `1 + x` beyond (`lpV_range`, `lpV_log`). Then `T' = (S1 - S2)·⌊log 2·2^256⌋/2^256`
  and `log2`'s output rounding.
* **Accurate path, `-1 < x ≤ -2^-26`**: with `a = |x|`, `log(1 - a) = log(1 + a) - log u`,
  `u = (1 + a)/(1 - a)`: the kernel twice, on `atanh_cr`'s `V` of `u` (`atCRV`, with `atan`'s
  reciprocal) and on the `V` of `1 + a`. Since `log2 u ≤ 2·|log2(1 - a)|` the kernels' relative
  errors stay relative to the result: `T'` within `6·2^-123` (`lp_N_comb`).
* **Accurate path, `2^-54 ≤ |x| < 2^-26`** (`Small.lean`, `LinSmall.lean`): the series to `x⁷` in
  integers, `u = |x|·2^106 = M·2^(E - 969)` exact in 3 limbs: `T_1 = u·2^118`, `T_2 = u²·2^11`
  exact, `A_k = ⌊u^k·⌊2^128/k⌋/2^(106k - 96)⌋` for `k = 3…7`, `N = (A_1 + A_3 + A_5 + A_7) ∓
  (A_2 + A_4 + A_6)` within `2^-161·|log1p x|·2^224` (`lpS_series`), output by `c64Bits` with the
  sign of `x` (rounding `N/2^224` exactly).

The three accurate paths are straight-line word programs, printed as cold C functions, shared by
both variants; the FMA and FMA-free programs differ only in Ziv's test and are each proved.

**Axioms** (`Mathri/Log1p/F64/CR/TMD.lean`), checked by `tools/tmd_log1p64.c` against CORE-MATH's
`src/binary64/log1p/log1p.wc` (both signs, and the `2^20` words on each side of `±2^-54`, `±2^-26`,
`±1`, `±2^53` and above `-1`):

* `Mathri.TMD.log1p_tmd`: for `|x| ≥ 2^-26`, every real within `2^-118·|log1p x|` of `log1p x`
  rounds to nearest as `log1p x`. The closest input is `0x1.fd15daa6ce332p+732`, at `2^-115.02`
  (8,673,413 inputs checked).
* `Mathri.TMD.log1p_tmd_small`: for `2^-54 ≤ |x| < 2^-26`, the same within `2^-160`. The closest
  is `0x1.8000000000003p-50`, at `2^-153.42` (4,310,022 inputs).

Below `2^-54` no axiom is needed: `|log1p x - x| ≤ x²/2 + … ≤ (3/4)·|x|·2^-54`.

### `mathri_log1p_in` (FMA) and its FMA-free variant

`Mathri.Log1p.F64.IN.Inst` (the files `Mathri/Log1p/F64/IN/`): the interval version, `[lo, hi]`
with `lo ≤ log1p x ≤ hi` and no binary64 strictly between, which `mathri_log1p_cr` uses for the
directed modes (`dirs64`). It runs in round-to-nearest; every path gives a strict truncation `z`
of `ℓ = log1p x` (`TruncOK`: `z` between `0` and `ℓ`, `ℓ` no binary64 unless `z = ℓ`), and the ends
are `endsSF(z, bits z)` (`Mathri.F64.enclX_trunc`):

    |x| < 2^-54:            endsSF(x, bits(-|x|))        [x⁻, x] for x ≠ 0, [x, x] at ±0
    2^-54 ≤ |x| < 2^-26:    the series path, truncated   (`log1p_accurate_small_in`)
    |x| ≥ 2^-26, x > -1:    asinh_in's step on log X + c  (`log1p_in_step`)
        finite → z;  else x > 0: `log1p_accurate_in`;  x < 0: `log1p_accurate_neg_in`
    +∞: [+∞, +∞];  -1: [-∞, -∞];  x < -1, -∞, NaN: [NaN, NaN]

* **Tiny** (`Spec.lean`, `lpIn_tiny`): `RN(ℓ) = x` (`lpCR_tiny`) and `ℓ < x` for `x ≠ 0`
  (`log(1 + x) < x`), so `x` and its neighbour toward `-∞` enclose `ℓ`; no axiom.
* **Fast path** (`Fast.lean`): `asinh_in`'s truncating step (`Mathri.Asinh.arInZN`: the kernel of
  `log2` times `log 2`, `v ∓ 2^-62·v` with FMA, `2^-61·v` without, their truncations compared) on
  `log1p_cr`'s `(X, c)` (`lpArgC_spec`). `lpInZ_ok` extends `arInZN_ok` to negative `ℓ` (the step
  works on `|v|`): a finite result is a strict truncation of `ℓ`.
* **Accurate paths** (`AccOut.lean`, `LinAcc.lean`, `LinSmall.lean`): `log1p_cr`'s three integer
  paths with the output truncated instead of rounded to nearest (`Mathri.Log2.l64OutTZ`,
  `c64BitsZ`): `T'` within `2^-120 + 2^-180` relative for `|x| ≥ 2^-26`, the series within `2^-161`.
  Below the axioms' margins the truncation is strict (`outTZ_truncOK119`, `lpSmallIn_spec`).

The accurate paths are shared by both variants; the FMA and FMA-free programs differ only in the
step, and are each proved.

**Axioms** (`Mathri/Log1p/F64/IN/TMD.lean`): `log1p_tmd` and `log1p_tmd_small` with binary64 numbers
in place of midpoints, checked by `tools/tmd_log1p64.c in` on the same inputs:

* `Mathri.TMD.log1p_in_tmd`: for `|x| ≥ 2^-26`, no binary64 within `2^-119·|log1p x|` of `log1p x`.
  The closest is `0x1.62a88613629b6p+678`, at `2^-118.03` (8,673,413 inputs).
* `Mathri.TMD.log1p_in_tmd_small`: for `2^-54 ≤ |x| < 2^-26`, the same within `2^-155`. The closest
  is `-0x1.7fffffffffffap-49`, at `2^-150.42` (4,310,022 inputs).

## Theorems

`Mathri.Log1p.F64.P0.Inst.log1p_p0` and `log1p_p0NoFma`: `Log1pSpec64 fn.run 0`, with no axiom.

`Mathri.Log1p.F64.P28.Gen.log1p_p28` and `log1p_p28NoFma`: `Log1pSpec64 fn.run 28`, with no axiom.

`Mathri.Log1p.F64.CR.Inst.log1p_cr` and `log1p_crNoFma`: `Log1pSpec64CR fn.run`
(`log1pCRFn_spec`), under `Mathri.TMD.log1p_tmd` and `Mathri.TMD.log1p_tmd_small`.

`Mathri.Log1p.F64.IN.Inst.log1p_in` and `log1p_inNoFma`: `Log1pSpec64In fn.run` (`log1pInFn_spec`),
under `Mathri.TMD.log1p_in_tmd` and `Mathri.TMD.log1p_in_tmd_small`.

## Not done

* A fast path for `2^-54 ≤ |x| < 2^-26`: these inputs always run the series path.

## Tests

Run in `~/scratch/c23/log1p`, through the printed C (`Mathri.Emit`), FMA and FMA-free builds
(`-DMATHRI_NO_FMA`):

* every input of CORE-MATH's `log1p.wc` (347,771) in RN, RD, RU and RZ, against CORE-MATH's
  `cr_log1p` in RD and RU, with MPFR deciding any disagreement;
* 10^8 random inputs, and edge inputs;
* the scalar function against the x2, x4 and x8 SPMD versions.

Both builds: 0 wrong and 0 lane mismatches in every mode, at most 1 ulp from RN, and no
disagreement between CORE-MATH and MPFR.

`log1p_cr`, both programs, in RN (`~/scratch/c23/log1p/cr64`, the C printed from
`Mathri.Log1p.F64.CR.Inst`):

* every input of `log1p.wc` with both signs (695,538), and 10^8 random and edge inputs, against
  CORE-MATH's `cr_log1p`, with MPFR deciding any disagreement: 0 wrong, 0 lane mismatches (x2, x4,
  x8), no CORE-MATH/MPFR disagreement;
* the exception flags of every one of those inputs: invalid, divide-by-zero, overflow and underflow
  exactly as Annex F asks (underflow allowed, not required, at `±2^-1022`): 0 errors;
* each accurate path called directly on 3·10^7 random inputs of its range, and on the words around
  every power of two: 0 wrong.

`log1p_in`, both programs (`~/scratch/c23/log1p/in64`, the C printed from
`Mathri.Log1p.F64.IN.Inst`), called in RN:

* every input of `log1p.wc` with both signs (695,536), the 129 words around each end of a branch
  (both signs), and 10^8 random and edge inputs: `lo` equal to CORE-MATH's `cr_log1p` in RD, `hi`
  to it in RU, and the end `MATHRI_RM_DIR` picks for RZ to it in RZ, with MPFR deciding any
  disagreement: 0 wrong, 0 lane mismatches (x2, x4, x8), no CORE-MATH/MPFR disagreement;
* each accurate path called directly on 3·10^7 random inputs of its range, and on the words around
  every power of two, against `cr_log1p` in RZ: 0 wrong.

`log1p_p28`, both programs, `tools/check_c64.py`: at most 33,966,183 ulp (`2^25.02`, at
`-0x1.ff7b2d360f6p-10`) on 3.2·10^6 inputs of each class, 0 lane mismatches (x2, x4, x8), and in
RD, RU, RZ the same results as in RN (the guard).

## Rough timings on other inputs

Apple M4, `~/scratch/c23/log1p/bench.c`. The figures are in ns per call: the minimum over 200
repetitions of 4096 inputs `x ∈ [-0.75, 4)` (`1 + x` for `log`), over two alternating runs.

| function | throughput | latency |
|---|---|---|
| `log1p_p0` (FMA) | 8.8 | 41.5 |
| `log1p_p0` (FMA-free) | 13.4 | 44.9 |
| libm `log1p` | 4.4 | 21.2 |
| `mathri_log_cr` | 7.6 | 33.9 |
| `mathri_log_p0` | 3.9 | 21.7 |
| libm `log` | 3.4 | 17.8 |

`log1p_p0` carries the rounding-mode guard. Both its kernels are the full-accuracy
`log x + c` kernels of `asinh` and `log2`, which explains the gap to `log_p0`.

`log1p_cr` (no guard: RN only so far), `~/scratch/c23/log1p/cr64/bench64.c`, minimum of 300
repetitions of 4096 inputs over two runs; `U`: `x ∈ [-0.75, 4)`, `W`: `|x|` log-uniform in
`[2^-30, 2^60]`, either sign (4% below `2^-26`, on the series path):

| function | U throughput | U latency | W throughput | W latency |
|---|---|---|---|---|
| `log1p_cr` (FMA) | 6.6 | 26.6 | 10.0 | 30.5 |
| `log1p_cr` (FMA-free) | 10.3 | 30.3 | 13.7 | 33.9 |
| CORE-MATH `cr_log1p` | 3.4 | 17.8 | 3.2 | 14.2 |
| libm `log1p` | 2.9 | 13.7 | 2.7 | 13.2 |

`log1p_in` (no guard), `~/scratch/c23/log1p/in64/bench.c`, same inputs and method as `log1p_cr`;
on `U` 0.28% of the inputs take an accurate path:

| function | U throughput | U latency | W throughput | W latency |
|---|---|---|---|---|
| `log1p_in` (FMA) | 7.6 | 34.7 | 10.7 | 37.1 |
| `log1p_in` (FMA-free) | 10.3 | 37.4 | 13.7 | 39.8 |
| CORE-MATH `cr_log1p` in RD, then RU (with the three `fesetround`) | 64.7 | 64.0 | 61.3 | 61.0 |
