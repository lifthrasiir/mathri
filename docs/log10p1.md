# `mathri_log10p1_*`: binary64 `log10(1 + x)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md) on `|x|` for the `|x| ≤ π/2` inputs of the other functions, latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `log10p1` | 102 / 27.4 | 102 / 27.2 | 102 / 27.3 | 102 / 27.3 |
| `mathri_log10p1_cr` | 83.7 / 21.7<br>(106 / 37.2) | 211 / 213<br>(233 / 237) | 212 / 214<br>(234 / 240) | 212 / 215<br>(233 / 236) |
| `mathri_log10p1_cr_x2` | 97.1 / 21.7<br>(110 / 29.3) | 204 / 104<br>(221 / 112) | 204 / 104<br>(221 / 112) | 206 / 103<br>(222 / 112) |
| `mathri_log10p1_cr_x4` | 133 / 20.0<br>(160 / 27.4) | 253 / 60.9<br>(272 / 65.2) | 254 / 61.1<br>(273 / 65.7) | 264 / 63.5<br>(283 / 68.0) |
| `mathri_log10p1_cr_x8` | 208 / 20.2<br>(258 / 26.8) | 325 / 39.5<br>(393 / 48.1) | 327 / 39.7<br>(395 / 48.0) | 341 / 40.0<br>(406 / 48.4) |
| `mathri_log10p1_p0` | 70.8 / 13.5<br>(101 / 32.8) | 149 / 151<br>(179 / 182) | 149 / 151<br>(179 / 182) | 149 / 152<br>(179 / 181) |
| `mathri_log10p1_p0_x2` | 72.6 / 12.1<br>(95.7 / 21.7) | 158 / 80.2<br>(181 / 91.3) | 154 / 79.8<br>(180 / 91.5) | 154 / 79.3<br>(178 / 91.8) |
| `mathri_log10p1_p0_x4` | 96.8 / 12.6<br>(129 / 20.4) | 188 / 45.0<br>(221 / 53.4) | 188 / 44.9<br>(223 / 53.8) | 188 / 44.9<br>(224 / 53.9) |
| `mathri_log10p1_p0_x8` | 126 / 11.6<br>(197 / 19.9) | 224 / 26.9<br>(303 / 37.0) | 225 / 27.0<br>(304 / 36.9) | 225 / 27.0<br>(304 / 36.9) |
| `mathri_log10p1_in` | 117 / 26.1<br>(138 / 40.3) | 196 / 199<br>(218 / 220) | 196 / 198<br>(218 / 222) | 196 / 199<br>(218 / 221) |
| `mathri_log10p1_in_x2` | 112 / 24.8<br>(124 / 33.7) | 202 / 103<br>(218 / 112) | 202 / 103<br>(218 / 112) | 202 / 102<br>(218 / 111) |
| `mathri_log10p1_in_x4` | 147 / 23.0<br>(168 / 30.6) | 229 / 56.8<br>(252 / 62.4) | 229 / 56.8<br>(251 / 62.5) | 229 / 56.8<br>(252 / 62.8) |
| `mathri_log10p1_in_x8` | 206 / 21.8<br>(255 / 30.4) | 304 / 37.8<br>(373 / 46.9) | 304 / 37.8<br>(372 / 46.9) | 305 / 37.8<br>(373 / 46.9) |

## Programs

### The kernel of `cr`, `p0`, `p4` (`p5`), `p12` and `in`

`mathri_log10p1_cr`, `_p0` and `_in` for `2^-23 ≤ |x| < 2^1019`, `x > -1`, and `_p4`, `_p12` from `2^-26` on, run the kernel described in [log1p.md](log1p.md#the-kernel-of-cr-p0-p4-p12-and-in), on the tables of the fast path of `log10_cr`. Where a test fails, and on the other inputs, but for the arms for tiny inputs described there, they call the older programs of the sections below (`…Inst`), whole, as cold functions; the middle tiers call the older `p0`.

| | with FMA | without FMA | |
|---|---|---|---|
| `mathri_log10p1_cr` | `Mathri.Log10p1.F64.CR.Gen.cr` | `Mathri.Log10p1.F64.CR.NoFma.cr` | `Log10p1Spec64CR`, under the axiom of the slow path |
| `mathri_log10p1_p0` | `Mathri.Log10p1.F64.P0.Gen.p0` | `Mathri.Log10p1.F64.P0.NoFma.p0` | `Log10p1Spec64 … 0`, no axiom |
| `mathri_log10p1_p4` | `Mathri.Log10p1.F64.P4.Gen.p4` | — | `Log10p1Spec64 … 4`, no axiom |
| `mathri_log10p1_p5` | (work version, below) | `Mathri.Log10p1.F64.P5.NoFma.p5` | `Log10p1Spec64 … 5`, no axiom |
| `mathri_log10p1_p12` | `Mathri.Log10p1.F64.P12.Gen.p12` | `Mathri.Log10p1.F64.P12.NoFma.p12` | `Log10p1Spec64 … 12`, no axiom |
| `mathri_log10p1_in` | `Mathri.Log10p1.F64.IN.Gen.fast` | `Mathri.Log10p1.F64.IN.NoFma.fast` | `Log10p1Spec64In`, under the axiom of the slow path |

The program of `cr` with FMA before this kernel is the work version `mathri_log10p1_cr_base2`.

The programs on the kernel of `cr` (`cr`, `p0`, `p4` or `p5`, `p12`, `in`) were tested on x86-64, through the printed C, against MPFR: 9.4 million inputs in the domain with FMA and as many without, over `[0, π/2]`, `(-1, 0)`, near `-1`, `±2^-32 … 2^57`, any word, the boundaries of the cells, the ends of the branches (from `2^-1023` to `2^1023`), tiny inputs and `2^k - 1`, `10^k - 1` with their neighbours. No wrong result of `cr`, no wrong end of `in`, no lane of x2, x4 or x8 different from the scalar function, and `p0`, the middle tiers and `in` equal in RD, RU and RZ to RN (one input in 64). The scalar functions raise invalid, divide-by-zero, overflow and underflow on the same inputs as the programs they replace, on every input of the test. The largest errors seen are 4.73 ulp for the quartic and 838 for the cubic. `cr` was tested in RD, RU and RZ on the same inputs (the directed modes run `in`), the lanes of its SPMD versions too: no wrong result, and the flags of the older program.

### The slow paths of `p0` and `cr`

`Mathri/Log10p1/F64/Fn.lean`, two double-double evaluations `rh + tl ≈ F = log10(1 + x)`, with FMA
or without (`nf`, Dekker's products in place of the FMAs):

* `smallT` (`|x| < 2^-30`), the series to degree 3:

      rh = x·C1h,  tl = fms(x, C1h, rh) + x·(C1l + x·(C2 + x·C3))

  with `C1h + C1l ≈ 1/ln 10` (to 2<sup>-110</sup>), `C2 ≈ -1/(2 ln 10)`, `C3 ≈ 1/(3 ln 10)`.
* `mainT`: `X + T = 1 + x` exactly (`log1p`'s `log1pT`: Fast2Sum below 2<sup>53</sup>, `(x, 1)`
  above), `c = RN(T/X) ≈ log(1 + T/X)`, the kernel of the binary64 `log2`, `h + l ≈ log2 X`
  ([log2.md](log2.md), `Mathri.Log2.l64KerN`), then the product by `LH + LL ≈ log10 2`:

      rh = h·LH,  tl = fma(l, LH, ((fms(h, LH, rh) + h·LL) + c·C1h))

**`mathri_log10p1_p0`** (`Mathri.Log10p1.F64.P0.Inst`, the slow path of the program above) returns `x·C1h` below 2<sup>-60</sup>, `RN(rh + tl)` of `smallT` below
2<sup>-30</sup>, of `mainT` above. It runs behind the rounding-mode guard (round-to-nearest only),
and has two programs: without FMA (`log10p1_p0NoFma`), the IR above on `nf`; with FMA
(`Mathri.Log10p1.F64.P0.Inst.log10p1_p0`, `p0P` in `Mathri/Log10p1/F64/P0/Fn.lean`), `mainP` in
place of `mainT`: the same steps on the kernel of `log2_p0` ([log2.md](log2.md),
`Mathri.Log2.l64pKer`, within `(1.1·2^-55 + 2^-80)·|log2 X|`, a degree-7 polynomial and no
double-double steps), about 15 cycles shorter. Special values on the words: `±0 → ±0` (`x·C1h`),
`+∞ → +∞`, `-1 → -∞`, below `-1`, `-∞` and NaNs → NaN; the flags are unspecified.

**`mathri_log10p1_p28`** (`Mathri/Log10p1/F64/PnFn.lean`, FMA and FMA-free): `log1p_p28`'s program
([log1p.md](log1p.md), `Mathri.Log1p.F64.PnFn`) times `C = RN(1/ln 10)`:

    2^-20 ≤ |x| < 2^1022, x > -1 (one test):  RN(K(RN(1 + x))·C)    K: the fast path of log_p26
    otherwise:                                mathri_log10p1_p0

`RN(1 + x)` is within `2^-52·(1 + x)`, which moves `log` by at most `2^-51` against
`|log(1 + x)| ≥ 2^-21`, and `K` is within `2^26·ulp ≤ 2^-26` relatively: `K` is within
`1.07·2^-26·|log(1 + x)|`; the product by `C` (`|C - 1/ln 10| ≤ 2^-56`) and its rounding keep the
whole below `1.08·2^-26·|F| ≤ 2^-25·|F| ≤ 2^28·ulp(F)` (`l10p1_64_fast`,
`Mathri/Log10p1/F64/PnSpec.lean`). Without FMA, the FMA-free fast path of `log_p26` and the
FMA-free `p0`. It runs behind the rounding-mode guard, as `p0`. Theorems
`Mathri.Log10p1.F64.P28.Gen.p28`, `p28NoFma`: `Log10p1Spec64 fn.run 28`, with no axiom.

**`mathri_log10p1_p5`** (`Mathri/Log10p1/F64/P5/Fn.lean`; with FMA a work version now, as `p4` is faster and closer; the FMA-free one is no longer printed, `P5.NoFma.p5` above replaces it): on the same inputs as
`p28`, `1 + x` kept whole as `X + T` (`log1pT`, as in `p0`), the fast path of `log_p3`
([log.md](log.md), within 2<sup>3</sup> ulp) on `X`, and `T/X` for `log(1 + T/X)`:

    2^-20 ≤ |x| < 2^1022, x > -1:  X + T = 1 + x,  RN(RN(K(X) + RN(T/X))·C)
    otherwise:                     mathri_log10p1_p0

The division runs beside the kernel. Error (`l10p1m64_fast`, `Mathri/Log10p1/F64/P5/Spec.lean`):
`log(1 + x) = log X + log(1 + T/X)` exactly; the kernel is within 2<sup>-49</sup>·|log X|,
`RN(T/X)` within 2<sup>-102</sup> of `log(1 + T/X)`, the sum adds 2<sup>-52</sup>·|Y|, and the
product by `C` and its rounding keep the whole within 1.2·2<sup>-49</sup>·|F| ≤ 2<sup>5</sup>·ulp(F).
Without FMA, the FMA-free fast path of `log_p3` and the FMA-free `p0`. Behind the rounding-mode
guard, as `p0`. Theorems `Mathri.Log10p1.F64.P5.Gen.p5`, `p5NoFma`: `Log10p1Spec64 fn.run 5`, with
no axiom. (`2^4` is out of reach: the kernel alone is `8·ulp(log X)`, up to `2^-49` relatively.)

## Error

* Below 2<sup>-60</sup>, `x·C1h` is within 2<sup>-56</sup>·|x| of `F`, below 2<sup>-54</sup>·|F|
  (`tiny_ok`).
* `smallT` is within 2<sup>-80</sup>·|F| (`smallT_spec`, `Mathri/Log10p1/F64/Small.lean`).
* `mainT` is within 80·2<sup>-69</sup>·|F|, and `|tl| ≤ 2^-11·|F|` (`mainT_spec`,
  `Mathri/Log10p1/F64/Main.lean`; the real sum `main_real` in `Err.lean`): the kernel's
  37·2<sup>-69</sup>·|log2 X| times `log10 2`, the roundings of `l·LH` and of the tail's sum
  (16·2<sup>-69</sup>·|F| each, as `|log2 X| ≤ 3.33·|F|` for `|x| ≥ 2^-30`), `l·(LH - log10 2)`;
  `c` against `log(1 + T/X)` and the other roundings stay below 2<sup>-102</sup>, against
  `|F| ≥ 2^-32`.

* `mainP` is within 2<sup>-54</sup>·|F| (`mainP_spec`, `Mathri/Log10p1/F64/P0/Main.lean`; the real
  sum `main_realP` in `P0/Err.lean`): the kernel's 9·2<sup>-58</sup>·|log2 X|, with `|l|` up to
  2<sup>-7</sup>·|log2 X|, and the same roundings.

Each is faithful by `Mathri.F64.faithful` (`ulp F ≥ 2^-53·|F|`), with no axiom: `p0F_faithful` in
`Mathri/Log10p1/F64/P0/Spec.lean` for the FMA-free program, `p0P_faithful` in `P0/Main.lean` for
the one with FMA.

## Hard-to-round cases

`tools/tmd_log10p1.c` recomputes with MPFR (400 bits) every input of CORE-MATH's
`src/binary64/log10p1/log10p1.wc` and its two neighbours, and the 2<sup>17</sup> inputs around `0`,
`-1/2`, `±2^-1022`, `±2^-60`, `±2^-53`, `±2^-30`, `±2^-26`, `±1`, `2^53`, and the 2<sup>13</sup>
around every `10^k - 1` (`k ≤ 22`): 7,992,151 inputs. Relative distances to the nearest midpoint
(round-to-nearest) and binary64 number (directed modes):

| region | closest to a midpoint | closest to a binary64 number |
| --- | --- | --- |
| `|x| < 2^-60` | `0x1.c88f431871012p-88`, 2<sup>-113.03</sup> | `0x1.4344cce37e791p-103`, 2<sup>-111.96</sup> |
| `2^-60 ≤ |x| < 2^-26` | `0x1.8f2da848b6c4p-46`, 2<sup>-111.57</sup> | `0x1.d6daed91d1de7p-30`, 2<sup>-112.47</sup> |
| `2^-26 ≤ x < 2^53` | `0x1.235004c62d5b6p+30`, 2<sup>-111.74</sup> | `0x1.be41d8fa665fap+4`, 2<sup>-120.20</sup> |
| `-1 < x ≤ -2^-26` | `-0x1.982a692412b99p-19`, 2<sup>-109.39</sup> | `-0x1.6c13e386e97bp-1`, 2<sup>-118.76</sup> |
| `x ≥ 2^53` | `0x1.e12d66744ff81p+429`, 2<sup>-121.78</sup> | `0x1.d01b2ef68a124p+763`, 2<sup>-115.26</sup> |

The one input past 2<sup>-118</sup> in round-to-nearest, `0x1.e12d66744ff81p+429`, is `log10`'s
hard case (`log10(1 + x)` and `log10 x` differ by 2<sup>-437</sup>·|F|). The exact cases
`x = 10^k - 1`, `k = 1 … 15`, are left out.

### `mathri_log10p1_cr` (FMA) and its FMA-free variant

The slow path of the programs above, the whole of `cr` before.

`Mathri.Log10p1.F64.CR.Inst` (the files `Mathri/Log10p1/F64/CR/`), in round-to-nearest. On the
word `ux` of `x` and `ax`, that of `|x|`:

    |x| < 2^-53:      ±0 → x;  |x| < 3·2^-1022: log10p1_accurate_sub;  else log10p1_accurate_tiny
                      (underflow flag on the result, or on x when the result is ±0)
    x = 10^k - 1:     k, exactly (k = 1 … 15, `Pow.lean`: a 64-entry table on the exponent)
    x ≥ 2^1020:       log10p1_accurate (the fast path's T/X would underflow)
    otherwise:        Ziv's test on p0's rh + tl, margin 2^-62·rh (`zivEnds`)
        ends equal → it;  else |x| < 2^-26: log10p1_accurate_small;
                       x > 0: log10p1_accurate;  x < 0: log10p1_accurate_neg
    +∞: +∞;  -1: -∞ (divide-by-zero);  x < -1, -∞: NaN (invalid);  NaN: NaN

* **Fast path** (`Fn.lean`, `Ziv.lean`): `p0`'s `smallT`/`mainT`, within 80·2<sup>-69</sup>·|F|;
  the ends `RN(rh + (tl ∓ rh·2^-62))` (`l1pZiv`). With FMA or without, only `rh + tl` changes.
* **Accurate paths, `|x| ≥ 2^-26`** (`Acc.lean`, `AccSpec.lean`, `LinAcc.lean`): `log1p_cr`'s
  (`Mathri.Log1p.lpAcc`, `lpNAcc`) with `⌊log10 2·2^256⌋` in place of `⌊log 2·2^256⌋`.
* **`2^-53 ≤ |x| < 2^-26`** (`Small.lean`, `LinSmall.lean`): `log1p_cr`'s integer series `N`
  (`lpSN`, within 2<sup>-161</sup>), times `⌊2^256/ln 10⌋/2^256` (`Consts.lean`), output by
  `c64Bits`: within 2<sup>-160</sup>·|F| (`lgpSN_err`).
* **`|x| < 2^-53`** (`Tiny.lean`, `TinySub.lean`, `TinyNorm.lean`, `LinTiny.lean`), where
  `F = x/ln 10 - x²/(2 ln 10) + …` and `|F - x/ln 10| ≤ 2^-53·|F|`:
  - `|x| < 3·2^-1022` (`log10p1_accurate_sub`): `x = n·2^-1074`, `n < 2^54`; the result is
    `RN(n·C/2^128)` on the subnormal grid with `C ≈ 2^128/ln 10 - 1.12` (`iC128s`), the bias
    keeping `n·C/2^128` strictly between `F/2^-1074` and its neighbours' midpoints
    (`lgpTSub_spec`, by `rn_of_halfUp`). No axiom: `|F - x/ln 10|` is below `2^-1074·2^-50`.
  - else (`log10p1_accurate_tiny`): with `|x| = M·2^(E-1075)` and `u = M·2^(E-899)` (`0` for
    `E < 899`), `N = P - σ·P·u/2^177 + P·u²·⌊2^128/3⌋/2^480`, `P = M·⌊2^130/ln 10⌋` (`lgpTN`):
    the series to `x³`, scaled into `[2^180, 2^185)` and within 2<sup>60</sup> of the exact value
    (`lgpT_err`), then `c64Bits` and the exponent `E - 981` added back (`lgpTNorm_spec`): within
    2<sup>-118</sup>·|F|.

The five accurate paths are straight-line word programs printed as cold C functions
(`log10p1_accurate`, `_neg`, `_small`, `_sub`, `_tiny`), shared by both variants.

**Axiom** (`Mathri/Log10p1/F64/CR/TMD.lean`): `Mathri.TMD.log10p1_tmd`. For every finite `x > -1`
but `log10p1HardX = 0x1.e12d66744ff81p+429`, every real within `2^-118·|F|` of `F` rounds to nearest
as `F`; `F(log10p1HardX)` rounds to `log10p1HardY = 0x1.02d4f53729e45p+7`. One axiom covers the
whole domain, subnormal results included (the series and tiny paths meet `2^-118` as well). The
hard input is `log10`'s; `log10p1_accurate` returns `log10p1HardY` on its word (`Acc.lean`,
`LinAcc.lean`), the proof taking its rounding from the axiom.
`tools/tmd_log10p1.c` checks the statement on its inputs (below) and prints `OK`.

**Theorem**: `Mathri.Log10p1.F64.CR.Inst.log10p1_cr` and `log10p1_crNoFma`:
`Log10p1Spec64CR fn.run` (`crFn_spec`), `#print axioms`: `propext`, `Classical.choice`,
`Quot.sound`, `Mathri.TMD.log10p1_tmd`.

**Flags**: inexact unless exact (`0`, `10^k - 1`, `+∞`); underflow for results below 2<sup>-1022</sup>
and for the subnormal inputs whose result rounds to `±0`; divide-by-zero at `-1`; invalid below.
CORE-MATH's `cr_log10p1` (`-frounding-math`) raises a spurious underflow above `2^1022` and on some
inputs below `2^-500`; MPFR decides (`mathri` agrees with MPFR on every tested input).

### `mathri_log10p1_in` (FMA) and its FMA-free variant

The slow path of the programs above, the whole of `in` before.

The interval version behind the directed modes of `mathri_log10p1_cr` (`MATHRI_RM_DIR` picks an
end): `Mathri.Log10p1.F64.IN.Inst.log10p1_in` and `log10p1_inNoFma` (the files
`Mathri/Log10p1/F64/IN/`), called in round-to-nearest. It returns `[lo, hi]` with `lo = hi = F` when
`F` is a binary64 number, else the two binary64 neighbours of `F` (`EnclX`):

    |x| < 2^-53:      ±0 → [x, x];  |x| < 3·2^-1022: log10p1_accurate_sub_in;
                      else log10p1_accurate_tiny_in (truncated z, then endsS(z))
    x = 10^k - 1:     [k, k] (the table of `cr`)
    otherwise:        z = zStep(rh, tl) on `cr`'s fast path (`sin_in`'s last step, margin
                      2^-62·|rh|: RN(rh + (tl ∓ rh·2^-62)) truncated, or ∞ when the two disagree);
                      not finite → |x| < 2^-26: log10p1_accurate_small_in;
                      x > 0: log10p1_accurate_in;  x < 0: log10p1_accurate_neg_in
                      then [lo, hi] = endsS(z)  (z and its successor away from zero, ordered)
    +∞: [+∞, +∞];  -1: [-∞, -∞];  x < -1, -∞, NaN: [NaN, NaN]

* **Fast path** (`Fn.lean`): `cr`'s `rh + tl` (`crT_spec`, within 80·2<sup>-69</sup>·|F|) into
  `Mathri.Sin.zStep` (`zStep_ok`, `Mathri/Sin/F64/IN/Near.lean`): a truncation `z` of `F` with
  `F` not a binary64 number (`TruncOK`), or a non-finite `z`. No `x ≥ 2^1020` branch: the fast path
  is not finite there and the accurate path runs.
* **Accurate paths** (`Acc.lean`, `LinAcc.lean`, `LinTiny.lean`, `ZOut.lean`): `cr`'s, with
  their integer results output by truncation (`log2p1`'s `l64OutTZ`/`c64BitsZ`) in place of
  rounding to nearest. `log10p1_accurate_in` returns `log10p1InHardLo` on `log10p1InHardX`.
  `log10p1_accurate_tiny_in` adds `E - 981` to the exponent of the truncated `N` (`tnZ_truncOK`).
  `log10p1_accurate_sub_in` gives `⌊n·C/2^128⌋` (no `+2^127`), whose distance to `F/2^-1074`
  stays inside `(0, 1)` (`lgpTS_near`); `endsSF` of that word on the subnormal grid encloses `F`
  (`lgpSubIn_encl`, `enclX_grid`). Their errors are those of `cr` (`lgpT_err`, `lgpSN_err`,
  `lgp_F`, `lgpTN_near`), against the margin `2^-119` of the axiom.

The five accurate paths and the step are printed as functions (`log10p1_accurate_in`, `_neg_in`,
`_small_in`, `_tiny_in`, `_sub_in`; `log10p1_in_step`), shared by both variants.

**Axiom** (`Mathri/Log10p1/F64/IN/TMD.lean`): `Mathri.TMD.log10p1_in_tmd`. For every finite `x > -1`,
`x ≠ 0`, but the exact `10^k - 1` (`log10p1Exact`, `k = 1 … 15`) and
`log10p1InHardX = 0x1.be41d8fa665fap+4`, every binary64 number is farther than `2^-119·|F|` from `F`;
and `log10p1InHardLo < F(log10p1InHardX) < log10p1InHardHi`, the two neighbours
(`0x1.75f49c6ad3badp+0`, `…baep+0`). `tools/tmd_log10p1.c in` checks this statement, both signs,
on the inputs of the `cr` audit (8,675,959 with the neighbours and the region around the hard
inputs) and prints `OK`: the closest are `0x1.e39c8e5d7099p+0` (2<sup>-118.53</sup>) and
`-0x1.6c13e386e97bp-1` (2<sup>-118.76</sup>); the exception lies at 2<sup>-120.20</sup>;
`x ≥ 2^53`: 2<sup>-115.26</sup>. The tiny and subnormal paths need no axiom (the gap is
`2^-50·ulp` or more), nor do the exact cases.

**Theorem**: `log10p1_in`, `log10p1_inNoFma`: `Log10p1Spec64In fn.run` (`log10p1InFn_spec`,
`Mathri/Log10p1/F64/IN/Spec.lean`), `#print axioms`: `propext`, `Classical.choice`, `Quot.sound`,
`Mathri.TMD.log10p1_in_tmd`.

**Flags**: as `log1p_in`, invalid below `-1` and divide-by-zero at `-1`; the `MATHRI_RM_DIR`
wrapper drops the flags of `_in`.

## Tests of `in`

Run in `~/scratch/c23/log10p1/in64`, through the printed C, FMA and FMA-free builds, called in
round-to-nearest; `lo` against CORE-MATH's `cr_log10p1` in `FE_DOWNWARD`, `hi` in `FE_UPWARD`, the
end `MATHRI_RM_DIR` picks for round-toward-zero in `FE_TOWARDZERO` (MPFR on disagreement):

* every input of `log10p1.wc` with both signs, the ends of every branch (`±0`, `3·2^-1022`,
  `2^-53`, `2^-26`, `2^1020`, `±1`, …) with 64 neighbours on each side, the 15 exact cases and
  their neighbours, the exception, and 10<sup>8</sup> random inputs (as for `cr`, plus below
  `3·2^-1022`), 102,563,556 in all: no wrong end in either program, and the CORE-MATH and MPFR
  references agree;
* the x2, x4 and x8 SPMD versions against the scalar one: no mismatch;
* the five accurate paths called directly against CORE-MATH in round-toward-zero, 2·10<sup>6</sup>
  random inputs each and every power of two with its neighbours: no error.

Rough, Apple M4, called in round-to-nearest, ns per call (throughput, latency; twice, the same):

| ns per call (thr, lat) | U | W |
| --- | --- | --- |
| `log10p1_in` | 7.6, 34.9 | 7.6, 34.7 |
| FMA-free | 10.5, 36.4 | 10.3, 36.1 |
| CORE-MATH `cr_log10p1` in RD then RU | 80.3, 80.1 | 78.6, 78.9 |

(`U`, `W` as for `cr`.)

## Tests of `cr`

Run in `~/scratch/c23/log10p1/cr64`, through the printed C, FMA and FMA-free builds
(`-DMATHRI_NO_FMA`), in round-to-nearest, against CORE-MATH's `cr_log10p1` (MPFR on disagreement):

* every input of `log10p1.wc` with both signs (2,553,754), and 10<sup>8</sup> random inputs (any
  word, subnormals, tiny, around `2^-53`, `2^-30`, `2^-26`, near `-1`, around every `10^k - 1`,
  up to `DBL_MAX`): no wrong result in either program;
* the scalar function against the x2, x4 and x8 SPMD versions: no mismatch;
* the flags (invalid, divide-by-zero, underflow, inexact) against CORE-MATH, MPFR deciding
  CORE-MATH's spurious ones: no error.

## Rough timings on other inputs

Rough, Apple M4, `x` uniform in `[-0.75, 4)`, guard dropped, ns per call (throughput, latency):
`log10p1_p0` 5.6, 26.9; FMA-free 9.0, 28.8; CORE-MATH `cr_log10p1` 4.9, 23.0; libm `log10(1 + x)`
2.2, 12.7. `p0` pays for `log2`'s accurate kernel (2<sup>-69</sup>) and the division `T/X`.

`cr`, in a second run on a busier machine (every program twice, the minimum; both runs within 8%),
on `U`: uniform in `[-0.75, 4)`, `W`: `|x|` log-uniform in `[2^-30, 2^60]`, `S`: `|x|`
log-uniform in `[2^-60, 2^-30]`:

| ns per call (thr, lat) | U | W | S |
| --- | --- | --- | --- |
| `log10p1_cr` | 9.0, 35.9 | 8.5, 35.6 | 14.9, 23.7 |
| FMA-free | 13.4, 38.3 | 12.9, 37.8 | 15.1, 27.1 |
| `log10p1_p0` | 7.1, 33.9 | 7.1, 33.9 | 1.2, 7.3 |
| CORE-MATH `cr_log10p1` | 6.1, 30.3 | 5.9, 28.1 | 4.6, 20.8 |

Ziv's test and the table of `10^k - 1` add about 2 ns to `p0`. On `S`, the quarter of the inputs
below `2^-53` ran the integer tiny path every time; the arm for tiny inputs of the kernel of `cr` ([log1p.md](log1p.md#the-kernel-of-cr-p0-p4-p12-and-in)) has replaced it for most of them.

## Merge candidates

From `in`: `enclX_grid` and `endsSF_sub` (`IN/Acc.lean`: the ends on the subnormal grid), `ow_sub'`
(`IN/LinTiny.lean`), `ZOut.lean` (`log2p1`'s truncating output, other bounds), and `cr`'s pieces
made public for it (`gLgpAccT`, `gLgpSN`, `gLgpTNN`, `lgpTN_near`, `lgpTS_near`). The pattern
`hard_trunc` (an exception's truncation from the axiom's second conjunct) recurs in every `_in`.

Copied, not imported, to keep `Mathri/Log1p` and the uncommitted `Log2p1` untouched:
`LinAcc.lean` and `gLgpS`'s first half (`Mathri.Log1p`'s `LinAcc`, `gLpS`), `lpSN_err'`
(`Small.lean`, private), `c64BitsSh981_spec` (`TinyNorm.lean`, `log2p1`'s `c64BitsSh_spec` at
another shift). The helpers `lgp_sgn`, `lgp_roundAt_sgn`, `nat_div_near`, `sgn_shl`, `two_limbs`
and `lin_eval` are generic and could move to `Mathri.F64`.
