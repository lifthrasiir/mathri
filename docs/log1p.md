# `mathri_log1p_*`: binary64 `log(1 + x)`

C23 also names it `logp1`: every `mathri_log1p_<a>` is also exported as `mathri_logp1_<a>`, the same program (`Mathri.Emit.Library.aliases`).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#log1p"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1p.ryzen-9700x.svg" alt="log1p on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#log1p"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1p.apple-m4.svg" alt="log1p on Apple M4" width="49%"></a>
</p>

## Axioms

What `_cr` assumes beyond the standard axioms of Lean (see the [README](../README.md#axioms)):

* `log1p`/`logp1`: [`log1p_tmd`](../Mathri/Log1p/F64/CR/TMD.lean#L46), [`log1p_tmd_small`](../Mathri/Log1p/F64/CR/TMD.lean#L59)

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

### The kernel of `cr`, `p0`, `p4`, `p12` and `in`

`log1p`, `log2p1` and `log10p1` share one kernel, that of the fast path of `log_cr`, `log2_cr` and `log10_cr` ([log.md](log.md#the-fast-path-of-cr)) with its tables, on the double-double argument `X + T = 1 + x` (`Mathri/Log1p/F64/DDFn.lean`). For `-1 < x < 2^1019` and `|x|` from `2^-26` (`log1p`, and the middle tiers of all three) or `2^-23` (the others), with no division and no comparison but the domain's:

    X = 1 + x,  T from 2Sum                  X + T = 1 + x exactly, whichever term is larger
    X = 2^k·z,  v = z·R[j] - 1               exact, |v| ≤ 23/4000
    s = k·CH + Lh[j],  lo = k·CL + Ll[j]     s exact
    d1 = d·(1 - v),  d = T·(2^-k·R[j])       log(1 + v + d) = log(1 + v) + d1 + O(d·v²)
    base e:          t = v,        a = lo + d1
    another base:    t = v·C0h,    a = (v·C0h - t) + (v·C0l + (d1·C0h + lo))        C0h + C0l = 1/log b
    h = s + t,  l = v²·Q(v) + (((s - h) + t) + a)                                   Q a quintic

Outside that domain (`Mathri/Log1p/F64/DDTiny.lean`), where a cold call would run lane by lane in the SPMD versions, on half of all binary64 numbers:

* `log1p_cr` returns `x` below `2^-54` (and raises underflow for a subnormal one), `log1p_in` `x` and its neighbour towards `-∞`.
* `log2p1_cr`, `log10p1_cr` and their `in`, for `2^-1018 ≤ |x| < 2^-40` (`Mathri/Log1p/F64/DDTinyFn.lean`): with `x = X·2^-K`, `1 ≤ |X| < 2`, by the word, `h = RN(X·C0h)` and `l = (X·C0h - h) + X·(C0l + x·p0)`, so that nothing overflows or underflows whatever `x`; `h + l` is within `2^-67` of `2^K·log_b(1 + x)`, between 2/5 and 4 (`lpTnHL_spec`, `DDTinyCr.lean`). Then a rounding test with `2^-62·h`, or the neighbour test, and `2^-K` on the results by the word, exact as they are normal (`lpTnCr_spec`, `lpTnIn_spec`). Over the whole domain, `|x|` log-uniform, this makes the four functions 3 to 25 times as fast on x86 as when those inputs ran the integer paths of the older programs.
* `p0` and the middle tiers return `x/log b` (`x`, or `x·C0h`) below `2^-58`, and `x/log b + x²·p0`, `p0` the first coefficient of `Q`, below `2^-30`: with one rounding it is faithful, as a product and a sum within 4 ulp (`lpTinyF_spec`). Without FMA `p0` has no second arm in bases 2 and 10, whose product would round first.
* The SPMD versions of `log1p_cr` and of the tiers with FMA (`Mathri/Log1p/F64/Spmd/`) have no arm for an `x` below `2^-54` (`2^-58` in the tiers): of two lanes one is mostly tiny on inputs of every magnitude, and the branches around the two arms would be mispredicted in most calls. Such a lane passes the test of the fast path, runs it for nothing (`1 + x = 1`, the polynomial is 0) and its `x` is selected at the end (`lpSelSIR`). The functions computed are those of the scalar programs. So do the programs of the directed modes (`Mathri/Log1p/F64/AnyMode/Spmd.lean`): `crAllSFn` of `log1p_cr`, with the tiny result of `crAllFn`, and `lpSFn` of the tiers (`Mathri.AltSplit`).

On the inputs that are left, and where a test below fails, each program calls the one it replaced (the sections `Inst` below), whole, as a cold function. The ends (`Mathri.Log1p.F64.DDSpec`):

* **`cr`**: the rounding test of `log_cr` with a larger constant `cE` (5.125, 7.25, 2.25 in bases e, 2, 10) for the part of the error that `T` adds (`lpCr_spec`).
* **`p0`**: `h + l`, with no test, so no axiom (`lpP0_spec`).
* **`in`**: `lo = h + (l - w)`, `hi = h + (l + w)`, accepted when they are neighbours (`Mathri/F64/NbrS.lean`). `w = 2^i(1 - 2^-10) - cE·2^-53·v²`, `2^i` from the exponent of `h`: near `x = 0` the error in `v²` is not small against the gap of the neighbours, and a constant `w` gives wrong ends there (`lpIn_spec`).
* **`p4`, `p12`** (`Mathri/Log1p/F64/DDMid.lean`): `T = x - (X - 1)`, exact up to `x = 2^51` and nothing against the logarithm beyond (`lpArgQ`); no compensation, `h + (v²·q(v) + l0)` with `h = s + v` or `fma(v, C0h, s)`, `l0 = lo + d` or `fma(d, C0h, lo)`, and `q` a quartic or a cubic (`dmMain_spec`). `h` rounds once, half an ulp; the polynomial's own error is most of the rest.

**Without FMA** (`Mathri/Log1p/F64/NoFma/`) the tables, the polynomial, the domain and the ends are the same:

* `R[j]` has 9 bits, so with `zh` the significand `z` without its low 13 bits, `v = (zh·R[j] - 1) + (z - zh)·R[j]` is exact operation by operation; so is `k·CH + Lh[j]` (`lfRedN_spec`). `d1 = d·(1 - v)` as written: `v·d` as a term could underflow for `x` near `2^1019`.
* In another base, `vh` is `v` without its low 27 bits and `Chh` is `1/log b` cut to 26 bits: `t = vh·Chh` and `(v - vh)·Chh` are exact, and `a = (v - vh)·Chh + (v·C2 + (d1·C0h + lo))`, `C2 = RN(1/log b - Chh)` (`lfDDgN_pre`).
* The other FMAs are products and sums. `v²·Q(v)` rounds once more: `cE` is 5.625, 8.125 and 2.5, and `cr`'s test adds `2^-69·|h|` instead of `2^-70·|h|` (`lfOutN_spec`).
* In bases 2 and 10 the head of the middle tiers is `s + v·C0h`, rounded twice, `v·C0h` up to three times the result: the quartic's tier is `p5` there, not `p4` (`dmMainN_spec`).

The words and their checks are in `Mathri/{Log1p,Log2p1,Log10p1}/F64/DDData.lean`, written by `tools/gen/log/synth_log1p64_mid.py`; `DDProg.lean` of each family joins the domain and the rest.

### `mathri_log1p_p4`, `mathri_log1p_p12`

The middle tiers of the kernel above, with FMA (`P4.Gen.p4`, `P12.Gen.p12`) and without (`P4.NoFma.p4`, `P12.NoFma.p12`), for `2^-26 ≤ |x| < 2^1019`, with the small arms above, and the older `p0` on what is left. In round-to-nearest (the C carries the rounding-mode guard).

### `mathri_log1p_p0` (FMA) and its FMA-free variant

`Mathri.Log1p.F64.P0.Gen.p0` and `P0.NoFma.p0`: `h + l` of the kernel above for `2^-26 ≤ |x| < 2^1019`, with the small arms above. The rest of this section is the program it calls on what is left, `Mathri.Log1p.F64.P0.Inst`, the whole of `p0` before.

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

For `2^-26 ≤ |x|`, `-1 < x < 2^1019`, `mathri_log1p_cr` runs the kernel above with the rounding test, `cE = 5.125` (theorem `Mathri.Log1p.F64.CR.Gen.cr`), and returns `x` below `2^-54`. Where the test fails, and on the other inputs, it calls the program below (work version `mathri_log1p_cr_base2`). Without FMA, `Mathri.Log1p.F64.CR.NoFma.cr` does the same on the kernel without FMA, in front of the FMA-free program below.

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

**Axioms** (`Mathri/Log1p/F64/CR/TMD.lean`), checked by `tools/tmd/tmd_log1p64.c` against CORE-MATH's
`src/binary64/log1p/log1p.wc` (both signs, and the `2^20` words on each side of `±2^-54`, `±2^-26`,
`±1`, `±2^53` and above `-1`):

* `Mathri.TMD.log1p_tmd`: for `|x| ≥ 2^-26`, every real within `2^-118·|log1p x|` of `log1p x`
  rounds to nearest as `log1p x`. The closest input is `0x1.fd15daa6ce332p+732`, at `2^-115.02`
  (8,673,413 inputs checked).
* `Mathri.TMD.log1p_tmd_small`: for `2^-54 ≤ |x| < 2^-26`, the same within `2^-160`. The closest
  is `0x1.8000000000003p-50`, at `2^-153.42` (4,310,022 inputs).

Below `2^-54` no axiom is needed: `|log1p x - x| ≤ x²/2 + … ≤ (3/4)·|x|·2^-54`.

### `mathri_log1p_in` (FMA) and its FMA-free variant

`Mathri.Log1p.F64.IN.Gen.fast` and `IN.NoFma.fast`: the neighbour test on the kernel above for `2^-26 ≤ |x| < 2^1019`, and the ends at `x` below `2^-54`. Where the test fails, and elsewhere, they call the program of the rest of this section, which was the whole of `in` before.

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
in place of midpoints, checked by `tools/tmd/tmd_log1p64.c in` on the same inputs:

* `Mathri.TMD.log1p_in_tmd`: for `|x| ≥ 2^-26`, no binary64 within `2^-119·|log1p x|` of `log1p x`.
  The closest is `0x1.62a88613629b6p+678`, at `2^-118.03` (8,673,413 inputs).
* `Mathri.TMD.log1p_in_tmd_small`: for `2^-54 ≤ |x| < 2^-26`, the same within `2^-155`. The closest
  is `-0x1.7fffffffffffap-49`, at `2^-150.42` (4,310,022 inputs).

## Directed rounding modes

With FMA and `|x| < 2^1000`, `log1p` runs another program in the caller's mode ([`Mathri/Log1p/F64/AnyMode/`](../Mathri/Log1p/F64/AnyMode/), [why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)), shared by the three functions: the kernel that [`log_cr`](log.md#directed-rounding-modes) uses there, on `x` itself below 2<sup>-8</sup> and otherwise on `u = 1 + x` rounded, with `(1 + x - u)/u` added to the low part; `1 + x - u` is computed for `|x| < 1` and for `|x| ≥ 1` and selected, as a branch on it would be mispredicted in half of the calls on ordinary inputs. Below 2<sup>-56</sup> the result of the `pN` comes from `x/ln b` alone. They return a faithful sum: the low part is first moved against the direction of the rounding, by more than its error and less than an ulp, so that one addition ends within an ulp ([`CrBias.lean`](../Mathri/Log/F64/AnyMode/CrBias.lean)). `cr` returns the rounded one if its test decides, for `|x|` from 2<sup>-1021</sup> on ([`CrInst.lean`](../Mathri/Log1p/F64/AnyMode/CrInst.lean)): below 2<sup>-56</sup> and from 2<sup>1000</sup> on it runs the arms of the program without FMA (`Mathri.Log1p.AnyMode.crAllFn`). Fewer than 0.2% of the inputs fail, except near exact results; they, and the subnormal ones, take the end of `mathri_log1p_in` that the mode selects, in round-to-nearest.

Without FMA, outside round-to-nearest, the three functions run in the caller's mode on every `x` ([`Mathri/Log1p/F64/AnyMode/NoFma/`](../Mathri/Log1p/F64/AnyMode/NoFma/)): the FMA-free kernel of [`log`](log.md#directed-rounding-modes) on the same arguments, `p0`'s polynomial below 2<sup>-8</sup>. The `pN` usually return a faithful sum. `cr` first tries its rounding test and `_in` takes its ends from the same `h + l`, with its integer accurate paths where that does not decide.

For `log2p1` and `log10p1`, the `pN` use just the slope for `|x| < 2^-56`
([`Slope.lean`](../Mathri/Log1p/F64/AnyMode/NoFma/Slope.lean)). In this range the nearest binary64
`c` to `1/ln b` gives a product `|x|·c` below the exact magnitude for either sign of nonzero `x`,
by at most one ulp. At `p0`, take the smaller of `|x|·c` and `−(|x|·(−c))` in the caller's
mode, advance one word and restore the sign of `x`. This is faithful even when the product underflows.
The other tiers use `x·c` directly, within two ulps. The two paths preserve signed zeros.


## Theorems

`Mathri.Log1p.F64.P0.Gen.p0` and `P0.NoFma.p0`: `Log1pSpec64 fn.run 0`, with no axiom; so are their slow paths `P0.Inst.log1p_p0` and `log1p_p0NoFma`.

`Mathri.Log1p.F64.P4.Gen.p4`, `P4.NoFma.p4`: `Log1pSpec64 fn.run 4`; `P12.Gen.p12`, `P12.NoFma.p12`: `Log1pSpec64 fn.run 12`; no axiom.

`Mathri.Log1p.F64.P28.Gen.log1p_p28` and `log1p_p28NoFma`: `Log1pSpec64 fn.run 28`, with no axiom.

`Mathri.Log1p.F64.CR.Gen.cr`, `CR.NoFma.cr`, and their slow paths `CR.Inst.log1p_cr` and
`log1p_crNoFma`: `Log1pSpec64CR fn.run` (`log1pCRFn_spec`), under `Mathri.TMD.log1p_tmd` and `Mathri.TMD.log1p_tmd_small`.

`Mathri.Log1p.F64.IN.Gen.fast`, `IN.NoFma.fast`, and their slow paths `IN.Inst.log1p_in` and
`log1p_inNoFma`: `Log1pSpec64In fn.run` (`log1pInFn_spec`),
under `Mathri.TMD.log1p_in_tmd` and `Mathri.TMD.log1p_in_tmd_small`.

## Not done

* A fast path for `2^-54 ≤ |x| < 2^-26`: these inputs always run the series path.

## Tests

The programs on the kernel of `cr` (`cr`, `p0`, `p4`, `p12`, `in`) were tested on x86-64, through the printed C, against MPFR: 9.4 million inputs in the domain with FMA and as many without, over `[0, π/2]`, `(-1, 0)`, near `-1`, `±2^-32 … 2^57`, any word, the boundaries of the cells, the ends of the branches (from `2^-1023` to `2^1023`), tiny inputs and `2^k - 1`, `10^k - 1` with their neighbours. No wrong result of `cr`, no wrong end of `in`, no lane of x2, x4 or x8 different from the scalar function, and `p0`, the middle tiers and `in` equal in RD, RU and RZ to RN (one input in 64). The scalar functions raise invalid, divide-by-zero, overflow and underflow on the same inputs as the programs they replace, on every input of the test. The largest errors seen are 4.55 ulp for the quartic and 964 for the cubic. `cr` was tested in RD, RU and RZ on the same inputs (the directed modes run `in`), the lanes of its SPMD versions too: no wrong result, and the flags of the older program.

The other tests were run in `~/scratch/c23/log1p`, through the printed C (`Mathri.Emit`), FMA and FMA-free builds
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
| Apple `log1p` | 4.4 | 21.2 |
| `mathri_log_cr` | 7.6 | 33.9 |
| `mathri_log_p0` | 3.9 | 21.7 |
| Apple `log` | 3.4 | 17.8 |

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
| Apple `log1p` | 2.9 | 13.7 | 2.7 | 13.2 |

`log1p_in` (no guard), `~/scratch/c23/log1p/in64/bench.c`, same inputs and method as `log1p_cr`;
on `U` 0.28% of the inputs take an accurate path:

| function | U throughput | U latency | W throughput | W latency |
|---|---|---|---|---|
| `log1p_in` (FMA) | 7.6 | 34.7 | 10.7 | 37.1 |
| `log1p_in` (FMA-free) | 10.3 | 37.4 | 13.7 | 39.8 |
| CORE-MATH `cr_log1p` in RD, then RU (with the three `fesetround`) | 64.7 | 64.0 | 61.3 | 61.0 |
