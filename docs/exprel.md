# `mathri_exprel_*`, `mathri_log1mexp_*`, `mathri_sqrt1pm1_*`, `mathri_exprelf_*`, `mathri_log1mexpf_*`, `mathri_log1pmxf_*`, `mathri_sqrt1pm1f_*`

    exprel(x)   = (e^x - 1)/x      ±0 → 1, +∞ → +∞, -∞ → +0; x > 0x1.750868p+6 (binary64: 0x1.662dae9df3736p+9) → +∞ (overflow)
    log1mexp(x) = log(1 - e^x)     x < 0; ±0 → -∞ (division by zero), -∞ → -0, x > 0 → NaN (invalid)
    log1pmx(x)  = log(1 + x) - x   x > -1; ±0 → +0, -1 → -∞ (division by zero), +∞ → -∞, x < -1 → NaN (invalid)
    sqrt1pm1(x) = √(1 + x) - 1     x ≥ -1; ±0 → ±0, +∞ → +∞, x < -1 → NaN (invalid)

NaN gives NaN. ISO C has none of the four. They are stated in `Mathri/Special/Exprel/Real.lean`, their promises in `Mathri/Special/Exprel/Promise.lean`.

`_p0` in binary32: within one ulp with no axiom. `log1pmxf` runs one program in every mode, in binary64 in the caller's mode: with FMA one of its own ([below](#log1pmxf-with-fma)), without it one whose result is rounded to nearest on its words. Outside round-to-nearest, `exprelf` and `sqrt1pm1f` run such programs too (`mathri_<f>_p0_any`); `log1mexpf_in`, and `log1mexpf_cr` by its ends, try a shorter program [without a change of mode](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan): `log(1 + e^x/(e^x - 1))` with its sign changed, for `-82 < x < 0` (`Mathri/Special/Exprel/F32/IN/AnyMode.lean`). `log1mexpf` also has `_cr`, correctly rounded in every mode, and `_in`, on the axiom `Mathri.TMD.log1mexpf_cell`. The others have neither: no search of their hardest cases was made. `sqrt1pm1` is exact at thousands of inputs (`x = k² - 1` and more), and `exprel`, `log1pmx` and `sqrt1pm1` lie next to points of the grid near `0`, so a search would need a treatment of its own for each.

In binary64, in round-to-nearest, with no axiom: `sqrt1pm1` from `_p2` on (within 2<sup>2</sup> ulp), `exprel` and `log1mexp` from `_p3` on (within 2<sup>3</sup> ulp). Outside round-to-nearest, `sqrt1pm1` `_p2` runs a program of the caller's mode, within 4 ulp, and so does `log1mexp` `_p3`, within 2<sup>3</sup> ulp: the steps of its program of round-to-nearest with `exp`, `expm1`, `log` and `log1p` of that mode (`Mathri/Special/Exprel/F64/AnyMode/`). The binary64 `log1pmx` has a page of its own, [`log1pmx.md`](log1pmx.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#exprel"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/exprel.ryzen-9700x.svg" alt="exprel on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#exprel"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/exprel.apple-m4.svg" alt="exprel on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#exprelf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/exprelf.ryzen-9700x.svg" alt="exprelf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#exprelf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/exprelf.apple-m4.svg" alt="exprelf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#log1mexp"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1mexp.ryzen-9700x.svg" alt="log1mexp on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#log1mexp"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1mexp.apple-m4.svg" alt="log1mexp on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#log1mexpf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1mexpf.ryzen-9700x.svg" alt="log1mexpf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#log1mexpf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1mexpf.apple-m4.svg" alt="log1mexpf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#log1pmxf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1pmxf.ryzen-9700x.svg" alt="log1pmxf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#log1pmxf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1pmxf.apple-m4.svg" alt="log1pmxf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sqrt1pm1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sqrt1pm1.ryzen-9700x.svg" alt="sqrt1pm1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sqrt1pm1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sqrt1pm1.apple-m4.svg" alt="sqrt1pm1 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sqrt1pm1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sqrt1pm1f.ryzen-9700x.svg" alt="sqrt1pm1f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sqrt1pm1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sqrt1pm1f.apple-m4.svg" alt="sqrt1pm1f on Apple M4" width="49%"></a>
</p>

## Programs

### binary32

`Mathri/Special/Exprel/F32/P0/Fn.lean`. Each finds a binary64 value within 2<sup>-26</sup> relatively and rounds it once, on the binary64 `e^x` (`E`), `log(1 + x)` (`L`) and `log x` (`G`) of `mathri_exp_p0`, `mathri_log1p_p0` and `mathri_log_p0` without FMA. These programs have no FMA, so each serves both ladders; only `exprelf` and `log1pmxf` have another with FMA.

    exprel     |x| < 2^-16          1 + x(1/2 + x/6)
               x < -64              -1/x
               otherwise            (E(x) - 1)/x
    log1mexp   -104 < x < -2^-16    L(-E(x))
               -2^-16 ≤ x < 0       G(-x) + x/2
               x ≤ -104             -0
    log1pmx    |x| < 2^-16          x²(x/3 - 1/2)
               otherwise            L(x) - x
    sqrt1pm1                        x/(√(1 + x) + 1)

With FMA `exprelf` (`mathri_exprelf_p0_tab`, `Mathri.Special.Exprel.F32.P0.TabEx`) is `K(x)/x` for `2^-8 ≤ |x| < 17.25`, with the table kernel `K` of `expm1f_cr` ([exptab.md](exptab.md#expm1f-exp2m1f-exp10m1f)), within `15.9·2^-52` of `e^x - 1` relatively in every mode: no second reduction in binary64 and no branch on the sign. The other `x` run the program above, in place. Outside round-to-nearest it runs `mathri_exprelf_p0_tab_any`, the same quotient rounded to nearest on its words. Neither needs an axiom (`qF_spec`, `rnFn_spec`, `anyFn_spec`).

`log1mexpf_cr` and `_in` (`Mathri/Special/Exprel/F32/CellFn.lean`) run the binary64 `mathri_log1mexp_p3` instead, for `-104 < x < 0`, or take a listed exception by a perfect hash of the word of `x`; from `-104` down the magnitude is below 2<sup>-150</sup> and any tiny value has its rounding. `_cr` rounds the binary64 once, `_in` takes its ends, `[-2^-149, -0]` above `-2^-149`.

The subtractions `E(x) - 1`, `1 - E(x)` and `L(x) - x` cancel up to 19 bits of 53 before the series take over at 2<sup>-16</sup>, which leaves more than binary32 needs.

Scalar `sqrt1pm1f` takes a shorter way, in every mode: `√(1 + x) - 1` itself for `|x| ≥ 2^-12`, where the cancellation leaves 38 bits or more, and `x(1/2 - x/8)` below, both computed and one selected (`kerM_spec` in `Sq.lean`, within 2<sup>-26</sup>). The SPMD versions keep the quotient, which is fewer operations.

#### `log1pmxf` with FMA

`Mathri/Special/Exprel/F32/P0/FmaLp.lean`, in binary64 in the caller's mode, for `x > -1`, `0 < |x| < 2^126`; the other
`x` go to the program without FMA.

    u = 1 + x;  k, v, s + lo        the front of log_cr's fast path: log u ≈ s + v + lo + (log(1 + v) - v), |v| ≤ 23/4000
    |x| < 2^-8:  v = x, w = 0       log(1 + x) - x itself: no cancellation, however small x is
    otherwise:   w = ((s - x) + v) + lo
    d = v²·p(v) + w                 p(v) = -1/2 + v/3 - v²/4 + v³/5
    (float)(d·t)

* The two cases differ in `v` and `w` only, so they are two selects, and no branch depends on an ordinary `x`.
* `d` is within `2^-27` of the result, relatively (`FmaKer.lean`: `small_spec`, `big_spec`).
* The conversion rounds in the caller's mode, which alone could end an ulp and a bit away. The result is negative:
  `t = 1 + 2^-26` where the mode rounds that up, and in round-to-nearest, and `1 - 2^-26` where it rounds it down, so that
  `d·t` lies on the side of the exact value from which the rounding crosses it or stops short of it by less than an ulp
  (`Mathri/Special/F32/NegRnd.lean`, `negRnd_faithful`). `t` comes from the mode itself, by three operations on
  constants: `(-1 - 2^-60) + 1` is `-2^-52` in round-down and `0` in the other modes.

### binary64

`Mathri/Special/Exprel/F64/Fn.lean`, on the binary64 `e^x` (`E`), `e^x - 1` (`M`), `log(1 + x)` (`L`) and `log x` (`G`), each within one ulp and without FMA. These programs have no FMA either.

    sqrt1pm1   |x| < 2^-60          x/2
               -1 ≤ x ≤ 2^110       x/(√(1 + x) + 1)
               x > 2^110            √x
    exprel     |x| < 2^-60          1
               x < -64              -1/x
               -64 ≤ x ≤ 709        M(x)/x
               x > 709              E(x/2)·(E(x/2)/x)
    log1mexp   x < -40              -E(x)
               -40 ≤ x < -45/64     L(-E(x))
               -45/64 ≤ x ≤ -2^-60  G(-M(x))
               -2^-60 < x < 0       G(-x)

In scalar code `sqrt1pm1` tests the word of `|x|` once for the quotient and once for `x/2`, and its directed modes run the quotient too, for `-1 ≤ x < 8` (`Mathri/Special/Exprel/F64/SqFast.lean`). For `x > 0` a directed mode rounds `1 + x`, its root and the divisor to one side, by at most 1.9·2<sup>-52</sup> of the divisor in all, and the quotient back from the other side, so the errors do not add up: within 3.8 ulp (`dirK_spec` in `SqDir.lean`). Above 8 the older program of the directed modes goes on, which corrects the root.

`-45/64` is near `-log 2`, where `e^x = 1/2`: below it `L` takes a small argument, above it `M` loses nothing near `0`.

## Proof

- The kernels against the exact values: `Mathri/Special/Exprel/F32/P0/Err.lean` (`sqQ_spec`, `exQ_spec`), `ErrLog.lean` (`lpQ_spec`, `lmQ_spec`), with the series and the lower bounds of the magnitudes in `Real.lean`.
- `p0_rnd` (`Spec.lean`): a binary64 within 2<sup>-26</sup> of the exact value, rounded, is within one ulp, subnormal results included.
- `0x1.750868p+6` is the last binary32 whose `exprel` is below 2<sup>128</sup>: `exprel_top` and `exprel_ovf`, from two verified bounds of `e^x` (`interval`) and monotonicity.
- `log1mexpf_cr`, `_in`: the binary64 value lies in the cell of the exact one on the 25-bit grid, by the axiom and the kernel's `2^3` ulp, at most 2<sup>-49</sup> relatively (`lmV_cell`, `Mathri/Special/Exprel/F32/Cell.lean`), which gives its rounding (`lm_cr`) and its ends (`lm_in`).
- binary64: the kernels in `Mathri/Special/Exprel/F64/Err.lean` (`exprel`, `log1mexp`) and `ErrSqrt.lean` (`sqrt1pm1`), the ranges put together in `Spec.lean` (`sqD_spec`, `exD_spec`, `lmD_spec`).
- `sqrt1pm1` in scalar code: `SqFast.lean` (`SqDir.lean` for the directed modes) in binary64 and `SqInst.lean` (`Sq.lean`) in binary32.

## The axiom

`Mathri.TMD.log1mexpf_cell` (`Mathri/Special/Exprel/F32/CR/TMD.lean`): for each of the 1120927743 binary32 `-104 < x < 0`, the cell of the 25-bit grid that holds `-log(1 - e^x)` holds every real within 2<sup>-49</sup> of it, relatively, but for 109 listed inputs, given with their cells. `tools/tmd/tmd_log1mexpf_cell.c` decides it with MPFR on every one of them, in 6.5 minutes on 4 CPUs of a cloud machine. `tools/gen/log/gen_log1mexpf_cr.py` writes the exceptions of the programs from the list.

## Tests

`tests/ext_exprel.c` (`tools/check_ext.py`): the public names against MPFR in the four modes, scalar and SPMD, with and without FMA: 19091448 results in each build, all within the promise (`log1mexpf_cr` and `_in` exact, one ulp for the other binary32 names, 2<sup>2</sup> for `sqrt1pm1` and 2<sup>3</sup> for `exprel` and `log1mexp` in binary64).

`mathri_log1mexpf_cr` and `_in` were also run in round-to-nearest (scalar, with FMA) on every binary32 `-128 < x < 0`, 1124073471 inputs, against long double and MPFR: no wrong result.
