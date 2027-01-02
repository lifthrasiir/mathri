# `mathri_logistic*`, `mathri_log1pexp*`, `mathri_logit*`

    logistic(x) = 1/(1 + e^-x)      +∞ → 1, -∞ → +0, ±0 → 1/2
    log1pexp(x) = log(1 + e^x)      +∞ → +∞, -∞ → +0 (softplus)
    logit(x)    = log(x/(1 - x))    0 < x < 1; 1/2 → +0, ±0 → -∞, 1 → +∞ (division by zero), every other x → NaN (invalid)

NaN gives NaN. ISO C has none of the three. `Mathri.Special.Logistic.logistic`, `log1pexp` and `logit` (`Mathri/Special/Logistic/Real.lean`) state them, `Mathri/Special/Logistic/Spec.lean` the promises.

| Function | Accuracy | Axiom |
|---|---|---|
| `mathri_logisticf_cr`, `_in` | correctly rounded in every mode; strict enclosure | `Mathri.TMD.logisticf_cell` |
| `mathri_log1pexpf_cr`, `_in` | the same | `Mathri.TMD.log1pexpf_cell` |
| `mathri_logitf_cr`, `_in` | the same | `Mathri.TMD.logitf_cell` |
| `mathri_logistic_p2`, `mathri_log1pexp_p2`, `mathri_logit_p2` | within 2<sup>2</sup> ulp in every mode, outside round-to-nearest by programs of the caller's mode | none |

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#log1pexp"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1pexp.ryzen-9700x.svg" alt="log1pexp on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#log1pexp"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1pexp.apple-m4.svg" alt="log1pexp on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#log1pexpf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1pexpf.ryzen-9700x.svg" alt="log1pexpf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#log1pexpf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log1pexpf.apple-m4.svg" alt="log1pexpf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#logistic"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logistic.ryzen-9700x.svg" alt="logistic on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#logistic"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logistic.apple-m4.svg" alt="logistic on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#logisticf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logisticf.ryzen-9700x.svg" alt="logisticf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#logisticf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logisticf.apple-m4.svg" alt="logisticf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#logit"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logit.ryzen-9700x.svg" alt="logit on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#logit"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logit.apple-m4.svg" alt="logit on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#logitf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logitf.ryzen-9700x.svg" alt="logitf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#logitf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logitf.apple-m4.svg" alt="logitf on Apple M4" width="49%"></a>
</p>

## Programs

All of them are compositions of a binary64 `e^x` (`E`), `log(1 + x)` (`L`) and `log x`. Without FMA `log1pexp` runs `mathri_exp_p0` and `mathri_log1p_p0` of that build, each within one ulp, and `logistic` without FMA the same `exp`; `logit` and, with FMA, `logistic` have kernels of their own ([below](#binary64)). `logit` has no FMA, so it serves both ladders; `log1pexp` has a [program with FMA](#binary64) too. The binary32 programs run the main paths alone, each with FMA and without (below). The formulas are chosen so that no step cancels:

    logistic x = 1/(1 + E(-x))
    log1pexp x = L(E(x))
    logit x    = -L((1 - 2x)/x)  for x < 1/2,   L((2x - 1)/(1 - x))  from 1/2 on

`log(1 + t)` for `t ≥ 0` passes on a relative error of `t` with a factor of at most about 1 (`Mathri.Special.Logistic.log1p_relK`), and `1 - 2x`, `2x - 1` and `1 - x` are rounded once from exact operands. The three kernels are within 2<sup>-50</sup> relatively (`Mathri/Special/Logistic/F64/Kernel.lean`).

### binary32

`Mathri/Special/Logistic/F32/Fn.lean`. The program finds one binary64 `v` in the cell of the 25-bit grid (binary32's values and their midpoints) that holds the exact value; `_cr` returns `v` rounded, `_in` its ends (`Mathri.Special.Logistic.posEnds`, `Mathri.F32.tail2FM`). `logisticf_cr` and `_in` are right in every mode and run in the caller's (`Mathri.Special.Logistic.F32.expFn_relM` bounds its `e^x`). `log1pexpf_in` and `logitf_in`, whose kernels' errors do not fit the axioms there, first try the same formulas with a looser bound [without a change of mode](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan) (`Mathri/Special/Logistic/F32/IN/AnyMode.lean`); in the directed modes `_cr` takes their ends (`dirs32`).

    logistic   2^-15 ≤ |x| < 104            1/(1 + E(-min(x, 18))), or the value listed for x (17 inputs)
               0 < |x| < 2^-15              (1/2 + m/4) ∓ 2^-52, towards 1/2, where m = x,
                                            at least 2^-38 in magnitude
               |x| ≥ 104                    2^-200 below, 1 - 2^-40 above
    log1pexp   -104 < x < 24                the kernel, or the value listed for x (29 inputs)
               x ≤ -104                     2^-200
               x ≥ 24                       x; the ends are x and the next binary32
    logit      0 < x < 1, x ≠ 1/2           the kernel with its sign, or the value listed for x (51 inputs)

In round-to-nearest `logit` first takes `log(y/(1 - y))`, `y = (double)x`, from one division and the first step of `mathri_log_p20` (`Mathri/Special/Logistic/F32/Front.lean`), and tests the word of the result: where its magnitude is at least `2^-11` and no binary32 (for `_cr`, no midpoint either) is near, that decides the rounding, with no axiom. About 1 input in 60 for `_cr`, and 1 in 120 for `_in`, goes on to the program above, a cold call.

- `E` is the main path of `mathri_exp_p0`, with no range tests (`Mathri/Special/Logistic/F32/Exp.lean`): within 2<sup>-52</sup>, relatively, for `|y| ≤ 690`. `L(t)` is the main path of `mathri_log_p1` on `X = RN(1 + t)`, plus `T/X`, where `X + T = 1 + t` exactly (Fast2Sum), and `t(1 - t/2)` below `2^-30` (`Mathri/Special/Logistic/F32/Log.lean`): within 5.2·2<sup>-53</sup>, relatively, for `2^-901 ≤ t ≤ 2^1000`. It has no range tests either.
- `logistic` tests the word of `|x|` once for its main range, clamps at `18` with a select, and computes both arms outside it. `logit` chooses the operands of its quotient with selects.
- Near `0`, `logistic x` lies less than 2<sup>-49</sup> from `1/2 + x/4`, towards `1/2`, and `1/2 + x/4` is often on the grid itself: no search is needed there (`Mathri.Special.Logistic.edge_pos`, `edge_neg`), and a list would have hundreds of inputs.
- From `24` on, `x < log1pexp x < x + 2^-30`, less than half an ulp above `x` (`next_enclX`).
- The axioms (`Mathri/Special/Logistic/F32/CR/TMD.lean`): for every binary32 `x` of the ranges with a kernel, the cell of the exact value holds everything within 2<sup>-50</sup> of it, relatively, but for the listed inputs, whose cell is listed. `tools/tmd/tmd_logisticf_cell.c` decided every input with MPFR (341835776 for `logistic`, 1065353214 for `logit`, all of `(-104, 24)` for `log1pexp`), in 2 to 8 minutes per function on 4 cores of a cloud machine.
- `tools/gen/exp/gen_logisticf_cr.py` writes the exceptions and their perfect hashes (`Mathri/Special/Logistic/F32/CR/Data.lean`) and checks every listed cell with mpmath.

### binary64

With FMA, `logistic` runs one program in every rounding mode ([`P2/TabFn.lean`](../Mathri/Special/Logistic/F64/P2/TabFn.lean)), on the table of 2<sup>k/512</sup> that [`sinh` and `cosh`](sinh.md#directed-rounding-modes) use. For `a = |x| < 40` their kernel gives `e^-a/2 = tm·(1 + qm)` within `7.65·2^-62` of itself, and

    M + ml = tm + tm·qm;  D + dl = 1/2 + M + ml
    q = N/D                                  N + Nl = 1/2 for x ≥ 0, M + ml for x < 0
    w = 2q for x ≥ 0, 2 - 2q for x < 0       close to 1/D
    q + w·((N - q·D) + (Nl - q·dl))

The correction makes good every rounding but the last, so the result is within `1.1·2^-52`, relatively, in every mode (`lgTab_spec` in [`P2/Tab.lean`](../Mathri/Special/Logistic/F64/P2/Tab.lean)); the sign of `x` only selects operands. Below `2^-52` a select gives `1/2`, from 746 on `1`, or a product that underflows. Between 40 and 746, on `±∞` and NaN it calls the program without FMA of the mode (`lgFull_spec`).

The programs of round-to-nearest without FMA are in `Mathri/Special/Logistic/F64/Fn.lean`, their error bounds in `Mathri/Special/Logistic/F64/Ulp.lean`:

    logistic   x < -40            E(x)
               -40 ≤ x < -2       b - b·(b/(1 + b)), b = E(x)
               -2 ≤ x < 40        1/(1 + E(-x))
               x ≥ 40             1
    log1pexp   x < -40            E(x)
               -40 ≤ x < 40       L(E(x))
               x ≥ 40             x

With FMA `log1pexp` ([`P2/Front.lean`](../Mathri/Special/Logistic/F64/P2/Front.lean)) tests `2^-54 ≤ |x| < 32` once and runs `L(E(x))` there on `mathri_exp_p0` and `mathri_log1p_p0` with FMA. Outside, selects give `log 2` next to 0, `x` from 32 up and `+0` from -746 down; only `-746 < x ≤ -32` and NaN call the whole composition.

- `1/(1 + E(-x))` adds the error of `e^-x`, times `e^-x/(1 + e^-x)`, and two roundings: below 4 ulps only while `e^-x` is not large, hence the second formula, whose correction is below `b/7`.
- `L(E(x))`: the error of `E` counts for 2 ulps at most, and that of `L` for 2, since the ulps of `e^x` and of `log(1 + E(x))` are at most twice that of the result.

There is no search of the hardest cases, so no `_cr` and no `_in`. A `_p0` needs the quotients and `1 + e^x` as double-doubles, on the kernels `Mathri.Exp.efnKer64` and `Mathri.Log1p.lnAddD`.

Outside round-to-nearest, the binary64 `_p2` run programs of the caller's mode, within 4 ulp with no axiom ([`Mathri/Special/Logistic/F64/AnyMode/`](../Mathri/Special/Logistic/F64/AnyMode/)): `logistic` without FMA from the FMA-free kernel of `exp`, `log1pexp` by the steps of its program of round-to-nearest with `exp` and `log1p` of the caller's mode, and `logit` as `log` of the quotient `x/(1 - x)` corrected for its rounding, with its series next to 1/2. That program is right in round-to-nearest too (`ltFn_spec`), where `logit` runs it as well.

`logit_p2` uses the same logarithm for small and ordinary arguments. For `0 < x < 2^-70` the argument is `x · 2^53`, which is exact and normal even for the least subnormal. The correction is the nearest binary64 value to `-53 log 2`. Its error is below `2^-50`, and the omitted term `-log(1 - x)` is below `2^-69`. With the logarithm returned as a pair `(h, l)`, both paths finish with `h + (l + correction)`. [The small-input proof](../Mathri/Special/Logistic/F64/AnyMode/NoFmaLogit/Main.lean) accounts for both additions.

## Tests

`tests/ext_logistic.c` (`tools/check_ext.py`): the public names against MPFR in the four modes, scalar and SPMD, with and without FMA: 11781060 results in each build for the binary32 functions, 18936736 with the binary64 ones.

Once, in round-to-nearest, `_cr` and `_in` on every binary32 `x` with `2^-28 ≤ |x| < 128` for `logisticf` and `log1pexpf` (587202560 inputs each) and with `0 < x < 1` for `logitf` (1065353215), against x87 extended precision, with MPFR where it does not decide: no difference. The present programs give the same bits as those on all 2^32 inputs, `_cr` and `_in`, with FMA and without (round-to-nearest).
