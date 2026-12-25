# `mathri_logistic*`, `mathri_log1pexp*`, `mathri_logit*`

    logistic(x) = 1/(1 + e^-x)      +∞ → 1, -∞ → +0, ±0 → 1/2
    log1pexp(x) = log(1 + e^x)      +∞ → +∞, -∞ → +0 (softplus)
    logit(x)    = log(x/(1 - x))    0 < x < 1; 1/2 → +0, ±0 → -∞, 1 → +∞ (division by zero), every other x → NaN (invalid)

NaN gives NaN. ISO C has none of the three. `Mathri.Logistic.logistic`, `log1pexp` and `logit` (`Mathri/Logistic/Real.lean`) state them, `Mathri/Logistic/Spec.lean` the promises.

| Function | Accuracy | Axiom |
|---|---|---|
| `mathri_logisticf_cr`, `_in` | correctly rounded in every mode; strict enclosure | `Mathri.TMD.logisticf_cell` |
| `mathri_log1pexpf_cr`, `_in` | the same | `Mathri.TMD.log1pexpf_cell` |
| `mathri_logitf_cr`, `_in` | the same | `Mathri.TMD.logitf_cell` |
| `mathri_logistic_p2`, `mathri_log1pexp_p2`, `mathri_logit_p2` | within 2<sup>2</sup> ulp in round-to-nearest, which the guard sets in the other modes | none |

## Timings

Not measured yet.

## Programs

All of them are compositions of the binary64 `e^x` (`E`), `log(1 + x)` (`L`) and `log x` of `mathri_exp_p0`, `mathri_log1p_p0` and `mathri_log_p0` without FMA, each within one ulp. No program has an FMA, so each serves both ladders. The formulas are chosen so that no step cancels:

    logistic x = 1/(1 + E(-x))
    log1pexp x = L(E(x))
    logit x    = -L((1 - 2x)/x)  for x < 1/2,   L((2x - 1)/(1 - x))  from 1/2 on

`log(1 + t)` for `t ≥ 0` passes on a relative error of `t` with a factor of at most about 1 (`Mathri.Logistic.log1p_relK`), and `1 - 2x`, `2x - 1` and `1 - x` are rounded once from exact operands. The three kernels are within 2<sup>-50</sup> relatively (`Mathri/Logistic/F64/Kernel.lean`).

### binary32

`Mathri/Logistic/F32/Fn.lean`. The program finds one binary64 `v` in the cell of the 25-bit grid (binary32's values and their midpoints) that holds the exact value; `_cr` returns `v` rounded, `_in` its ends (`Mathri.Logistic.posEnds`, `Mathri.F32.tail2FM`). In the directed modes `_cr` runs `_in` (`dirs32`).

    logistic   -104 < x < 18, |x| ≥ 2^-15   the kernel, or the value listed for x (17 inputs)
               2^-24 ≤ |x| < 2^-15          (1/2 + x/4) ∓ 2^-52, towards 1/2
               0 < |x| < 2^-24              1/2 ± 2^-40
               x ≤ -104, x ≥ 18             2^-200, 1 - 2^-40
    log1pexp   -104 < x < 24                the kernel, or the value listed for x (29 inputs)
               x ≤ -104                     2^-200
               x ≥ 24                       x; the ends are x and the next binary32
    logit      0 < x < 1, x ≠ 1/2           the kernel with its sign, or the value listed for x (51 inputs)

- Near `0`, `logistic x` lies less than 2<sup>-49</sup> from `1/2 + x/4`, towards `1/2`, and `1/2 + x/4` is often on the grid itself: no search is needed there (`Mathri.Logistic.edge_pos`, `edge_neg`), and a list would have hundreds of inputs.
- From `24` on, `x < log1pexp x < x + 2^-30`, less than half an ulp above `x` (`next_enclX`).
- The axioms (`Mathri/Logistic/F32/CR/TMD.lean`): for every binary32 `x` of the ranges with a kernel, the cell of the exact value holds everything within 2<sup>-50</sup> of it, relatively, but for the listed inputs, whose cell is listed. `tools/tmd_logisticf_cell.c` decided every input with MPFR (341835776 for `logistic`, 1065353214 for `logit`, all of `(-104, 24)` for `log1pexp`), in 2 to 8 minutes per function on 4 cores of a cloud machine.
- `tools/gen_logisticf_cr.py` writes the exceptions and their perfect hashes (`Mathri/Logistic/F32/CR/Data.lean`) and checks every listed cell with mpmath.

### binary64

`Mathri/Logistic/F64/Fn.lean`, the error bounds in `Mathri/Logistic/F64/Ulp.lean` and `UlpLogit.lean`.

    logistic   x < -40            E(x)
               -40 ≤ x < -2       b - b·(b/(1 + b)), b = E(x)
               -2 ≤ x < 40        1/(1 + E(-x))
               x ≥ 40             1
    log1pexp   x < -40            E(x)
               -40 ≤ x < 40       L(E(x))
               x ≥ 40             x
    logit      0 < x < 2^-1000    log x
               2^-1000 ≤ x < 1    as above

- `1/(1 + E(-x))` adds the error of `e^-x`, times `e^-x/(1 + e^-x)`, and two roundings: below 4 ulps only while `e^-x` is not large, hence the second formula, whose correction is below `b/7`.
- `L(E(x))`: the error of `E` counts for 2 ulps at most, and that of `L` for 2, since the ulps of `e^x` and of `log(1 + E(x))` are at most twice that of the result.
- `logit` from `1/4` on: the operands of the quotient are exact. Below, the quotient `t` is at least 2, where `log(1 + t)` passes on at most 5/8 of a relative error.

There is no search of the hardest cases, so no `_cr` and no `_in`. A `_p0` needs the quotients and `1 + e^x` as double-doubles, on the kernels `Mathri.Exp.efnKer64` and `Mathri.Log1p.lnAddD`.
- Until `mathri-emit` takes a family without a `_p0`, these are registered apart, in `Mathri.Registry.logistic64Fams`.

## Tests

`tests/ext_logistic.c` (`tools/check_ext.py`): the public names against MPFR in the four modes, scalar and SPMD, with and without FMA: 11781060 results in each build for the binary32 functions, 18936736 with the binary64 ones (`-DMATHRI_LOGISTIC64=1`).

Once, in round-to-nearest, `_cr` and `_in` on every binary32 `x` with `2^-28 ≤ |x| < 128` for `logisticf` and `log1pexpf` (587202560 inputs each) and with `0 < x < 1` for `logitf` (1065353215), against x87 extended precision, with MPFR where it does not decide: no difference.
