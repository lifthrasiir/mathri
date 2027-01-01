# `mathri_log_ndtrf_*`: binary32 `log_ndtr`

`log_ndtr x = log Φ(x)`, the logarithm of the standard normal distribution function `Φ(x) = 1/√(2π)·∫_(-∞)^x e^(-t²/2) dt`. It is accurate in both tails: about `-x²/2` for `x → -∞`, and about `-(1 - Φ(x))` for `x → +∞`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#log_ndtrf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log_ndtrf.ryzen-9700x.svg" alt="log_ndtrf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#log_ndtrf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/log_ndtrf.apple-m4.svg" alt="log_ndtrf on Apple M4" width="49%"></a>
</p>

## What it promises

`mathri_log_ndtrf_p0` is within an ulp of `log Φ(x)` for every finite binary32 with `log Φ(x) > -2^128`, down to `x = -0x1.6a09e6p+64` (`Mathri.Special.LogNdtr.F32.P0.Gen.p0`); below, the result overflows to `-∞`. `+∞` gives `+0`, `-∞` gives `-∞`, NaN gives NaN. From `x = 14.25` on, `-2^-150 < log Φ(x) < 0` and the result is `-0`. The theorem uses no axiom beyond Lean's three. It is proved in round-to-nearest, which the C sets for the call.

There is no `_cr` and no `_in`: the kernel's error, about `2^-36`, is too large for a table-maker's-dilemma axiom with a short list of exceptions, and no search was made. Every other name `mathri_log_ndtrf_pN` runs `_p0`.

## The program

On `a = |x|`, in binary64, rounded once to binary32 (`Mathri/Special/LogNdtr/F32/P0/Fn.lean`):

    x ≥ 14.25:            y = -2^-200
    -30 < x < 14.25:      w = erfc(C·a)/2                          C ≈ 1/√2
                          y = log1p(-w)  (x ≥ 0),   log w  (x < 0)
    x ≤ -30:              u = 1/(a·a),  q = (C'/a)·(1 - u·(1 - 3u))   C' ≈ 1/√(2π)
                          y = log q - (a·a)/2

`erfc`, `log1p` and `log` are the bodies of `mathri_erfc_p0`, `mathri_log1p_p0` and `mathri_log_p1` (the last two with FMA or without), called as functions; the proof uses only their promises. These calls are the only difference between the two ladders. The last input in range, whose result rounds to the largest finite binary32, and the overflow have branches of their own.

## The proof

- `Φ(x) = erfc(-x/√2)/2` (`Mathri.Special.LogNdtr.ndtrR_eq`), from the definition as an integral.
- Rounding `C·a` moves the argument of `erfc` by a relative `2^-51`, and `erfc` by `2^-36` at most for `a/√2 ≤ 22` (`erfc_rel`): `erfc T = e^(-T²)·erfcx T`, with the slope of `erfcx` at most `2/√π` and `erfcx T ≥ 1/100`.
- `|log W| ≥ 1/2` for `W ≤ 1/2`, and `|log(1 - W)| ≥ W`, so neither logarithm amplifies that by more than 4 (`log_rel`, `log1p_rel`).
- Below `-30`, `log Φ(-a) = -a²/2 + log((1 - u + 3u² - …)/(a√(2π)))`. The asymptotic expansion errs by less than its next term `15u³` (`FloatLib.Numerics.sum_erfcxTerm_le`), `10^-7` against a result of at least 450 in magnitude (`logNdtr_far`).

## Tests

`tests/ext_log_ndtr.c` compares the printed C with MPFR on random inputs and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/runcap.py python3 tools/mini_emit.py build/mini LogNdtr && tools/check_ext.py --c build/mini log_ndtr
