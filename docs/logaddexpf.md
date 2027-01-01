# `mathri_logaddexpf_*`: binary32 `logaddexp`

`logaddexp(x, y) = log(e^x + e^y)`, for every pair of finite inputs. An input `+∞` gives `+∞`, and an
input `-∞` gives the other input as it is; a NaN gives NaN, against an infinity too.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#logaddexpf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logaddexpf.ryzen-9700x.svg" alt="logaddexpf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#logaddexpf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logaddexpf.apple-m4.svg" alt="logaddexpf on Apple M4" width="49%"></a>
</p>

## `mathri_logaddexpf_p0`

Within one ulp, under the axiom `Mathri.TMD.logaddexpf_zero` below (`Mathri/Special/Logaddexp/F32/P0/Fn.lean`, proof
`Spec.lean`). In binary64, with `M = max(x, y)` and `m = min(x, y)`,

    d = RN(m - M), at least -200
    R = M + log1p(exp(d))
    if M < 0 and |R| < 2^-14·|M|: R = near(M, m)

rounded once to binary32. `exp` is the body of `mathri_exp_p1` and `log1p` that of `mathri_log1p_p0`, or
of their FMA-free variants. Off the cancellation the error is at most `2^-27` of the result
(`fast_spec`).

**Near 0.** For `M < 0` the sum cancels where `e^x + e^y` is near 1. The program then takes
`S = e^M + e^m - 1` and returns `S - S²/2`, which is `log(1 + S)` to about `2^-29` there. `e^m` comes as
a double-double within `2^-92` from the FMA-free double-double kernel of the binary64 `exp2`
(`Mathri.Exp2.ddExp2N`), at `m/log 2`: `m` has 24 bits, so its products by the first two parts of
`1/log 2` are exact (`dd_spec`). `e^M - 1` comes from the same kernel for `M < -2^-13` and from
its series above (`nearA_spec`, `nearB_spec`). The leading parts of `e^m` and of `1 - e^M`
subtract exactly.

**The axiom.** The error of `S` is absolute, so the proof needs to know how small `log(e^x + e^y)` can
be: `logaddexpf_zero` says that for binary32 `y ≤ x < 0` it is at least `2^-57·|x|` in magnitude, and
at least `2^-52·|x|` for `x > -1/2`. `tools/tmd/tmd_logaddexpf_zero.c` decides it for every pair (45 s on
4 cores): for each of the 1,060,205,079 binary32 `x` in `(-log 2, 0)` only the binary32 `y` around
`log(1 - e^x)` matter, and below `-log 2` the bound follows from the binary32 number next to it. The
least ratios are `2^-56.22`, at `x = -0x1.44e756p-1`, `y = -0x1.82beccp-1`, and `2^-51.33` for
`x > -1/2`.
