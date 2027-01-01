# `mathri_shif_*`: binary32 `shi`

`shi x = Shi(x) = ∫₀ˣ sinh(t)/t dt`, the hyperbolic sine integral. It is odd and increasing, about `x` near `0` and about `e^x/(2x)` for large `x`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#shif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/shif.ryzen-9700x.svg" alt="shif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#shif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/shif.apple-m4.svg" alt="shif on Apple M4" width="49%"></a>
</p>

## What it promises

`mathri_shif_p0` is within an ulp for every finite binary32 with `|Shi(x)| < 2^128`, that is `|x| < 93.9479…`, and gives `±∞` beyond (`Mathri.Special.Shi.F32.P0.Gen.p0`, `p0NoFma`). `±0` give `±0`, `±∞` give `±∞`, NaN gives NaN. Every name `mathri_shif_p0`, `_p1`, … runs it. The proof is for round-to-nearest, which the C sets for the call. It uses no axiom but Lean's three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The program

On `a = |x|`, in binary64, with the sign of `x` put back before the one rounding to binary32 (`Mathri/Special/Shi/F32/P0/Fn.lean`):

    0 < a < 12:           y = (2^18·a)·S(a·a/512)     23 terms of Σ_k a^(2k)/((2k+1)(2k+1)!)
    12 ≤ a < 93.9479…:    y = E·P(12/a - 9/16)/a      E = e^a, P of degree 14
    a ≥ 93.9479…:         y = 2^200                   which rounds to +∞

`P` interpolates `x·e^(-x)·Shi(x)` at 15 Chebyshev nodes ([`tools/gen/expint/gen_shif.py`](../tools/gen/expint/gen_shif.py)). `E` is the binary64 exponential of `Mathri.Exp.expE`, within `5/2^54` in every mode. With FMA the two polynomials take one FMA per step and `E` comes from `Mathri.Erfc.expEF`, within the same bound, its last step one FMA (`Gen.p0`); the FMA-free ladder runs `Gen.p0NoFma`. One proof covers both.

## The proof

`y` is within `2^-26·Shi(a)` of `Shi(a)` (`Mathri.Special.Shi.val_spec`), which makes its rounding faithful. `Shi` is known only through its derivative `sinh(x)/x`:

- if `|D'| ≤ B'` and `|D| ≤ B` at the left end of an interval, `|D| ≤ B` on all of it (`barrier`);
- the series: the derivative of a partial sum misses `sinh(x)/x` by the remainder of the series of `e^x` (`abs_series_sub_le`);
- `P`: the derivative of `e^x·P(12/x - 9/16)/x` is `e^x/x` times a polynomial in `12/x`. That polynomial is within `2^-26` of `(1 - e^(-2x))/2`, checked on 64 pieces, so that the error stays below `2^-28·e^x/x` from `12` on (`far_spec`). At `12`, `P` is compared with 40 terms of the series and a rational enclosure of `e^-12` (`P_base`);
- the ends of the range follow from `P` and enclosures of `e^-x` at the two binary32 around `Shi(x) = 2^128` (`shiR_over`, `shiR_under`).

The checks on rationals are in `Mathri/Special/Shi/F32/P0/Cert.lean`.

## Tests

`tests/ext_shi.c` compares the printed C with the series in MPFR on random inputs and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/runcap.py python3 tools/mini_emit.py build/mini Shi && tools/check_ext.py --c build/mini shi
