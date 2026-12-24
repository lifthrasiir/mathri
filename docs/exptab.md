# Tables for the binary32 exponentials and hyperbolic functions

With FMA, the scalar `mathri_<f>_cr` of `expf`, `exp2f`, `exp10f`, `expm1f`, `exp2m1f`, `exp10m1f`, `sinhf`, `coshf` and `tanhf` is a short kernel over a table for the inputs that matter to speed, in front of the program that was `mathri_<f>_cr` before, a cold call for everything else:

    ux = bits(x)
    lo ≤ ux & 0x7fffffff < hi:   (float)K(x)            one unsigned comparison
    otherwise:                   mathri_<f>_cr's previous program, `mathri_<f>_cr_slow`

The previous program is also a certified function of its own, `mathri_<f>_cr_cp`. The SPMD versions `mathri_<f>_cr_x<N>` run it: they have a polynomial of higher degree and a smaller table, or none, which suits vector registers better than one or more gathers per lane.

## Every rounding mode, no rounding test

`K` runs in the caller's rounding mode. There is no guard and no test on its result: the axiom `Mathri.TMD.<f>_cell` says that `f(x)`, with a margin of 2<sup>-49</sup> or 2<sup>-48</sup> on each side, relatively, lies in one cell of the 25-bit grid (the binary32 values and their midpoints), but for the inputs it lists. A binary64 in the same cell rounds as `f(x)` does in every mode. So a kernel within less than that margin of `f(x)`, in every mode, is correctly rounded in every mode (`Mathri.FastM.fast_isRound` in [`Mathri/Exp2/F32/CR/FastM.lean`](../Mathri/Exp2/F32/CR/FastM.lean)). No axiom is new.

The inputs that the axiom lists inside the fast path are evaluated, in Lean, in each of the six modes, and the result is compared with the binary32 that the mode selects for the listed cell (`hardOK`, `hardEval`). Where such an input came out wrong, an entry of the table was moved by one ulp; the certificate allows for it.

| | fast path | table | error bound, units of 2<sup>-52</sup> | margin |
|---|---|---|---|---|
| `exp2f` | `2^-8 ≤ \|x\| < 126` | `2^(j/256)` | 3 | 8 |
| `expf` | `2^-16 ≤ \|x\| < 32` | `2^(j/256)` | 5.2 | 8 |
| `exp10f` | `2^-8 ≤ \|x\| < 37.9`, but words that end in 20 zeros | `2^(j/256)` | 6.8 | 8 |
| `expm1f` | `2^-8 ≤ \|x\| < 17.25` | `2^(j/128)`, with a low part | 15.9 | 16 |
| `exp2m1f` | `2^-7 ≤ \|x\| < 24` | as `expm1f` | 11 | 32 |
| `exp10m1f` | `2^-6 ≤ \|x\| < 7.5`, but words that end in 21 zeros | as `expm1f` | 5 | 8 |
| `sinhf`, `coshf` | `2^-7 ≤ \|x\| < 255/128` | `sinh`, `cosh` of `k/128` | 7 | 16 |
| `sinhf`, `coshf` | `255/128 ≤ \|x\| < 88` | the kernel of `expf` | 13 | 16 |
| `tanhf` | `2^-5 ≤ \|x\| < 8` | 128 polynomials | 15 | 16 |
| `tanhf` | `2^-12 ≤ \|x\| < 2^-5` | none | 3 | 16 |

The bounds are those of the theorems; `2^-52` is the largest error of one binary64 operation outside round-to-nearest, twice that in it.

## `exp2f`, `expf`, `exp10f`

With `B = 1.5·2^15`, whose last bit is `2^-8`, the sum in binary32

    exp2f:    s = x + B;            r = x - (s - B)                exact in binary32
    expf:     s = fma(x, C, B);     r = fma(x, C', -(s - B))       C, C' = 1/log 2 in binary32, binary64
    exp10f:   s = fma(x, C, B);     r = fma(-(s - B), C', x)       C = log2 10, C' = log10 2

leaves `k` in the low bits of the word of `s`, with `s - B = k/256` within `1/256` of `x·log2 b` whichever way the mode rounds (`big_round`), and then

    te = ofBits(T[k mod 256] + (k << 44))          2^(k/256): the entry holds its word minus j << 44
    r2 = r·r;  q = fma(r2, fma(r, c3, c2), fma(r, c1, c0));  y = fma(te·r, q, te)

One 64-bit shift and one addition put the exponent in. `tail8_spec` ([`Tail8.lean`](../Mathri/Exp2/F32/CR/Tail8.lean)) bounds the kernel by three units: one for the last operation, one for the table and three quarters of one for the polynomial. The inputs with at most four significant bits (three in `exp10m1f`) go to the previous program: the integers among them are where `10^x` can be a binary32 or a midpoint.

## `expm1f`, `exp2m1f`, `exp10m1f`

The table has 128 steps, and a second table holds what the first loses to rounding, relatively, `tl`:

    w = fma(r·r, p(r), c·r + tl)         tl + (b^r - 1), p a cubic
    y = fma(te, w, te - 1)

`te - 1` cancels for small `|x|`, which is why the fast paths start at `2^-8` … `2^-6`; `m1_finish` ([`M1.lean`](../Mathri/Exp2/F32/CR/M1.lean)) carries the relative error through the subtraction.

## `sinhf`, `coshf`

Below `255/128`, `x = k/128 + r` with the reduction of `exp2f`, and the addition theorem on the pair `S = sinh(k/128)`, `C = cosh(k/128)`:

    c = fma(r2, h1, h0);  g = fma(r2, g1, g0);  sr = fma(r·r2, g, r)
    sinhf:  y = fma(C, sr, fma(S·r2, c, S))
    coshf:  y = fma(S, sr, fma(C·r2, c, C))

There is no division and no second exponential. From there up, `E` is the kernel of `expf` at `|x|`, and `y = ±(E/2 - 1/(2E))` or `E/2 + 1/(2E)`. The kernel of the table checks each pair against powers of a rational enclosure of `e^(1/128)` (`scOK`).

## `tanhf`

No division either. Each binade from `2^-5` to `8` has 16 cells, and each cell its own polynomial of degree 7 in the distance `r` to its centre `c`:

    ax = ux & 0x7fffffff
    a  = ((ax - 0x3d000000) >> 19)·8                       the first entry of the row
    r  = ofBits(ax) - ofBits((ax & 0xfff80000) + 0x40000)   exact in binary32
    y  = Estrin's scheme on TH[a … a+7], with the sign of x

Below `2^-5`, `y = x + x·x²·(t0 + … + t4·x^8)`.

The rows are checked by the kernel of Lean ([`TanhRow.lean`](../Mathri/Sinh/F32/CR/TanhRow.lean)). As

    (P(r) - tanh(c + r))·(cosh r + T·sinh r) = P(r)·(cosh r + T·sinh r) - (T·cosh r + sinh r),    T = tanh c,

the right side is a polynomial in `r` once `cosh` and `sinh` are replaced by their Taylor polynomials, and the factor on the left is at least `7/8`. The sum of the magnitudes of its Chebyshev coefficients on the cell bounds it (`polyLe_spec`), with `T` from a rational enclosure of `e^(2h)`. This leaves at most `11.6` units of `2^-52`; three roundings at full scale make the rest.

## Modules

The shared ones are in `Mathri/Exp2/F32/CR/` (namespace `Mathri.FastM`): `FastM` (the fast path and the listed inputs), `RedM`, `RedInv` (the reductions), `TabM`, `LowTab` (the tables), `ExpPoly`, `Tail8`, `Tail7`, `M1` (the kernels). Each function has its kernel and the promise in `TabSpec`, and its certified function in `GenTab`; the hyperbolic ones are `Mathri.Sinh.F32.CR.{HypTab, HypKer, HypSpec, TabSpec, GenSinh, GenCosh}` and `{TanhRow, TanhKer, TanhCell, TanhSmall, TanhSpec, GenTanh}`. [`tools/gen_exptab.py`](../tools/gen_exptab.py) writes the tables, coefficients and listed inputs.

[`tests/proto/exp32`](../tests/proto/exp32) holds C prototypes of the kernels with their own tests and benchmark.
