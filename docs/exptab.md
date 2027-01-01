# Tables for the binary32 exponentials and hyperbolic functions

With FMA, the scalar `mathri_<f>_cr` of `expf`, `exp2f`, `exp10f`, `expm1f`, `exp2m1f`, `exp10m1f`, `sinhf`, `coshf` and `tanhf` is a short kernel over a table for the inputs that matter to speed, in front of the program that was `mathri_<f>_cr` before, a cold call for everything else:

    ux = bits(x)
    lo ≤ ux & 0x7fffffff < hi:   (float)K(x)            one unsigned comparison
    otherwise:                   mathri_<f>_cr's previous program, `mathri_<f>_cr_slow`

The previous program is also a certified function of its own, `mathri_<f>_cr_cp`. The SPMD versions `mathri_<f>_cr_x<N>` run it, but those of `sinhf` and `coshf`, which run the tables and have no such function: it has a polynomial of higher degree and a smaller table, or none, which suits vector registers better than one or more gathers per lane.

## Timings

On a cloud virtual machine with an Intel Xeon at 2.1 GHz (clang 18.1.3, `-O3 -march=x86-64-v3`), **not comparable with the M4 timings of the functions' own pages**. In ns, as the machine gives no cycle counter; latency / throughput of the scalar functions by `tests/bench_table.c`, each cell the minimum of 13 runs. The machine is shared: most throughputs jumped between two levels, up to 2.4 times apart (2.8 in one cell), and the latencies varied by up to 36% (48% in one cell), so a difference of a few percent means nothing. Mathri's are the C printed from Lean, before `c/` had it; CORE-MATH is its commit 441f0ee.

| | CORE-MATH | before (`cr_cp`) | `cr` | CORE-MATH, upward | before, upward | `cr`, upward |
|---|---:|---:|---:|---:|---:|---:|
| `exp2f` | 10.60 / 2.90 | 14.48 / 2.87 | 11.09 / 2.40 | 10.97 / 2.93 | 13.94 / 2.83 | 10.69 / 2.42 |
| `expf` | 11.97 / 2.95 | 15.14 / 2.92 | 12.51 / 2.61 | 12.03 / 3.22 | 15.26 / 2.86 | 13.15 / 2.69 |
| `exp10f` | 14.41 / 3.69 | 16.10 / 3.36 | 12.78 / 2.56 | 14.79 / 3.66 | 15.94 / 3.18 | 12.47 / 2.65 |
| `expm1f` | 14.57 / 3.93 | 28.25 / 8.27 | 14.63 / 3.10 | 15.10 / 4.14 | 29.32 / 8.01 | 14.30 / 2.83 |
| `exp2m1f` | 16.29 / 4.20 | 21.71 / 4.69 | 12.72 / 2.81 | 16.95 / 4.16 | 22.90 / 4.79 | 13.15 / 2.80 |
| `exp10m1f` | 16.42 / 4.61 | 21.36 / 4.94 | 14.34 / 3.14 | 17.25 / 4.63 | 21.48 / 4.72 | 14.24 / 3.06 |
| `sinhf` | 15.45 / 4.76 | 28.93 / 7.61 | 11.59 / 2.66 | 15.91 / 4.82 | 29.55 / 7.82 | 12.31 / 2.72 |
| `coshf` | 15.14 / 4.71 | 21.44 / 8.07 | 12.41 / 2.68 | 16.13 / 5.06 | 28.46 / 7.27 | 12.27 / 2.74 |
| `tanhf` | 14.72 / 3.43 | 27.57 / 7.37 | 13.38 / 3.13 | 15.74 / 3.74 | 26.80 / 6.97 | 12.98 / 3.13 |

Against the program before, latency in round-to-nearest falls by 17% to 23% in `expf`, `exp2f` and `exp10f`, by 33% to 51% in `exp10m1f`, `exp2m1f`, `coshf`, `expm1f` and `tanhf`, and by 60% in `sinhf`. Against CORE-MATH, latency there is 18% to 25% lower in `coshf`, `exp2m1f` and `sinhf`, 9% to 13% lower in `tanhf`, `exp10f` and `exp10m1f`, the same in `expm1f`, and 5% higher in `expf` and `exp2f`, which gain only throughput. The throughput is better than CORE-MATH's in all nine, by 9% (`tanhf`) to 44% (`sinhf`) in round-to-nearest.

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
| `sinhf`, `coshf` | `2^-12 ≤ \|x\| < 2^-7` | a polynomial, no table | 2 | 16 |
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

### The `_pN` in every rounding mode

With FMA the scalar `p0` … `p20` of these three are one program for the four modes too, with no test of the mode and no other program behind it (that test costs about 2 cycles per element on the M4). `p0` (and `p1`) is the kernel of `cr` above with the family's ends (`mathri_<f>_p0_scalar`, `Mathri.<F>.F32.P0.GenAny.certified`); it rests on `Mathri.TMD.<f>_cell`, in round-to-nearest too, where the older program needed no axiom. Its SPMD form `mathri_<f>_p0_dir` (`GenAny.dir`), whose other inputs are vector code in place, is what the SPMD `_pN` run outside round-to-nearest.

`p6` (`p7` of `exp10f`), `p16` and `p20` stay in binary32 (`Mathri.<F>.F32.AnyMode.Inst`), on the same reduction:

    te = ofBits(T32[k mod 256] + (k << 15))        2^(k/256)·(1 + h²/4) in binary32,  h = log 2/256
    p6:   te + te·R                                R = r·log 2 (exp2f), r (expf), r·log 10 (exp10f)
    p16:  te
    p20:  Schraudolph's trick

`te` is within 2<sup>-8</sup> of `b^x` and `te + te·R` within about 2<sup>-18</sup>, in every mode (`te32_close`, `lin32_close` in [`Tab32.lean`](../Mathri/Exp2/F32/AnyMode/Tab32.lean)). The factor `1 + h²/4` halves the error of `1 + R` for `e^R`, as it leaves `h²/4` of each sign. A mode that is not round-to-nearest moves `k` by up to a whole step instead of half of one; the bounds are for a whole step. Every other input runs the directed-mode program of the family, in place, without an unpredictable branch for a tiny or a huge `x`; through it these programs rest on the `cell` axiom, the kernels on none.

## `expm1f`, `exp2m1f`, `exp10m1f`

The table has 128 steps, and a second table holds what the first loses to rounding, relatively, `tl`:

    w = fma(r·r, p(r), c·r + tl)         tl + (b^r - 1), p a cubic
    y = fma(te, w, te - 1)

`te - 1` cancels for small `|x|`, which is why the fast paths start at `2^-8` … `2^-6`; `m1_finish` ([`M1.lean`](../Mathri/Exp2/F32/CR/M1.lean)) carries the relative error through the subtraction.

Inputs of every magnitude: with FMA the scalar `cr`, `p0` and `p14` of these three have a [second fast path](optimizing.md#inputs-of-every-magnitude) for a trivial result (`Mathri.<F>.F32.QuickInst`). For `expm1f` below `2^-25` the result is `x` or its neighbour, by one rounded operation on operands that selects choose. `exp2m1f` and `exp10m1f` are not next to `x` there: the block computes `x·(L + C·x)` in binary64, with `L` next to `log b` and `C` next to `(log b)²/2` ([`QuickLin.lean`](../Mathri/Expm1/F32/QuickLin.lean)). A large `x` is the third case of the same selects. The fast path of `p0` and `p14` starts at the bound of the block, so that one predictable test decides. Outside round-to-nearest `p0`, `p3` (`p4`) and `p14` run `mathri_<f>_p0_any`, the program of `cr` with the family's `+∞`, behind the same block.

The SPMD versions have no such block: there the slow path is printed in place, as vector code (`mathri_<f>_cr_vec`, `Mathri.<F>.F32.CR.GenVec`, and `mathri_<f>_p0_tab_dir`), instead of a call for each lane.

## Interval versions in the directed modes

With FMA `exp2f_in`, `expf_in`, `expm1f_in` and `exp2m1f_in` run the kernel of `cr` above, in the caller's mode, on the fast path of `cr` ([`DirFn.lean`](../Mathri/Exp2/F32/IN/DirFn.lean), and `Mathri.<F>.F32.IN.DirTab`):

    y = K(x);  c = (float)y
    c = y                 the slow path (a cold call): `2^x` and `2^x - 1` are exact at an integer
    otherwise             [c⁻, c] if y < c, else [c, c⁺]

There is no second evaluation and no neighbour test. `y` lies in the cell of `f(x)` on the 25-bit grid, by the axiom of `cr`, so no binary32 lies between the two, and the ends of `y` are those of `f(x)` (`Mathri.FastM.CellKer.enclX` in [`CellKer.lean`](../Mathri/Exp2/F32/CR/CellKer.lean)). For the inputs that the axiom lists the ends are evaluated in each mode and compared with the two directed roundings (`evalIn`). The theorem holds in round-to-nearest too, where the neighbour test of each function comes first.

## `sinhf`, `coshf`

Below `255/128`, `x = k/128 + r` with the reduction of `exp2f`, and the addition theorem on the pair `S = sinh(k/128)`, `C = cosh(k/128)`:

    c = fma(r2, h1, h0);  g = fma(r2, g1, g0);  sr = fma(r·r2, g, r)
    sinhf:  y = fma(C, sr, fma(S·r2, c, S))
    coshf:  y = fma(S, sr, fma(C·r2, c, C))

There is no division and no second exponential. From there up, `E` is the kernel of `expf` at `|x|`, and `y = ±(E/2 - 1/(2E))` or `E/2 + 1/(2E)`. Below `2^-7` the first kernel would cancel (and in the directed modes its reduction rounds), so a polynomial in `x` alone answers there: `fma(x, w, x)` with `w = fma(z, g, -2^-53)`, and `fma(z, c, 1)`, `z = x²`. The `-2^-53` is for `sinh 0x1.250bfep-11`, whose nearest binary64 is the middle of two binary32. The kernel of the table checks each pair against powers of a rational enclosure of `e^(1/128)` (`scOK`).

## `tanhf`

No division either. Each binade from `2^-5` to `8` has 16 cells, and each cell its own polynomial of degree 7 in the distance `r` to its centre `c`:

    ax = ux & 0x7fffffff
    a  = ((ax - 0x3d000000) >> 19)·8                       the first entry of the row
    r  = ofBits(ax) - ofBits((ax & 0xfff80000) + 0x40000)   exact in binary32
    y  = Estrin's scheme on TH[a … a+7], with the sign of x

For `2^-12 ≤ |x| < 2^-5`, `y = x + x·x²·(t0 + … + t4·x^8)`.

For `|x| < 2^-12` and for finite `|x| ≥ 10`, the program evaluates the corresponding
expression of the general kernel inline. The first one multiplies by a binary64 number
just below one, the second rounds a signed binary64 number close to one. This lets an
SPMD call on a mixture of the two finish without calling a scalar helper per lane.
Only `8 ≤ |x| < 10` and nonfinite inputs still go through the cold call.
[`tanhEndFn_spec`](../Mathri/Sinh/F32/CR/TanhSpec.lean) identifies both paths with
the original program in every rounding mode.

The rows are checked by the kernel of Lean ([`TanhRow.lean`](../Mathri/Sinh/F32/CR/TanhRow.lean)). As

    (P(r) - tanh(c + r))·(cosh r + T·sinh r) = P(r)·(cosh r + T·sinh r) - (T·cosh r + sinh r),    T = tanh c,

the right side is a polynomial in `r` once `cosh` and `sinh` are replaced by their Taylor polynomials, and the factor on the left is at least `7/8`. The sum of the magnitudes of its Chebyshev coefficients on the cell bounds it (`polyLe_spec`), with `T` from a rational enclosure of `e^(2h)`. This leaves at most `11.6` units of `2^-52`; three roundings at full scale make the rest.

## Modules

The shared ones are in `Mathri/Exp2/F32/CR/` (namespace `Mathri.FastM`): `FastM` (the fast path and the listed inputs), `RedM`, `RedInv` (the reductions), `TabM`, `LowTab` (the tables), `ExpPoly`, `Tail8`, `Tail7`, `M1` (the kernels). Each function has its kernel and the promise in `TabSpec`, and its certified function in `GenTab`; the hyperbolic ones are `Mathri.Sinh.F32.CR.{HypTab, HypKer, HypSpec, TabSpec, GenSinh, GenCosh}` and `{TanhRow, TanhKer, TanhCell, TanhSmall, TanhSpec, GenTanh}`. [`tools/gen/exp/gen_exptab.py`](../tools/gen/exp/gen_exptab.py) writes the tables, coefficients and listed inputs.

[`tests/proto/exp32`](../tests/proto/exp32) holds C prototypes of the kernels with their own tests and benchmark.

## Tests

The C printed from Lean, before `c/` had it, on the cloud machine of [Timings](#timings), with no wrong result:

- With FMA, `tools/check_c.py`: on every binary32, against MPFR's tables, the 16-lane version in all four rounding modes and the scalar in the three directed ones; the other widths against the scalar on samples; the exception flags. The scalar in round-to-nearest was compared with CORE-MATH, also on every binary32.
- Without FMA, where the programs are the ones before: `exp2m1f` and `exp10m1f`, whose printed file changed there, on every binary32 in all four modes; the other seven on a sample of 3.2 million.
- The Lean model against the C on 20,000 random words of each function.
