# `mathri_erfinv_*` and `mathri_erfinvf_*`: the inverse of `erf`

`erfinv(x) = erf⁻¹(x)` for `|x| < 1` (`Mathri/Special/Erfinv/Spec.lean`): `±0` give `±0`, `±1` give `±∞` (division by zero), `|x| > 1`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: `|erf⁻¹ x|` is below 4 on binary32 and below 6 on binary64.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_erfinvf_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Erfinv.F32.CR.Gen.cr`, `certifiedIn` | `Mathri.TMD.erfinvf_cell` |
| `mathri_erfinvf_in` | strict enclosure | `Mathri.Special.Erfinv.F32.CR.Gen.certifiedIn` | `Mathri.TMD.erfinvf_cell` |
| `mathri_erfinvf_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | as `_cr`, whose program they run | as `_cr` |
| the work version `mathri_erfinvf_p0` | within one ulp | `Mathri.Special.Erfinv.F32.P0.Gen.p0` | none |
| `mathri_erfinv_pN`, `N ≥ 2` | within 2<sup>N</sup> ulp | `Mathri.Special.Erfinv.F64.P2.Inst.erfinv` | none |

The binary64 family has no `_cr` and no `_in`: no search has decided its hard cases. Its names start at `_p2` because no more accurate program is proved. Not timed yet.

`erfcinv` ([erfcinv.md](erfcinv.md)) and `ndtri` ([ndtri.md](ndtri.md)) run the same kernels.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#erfinv"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfinv.ryzen-9700x.svg" alt="erfinv on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#erfinv"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfinv.apple-m4.svg" alt="erfinv on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#erfinvf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfinvf.ryzen-9700x.svg" alt="erfinvf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#erfinvf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfinvf.apple-m4.svg" alt="erfinvf on Apple M4" width="49%"></a>
</p>

## The program

`erfinv`, `erfcinv` and `ndtri` share a kernel, with FMA or without (`Mathri/Special/Erfinv/F64/Row/`), on one table of 256 rows of 10 coefficients. With `z = erf(y)` for the result `y`:

    |z| ≤ 1/2:                 y = z·P(z² - j/128)         33 rows, j = 0 … 32
    q = 1 - |z| ≥ 2^-22:       y = ±P(q - c)               168 rows, 8 to a binade of q
    q = -log(1 - |z|) below:   y = ±P(q - c)               45 rows, 8 to a binade of q

The row of `q` is the first 15 bits of its word, `c` that word with the next bit set, so that neither needs a table; the rows of `z²`, whose index an addition of `1.5·2^45` leaves in the low bits, are in the gap between those of the two `q`. The cases thus differ only in a row, an argument and a factor, three selects, and `P`, of degree 9 by Estrin's scheme, is the same code for all inputs. The logarithm, the FMA-free one of `log_p0` as a pair, is out of line. The error is at most 3.25 · 2<sup>-53</sup> relatively, hence 4 ulp.

`|x| < 2^-27` is `x·√π/2` in `erfinv`. The inputs that are left (the ends of the domain, and the subnormal ones of `erfcinv` and `ndtri`) take, out of line, the program below.

## The older program

This one (`Mathri/Special/Erfinv/F64/Fn.lean`) has no FMA, is proved in every rounding mode, and is what `_p2` runs in the directed ones, in the caller's mode ([`Mathri/Special/Erfinv/F64/AnyMode/Prog.lean`](../Mathri/Special/Erfinv/F64/AnyMode/Prog.lean)). The binary32 functions run that program on the inputs that their kernel leaves. In round-to-nearest the older one is:

    |x| < 1/2:         z = x·x - 1/8,  y = x·(c₀ + z·(c₁ + … + z·c₂₀))
    1/2 ≤ |x| < 1:     u = 1 - |x|                         exact
                       s = -log u                          log_p0 without FMA
                       v = s·2^(2-e) - C                   the product exact
                       y = c₀ + v·(c₁ + … + v·c₁₂),        with the sign of x

In the tail `y = erfc⁻¹(e^(-s))` grows like `√s`, so that a few cells cover every `u` down to `2^-1074`, which `erfcinv` needs: 8 a binade of `s`, 88 from `1/2` to `1024`, a row of 16 words each. The top bits of the word of `s` are the index. `C` is close to the middle of its cell, moved until `erfc⁻¹(e^(-κC))` is all but a binary64: `c₀` then has almost no error of its own.

The work version of the binary32 function is this program between two conversions, so that one rounding matters; `_cr` and `_in` have a [kernel of their own](#the-binary32-kernel) in front.

## The binary32 kernel

`erfinvf`, `erfcinvf` and `ndtrif` share a kernel in binary64 arithmetic, within 2<sup>-39</sup> relatively (`Mathri/Special/Erfinv/F32/Row/`). It is the binary64 one with less precision: rows of 8 coefficients (degree 7), `q = 1 - |z|` from `2^-24` on in 184 rows, `-log(1 - |z|)` below in 22, with the logarithm of `powf`. `erfinvf` never needs that one.

A binary64 this close to `y` decides the rounding unless it is near a binary32 value or a midpoint: a test of 28 bits of its word, which 1 input in 4096 fails. Those take the older binary64 program in two words (`AnyMode/Prog.lean`), which is right in every mode, with the exceptions of the axiom. So does `|x| < 2^-124` in `erfinvf`, where the result may be subnormal. With FMA `_cr` has a program with it, `_in` runs the FMA-free one everywhere.

## Correct rounding (binary32)

`mathri_erfinvf_cr` runs the kernel above. For the inputs it leaves, it looks the word of `x` up among the exceptions (a perfect hash) and rounds the binary64 listed there, else that of the binary64 program. `mathri_erfinvf_in` gives the two binary32 around it. Every step is proved in every rounding mode, so both run in the caller's mode, without a guard. `Mathri/Special/Erfinv/F32/Cell.lean` proves this for the three functions at once: the binary64 program is within 2<sup>-50</sup> relatively, and the axioms say that, but for the exceptions, no point of the grid of binary32 values and midpoints is that close to the result.

`tools/tmd/tmd_erfinvf_cell.c` decides the axioms for every input. MPFR alone would take hours; the tool therefore first runs the binary64 program, whose error is a theorem without an axiom, and lets MPFR decide each input that this puts within 2<sup>-47</sup> of the grid, from the signs of `erf(y) - x` or `erfc(y) - x` at two points 2<sup>-99</sup> apart. So the inputs left out rest on that theorem and on the compiled C of the program, not on MPFR. 5 to 10 s a function on a 4-core cloud x86 machine:

| Function | Inputs | Decided by MPFR | Listed |
|---|---|---|---|
| `erfinvf` | 1065353215 (`0 < x < 1`) | 512 | 8 |
| `erfcinvf` | 1073741822 (`0 < x < 2`, not 1) | 529 | 45 |
| `ndtrif` | 1065353214 (`0 < x < 1`, not 1/2) | 508 | 43 |

`tools/gen/erf/gen_erfinvf_cr.py` writes the axioms and the exceptions from its output.

## The proof

Nothing here needs a bound of `erf⁻¹` itself: `erf⁻¹` is the solution of a differential equation (`Mathri/Special/Erfinv/Ode.lean`). For a polynomial `p` for `erfc⁻¹(e^(-κ(C + v)))` on `|v| ≤ r` put

    W(v) = 2/(κ√π) · p'(v) · e^(κ(C + v) - p(v)²),        W' = W · D/p',   D = p'' + κp' - 2pp'²

`W = 1` for the exact solution. `D` is a polynomial with rational coefficients, whose size on the cell a sum of absolute values bounds: `W` stays near its value at one point. And `erfc(p(v)) - e^(-κ(C + v))` has the derivative `κe^(-κ(C + v))·(1 - W)`; integrated from the right end of the cell, where it is known, its relative error does not grow, however wide the cell. So a cell needs two numbers at one point, `erfcx(p(r))` and `e^(κ(C + r) - p(r)²)`, from the enclosures of `Mathri.Real.erfcxChk` and FloatLib. FloatLib's Lipschitz bound of `erf⁻¹` turns the error of `erfc(p(v))` into one of `p(v)`. The center is the case `κ = 0`, from the value at 0.

These polynomials (degree 20, coefficients of 110 bits; the center has 44 odd terms) are within 2<sup>-59</sup>; they are only in the certificates. `Mathri/Special/Erfinv/F64/Kernel.lean` compares the program's words with them coefficient by coefficient and adds the roundings and the logarithm's ulp: 3.4 · 2<sup>-53</sup> relatively in the center, 3.95 · 2<sup>-53</sup> in the tail, hence 4 ulp.

`tools/gen/erf/gen_erfinv.py` writes `Mathri/Special/Erfinv/F64/Data.lean` and the certificates `Mathri/Special/Erfinv/F64/Cert/*.lean`, about 20 s each for the kernel.

The proofs of the kernels on small rows, binary64 and binary32, compare each row with a polynomial of higher degree. For `z²` and for `-log` those are the certificates above, shifted (`Mathri/Special/Erfinv/Shift.lean`); for `q = c - v` it is a Taylor polynomial of `erfc⁻¹(c - v)`, checked by the same equation with `κ = 0` (`UCell` in `Mathri/Special/Erfinv/UCell.lean`, the polynomials in `Mathri/Special/Erfinv/Cert/`). The coefficients of the difference in Chebyshev's basis bound it (`Mathri.Erf.chebB`): in powers the bound would be a hundred times larger. `F64/Row/Ker.lean` and `F32/Row/Ker.lean` add the roundings. `tools/gen/erf/gen_erfinv_rows.py` writes the tables and the certificates.

## Tests

`tests/ext_erfinv.c` compares every name, scalar and SPMD, in the four rounding modes with Newton's method on MPFR's `erf` and `erfc` (`tests/ext_erfinv.h`), on random inputs, at the cuts of the domain, at every input the axioms list and on the special inputs.
