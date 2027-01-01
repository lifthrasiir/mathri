# `mathri_j0f_*`, `mathri_j1f_*`, `mathri_y0f_*`, `mathri_y1f_*` and the binary64 `mathri_j0_*`, `mathri_j1_*`, `mathri_y0_*`, `mathri_y1_*`: `J₀`, `J₁`, `Y₀`, `Y₁`

The Bessel functions of the first and the second kind of the orders 0 and 1, `J_n(x) = 1/π·∫₀^π cos(n·t - x·sin t) dt` and
`Y_n(x)` for `x > 0`: the two solutions of `x²y″ + xy′ + (x² - n²)y = 0` that go as `√(2/(πx))` times the cosine and the sine of
`x - (2n + 1)π/4` for large `x`. They oscillate, with infinitely many zeros. The names are those of POSIX, which has them in
`double` only.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#j0f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/j0f.ryzen-9700x.svg" alt="j0f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#j0f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/j0f.apple-m4.svg" alt="j0f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#j1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/j1f.ryzen-9700x.svg" alt="j1f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#j1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/j1f.apple-m4.svg" alt="j1f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#y0f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/y0f.ryzen-9700x.svg" alt="y0f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#y0f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/y0f.apple-m4.svg" alt="y0f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#y1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/y1f.ryzen-9700x.svg" alt="y1f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#y1f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/y1f.apple-m4.svg" alt="y1f on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#j0"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/j0.ryzen-9700x.svg" alt="j0 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#j0"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/j0.apple-m4.svg" alt="j0 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#j1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/j1.ryzen-9700x.svg" alt="j1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#j1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/j1.apple-m4.svg" alt="j1 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#y0"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/y0.ryzen-9700x.svg" alt="y0 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#y0"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/y0.apple-m4.svg" alt="y0 on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#y1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/y1.ryzen-9700x.svg" alt="y1 on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#y1"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/y1.apple-m4.svg" alt="y1 on Apple M4" width="49%"></a>
</p>

## What they promise

Each `_p0` is within an ulp at every finite `x` (`Y_n`: at every finite `x > 0`), next to the zeros and at the largest `x` too,
subnormal results included, with FMA and without, and with no axiom but Lean's three
(`Mathri/Special/BesselJ/F32/P0/Inst.lean`, `Mathri/Special/BesselJ/F64/P0/Inst.lean`). Near `0`, `Y₁(x) ≈ -2/(πx)` leaves the finite range; `-∞` is given only where the
value, or an ulp more, is beyond the largest finite one.

| | `±0` | `+∞` | `-∞` | `x < 0` |
|---|---|---|---|---|
| `J₀` | 1 | +0 | +0 | `J₀(-x)` |
| `J₁` | `±0` | +0 | -0 | `-J₁(-x)` |
| `Y₀`, `Y₁` | `-∞` | +0 | NaN | NaN, as `Y_n` is not real there |

NaN gives NaN. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The binary32 programs

`Mathri/Special/BesselJ/F32/Fn.lean`, in binary64, for `a = |x|`:

    Y, x < 2^-7    two polynomials in x², one of them times log x
    a < 49/2       a polynomial about the centre of x's row
    a ≥ 49/2       an amplitude times the sine of the distance from the nearest zero

A row has a width of 1, but that `Y` has four a binade from `2^-7` to 8, where it needs no logarithm that way. Where the function has a zero in it, the row's centre `c` is the binary64 next to that zero, and the row gives
`f + (a - c)·h(a - c)` with the tiny `f`, the value at `c`. The subtraction is exact, so the result is as accurate relatively at the
zero as elsewhere.

For a large `a`, `J_n(a) = √(2/(πa))·β·cos θ` and `Y_n(a) = √(2/(πa))·β·sin θ` with `θ = a + φ - (2n + 1)π/4`; `β` and `φ` are
polynomials in `1/a`. The tables of `sinf` give `a` minus the nearest zero of the leading term, modulo `π`, as a 64-bit integer;
`φ` is added to it in binary64. That sum cancels next to a zero of the function, but never by more than the proof allows for.

One rounding to binary32 ends each program.

Outside round-to-nearest each runs the same scheme in the caller's mode, with no change of it (`mathri_j0f_p0_any` and the others,
`Mathri/Special/BesselJ/F32/P0/Any.lean`). The errors of the rows and of the far path are proved for every mode at once, a unit in the last place
of binary64 in place of half of one. What differs is the number of the row, as `x + 2^52` is not the nearest integer there (`x + 1/2 + 2^10` and its integer part), the
logarithm, that of `mathri_log_p0_any`, and the end, a rounding to nearest on the words.

### The proof

* The rows are Taylor's expansions of a solution of the equation about the centre, with a bound of the rest from the equation
  itself (`Mathri/Special/BesselJ/Row.lean`), from enclosures of the values there (`Center.lean`). The rows of `Y` below `1/2`
  have an estimate of their own, for the large coefficient `1/x` of the equation there (`RowLow.lean`).
* The asymptotic series comes from an integral, with a bound of its rest; `φ` and `β` are checked against it as polynomials
  (`asyOK` in `Asym.lean`).
* The relative error next to a zero needs a lower bound of the distance of every binary32 `x` from the zeros of
  `sin θ` or `cos θ`. `Mathri/Special/Real/Window.lean` proves it for blocks of consecutive floats by a descent as in Euclid's
  algorithm, and the certificates (`F32/Cert/Far…`) go through all blocks.
* The value before the last rounding is within `3/2·2^-26` relatively, or `2^-152`, and so its rounding is one of the two
  neighbours of the exact value (`Mathri/Special/F32/RndFar.lean`).

### Tests

`tests/ext_besselj.c` compares with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`), after a check of
MPFR's functions against the integral above and the Wronskian `J₁Y₀ - J₀Y₁ = 2/(πx)`.

## The binary64 programs

`Mathri/Special/BesselJ/F64/Fn.lean`, for `a = |x|`:

    Y, x < 1/2          polynomials in x²/4 and the logarithm as a pair
    a < 44              a row of a table: the function about a centre, as a pair
    a ≥ 44              √(2/(πa)) times the modulus and the sine of the phase, a function of its own
    J₁, a < 2^-60       x/2
    Y, x < 2^-1000      Y₀ (for Y₁ below 2^-449) by a scaled argument, out of line with the other special cases

**Rows.** A table has 128 rows of 16 words (16 KB a function). `J` has a row for each multiple of `π/8`, the nearest to `a`; `Y` has eight a binade from `1/2` to 4
and then those of `J`. A select picks the row of `Y`. A row holds a centre `c`, `f(c)` and `f'(c)` as pairs and eleven more coefficients of a polynomial in
`z = a - c`, which is exact. Where the function has a zero in the row, `c` is the binary64 next to it, so that the result is as accurate relatively at the
zero as elsewhere. The sum is a pair until the last addition.

**Far path.** `J_n(a)` and `Y_n(a)` are `√(2/(πa))·β·sin(a + φ + k·π/128)`, where `k` is 32, 224 or 160: `J₀` and `Y₀` share one function, `J₁` and `Y₁` another. The modulus
`β` is a polynomial in `1/a²`, the phase `φ` is `1/a` times one. The Payne–Hanek reduction of the FMA-free `sin` gives `a` modulo `π/128` as a pair; `φ` is a small pair beside it, and
the sine comes from the table of `sin` and `cos` at the multiples of `π/128`. The square root and the division are taken of a scaled `a`, so
that the largest arguments work like the others.

Within half a step of a multiple of `π` in the phase, where the zeros are, another function goes on (one argument in 128, by a branch). It takes `a + k·π/128`
from the integer reduction with its whole precision, adds `φ`, evaluated in pairs, and has the sine as an odd polynomial, so that its result is right relatively.

### The proof

* The rows are Taylor's expansions, as in binary32, with enclosures of 190 bits; `Mathri.IR.SL` bounds the rounding errors of the program by computation
  (`Ker.lean`, `Row.lean`). The certificates are `F64/Cert/Row…`.
* The asymptotic series is that of binary32 with more terms (`Asym64.lean`, `Cert/AsyF.lean`, `Cert/AsyC.lean`).
* The path next to the zeros needs a lower bound of the distance of every binary64 `x` from the zeros of the asymptotic form. Up to `2^63` it comes from a
  descent as in Euclid's algorithm for blocks of consecutive numbers (`Cert/Blk…`). From `2^63` on `φ(x)` is too small to matter, and the distance is that
  of `4x` from the multiples of `π`: the certificate of the library up to `x < 2^1023`, and a descent of its own for the last binade below `2^1024`, where `4x`
  is beyond that certificate (`Cert/PiTop.lean`).

### Tests

`tests/ext_besselj64.c` compares with MPFR in the four rounding modes, scalar and SPMD: everywhere, at the ends of the ranges, next to 500 zeros and then to zeros up to `3·10^13`,
at `2^63` and in the last binade.
