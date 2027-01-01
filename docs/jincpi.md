# `mathri_jincpif_*`, `mathri_jincpi_*`: `2·J₁(πx)/(πx)`

`jincpi(x) = 2·J₁(πx)/(πx)`, and `1` at `0`, with `J₁` the Bessel function of the first kind (docs/besselj.md): what
`sin(πx)/(πx)` is to a slit, this is to a disc. It is the Fourier transform of a uniform disc of diameter 1 and mass 1, and its square is the Airy
pattern of a round aperture. Other libraries scale it otherwise: `J₁(x)/x`, with `1/2` at `0`, is also called `jinc`. It is
even, at most 1 in magnitude, and has its first zero at `x ≈ 1.2197`.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#jincpif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/jincpif.ryzen-9700x.svg" alt="jincpif on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#jincpif"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/jincpif.apple-m4.svg" alt="jincpif on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#jincpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/jincpi.ryzen-9700x.svg" alt="jincpi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#jincpi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/jincpi.apple-m4.svg" alt="jincpi on Apple M4" width="49%"></a>
</p>

## What it promises

`mathri_jincpif_p0` and `mathri_jincpi_p0` are within an ulp at every finite `x`, next to the zeros and at the largest `x` too, subnormal
results included, with FMA and without, and with no axiom but Lean's three (`Mathri/Special/Jincpi/F32/P0/Gen.lean`, `Mathri/Special/Jincpi/F64/P0/Gen.lean`). `±0` give 1, `±∞` give `+0`, NaN gives NaN. A value that
rounds to a zero may have either sign.

In binary64 the result is subnormal from `x ≈ 2^680` on and rounds to 0 a little beyond `2^715`.

There is no `_cr` or `_in` version: the hard cases have not been searched.

## The binary32 program

`Mathri/Special/Jincpi/F32/Fn.lean`, in binary64, for `a = |x|`, no less than `2^-30`, below which the value is 1 to far more than
binary32 can tell. With `q = (2/π)/a` it is `J₁(πa)·q`, rounded once, and `J₁(πa)` comes from the table and the constants of `j1f`:

    a < 31/4     the row of πa, a polynomial in z = πa - c about its centre c
    a ≥ 31/4     an amplitude times the sine of the distance from the nearest zero, by polynomials in 16/(πa) = 8q

For `z`, `π` is split into `P₁` of 27 bits and `P₂`: `a·P₁` is exact, its difference to `c` nearly so, and `a·P₂` is added at the end. Next to a
zero of the function that leaves `z` a relative error of about `2^-51`.

For the far path, `πa` modulo `π` is `π` times `a` modulo 1: a sum with `2^31` and a shift give it exactly as a 64-bit integer,
without the tables that `j1f` needs. From `2^24` on every `a` is an even integer, and the integer is the same for all.

Outside round-to-nearest `mathri_jincpif_p0_any` runs the scheme in the caller's mode (`Mathri/Special/Jincpi/F32/P0/Any.lean`), as `j1f` does (docs/besselj.md).

### The proof

* The rows are those of `j1f`, checked again with the rows a little wider, and with a lower bound of `|J₁|` against the error of `z`
  (`Mathri/Special/Jincpi/F32/Row.lean`, `Cert/Row.lean`).
* The far path is a case of the theorem for `j1f` (`far_core`), which needs the distance of `πa` from the zeros of its leading form
  (`Mathri/Special/Jincpi/F32/Dist.lean`). Below 1024 the two binary32 numbers around each zero are checked (`Cert/Dist.lean`). From there on `a` is
  `n + 1/4`, where the phase `φ ≈ 3/(8πa)` alone is the distance, or a multiple of its last place away from it, which is more than `φ`.

Outside round-to-nearest, with FMA, `mathri_jincpi_p0` first tries `mathri_jincpi_p0_any` in the caller's mode (`F64/P0/Any.lean`). It decides below `2^-28` (1), from
`2^55` to `2^678` (the last line above, `F64/BigK.lean`, `F64/Big.lean`) and from `2^715` on (0), and gives NaN elsewhere, where the program runs with the mode changed.

### Tests

`tests/ext_jincpi.c` compares with MPFR in the four rounding modes, scalar and SPMD (`tools/check_ext.py`).

## The binary64 program

`Mathri/Special/Jincpi/F64/Fn.lean`, for `a = |x|`:

    a < 2^-28      1, chosen by a select
    a < 255/16     a row of a table: J₁(πa) about a centre, as a pair, times (2/π)/a
    a ≥ 255/16     (2√2/π²)·a^(-3/2)·β·sin(πa + φ + 7π/4), a function of its own
    a ≥ 2^55       -(2/π²)·a^(-3/2), with FMA: πa is a multiple of 2π there, and φ is below 2^-57

**Rows.** The table has 128 rows of 16 words (16 KB), one for each multiple of `1/8`, and the addition of a constant to `a` gives the number of the nearest. The rows
are in `a`, not in `πa`, so that `z = a - c` is exact. Where the function has a zero in the row, `c` is the binary64 next to it. The quotient `(2/π)/a` is a pair
as well, and the product is rounded once.

**Far path.** The modulus `β` and the phase `φ` are those of `J₁` (docs/besselj.md) for `πa`, as polynomials in `1/a`, and so are the table of `sin` and `cos` at the
multiples of `π/128` and the path next to the zeros. What differs is the reduction: `128a` modulo 256 is a shift of the significand, exact, and 0 for the
largest `a`. The root and the division are taken of `B` in `a = B·4^k`, `1 ≤ B < 4`; the result is scaled by `2^-3k` in two steps, the second of which rounds the subnormal ones.

Within half a step of a multiple of `π` in `πa + 7π/4` (by a branch) another function goes on, with the fraction of `a` and `φ` in pairs.

### The proof

* The rows are checked as those of `j1` are (`Row.lean`, `Cert/Row.lean`), and so is that `|J₁(πa)| ≥ 2^-200` at every `a` of a row (`Cert/Low.lean`), without which the
  tiny errors of the product could not be counted in ulps (`RowOut.lean`).
* The far path needs a lower bound of the distance of every `a` from the zeros of the asymptotic form (`Near.lean`): below
  `2^25` from the descent for blocks of consecutive numbers (docs/besselj.md), beyond from the grid, as the zeros are `n + 1/4 - φ/π` with a small `φ`.
* `Range.lean` joins the ranges.

### Tests

`tests/ext_jincpi.c` compares with MPFR in the four rounding modes, scalar and SPMD: everywhere, at the ends of the rows and of the ranges, 16 binary64 numbers on each side of
zeros up to `2^47`, at `n + 1/4`, at every power of 2 from `2^52` to `2^715`, and where the result is subnormal.
