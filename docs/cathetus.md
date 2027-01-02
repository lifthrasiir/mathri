# `mathri_cathetusf_*` and `mathri_cathetus_*`: `cathetus(x, y) = √(x² - y²)`

The other leg of a right triangle with hypotenuse `x` and leg `y`. It is defined for `|y| ≤ |x|` and is at most `|x|`,
so it never overflows. `|x| = |y|` gives `+0`; `x = ±∞` with a finite `y` gives `+∞`; a NaN, an infinite `y`
(`cathetus(∞, ∞)` too) or `|y| > |x|` gives NaN.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cathetusf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cathetusf.ryzen-9700x.svg" alt="cathetusf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cathetusf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cathetusf.apple-m4.svg" alt="cathetusf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#cathetus"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cathetus.ryzen-9700x.svg" alt="cathetus on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#cathetus"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/cathetus.apple-m4.svg" alt="cathetus on Apple M4" width="49%"></a>
</p>

## The programs

Neither has an axiom (`Mathri/Special/Cathetus`). The difficulty is the cancellation when `|y|` is close to `|x|`.

* **binary32** (`_cr`) takes both magnitudes to binary64, where the squares are exact, so `x² - y²` is rounded once and
  `√` once. The result is within `1.5·2⁻⁵³` of the true root, which decides the rounding to binary32 unless its low bits
  are those of a midpoint between two binary32 values. Then, in a cold path, the sign of `x² - y² - m²` is computed
  exactly for that midpoint `m`, as in `hypotf`. One program, without FMA, serves every target.
* **binary32** (`_in`, and `_cr` in RD, RU and RZ) takes the `_cr` result `c`, the float nearest the root `h`, and
  finds the side of `h` from the exact sign of `x² - y² - c²`: with `s` the rounded `x² - y²` and `sl` its exact error,
  it is the sign of `(s - c²) + sl`, whose first difference is exact. The ends are `c` and its neighbour on that side
  (`Mathri/Special/Cathetus/F32/IN`). In RD, RU and RZ it first tries the word of `√((a - b)(a + b))`, each operation in
  the caller's mode, [without a change of mode](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan) (`AnyMode.lean`); where
  `|y| < 2⁻¹²·|x|`, about, the ends are `|x|` and the float below it.
* **binary64** (`_p0`, within one ulp) writes `x² - y² = (x - y)(x + y)`. With `a = |x| > b = |y|`, both factors are split
  without error, `s + sl = a - b` and `t + tl = a + b`, and `s·t + (s·tl + sl·t)` is within `2⁻¹⁰¹` of the product,
  relatively, so that its square root is within one ulp. With FMA this is two FMA operations; without, `s·t` takes
  Dekker's product. One test sends `a` outside `[2⁻³⁰⁰, 2³⁰⁰)` and every special input to a cold path, which scales by
  `2^±700` (replacing `b` by 0 when it is more than 60 binades below `a`, where it does not count) and is also right for
  subnormal results.

* **binary64 in RD, RU and RZ, with FMA** ([`AnyMode.lean`](../Mathri/Special/Cathetus/F64/AnyMode.lean)) runs in the
  caller's mode ([why](../DEVELOPING.md#no-change-of-mode-in-the-directed-modes)), without a division. `|y|` with its
  word at least 28 binades below that of `|x|` gives `|x|`. Otherwise, with `|x|` in `[2⁻³⁰⁰, 2³⁰⁰)`, the mode rounds
  `s`, `t`, `p = s·t` and `h = √p` to one side, so that the residual `h² - p - (errors)` is a sum of terms of one sign
  and `h` is corrected with a seed of `1/(2√p)` that is never too small, as in [`hypot`](hypot.md#directed-rounding-modes)
  (`Mathri.F64.rootFix_spec`): within one ulp. On the other inputs (close operands outside that range, and those
  whose result is NaN, a zero or comes from two infinities) the round-to-nearest program runs after a change of the mode.

No correctly rounded binary64 program has been written. Since the function is algebraic, one would need no search of hard
cases: the side of a midpoint can be decided in integers, as in `hypot`.

## Proofs

`Mathri.Special.Cathetus.F32.cathF_spec`, `Mathri.Special.Cathetus.F32.inF_spec` (the strict enclosure) and
`Mathri.Special.Cathetus.F64.cathF_spec`, on every input, and `Mathri.Special.Cathetus.F64.AnyMode.try_spec` in the directed modes. They share
`Mathri/Special/F64/RootFaithful.lean` (the root of a radicand with a relative error below `2⁻¹⁰⁰` is within one ulp),
`Mathri/Special/F64/RootScale.lean` (scaling, and the exact difference) and `Mathri/Special/F32/RootRound.lean`.

## Tests

`tests/ext_cathetus.c` compares with MPFR (`x² - y²` formed with one rounding) on random inputs of every magnitude, on
inputs with `|y|` a few ulps below `|x|`, at the edges of the ranges and, for binary32, on Pythagorean triples
(`tools/check_ext.py`).

## Conventions

The name is pxfm's. `cathetus(x, y)` takes the hypotenuse first. Where `|y| > |x|` the result is NaN.
