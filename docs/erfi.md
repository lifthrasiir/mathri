# `mathri_erfi_*`: binary64 `erfi`

`erfi(x) = 2/√π·∫₀ˣ e^(t²) dt = -i·erf(ix)`, the imaginary error function: odd and increasing, `±0`
give `±0`, `±∞` give `±∞`, NaN gives NaN. It overflows from `|x| ≈ 26.71` on, where the result is `±∞`.

`mathri_erfi_p5` is within `2^5` ulp on every finite input, with no axiom
(`Mathri.Special.Erfi.F64.erfiD_spec`); `±∞` is returned only where a value within `2^5` ulp of `erfi(x)` lies
beyond the largest finite one (`Mathri.F64.Close64`). There is no more accurate program: that needs
the exponential and its products beyond binary64, and `_cr` and `_in` a search of the inputs hardest
to round.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#erfi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfi.ryzen-9700x.svg" alt="erfi on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#erfi"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfi.apple-m4.svg" alt="erfi on Apple M4" width="49%"></a>
</p>

## The program

`Mathri/Special/Erfi/F64/P5/Fn.lean`, with `a = |x|`, `E(t) ≈ e^t` by `exp`'s table and polynomial of every
mode (`Mathri.Exp.expC`):

    a < 7/16:             x·Q(x²)                          erfif's series
    7/16 ≤ a < 26.75:     a² = Xh + Xl, Xh exact           (Mathri.Erfc.c64Sq)
                          K = ((P_i(a - C[i])·E(Xl))·E(Xh/2))·E(Xh/2),  i = ⌊16a⌋ - 7
                          with the sign of x
    beyond:               ±∞

`P_i` is a polynomial of degree 8 for `g(a) = e^(-a²)·erfi(a)` on a cell of width 1/16, certified as in
[erfif.md](erfif.md): the chain of finer polynomials, which the equation `g' = 2/√π - 2x·g` ties to
`g(0) = 0`, runs over 428 cells up to `26.75` (`tools/gen/erf/gen_erfif.py data64`).

`e^(a²)` would lose up to `a²` ulp to the rounding of its argument; the split square avoids it. The
exponential in two halves keeps every product but the last away from the overflow, which matters as
`e^(a²)` exceeds `2^1024` before `erfi(a) ≈ e^(a²)/(√π·a)` does.

In units of `2^-54`, of which an ulp is at least 2, the program loses 16 in `P_i`, 6 and twice 5 in
the exponentials and 4.5 in each of the three products: 46.

With FMA, the exponentials and both polynomials use it.

In RD, RU and RZ, `mathri_erfi_p5` changes no rounding mode: it runs the FMA-free program in the caller's
mode (`Mathri.Special.Erfi.F64.AnyMode.try_spec`), but for `26.5 ≤ |x| < 26.75`, where the last
product could round down to the largest finite value, and for `±∞` and NaN. These run in
round-to-nearest.
