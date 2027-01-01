# `mathri_logcosh_*`: `log(cosh x)` in binary64

`logcosh x = log(cosh x)` (`Mathri.Special.Logcosh.logcosh`), about `x²/2` near `0` and `|x| - log 2` far out. The
binary32 functions are in [logcosh.md](logcosh.md).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#logcosh"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logcosh.ryzen-9700x.svg" alt="logcosh on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#logcosh"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/logcosh.apple-m4.svg" alt="logcosh on Apple M4" width="49%"></a>
</p>

## Accuracy

| Function | Accuracy | Rests on |
| --- | --- | --- |
| `mathri_logcosh_p0` | faithful (within an ulp), in round-to-nearest | no axiom |
| `mathri_logcosh_pN` | run `mathri_logcosh_p0` | |

Every finite input has a finite result. `±0` gives `+0`, `±∞` gives `+∞`, NaN gives NaN. The bound holds down to
underflow: a result below `2^-1022` is within a subnormal ulp. There is no `_cr` (no search of the hardest cases
has been run), no `_in` and nothing outside round-to-nearest.

## The program

On `a = |x|` (`Mathri/Special/Logcosh/F64/Fn.lean`):

    a < 2^-26      (a/2)·a                        the next term, -a⁴/12, is below half an ulp's share
    a < 1/2        h·h/2 + ((a - h)·(a + h)/2 + a⁴·P(a²))
                                                  h is a's top 26 bits, h·h/2 exact; P of degree 10
    a < 22         log(s + l), as K(s, l/s)       s + l = cosh a, a double-double from the exp kernel;
                                                  K the kernel of log with an addend
    finite a       a - log 2                      log(1 + e^(-2a)) < 2^-62
    otherwise      a                              +∞ and NaN

The FMA and FMA-free programs differ in the two kernels only (those of `exp` and of `log2`).

## The proof

* The polynomial path (`Mathri/Special/Logcosh/F64/Poly.lean`): the derivative of
  `log cosh a - a²/2 - a⁴·P(a²)` is `tanh a - a·Q(a²)`, and `sinh a - a·Q(a²)·cosh a` is, up to Taylor's
  remainders, a polynomial that a Chebyshev certificate bounds. So the approximation is within `a²/2^57`. `P` and
  the certificate are written by `tools/gen/hyp/gen_logcosh.py`.
* The rounding errors of the paths are in `Mathri/Special/Logcosh/F64/Err.lean` (below `1/2`) and `Core.lean`
  (above), which ends in `Mathri.Special.Logcosh.F64.lcF_spec`.

## Tests

`tests/ext_logcosh64.c` compares the function and its SPMD versions with MPFR (`tools/check_ext.py`).
