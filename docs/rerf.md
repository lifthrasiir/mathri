# `mathri_rerff_*` and `mathri_rerf_*`: `rerf(x) = 1/erf(x)`

The reciprocal of the error function: odd, falling from `+∞` at `+0` to `1`. `±0` give `±∞`, `±∞` give `±1` and NaN
gives NaN. For small `x` it is near `√π/(2x)`, which leaves the finite range for the least subnormal arguments: the
result is then `±∞`. The name is pxfm's (`f_rerff`, `f_rerf`).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#rerff"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rerff.ryzen-9700x.svg" alt="rerff on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#rerff"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rerff.apple-m4.svg" alt="rerff on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#rerf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rerf.ryzen-9700x.svg" alt="rerf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#rerf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/rerf.apple-m4.svg" alt="rerf on Apple M4" width="49%"></a>
</p>

## The binary32 programs

`mathri_rerff_cr` and `mathri_rerff_in` (`Mathri/Special/Rerf/F32/CR/Fn.lean`) are the correctly rounded function and
its interval version, on one binary64 core; the directed rounding modes run the interval version, which there first tries
`1/erf x` from a shorter kernel of the caller's mode [without a change of mode](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan)
(`Mathri/Special/Rerf/F32/IN/AnyMode.lean`). There is no `_p0`:
the core of a faithful program would be the same quotient.

    1858553·2^-149 ≤ |x| < 31/8     N/K
    |x| < 1858553·2^-149            ±2^200, which overflows
    |x| ≥ 31/8                      ±(1 + 2^-30)

`K` is the polynomial of `mathri_erff_cr` for the cell of `x` ([erff.md](erff.md)), near `erf x`, with the tables of
that function. `N` is `1`, but `1 + 2^-52` for `|x| = 0x1.5ea3dp-7`, whose quotient would otherwise be a midpoint of
binary32.

* A quotient within `2^-49/erf x` of `1/erf x` rounds like it unless a value or a midpoint of binary32 lies between.
  The axiom (`Mathri/Special/Rerf/F32/CR/TMD.lean`) says that this can happen only for the 18 arguments it lists, and
  gives the cell of each. `tools/tmd/tmd_rerff_cell.c` decides every binary32 argument of the range with MPFR; its output
  is the list.
* At the listed arguments the kernel checks the quotient itself.
* Up to `1858552·2^-149`, `1/erf x` is past `2^128`; from `31/8` on it is between `1` and `1 + 2^-24`. Both are proved
  without the axiom (`Mathri/Special/Rerf/Real.lean`).

## The binary64 program

`mathri_rerf_p0` (`Mathri/Special/Rerf/F64/Fn.lean`) is within an ulp on every finite nonzero input, or `±∞` where a
value within an ulp of the result is past the largest finite one. No axiom.

    2^-30 ≤ |x| < 95.5/16       s + l near erf |x|
                                e = RN(s + l),  d = s + l - e,  q = RN(1/e)
                                r = (1 - q·e) - q·d
                                q + q·r
    |x| ≥ 95.5/16               1
    |x| < 2^-30                 (√π/2)/|x|

* `s + l` is the first stage of `mathri_erf_cr` ([erf.md](erf.md)), with its tables: within `2^-56` relatively. One
  Newton step from the rounded quotient takes both parts into the result
  (`recip_step` in `Mathri/Special/Rerf/Real.lean`). `1 - q·e` is exact with FMA and by Dekker's product without.
* The quotient `(√π/2)/|x|` is taken of `|x|·2^64`, which is not subnormal, and multiplied by `2^64`: only that last
  product can overflow, exactly where the result does. The next term of `1/erf` is `|x|·√π/6`, below `2^-60` of it.
* From `95.5/16` on, `1/erf x` is within `2^-53` of `1`.

With FMA, the directed modes have a program of their own in the caller's mode
([`Mathri/Special/Rerf/F64/AnyMode/`](../Mathri/Special/Rerf/F64/AnyMode/)), within an ulp on every finite input
(`Mathri.Special.Rerf.F64.rerfAny_spec`), no axiom:

    2^-30 ≤ |x| < 95/16         h + r near erf |x|, from the rows in the caller's mode (erf.md);  q = 1/h,
                                p = q·((1 - q·h) - q·r),  then the end `fixDD` of DEVELOPING.md on q + p
    2^-1020 ≤ |x| < 2^-30       q = C/|x|,  t = C - q·|x| (exact),  q + t·(q·K),  C ≈ √π/2, K just below 4/√π
    |x| < 2^-1020               the same on |x|·2^64, times 2^64;  ∞ up to 997802812808685·2^-1074
    |x| ≥ 95/16                 1, by the second line with C for |x|

The last rounding of the second line adds twice the remainder to a quotient that is rounded already: in every directed mode
that ends within an ulp of whatever is near `C/|x|` (`Mathri.F64.fixQ_faithful`,
[`Mathri/F64/ModeQuot.lean`](../Mathri/F64/ModeQuot.lean)), though `C` itself is rounded. Without FMA the directed modes change
the rounding mode.

There is no `_cr` and no `_in` in binary64: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_rerf.c` compares with MPFR, in the four rounding modes, scalar and SPMD, on random inputs of every magnitude,
the arguments of the axiom, and those on both sides of the overflow and of each change of method
(`tools/check_ext.py`).
