# `mathri_cot_*`, `mathri_csc_*`, `mathri_sec_*`: binary64 `cot`, `csc`, `sec`

`mathri_cot_p0`, `mathri_csc_p0` and `mathri_sec_p0` are within one ulp of `cos(x)/sin(x)`, `1/sin(x)` and `1/cos(x)` at every finite binary64, with no axiom. `cot` and `csc` give ±∞ at ±0 (division by zero) and where the result overflows, `0 < |x| ≤ 2^-1024`; `sec(±0) = 1`; NaN and ±∞ give NaN. The hardest cases of these functions in binary64 are not known, so there is no `_cr` and no `_in`. The binary32 functions are in [cotf.md](cotf.md).

## Timings

Not measured yet.

## The program

The three share one program without FMA (`Mathri/Special/Cot/F64/P0`), for both ladders:

    |x| ≤ 2^-1024      ±∞                                       (cot, csc)
    |x| < 2^-27        1/x (cot, csc), 1 (sec)
    |x| < 64           Cody–Waite, then the kernel
    otherwise          Payne–Hanek on |x|, then the kernel, negated for x < 0 where the function is odd

The reductions and the kernel are those of the FMA-free [`mathri_tan_p0`](tan.md): the pair kernel of `mathri_sin_cr` gives `sin x` and `cos x` as double-doubles within `41·2^-64` relatively. The numerator (`cos x`, or 1) and the denominator are divided as double-doubles, which is within `2^-56` of the function (`Mathri.Tan.tqn_spec`), and the last addition rounds once.

Below `2^-27`, `|1/x - f(x)| ≤ 2^-55·|1/x|` for `cot` and `csc`: less than half an ulp, so `RN(1/x)` is within one.

## Tests

`tests/ext_cot.c`, `tests/ext_csc.c` and `tests/ext_sec.c` compare the public names with MPFR (`tools/check_ext.py`).
