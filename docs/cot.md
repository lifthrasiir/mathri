# `mathri_cot_*`, `mathri_csc_*`, `mathri_sec_*`: binary64 `cot`, `csc`, `sec`

`mathri_cot_p0`, `mathri_csc_p0` and `mathri_sec_p0` are within one ulp of `cos(x)/sin(x)`, `1/sin(x)` and `1/cos(x)` at every finite binary64, with no axiom. `cot` and `csc` give ±∞ at ±0 (division by zero) and where the result overflows, `0 < |x| ≤ 2^-1024`; `sec(±0) = 1`; NaN and ±∞ give NaN. The hardest cases of these functions in binary64 are not known, so there is no `_cr` and no `_in`. The binary32 functions are in [cotf.md](cotf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_cot_p0` | [-π/2, π/2] | 85.5 / 21.8<br>(85.5 / 21.8) | 170 / 170<br>(171 / 171) | 172 / 171<br>(171 / 171) | 172 / 171<br>(171 / 170) |
| | All (log-uniform) | 94.2 / 30.8<br>(94.3 / 31.1) | 178 / 180<br>(177 / 179) | 179 / 180<br>(177 / 179) | 178 / 180<br>(177 / 178) |
| `mathri_cot_p0_x2` | [-π/2, π/2] | 93.5 / 18.5<br>(96.0 / 18.5) | 179 / 93.1<br>(179 / 93.2) | 179 / 93.2<br>(179 / 93.2) | 179 / 92.6<br>(179 / 93.2) |
| | All (log-uniform) | 149 / 41.0<br>(148 / 40.6) | 230 / 117<br>(233 / 119) | 230 / 118<br>(232 / 118) | 230 / 117<br>(232 / 118) |
| `mathri_cot_p0_x4` | [-π/2, π/2] | 138 / 18.1<br>(137 / 18.1) | 223 / 54.3<br>(223 / 53.8) | 222 / 54.1<br>(221 / 53.8) | 222 / 54.3<br>(221 / 54.1) |
| | All (log-uniform) | 234 / 42.3<br>(234 / 42.3) | 319 / 78.2<br>(320 / 78.4) | 319 / 78.3<br>(320 / 78.3) | 319 / 78.2<br>(319 / 78.3) |
| `mathri_cot_p0_x8` | [-π/2, π/2] | 176 / 17.5<br>(176 / 17.4) | 282 / 34.1<br>(282 / 34.0) | 281 / 34.2<br>(282 / 34.0) | 282 / 34.2<br>(282 / 34.1) |
| | All (log-uniform) | 370 / 40.5<br>(369 / 40.6) | 481 / 59.0<br>(481 / 59.0) | 481 / 59.0<br>(481 / 59.0) | 481 / 58.9<br>(481 / 59.0) |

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
