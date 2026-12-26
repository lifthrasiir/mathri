# `mathri_silu_*`: binary64 `silu`

`silu(x) = x/(1 + e^-x)`, the sigmoid linear unit, also called swish: `±0` give `±0`, `+∞` gives
`+∞`, `-∞` gives `-0`, NaN gives NaN. No input overflows; the left tail underflows from `x ≈ -715`
down, to `-0` from `x ≈ -752` down.

`mathri_silu_p3` is within `2^3` ulp on every finite input, with no axiom (`Mathri.Special.Silu.F64.siluD_spec`).
There is no more accurate program: `mathri_silu_p0` … `p2` need `e^-x` beyond binary64, and `_cr` and
`_in` a search of the inputs hardest to round.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_silu_p3` | [-π/2, π/2] | 56.0 / 7.5<br>(55.7 / 7.5) | 136 / 137<br>(135 / 136) | 135 / 136<br>(138 / 138) | 135 / 136<br>(135 / 136) |
| | All (log-uniform) | 46.7 / 18.1<br>(47.0 / 18.6) | 126 / 127<br>(129 / 127) | 126 / 127<br>(128 / 128) | 126 / 127<br>(126 / 127) |
| `mathri_silu_p3_x2` | [-π/2, π/2] | 64.3 / 8.1<br>(64.4 / 8.1) | 149 / 76.1<br>(149 / 75.6) | 149 / 76.1<br>(150 / 75.6) | 149 / 75.8<br>(150 / 76.1) |
| | All (log-uniform) | 79.3 / 17.5<br>(79.3 / 17.6) | 161 / 81.6<br>(160 / 82.0) | 162 / 81.2<br>(159 / 80.6) | 159 / 82.0<br>(161 / 82.1) |
| `mathri_silu_p3_x4` | [-π/2, π/2] | 91.8 / 8.6<br>(92.4 / 8.5) | 184 / 43.0<br>(184 / 43.0) | 184 / 43.0<br>(184 / 42.9) | 184 / 43.1<br>(184 / 43.1) |
| | All (log-uniform) | 108 / 12.2<br>(108 / 12.2) | 197 / 46.9<br>(197 / 47.0) | 197 / 46.9<br>(197 / 46.9) | 197 / 46.8<br>(197 / 46.9) |
| `mathri_silu_p3_x8` | [-π/2, π/2] | 99.3 / 8.6<br>(100 / 8.4) | 215 / 26.0<br>(216 / 26.0) | 215 / 26.0<br>(215 / 26.0) | 215 / 26.1<br>(215 / 26.0) |
| | All (log-uniform) | 110 / 9.6<br>(110 / 9.6) | 227 / 27.9<br>(227 / 27.7) | 227 / 27.6<br>(227 / 27.7) | 226 / 27.6<br>(226 / 27.7) |

## The program

`Mathri/Special/Silu/F64/P3/Fn.lean`, with `E(t) ≈ e^t` by `exp`'s table and polynomial of every mode
(`Mathri.Exp.expE`, within `5·2^-54` relatively for `|t| < 690`):

    |x| ≤ 689:            x/(1 + E(-x))
    x > 689, ±0:          x
    -760 ≤ x < -689:      (x·E(x/2))·E(x/2)      ≈ x·e^x; only the last product can underflow
    x < -760:             -0

In units of `2^-54`, of which an ulp is at least 2, the first path loses 5 in `e^-x` and at most 9 in
the sum and the quotient; the tail loses 5 twice and 4 in the products. The underflow of the last
operation adds at most an ulp. No FMA.
