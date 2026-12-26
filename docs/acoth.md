# `mathri_acothf_*` and `mathri_acoth_*`

`acoth(x) = atanh(1/x)` for `|x| > 1`: `±1` give `±∞` (division by zero), `±∞` give `±0`, `|x| < 1` and NaN
give NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_acothf_p0` | within 1 ulp | `Mathri.Special.Acoth.F32.P0.Gen.certified` |
| `mathri_acoth_p0` | within 1 ulp | `Mathri.Special.Acoth.F64.P0.Gen.certified` |
| `mathri_acoth_p2` (work version) | within 4 ulp | `Mathri.Special.Acoth.F64.P2.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acoth_p0` | ±(1, 1+π/2] | 118 / 29.7<br>(118 / 29.6) | 196 / 201<br>(196 / 201) | 196 / 201<br>(196 / 201) | 196 / 201<br>(196 / 201) |
| | All (log-uniform) | 30.2 / 5.6<br>(30.2 / 5.7) | 110 / 110<br>(111 / 109) | 111 / 109<br>(111 / 110) | 111 / 111<br>(111 / 109) |
| `mathri_acoth_p0_x2` | ±(1, 1+π/2] | 100 / 18.6<br>(100 / 18.9) | 182 / 93.7<br>(182 / 93.7) | 182 / 93.6<br>(182 / 93.6) | 182 / 93.6<br>(182 / 93.6) |
| | All (log-uniform) | 27.2 / 4.2<br>(27.2 / 4.2) | 110 / 55.0<br>(111 / 55.2) | 111 / 55.5<br>(110 / 55.2) | 111 / 55.1<br>(111 / 55.5) |
| `mathri_acoth_p0_x4` | ±(1, 1+π/2] | 131 / 17.4<br>(131 / 17.4) | 224 / 54.3<br>(224 / 54.1) | 224 / 53.8<br>(224 / 54.0) | 223 / 54.3<br>(223 / 54.1) |
| | All (log-uniform) | 58.2 / 5.7<br>(58.1 / 5.7) | 149 / 33.7<br>(149 / 33.6) | 149 / 33.8<br>(149 / 33.8) | 148 / 33.9<br>(149 / 33.7) |
| `mathri_acoth_p0_x8` | ±(1, 1+π/2] | 166 / 16.5<br>(167 / 16.3) | 272 / 32.3<br>(271 / 32.6) | 270 / 32.2<br>(271 / 32.6) | 271 / 32.1<br>(270 / 32.5) |
| | All (log-uniform) | 78.1 / 6.0<br>(78.2 / 6.0) | 181 / 21.0<br>(181 / 21.0) | 181 / 21.0<br>(181 / 21.0) | 181 / 21.0<br>(181 / 21.0) |
| `mathri_acothf_p0` | ±(1, 1+π/2] | 137 / 37.7<br>(137 / 37.7) | 216 / 221<br>(216 / 220) | 216 / 220<br>(216 / 221) | 216 / 221<br>(216 / 221) |
| | All (log-uniform) | 85.0 / 28.1<br>(85.2 / 28.0) | 162 / 165<br>(162 / 165) | 162 / 165<br>(162 / 165) | 162 / 165<br>(162 / 165) |
| `mathri_acothf_p0_x4` | ±(1, 1+π/2] | 139 / 22.1<br>(139 / 22.1) | 219 / 55.7<br>(219 / 55.7) | 219 / 55.7<br>(219 / 55.6) | 219 / 55.6<br>(219 / 55.7) |
| | All (log-uniform) | 136 / 23.0<br>(136 / 23.1) | 217 / 55.0<br>(217 / 55.0) | 217 / 55.0<br>(216 / 54.9) | 217 / 54.9<br>(217 / 55.0) |
| `mathri_acothf_p0_x8` | ±(1, 1+π/2] | 212 / 20.7<br>(212 / 20.7) | 309 / 38.0<br>(312 / 37.9) | 312 / 38.0<br>(312 / 38.0) | 312 / 37.8<br>(313 / 37.8) |
| | All (log-uniform) | 229 / 22.8<br>(230 / 22.8) | 325 / 39.9<br>(325 / 40.0) | 325 / 39.9<br>(325 / 39.9) | 326 / 39.9<br>(325 / 39.9) |
| `mathri_acothf_p0_x16` | ±(1, 1+π/2] | 386 / 23.4<br>(388 / 23.4) | 502 / 30.8<br>(504 / 30.8) | 502 / 30.8<br>(503 / 30.9) | 502 / 30.8<br>(501 / 30.8) |
| | All (log-uniform) | 405 / 24.3<br>(406 / 24.3) | 520 / 31.9<br>(521 / 32.0) | 521 / 32.0<br>(522 / 32.1) | 521 / 32.0<br>(521 / 32.0) |

## `mathri_acoth_p0`

`Mathri/Special/Acoth/F64/P0/Fn.lean`, with `a = |x|`, on the FMA-free double-double logarithm of `atanh_p0` (`log X + c`,
rounded once):

    1 < a < 3·2^25:   (log X + (T/X + e))/2     d = a - 1 (exact), q = 2/d rounded, X + T = 1 + q (exact)
    3·2^25 ≤ a:       1/a

The rounding of `q` alone would cost an ulp. Its residual `2 - q·d` is exact (Dekker's product), and
`e = (2 - q·d)/(d + 2)` is the first-order term of `log(1 + 2/d) - log(1 + q)`, right to about `2^-101`
(`Mathri.Real.log1p_recip`), so that only the last rounding counts.

## `mathri_acoth_p2` and `mathri_acothf_p0`

With `a = |x|`, the binary64 program (`Mathri/Special/Acoth/F64/Fn.lean`) is

    1 < a < 2^53:   log1p(2/(a - 1))/2
    2^53 ≤ a:       1/a

on the FMA-free `log1p_p0`. `a - 1` is exact below `2^53`, so near `1`, where `1/a` would lose the accuracy
of `a - 1`, only the quotient is rounded. A relative error of the argument of `log(1 + ·)` is no larger in the
result (`Mathri.Real.SubHom.err`: the function is concave and `0` at `0`), so the quotient costs one ulp
and `log1p_p0` two at most (`Mathri.F64.near_ulp`). From `2^53` up `acoth a = 1/a` to `2^-53`, relative.

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.
