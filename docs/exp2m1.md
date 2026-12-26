# `mathri_exp2m1_*`: binary64 `2^x - 1`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `exp2m1` | [-π/2, π/2] | 77.0 / 30.4 | 77.2 / 30.4 | 77.2 / 30.4 | 77.2 / 30.3 |
| | All (log-uniform) | 37.4 / 21.1 | 37.6 / 21.1 | 37.6 / 21.2 | 37.5 / 21.2 |
| `mathri_exp2m1_cr` | [-π/2, π/2] | 49.2 / 13.9<br>(49.1 / 15.7) | 167 / 167<br>(168 / 168) | 167 / 168<br>(167 / 167) | 180 / 181<br>(180 / 180) |
| | All (log-uniform) | 55.3 / 41.0<br>(55.6 / 41.0) | 184 / 181<br>(184 / 182) | 178 / 180<br>(186 / 182) | 184 / 187<br>(192 / 190) |
| `mathri_exp2m1_cr_x2` | [-π/2, π/2] | 63.4 / 13.9<br>(64.3 / 14.9) | 171 / 86.7<br>(174 / 87.9) | 173 / 87.2<br>(173 / 87.9) | 176 / 87.5<br>(177 / 88.4) |
| | All (log-uniform) | 106 / 42.5<br>(107 / 42.5) | 208 / 106<br>(208 / 107) | 208 / 106<br>(209 / 107) | 215 / 109<br>(216 / 109) |
| `mathri_exp2m1_cr_x4` | [-π/2, π/2] | 101 / 14.1<br>(104 / 15.6) | 235 / 56.7<br>(238 / 58.1) | 236 / 56.5<br>(238 / 58.0) | 246 / 59.4<br>(249 / 60.1) |
| | All (log-uniform) | 200 / 42.4<br>(213 / 42.9) | 325 / 77.9<br>(316 / 75.7) | 325 / 78.1<br>(317 / 76.0) | 334 / 80.5<br>(326 / 78.4) |
| `mathri_exp2m1_cr_x8` | [-π/2, π/2] | 137 / 13.9<br>(148 / 15.3) | 288 / 34.8<br>(304 / 36.5) | 289 / 35.1<br>(304 / 36.9) | 303 / 36.6<br>(318 / 38.5) |
| | All (log-uniform) | 373 / 44.5<br>(375 / 44.8) | 495 / 61.0<br>(511 / 62.7) | 498 / 61.3<br>(511 / 63.0) | 511 / 62.8<br>(523 / 64.4) |
| `mathri_exp2m1_p0` | [-π/2, π/2] | 41.1 / 6.4<br>(41.7 / 7.1) | 124 / 126<br>(125 / 127) | 124 / 126<br>(125 / 127) | 124 / 126<br>(125 / 128) |
| | All (log-uniform) | 22.5 / 18.2<br>(22.6 / 18.2) | 106 / 107<br>(107 / 107) | 106 / 107<br>(106 / 108) | 106 / 107<br>(106 / 107) |
| `mathri_exp2m1_p0_x2` | [-π/2, π/2] | 48.4 / 5.8<br>(49.8 / 6.4) | 132 / 66.2<br>(132 / 67.1) | 132 / 66.2<br>(132 / 67.2) | 132 / 66.2<br>(132 / 67.2) |
| | All (log-uniform) | 43.1 / 14.9<br>(42.9 / 14.9) | 127 / 63.8<br>(127 / 63.7) | 127 / 63.7<br>(127 / 64.0) | 127 / 63.8<br>(126 / 63.7) |
| `mathri_exp2m1_p0_x4` | [-π/2, π/2] | 72.7 / 6.5<br>(76.0 / 7.1) | 164 / 38.2<br>(167 / 39.9) | 164 / 38.2<br>(168 / 39.8) | 164 / 38.2<br>(167 / 39.9) |
| | All (log-uniform) | 77.2 / 11.7<br>(77.3 / 11.7) | 166 / 38.1<br>(166 / 38.1) | 166 / 38.2<br>(166 / 38.2) | 166 / 38.3<br>(166 / 38.2) |
| `mathri_exp2m1_p0_x8` | [-π/2, π/2] | 86.4 / 6.7<br>(92.3 / 7.4) | 195 / 24.2<br>(189 / 22.3) | 194 / 24.0<br>(189 / 22.2) | 195 / 24.2<br>(189 / 22.2) |
| | All (log-uniform) | 114 / 10.7<br>(109 / 10.9) | 214 / 26.5<br>(215 / 25.3) | 214 / 26.5<br>(214 / 25.3) | 214 / 26.4<br>(215 / 25.4) |
| `mathri_exp2m1_p9` | [-π/2, π/2] | 30.2 / 5.0<br>(36.3 / 5.0) | 110 / 111<br>(120 / 120) | 110 / 111<br>(120 / 120) | 110 / 110<br>(120 / 120) |
| | All (log-uniform) | 22.3 / 19.2<br>(22.7 / 18.9) | 107 / 107<br>(107 / 109) | 107 / 107<br>(107 / 109) | 107 / 107<br>(107 / 108) |
| `mathri_exp2m1_p9_x2` | [-π/2, π/2] | 35.8 / 3.3<br>(36.6 / 3.8) | 118 / 59.1<br>(120 / 60.6) | 118 / 59.2<br>(120 / 61.0) | 118 / 59.1<br>(120 / 60.5) |
| | All (log-uniform) | 47.5 / 16.3<br>(47.7 / 16.4) | 129 / 65.3<br>(130 / 65.4) | 129 / 65.1<br>(129 / 65.5) | 129 / 65.2<br>(129 / 65.1) |
| `mathri_exp2m1_p9_x4` | [-π/2, π/2] | 56.8 / 4.1<br>(60.8 / 4.4) | 151 / 34.4<br>(151 / 34.4) | 149 / 34.2<br>(151 / 34.4) | 149 / 34.2<br>(151 / 34.3) |
| | All (log-uniform) | 82.4 / 12.7<br>(83.0 / 12.7) | 170 / 39.1<br>(170 / 39.2) | 170 / 38.9<br>(170 / 39.2) | 170 / 38.9<br>(170 / 39.1) |
| `mathri_exp2m1_p9_x8` | [-π/2, π/2] | 60.7 / 4.2<br>(66.4 / 4.2) | 162 / 19.0<br>(162 / 18.9) | 162 / 18.8<br>(162 / 18.9) | 161 / 18.8<br>(162 / 19.1) |
| | All (log-uniform) | 119 / 12.4<br>(121 / 13.4) | 215 / 25.5<br>(221 / 26.4) | 215 / 25.5<br>(221 / 26.6) | 215 / 25.5<br>(221 / 26.5) |
| `mathri_exp2m1_p10` | [-π/2, π/2] | 30.0 / 6.1<br>(33.7 / 5.2) | 113 / 113<br>(117 / 118) | 113 / 113<br>(117 / 118) | 113 / 113<br>(117 / 118) |
| | All (log-uniform) | 28.7 / 24.5<br>(29.0 / 24.5) | 113 / 114<br>(112 / 114) | 113 / 114<br>(112 / 114) | 113 / 114<br>(112 / 114) |
| `mathri_exp2m1_p10_x2` | [-π/2, π/2] | 35.3 / 4.3<br>(37.7 / 4.9) | 121 / 60.8<br>(124 / 62.9) | 121 / 60.9<br>(124 / 63.2) | 121 / 60.9<br>(125 / 62.7) |
| | All (log-uniform) | 46.7 / 14.6<br>(60.3 / 25.1) | 130 / 66.0<br>(149 / 74.4) | 131 / 65.8<br>(145 / 74.4) | 131 / 65.9<br>(146 / 74.7) |
| `mathri_exp2m1_p10_x4` | [-π/2, π/2] | 60.2 / 4.6<br>(64.4 / 5.0) | 153 / 35.0<br>(155 / 35.8) | 153 / 35.0<br>(155 / 35.6) | 153 / 35.0<br>(155 / 35.9) |
| | All (log-uniform) | 80.4 / 11.0<br>(124 / 25.5) | 170 / 39.2<br>(215 / 50.6) | 170 / 39.2<br>(215 / 50.5) | 170 / 39.2<br>(215 / 50.6) |
| `mathri_exp2m1_p10_x8` | [-π/2, π/2] | 71.4 / 4.9<br>(85.5 / 5.3) | 169 / 19.8<br>(193 / 23.5) | 169 / 19.7<br>(193 / 23.5) | 168 / 19.7<br>(190 / 22.7) |
| | All (log-uniform) | 113 / 11.2<br>(240 / 27.4) | 220 / 25.9<br>(348 / 43.1) | 219 / 25.9<br>(348 / 43.1) | 220 / 25.9<br>(348 / 43.1) |
| `mathri_exp2m1_in` | [-π/2, π/2] | 56.6 / 15.6<br>(57.3 / 17.0) | 147 / 147<br>(148 / 149) | 147 / 147<br>(148 / 148) | 147 / 147<br>(148 / 148) |
| | All (log-uniform) | 65.3 / 42.2<br>(65.5 / 42.3) | 156 / 157<br>(157 / 158) | 157 / 157<br>(158 / 158) | 157 / 156<br>(157 / 158) |
| `mathri_exp2m1_in_x2` | [-π/2, π/2] | 66.6 / 15.7<br>(70.0 / 17.0) | 175 / 86.4<br>(177 / 87.1) | 175 / 86.4<br>(177 / 87.1) | 175 / 86.3<br>(177 / 86.9) |
| | All (log-uniform) | 113 / 43.7<br>(114 / 43.5) | 215 / 109<br>(209 / 106) | 214 / 109<br>(210 / 107) | 213 / 109<br>(210 / 107) |
| `mathri_exp2m1_in_x4` | [-π/2, π/2] | 109 / 17.1<br>(115 / 18.7) | 210 / 52.7<br>(214 / 54.5) | 209 / 52.8<br>(214 / 54.5) | 209 / 52.7<br>(214 / 54.5) |
| | All (log-uniform) | 212 / 44.4<br>(211 / 43.4) | 303 / 76.2<br>(295 / 74.0) | 303 / 76.1<br>(296 / 74.0) | 303 / 76.2<br>(296 / 74.2) |
| `mathri_exp2m1_in_x8` | [-π/2, π/2] | 161 / 17.7<br>(180 / 20.3) | 268 / 33.9<br>(285 / 36.4) | 268 / 33.9<br>(284 / 36.5) | 268 / 33.9<br>(284 / 36.4) |
| | All (log-uniform) | 383 / 45.0<br>(397 / 47.0) | 475 / 59.5<br>(490 / 61.4) | 475 / 59.5<br>(489 / 61.4) | 476 / 59.5<br>(489 / 61.5) |

The SPMD `cr` computes both the small path and the exp path in every lane and selects (no branch on `x` between `2^-53` and `1024`), which costs more than the branch of the scalar code.

An earlier scratch run in round-to-nearest put CORE-MATH's `cr_exp2m1` (no SPMD version) next to `mathri_exp2m1_cr`: on `|x| ≤ π/2` 76.1 / 30.3 against 71.7 / 28.5 (86.2 / 30.3); on `|x| ≤ 60` 73.0 / 29.6 against 66.6 / 26.3 (80.1 / 27.7).

## Programs

Three programs: `mathri_exp2m1_p9` (within 2^9 ulp, no axiom, which serves `p9` … `p51`; without FMA [`mathri_exp2m1_p10`](#p10) serves the scalar functions from `p10` on), `mathri_exp2m1_p0` (faithful, no axiom) and `mathri_exp2m1_cr` (correctly rounded to nearest under `Mathri.TMD.exp2m1_tmd`). All use FMA; without it each runs its own FMA-free program, proved separately. All are round-to-nearest programs: in another mode the C guard runs them in round-to-nearest, but `mathri_exp2m1_cr` takes the directed modes from the interval version `mathri_exp2m1_in` (strict enclosures under `Mathri.TMD.exp2m1_in_tmd`, with FMA and without; [`_in`](#_in-directed-rounding-modes)).

### The fast paths

Each begins with one short kernel in plain binary64 (`Ker.lean`, `Quick.lean`), and ends as `expm1`'s: [expm1.md](expm1.md#the-fast-paths), with the ranges and the widths of the tests. With FMA the kernel is

    s = x + SH;  r = x - (s - SH)          SH = 1.5·2^43: r = x - k/512 exactly, |r| ≤ 2^-10
    t, lam                                 2^(k/512) = t·(1 + lam), t with 42 bits
    P = fma(r², fma(r, C4, C3), fma(r, C2, C1))
    q = fma(r, P, fma(lam, r·C1, lam))     t + t·q within 3.66·2^-63·t of 2^x (ker2_ok)

Without FMA the reduction is the same, and `y = r·RN(log 2)` goes to the polynomial of `e^y - 1` that the three functions share ([expm1.md](expm1.md#the-fast-paths); `NoFma/`): `t + t·q` within `3.17·2^-63·t` of `2^x` (`kerN2_ok`).

The sections below describe the slow paths, whole programs that run where a test fails and outside the range. The slow path of `cr` is the program of [`cr`](#cr).

`mathri_exp2m1_p9` (`P9/`) drops `lam` (`q = r·P`): within 2^9 ulp on `2^-54 ≤ |x| < 900` (`ker92_ok`), 226 ulp at most in 48 million inputs, with `mathri_exp2m1_p0` as its slow path. Without FMA it has the polynomial in `y` and the same range (`ker9N2_ok`), 226 ulp at most in 16 million inputs.

### `p0`

`mathri_exp2m1_p0` (`Mathri/Exp2m1/F64/`) runs the kernel of `mathri_exp2_p0` (`Mathri.Exp2.Ker64`: `(th, fl, sb)` with `th + fl ≈ 2^(x - ie)` and `ie` in the word `sb`; `Mathri.Exp2.F64.Inst`, imported) and subtracts 1 with an exact Fast2Sum, with a polynomial near 0:

    |x| < 2^-60:     y = x·C1                                     C1 = RN(log 2)
    |x| < 2^-7:      y = xh·C1H + (xl·C1H + x·(C1L + x·P2(x)))     xh = hi(x, 28), xh·C1H exact
    -54 ≤ x < 60:    T = th·2^ie (exact),  f = fl·2^ie
                     (big, small) = x > 0 ? (T, -1) : (-1, T)
                     h = big + small,  e = small - (h - big)       h + e = T - 1 exactly
                     y = h + (e + f)
    60 ≤ x < 1024:   y = (th + fl)·2^ie                            the result of exp2's p0
    x < -54, -∞:     -1
    x ≥ 1024, +∞:    +∞ (overflow raised for a finite x)
    NaN:             NaN

`P2` and its coefficients are shared with the binary32 programs (`Mathri.Exp2m1.Poly`; Taylor's coefficients of `2^x - 1` rounded to binary64, `C1H + C1L` a split of `log 2` whose 28-bit `C1H` makes `xh·C1H` exact). With FMA the kernel is `Mathri.Exp2.e64KerIR`; the FMA-free variant is the same shell around `Mathri.Exp2.e64nKerIR`, a program of its own proved separately (`Mathri.Exp2m1.F64.P0.Gen.noFma`). The shell has no FMA of its own. The program computes the main and the large paths and selects one, so that it has no branch on `x` between `2^-7` and `1024`.

Every path is within `2^-54·|2^x - 1|` of `2^x - 1` before its last rounding to nearest, which is then faithful (`faith54`):

- `|x| < 2^-60`: `|2^x - 1 - x·log 2| ≤ (x·log 2)^2`, and `C1` is within `2^-55` of `log 2` (`super_real`).
- `2^-60 ≤ |x| < 2^-7`: `xh·C1H` is exact (`hi_spec` with `k = 28`), `xl = x - xh` exact and at most `2^-24·|x|`; the polynomial and the products are within `2^-56·|2^x - 1|` (`tiny_core`, from the check `Poly7OK` of the coefficients against Taylor's, `poly_tiny`), the two additions add `2^-57·3/2` (`tiny64_real`).
- `-54 ≤ x < 60`, `|x| ≥ 2^-7`: `T = th·2^ie` is exact, `|T| ≥ 1` for `x > 0` and `|T| ≤ 1` for `x < 0`, so `T` and `-1` have opposite signs and the larger first: Fast2Sum gives `h + e = T - 1` exactly (`f2s_opp`: either Sterbenz makes `big + small` exact, or `h` lies within a factor 2 of `big` and `h - big` is exact). With `|2^x - 1| ≥ 2^x/190` from `2^-7` on (`two_rpow_le_abs_sub_one`), the kernel's `44·2^-69` and the roundings of `f` and `e + f` stay within `2^-54·|2^x - 1|` (`main64_real`).
- `60 ≤ x < 1024`: `y = RN(th + fl)·2^ie = RN((th + fl)·2^ie)`, and the `-1` lies below `2^-60·2^x` (`big64_real`).
- `x < -54`: `2^x - 1` lies within `2^-54` of `-1`, below an ulp of it (`m1_spec`).

`Mathri.Exp2m1.p0DFn_spec` proves the program faithful around any kernel that meets `Mathri.Exp2.E64KerGood`, with no axiom. The program rounds to nearest: in the other modes the C guard (`MATHRI_RM_ENTRY`) runs it in round-to-nearest, as `mathri_exp2_p0` does. The modules:

- `Fn`: the model `shellD`, the program `p0DFn` and `p0DFn_run`.
- `ErrReal`: the real bounds of the paths.
- `Tiny`: below `2^-7` (`superD_spec`, `tinyD_spec`).
- `Main`: Fast2Sum on operands of opposite signs (`f2s_opp`), the main and the large paths (`mainD_spec`, `bigD_spec`).
- `Spec`: the word tests of the shell, the ends (`shellD_fin`, `shellD_ends`, `p0DFn_spec`).
- `P0.Gen`: `certified` (FMA) and `noFma`.

### Tests

Against CORE-MATH's `cr_exp2m1` (correctly rounded in every mode), with MPFR deciding any disagreement (none): the 240834 inputs of CORE-MATH's `exp2m1.wc` with both signs and 10^8 random and edge inputs (uniform words, `[-60, 1030]`, `[-1, 1]`, scaled tiny values, integers and their neighbours, `[-2^-6, 2^-6]`, `[1020, 1024]`, `[-56, -50]`), in round-to-nearest, downward, upward and toward zero: both programs (FMA and FMA-free) faithful everywhere, at most 1 ulp from the correctly rounded result; the `x2`, `x4`, `x8` SPMD versions equal to the scalar one on every input.

### `p10`

The scalar tier without FMA from `p10` on, where its latency is about 10% below `p9`'s; the SPMD versions run `p9`, and with FMA it is a work version. `mathri_exp2m1_p10` (`Mathri/Exp2m1/F64/PnFn.lean`, `P10/Gen.lean`) runs `mathri_exp2m1_p0` below `2^-7` in magnitude and `mathri_exp2_p1` ([exp2.md](exp2.md)) less one elsewhere:

    |x| < 2^-7:   the p0 program                    (bits(x) & 0x7fffffffffffffff) < bits(2^-7)
    otherwise:    exp2_p1(x) - 1

From `2^-7` up in magnitude `2^x ≤ 186·|2^x - 1|` (`two_le_186`, from `2^(-1/128) ≤ 185/186`), and `ulp(z) ≤ 2^-52·z + 2^-1074`: an `exp2` within `2^p` ulp of `2^x` gives, after the rounded subtraction, `2^x - 1` within `(372·2^p + 2)` ulp (`m1Fin_real`), 2^10 for `p = 1`. The ends come from the two programs: `±0` from `p0`, `+∞` (from `1024` up), `-1` at `-∞`, and NaN from `exp2_p1`, which the subtraction keeps (`m1DFn_spec`, generic in both programs; `exp2_p0` would give `p9`, but `exp2_p1` is faster). Without FMA it runs the FMA-free programs of both (`Mathri.Exp2m1.F64.P10.Gen.noFma`). It rounds to nearest: in the other modes the C guard (`MATHRI_RM_ENTRY`) runs it in round-to-nearest. On `check_c64.py`'s 19.2 million random and edge inputs it is within 277.3 ulp of `2^x - 1` (just above `2^-7`, where `2^x - 1` is smallest against `2^x`), with FMA and without, its `x2`, `x4`, `x8` versions equal to the scalar one.

### `cr`

`mathri_exp2m1_cr` (`Mathri/Exp2m1/F64/CR/`) reuses the kernel of `mathri_exp2_p0` and the accurate-path data of `exp2` (`Mathri.Exp2.F64.Inst`, `Mathri.Exp2.F64.Data`), and the paths of `mathri_expm1_cr` (`Mathri.Expm1`), on `z = x·log 2` or on `2^x` in place of `e^x`:

    ux = bits(x), ax = ux without its sign
    ax = 0                         x
    ax < 2^-53                     the tiny accurate path (cold)
    ax < 23/256                    the small path, then Ziv's test (cold: the series)
    ax < 54                        as on the two lines below       (tested first: no branch on the sign)
    23/256 ≤ x < 1024              an integer from 1 to 54: RN(2^n - 1) from the word
                                   else the exp path, then Ziv's test (cold: expm1's differences)
    x ≥ 1024, +∞                   +∞                       (overflow raised for a finite x)
    -54 < x ≤ -23/256              an integer from -53 to -1: RN(2^n - 1) from the word
                                   else the exp path, then Ziv's test (cold: expm1's differences)
    x ≤ -54                        -1 + 2^-60, which is -1  (inexact)
    -∞                             -1
    NaN                            NaN

- **Small path**, `2^-53 ≤ |x| < 23/256`: `zh = RN(x·C1)`, `lo = x·C1 - zh` exactly (an FMA, or Dekker's product without FMA), `zl = RN(x·C1L) + lo`; `expm1`'s polynomial path on `zh` (`Mathri.Expm1.emPolyP`) gives `(s, l₀, w₀)` with `s + l₀ ≈ e^zh - 1`, and `l = l₀ + (zl + zl·RN(s + l₀))`, since `e^(zh + zl) - 1 ≈ (e^zh - 1) + zl·(1 + (e^zh - 1))`. The width for Ziv's test is `w = w₀·(2 + 2^-46) + |zh|·2^-100` (`smCRF_spec`, `sm_core`); Ziv's test of `expm1` widened to `w ≤ 4` (`Ziv`).
- **Exp path**, `23/256 ≤ |x|`: `expm1`'s (`Mathri.Expm1.emExpP`) on `exp2`'s kernel at `x` itself: `th + fl ≈ 2^(x - ie)`, `Y = T - 2^-ie` or `2^-ie - T` with an exact Fast2Sum, `2^x - 1 = ±Y·2^ie` (`ExpPath`, `ExpRes`). From `23/256` on, `2^x ≥ 17/16` and `2^-x ≥ 17/16`, which is what `expm1`'s proof needs of `e^x` from `1/16`.
- **Integers**: `2^n - 1` is a binary64 for `-53 ≤ n ≤ 53`, and a tie at `54` (rounded to even, `2^54`). For these words the result is one rounded subtraction of `1` from the exact `2^n` built from the word (`Int`), with no inexact flag where it is exact, and the TMD axiom excludes `54`. (With FMA the first stage takes the integers below 11 in magnitude, and may raise inexact there.)
- **Accurate paths** (straight-line word programs, `Lin…`), each within `2^-118·|2^x - 1|` before its one rounding:
  - `2^-53 ≤ |x| < 23/256`: `A = ⌊|x|·⌊log 2·2^192⌋/2^192⌋ ≈ |x|·log 2·2^190`, `tanh`'s series (`Mathri.Sinh.gThHor`) for `cosh` and `sinh` of `A/2^190`, `V = Y1 ± (X1 - 2^197)` and `atan`'s output (`LinSer`, `AccS`);
  - `|x| ≥ 23/256`: `expm1`'s differences of `2^X` (`Mathri.Expm1.gEmP`, `gEmN` copied with the reduction as a parameter) on `exp2`'s exact `Y = (x + 2048)·2^128` (`LinExp`);
  - `0 < |x| < 2^-53` (`LinTiny`, `AccTiny`): with `y = |x|·log 2`, below `2^-1021` the result is on the grid of `2^-1074` and is `m·⌊log 2·2^128⌋` rounded half up (`m` the low 53 bits of the word; a two-sided copy of `Mathri.Sinh.rn_of_halfUp123`, `rn_halfUp_sub`); up to `2^-128` it is `atan`'s output of `V0 ≈ M·log 2·2^138` with `1023 - e` taken off the exponent field; up to `2^-53`, `V = V0 ± T1 + T2` with `T1 ≈ y²/2` and `T2 ≈ y³/6` in the same scale (`tT_real`, `t2_chain`, `t2_final`).

`Mathri.Exp2m1.crFn64_spec` (with FMA) and `crnFn_spec` (FMA-free, around `Mathri.Exp2.e64nKerIR`, `emHorNIR`, `dkLoIR`) prove the program correctly rounded to nearest around any kernel of `exp2` that keeps `E64KerGood` and any tiny path that keeps `TinyGood` (proved: `accT_good`); `Mathri.Exp2m1.F64.CR.Gen` holds `certified` and `noFma`. `#print axioms` of both: `propext`, `Classical.choice`, `Quot.sound`, `Mathri.TMD.exp2m1_tmd`.

The axiom `Mathri.TMD.exp2m1_tmd` ([`Mathri/Exp2m1/F64/CR/TMD.lean`](../Mathri/Exp2m1/F64/CR/TMD.lean)): for every finite binary64 `x` with `-54 < x < 1024` and `x ≠ 54`, `2^x - 1 ± 2^-118·|2^x - 1|` round to the same binary64 in round-to-nearest. It rests on CORE-MATH's list of worst cases (`exp2m1.wc`: BaCSeL's searches, the subnormal binade scaled up to `2^-106`, and `-54 ≤ x ≤ 1024` with at least 43 identical bits after the round bit). [`tools/tmd_exp2m1.c`](../tools/tmd_exp2m1.c) recomputes with MPFR every listed input with both signs, the inputs of `[2^-1022, 2^-1021)` scaled into every binade up to `2^-106`, and the `2^18` words on each side of the thresholds of the program and of every integer from `-54` to `54`: of 65693498 inputs (147 s on 2 threads) the closest is `0x1.3a6de04d8d384p-22`, at `2^-112.69·|2^x - 1|`, five bits from the bound. It is not proved in `MathriTMD`.

    cc -O2 -o tmd_exp2m1 tools/tmd_exp2m1.c -lmpfr -lgmp -lpthread
    ./tmd_exp2m1 core-math/src/binary64/exp2m1/exp2m1.wc

#### Tests of `cr`

Against CORE-MATH's `cr_exp2m1`, MPFR deciding any disagreement (none): the 481668 inputs of `exp2m1.wc` with both signs and 120482569 inputs in all (random and edge: uniform words, `[-60, 1030]`, `[-1, 1]`, `[-1/8, 1/8]`, log-uniform `|x|` in `[2^-1075, 2^-40)`, `[2^-60, 2^-50)` and `[2^-10, 2^-2)`, subnormals, the integers from `-60` to `1039` and their neighbours up to 3 ulps away, `[-56, -50]`, `[1020, 1024]`, and around `±23/256`), round-to-nearest: both programs (FMA and FMA-free) correctly rounded on every input, the `x2`, `x4`, `x8` SPMD versions equal to the scalar one on every input, and the same exception flags as CORE-MATH except at `±0x1.71547652b82fep-1022`: there the result is `±0x1p-1022` after rounding, `|2^x - 1|` just below `2^-1022`, and CORE-MATH raises underflow (it decides tininess before rounding on this machine), `mathri_exp2m1_cr` only inexact. The accurate paths alone, called on 17.3 million inputs across their domains, give `RN(2^x - 1)` on every one.

### `_in`: directed rounding modes

`mathri_exp2m1_in` ([`Mathri/Exp2m1/F64/IN/`](../Mathri/Exp2m1/F64/IN)) promises a strict enclosure of `2^x - 1` (`Exp2m1Spec64In`, `Mathri.F64.EnclX`: `lo = hi` exactly where `2^x - 1` is a binary64, else no binary64 strictly between them; theorems `Mathri.Exp2m1.F64.IN.Gen.certified` and `.inNoFma`, each proved on its own; `#print axioms` gives Lean's three and `Mathri.TMD.exp2m1_in_tmd`). Wired as entry `exp2m1` of `Mathri.Registry.dirs64` (and of `inFams`), `mathri_exp2m1_cr` takes in round-down, round-up and round-toward-zero the end of it that the mode selects, as `mathri_expm1_cr` does ([expm1.md](expm1.md#directed-rounding-modes)). It keeps `cr`'s shell, fast paths and kernels, and replaces Ziv's test and the rounding by `expm1_in`'s step toward zero (`IN/Fn.lean`). Each case gives a pair `(z, e)` and the ends `endsSF(z, e)` (`Mathri.F64.EndsS`):

    ax = 0                         (x, 0): [x, x]
    ax < 2^-53                     (the tiny accurate path, ux): the truncation, with the sign of x
    ax < 23/256                    the small path, then the step                       (z, bits z)
    23/256 ≤ x < 1024              an integer n from 1 to 53: (2^n - 1, 0), exact
                                   from 54 to 1023: (2^n - 2^(n-53), bits)            ([2^n - 2^(n-53), 2^n])
                                   else the exp path, then the step                    (z, bits z)
    x ≥ 1024                       the largest finite binary64                         ([MAX, +∞])
    -54 < x ≤ -23/256              an integer n from -53 to -1: (2^n - 1, 0), exact
                                   else the exp path, then the step
    x ≤ -54                        -1 + 2^-53                                          ([-1, -1 + 2^-53])
    +∞, -∞, NaN                    [+∞, +∞], [-1, -1], [NaN, NaN]

- **The step** on `(s, l, w)`: `y = s + l`, `d = (s - y) + l`; if `|d| > w` (on the magnitude words), `y` or the binary64 next to it toward zero (`stepZ`), else the accurate path of the range, which returns the strict truncation itself. On the small path `Mathri.Expm1.emStep_trunc` needs the error of `s + l` below `2^-56·|2^x - 1|` and `|l| ≤ |2^x - 1|/8`: `smP_spec` (`CR/Small.lean`, the bounds of `smCRF_spec` made explicit: error at most `|x|/2^58`, `|l| ≤ |x|/16`) with `|2^x - 1| ≥ |x|/2` below `23/256` (`IN/Step.lean`). On the exp path the step truncates `|T - 2^-ie|` and the scaling by the word keeps that (`e2ExpStep_trunc`, a copy of `expm1_in`'s for `2^x`).
- **The integers**: `intOKIn` is `cr`'s test with the range `1 ≤ x ≤ 1023` above zero and a filter on the low 43 bits of the word; it holds exactly at the integers of the two ranges (`intOKIn_nat`, `intOKIn_of_int`), so the exp path sees none and the axiom can leave them out. Up to `|n| = 53` the subtraction `2^n - 1` is exact (`intV_exact`); from `54` the binary64 below `2^n`, `2^n - 2^(n-53) < 2^n - 1`, is a strict truncation (`intBelow_trunc`; `IN/Int.lean`).
- **Accurate paths**: `cr`'s with `atan`'s truncating output (`Mathri.Atan.arcOutZ`) in place of the rounding one (`exp2m1_accurate_in`, `exp2m1_accurate_neg_in`, `exp2m1_accurate_small_in`, `exp2m1_accurate_tiny_in`; `IN/Lin*.lean`). Each value lies within `2^-118·|2^x - 1|` of `|2^x - 1|` (`cr`'s bounds, stated on their own in `CR/AccTiny.lean`: `accT0_val`, `accT1_val`, `accT2_val`), and the axiom puts every binary64 farther (`IN/AccPath.lean`, `IN/AccTiny.lean`). On the tiny path up to `2^-1021` the output, scaled by `1023 - e` on the word, truncates strictly (`tOutZ_trunc`, `IN/Out.lean`); below `2^-1021` the result is `±⌊|x|·⌊log 2·2^128⌋/2^128⌋·2^-1074`, which truncates strictly on the grid of `2^-1074` (`truncOK_sub`) except at `x = ±2^-1074`, where `0 < |2^x - 1| < 2^-1074` and the ends are `[+0, 2^-1074]` and `[-2^-1074, -0]`. The tiny path's sign word is that of `x`, which is that of the truncation (`endsSF_congr`).

The axiom `Mathri.TMD.exp2m1_in_tmd` ([`Mathri/Exp2m1/F64/IN/TMD.lean`](../Mathri/Exp2m1/F64/IN/TMD.lean)): for every finite `x` with `-54 < x < 1024` that is no integer, no binary64 lies within 2<sup>-118</sup>·|2<sup>x</sup> - 1| of `2^x - 1`. No input is listed. [`tools/tmd_exp2m1.c`](../tools/tmd_exp2m1.c) `in` recomputes with MPFR the inputs of the `cr` audit (`exp2m1.wc` of both signs, the subnormal binade scaled up to `2^-106`, the `2^18` words on each side of the thresholds and of the integers from `-54` to `54`) and those around `±23/256`, the integers left out: of 66740826 inputs (117 s on 2 threads) the closest is `-0x1.0317abf72cb8p-31`, at 2<sup>-111.27</sup>·|2<sup>x</sup> - 1|, seven bits from the bound.

    ./tmd_exp2m1 in core-math/src/binary64/exp2m1/exp2m1.wc

#### Tests of `_in`

Against CORE-MATH's `cr_exp2m1` in the same mode, MPFR deciding any disagreement (none), with FMA and without: `lo` is CORE-MATH's round-down result, `hi` its round-up result, and the end toward zero (`lo` for `x ≥ 0`, `hi` for `x < 0`) its round-toward-zero result, on `exp2m1.wc` of both signs, the edges (64 words on each side of each threshold and of the closest input of the audit, the integers, half-integers and their neighbours from `-60` to `1030`, the powers of two from `2^-1074` to `2^10` of both signs) and `2·10^8` random inputs (value-uniform on `[-60, 1030]`, uniform on `|x| < 0.09`, random words, log-uniform from `2^-60`): 0 differences in 200493419 inputs; the `x2`, `x4`, `x8` SPMD versions equal to the scalar one on every input.
