# `mathri_sincpif_*` and `mathri_sincpi_*`: `sincpi(x) = sin(πx)/(πx)`

The normalized `sinc`. `±0` give `1`, every other integer a zero, `±∞` the limit `+0`, NaN gives NaN. The programs return
`+0` at the nonzero integers, but their theorems promise a zero of either sign.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_sinc` | [-π/2, π/2] | 65.9 / 17.9 | 65.9 / 17.8 | 65.9 / 17.8 | 65.9 / 17.8 |
| | All (log-uniform) | 31.1 / 19.7 | 30.9 / 19.5 | 30.7 / 19.5 | 31.1 / 19.4 |
| `mathri_sincpi_p0` | [-π/2, π/2] | 123 / 32.1<br>(123 / 32.1) | 203 / 205<br>(203 / 205) | 202 / 205<br>(203 / 205) | 202 / 205<br>(203 / 205) |
| | All (log-uniform) | 22.7 / 18.6<br>(22.8 / 18.7) | 109 / 108<br>(109 / 107) | 109 / 108<br>(109 / 107) | 109 / 108<br>(109 / 108) |
| `mathri_sincpi_p0_x2` | [-π/2, π/2] | 110 / 21.4<br>(110 / 21.4) | 197 / 101<br>(197 / 102) | 197 / 101<br>(197 / 102) | 197 / 102<br>(197 / 102) |
| | All (log-uniform) | 30.3 / 9.3<br>(30.4 / 9.2) | 114 / 57.5<br>(114 / 57.4) | 114 / 57.4<br>(114 / 57.4) | 114 / 57.5<br>(114 / 57.4) |
| `mathri_sincpi_p0_x4` | [-π/2, π/2] | 145 / 19.8<br>(145 / 19.6) | 238 / 57.8<br>(239 / 57.6) | 238 / 57.5<br>(239 / 57.4) | 239 / 57.9<br>(238 / 57.5) |
| | All (log-uniform) | 61.8 / 7.6<br>(61.8 / 7.6) | 156 / 35.5<br>(156 / 35.5) | 156 / 35.5<br>(156 / 35.4) | 156 / 35.8<br>(156 / 35.4) |
| `mathri_sincpi_p0_x8` | [-π/2, π/2] | 188 / 18.4<br>(187 / 18.4) | 287 / 34.9<br>(288 / 34.8) | 288 / 34.8<br>(288 / 34.9) | 288 / 34.9<br>(288 / 34.8) |
| | All (log-uniform) | 101 / 8.8<br>(101 / 8.8) | 196 / 23.4<br>(195 / 23.5) | 195 / 23.5<br>(196 / 23.5) | 196 / 23.5<br>(196 / 23.5) |
| GSL `gsl_sf_sinc` | [-π/2, π/2] | 72.0 / 20.4 | 71.9 / 20.4 | 72.0 / 20.3 | 72.1 / 20.4 |
| | All (log-uniform) | 48.8 / 31.3 | 49.0 / 31.2 | 49.0 / 31.2 | 48.8 / 31.3 |
| `mathri_sincpif_cr` | [-π/2, π/2] | 133 / 34.5<br>(133 / 34.4) | 247 / 249<br>(248 / 250) | 248 / 250<br>(249 / 251) | 255 / 257<br>(256 / 258) |
| | All (log-uniform) | 56.4 / 33.0<br>(56.4 / 33.2) | 164 / 164<br>(164 / 164) | 164 / 164<br>(164 / 164) | 166 / 167<br>(165 / 167) |
| `mathri_sincpif_cr_x4` | [-π/2, π/2] | 142 / 22.0<br>(142 / 22.1) | 242 / 62.0<br>(243 / 61.9) | 243 / 62.1<br>(243 / 61.9) | 244 / 61.9<br>(244 / 61.8) |
| | All (log-uniform) | 111 / 20.3<br>(110 / 20.2) | 226 / 57.9<br>(227 / 57.7) | 226 / 57.8<br>(227 / 57.7) | 228 / 57.8<br>(228 / 57.7) |
| `mathri_sincpif_cr_x8` | [-π/2, π/2] | 211 / 20.7<br>(211 / 20.4) | 334 / 40.8<br>(334 / 40.9) | 335 / 40.9<br>(335 / 41.0) | 344 / 42.1<br>(344 / 42.3) |
| | All (log-uniform) | 196 / 19.4<br>(196 / 19.4) | 337 / 41.1<br>(338 / 41.0) | 338 / 41.2<br>(338 / 41.1) | 347 / 42.2<br>(347 / 42.1) |
| `mathri_sincpif_cr_x16` | [-π/2, π/2] | 380 / 22.3<br>(377 / 22.2) | 552 / 33.8<br>(552 / 33.8) | 555 / 33.6<br>(553 / 33.4) | 565 / 34.0<br>(563 / 34.4) |
| | All (log-uniform) | 367 / 21.7<br>(364 / 21.3) | 590 / 36.3<br>(587 / 35.6) | 590 / 36.2<br>(590 / 35.8) | 600 / 36.5<br>(600 / 36.3) |
| `mathri_sincpif_p0` | [-π/2, π/2] | 109 / 21.4<br>(109 / 21.4) | 191 / 192<br>(189 / 189) | 191 / 192<br>(188 / 190) | 191 / 192<br>(189 / 189) |
| | All (log-uniform) | 52.1 / 30.5<br>(52.7 / 30.6) | 137 / 136<br>(136 / 136) | 136 / 135<br>(137 / 135) | 137 / 135<br>(137 / 136) |
| `mathri_sincpif_p0_x4` | [-π/2, π/2] | 118 / 17.8<br>(118 / 17.6) | 204 / 52.6<br>(205 / 52.5) | 205 / 52.6<br>(205 / 52.5) | 205 / 52.6<br>(205 / 52.5) |
| | All (log-uniform) | 106 / 18.1<br>(106 / 18.1) | 190 / 48.8<br>(190 / 49.1) | 190 / 48.6<br>(191 / 48.9) | 190 / 48.8<br>(191 / 48.9) |
| `mathri_sincpif_p0_x8` | [-π/2, π/2] | 174 / 16.6<br>(176 / 16.4) | 269 / 32.3<br>(269 / 32.4) | 270 / 32.3<br>(270 / 32.4) | 269 / 32.3<br>(270 / 32.4) |
| | All (log-uniform) | 172 / 16.7<br>(172 / 16.8) | 265 / 31.7<br>(265 / 31.8) | 265 / 31.8<br>(266 / 31.8) | 266 / 31.7<br>(265 / 31.8) |
| `mathri_sincpif_p0_x16` | [-π/2, π/2] | 325 / 19.1<br>(323 / 19.1) | 426 / 26.0<br>(426 / 26.0) | 426 / 26.0<br>(426 / 26.0) | 427 / 26.0<br>(428 / 26.0) |
| | All (log-uniform) | 317 / 18.6<br>(316 / 18.6) | 418 / 25.5<br>(417 / 25.4) | 417 / 25.4<br>(417 / 25.4) | 417 / 25.5<br>(417 / 25.4) |

## The binary32 program

`mathri_sincpif_p0` (`Mathri/Special/Sincpi/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sincpi.F32.spfFn_spec`):

    |x| < 2^-16     1
    otherwise       round(sinpi(X)/(X·π)), X = x in binary64

* Below `2^-16`, `|sincpi x - 1| ≤ (πx)²/5 < 2^-30`.
* `sinpi(X)` is the body of the FMA-free `mathri_sinpi_p0` ([pi.md](pi.md)), called as a C function of its own,
  exact at the integers. The denominator is within `2^-43` relatively, the quotient within `2^-40`, and the one
  rounding to binary32 gives one of the two neighbours (`Mathri.F64.rnd_p0`), subnormal results included.

It has no FMA, so that both ladders run it.

## `mathri_sincpif_cr` and `mathri_sincpif_in`

As for `sinhcf` ([sinhc.md](sinhc.md)), both run the binary64 `mathri_sincpi_p0` below on the exact binary64 `x` and
round once (`Mathri/Special/Sincpi/F32/CR/Fn.lean`, `Mathri/Special/Sincpi/F32/IN/Fn.lean`): its result is within `2^-52`
relatively, and `tools/tmd_sinhcf.c` has decided with MPFR, for each of the 310,378,496 binary32 `x` from `2^-14` up to
below `2^23`, whether that rounds as `sin(πx)/(πx)` does. The axioms `Mathri.TMD.sincpif_tmd` and `sincpif_in_tmd`
(`Mathri/Special/Sincpi/F32/CR/TMD.lean`) state the outcome, with the exceptions listed.

* `_cr`: two inputs are listed, `|x| = 0x390d23e4` and `0x40419d08`, on which the program has been run in the kernel,
  for both signs. On the second the binary64 value is exactly between two binary32 numbers, just above the function;
  the program subtracts `2^-59` from it, on this word alone and without a branch. Below `2^-14` it returns `RN(1 - x²) = 1`; at a nonzero integer the binary64 value is a zero.
* `_in`: three inputs are listed, which the program keeps as exceptions; `[1⁻, 1]` below `2^-14`, two zeros at the nonzero integers. The directed modes of `_cr` take their
  results from its ends.

## The binary64 program

`mathri_sincpi_p0` (`Mathri/Special/Sincpi/F64/Fn.lean`) is within an ulp on every finite input, with no axiom and no FMA
(`Mathri.Special.Sincpi.F64.pdFn_spec`). With `a = |x|`:

    a < 2^-27       1
    a ≥ 2^52        +0, an integer
    otherwise       a = 2m + (K + t)/128, exact, |t| ≤ 1/2
                    t = 0 and 128 | K: +0, an integer
                    rh + rl ≈ t·π/128
                    h + l ≈ sin(Kπ/128 + rh + rl) = sin(πa)
                    ((h + l)·(1/π))/a, rounded once

* The reduction and `t·π/128` as a pair are those of the FMA-free `mathri_sinpi_p0` (`Mathri.Pi.ppRed`,
  `ppnDD`), the pair kernel that of the FMA-free `mathri_sin_cr` (`Mathri.NoFma.nfCRKP`), within `41·2^-64`
  relatively off the integers.
* The product by `1/π`, itself a pair of binary64, keeps the pair within `2^-57` (`Mathri.Special.Sincpi.ipPair_spec`).
* The quotient by `a` is that of `sinc` ([sinc.md](sinc.md), `Mathri.Special.Sinc.dqPair`): within `2^-55` relatively
  before its last addition rounds, half of what a result within an ulp allows.

There is no binary64 `_cr` or `_in`: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_sincpi.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude and at integers (`tools/check_ext.py`).
