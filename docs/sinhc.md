# `mathri_sinhcf_*` and `mathri_sinhc_*`: `sinhc(x) = sinh(x)/x`

`sinh(x)/x`, with `1` at `±0`: at least 1 everywhere, `+∞` at `±∞`, NaN on NaN. It overflows binary32 later than
`sinh` does, from the word `0x42bbeaee` (`|x| = 0x1.77d5dcp6 ≈ 93.96`) on, where the result is `+∞`; the binary32 just
below gives at most `2^128·(1 - 2^-19)`, so that no result lies between the overflow threshold and `2^128`
(`Mathri.Special.Sinhc.ovf_lo32`, `ovf_hi32`).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_sinhc_p0` | [-π/2, π/2] | 101 / 25.7<br>(100 / 25.8) | 184 / 185<br>(184 / 185) | 184 / 185<br>(183 / 185) | 184 / 185<br>(183 / 185) |
| | All (log-uniform) | 21.4 / 18.9<br>(21.3 / 19.0) | 105 / 104<br>(105 / 104) | 105 / 103<br>(105 / 104) | 105 / 104<br>(106 / 104) |
| `mathri_sinhc_p0_x2` | [-π/2, π/2] | 113 / 23.7<br>(113 / 23.7) | 199 / 100<br>(199 / 101) | 199 / 101<br>(199 / 101) | 199 / 101<br>(199 / 101) |
| | All (log-uniform) | 26.7 / 9.0<br>(26.8 / 9.0) | 111 / 55.5<br>(110 / 55.4) | 111 / 55.4<br>(111 / 55.3) | 111 / 55.2<br>(112 / 55.5) |
| `mathri_sinhc_p0_x4` | [-π/2, π/2] | 160 / 22.6<br>(159 / 22.7) | 252 / 61.9<br>(251 / 61.8) | 252 / 61.9<br>(251 / 61.9) | 252 / 61.8<br>(251 / 61.8) |
| | All (log-uniform) | 60.5 / 6.5<br>(60.5 / 6.5) | 148 / 33.7<br>(148 / 33.7) | 148 / 33.7<br>(148 / 33.6) | 148 / 33.6<br>(148 / 33.7) |
| `mathri_sinhc_p0_x8` | [-π/2, π/2] | 223 / 22.2<br>(224 / 22.2) | 332 / 41.2<br>(332 / 41.1) | 331 / 40.8<br>(331 / 40.9) | 336 / 41.6<br>(331 / 41.0) |
| | All (log-uniform) | 82.7 / 7.5<br>(83.3 / 7.5) | 186 / 22.1<br>(186 / 22.3) | 186 / 22.3<br>(186 / 22.2) | 186 / 22.4<br>(186 / 22.3) |
| `mathri_sinhcf_cr` | [-π/2, π/2] | 111 / 28.7<br>(111 / 28.5) | 238 / 242<br>(237 / 241) | 237 / 242<br>(238 / 243) | 240 / 242<br>(242 / 242) |
| | All (log-uniform) | 34.5 / 20.4<br>(34.9 / 19.9) | 151 / 145<br>(151 / 145) | 146 / 147<br>(147 / 146) | 151 / 147<br>(150 / 147) |
| `mathri_sinhcf_cr_x4` | [-π/2, π/2] | 160 / 25.7<br>(160 / 25.7) | 268 / 67.4<br>(267 / 67.4) | 268 / 67.6<br>(269 / 67.5) | 268 / 67.4<br>(268 / 67.3) |
| | All (log-uniform) | 68.8 / 10.1<br>(68.8 / 10.2) | 156 / 39.0<br>(156 / 39.0) | 156 / 39.0<br>(156 / 39.1) | 157 / 39.1<br>(157 / 39.1) |
| `mathri_sinhcf_cr_x8` | [-π/2, π/2] | 256 / 25.8<br>(255 / 25.6) | 375 / 46.1<br>(375 / 46.4) | 377 / 46.4<br>(375 / 46.4) | 387 / 47.8<br>(387 / 47.6) |
| | All (log-uniform) | 142 / 12.3<br>(142 / 12.3) | 246 / 29.4<br>(245 / 29.4) | 246 / 29.3<br>(245 / 29.4) | 256 / 30.9<br>(256 / 30.7) |
| `mathri_sinhcf_cr_x16` | [-π/2, π/2] | 448 / 26.8<br>(449 / 26.7) | 616 / 37.4<br>(612 / 37.6) | 618 / 37.9<br>(614 / 37.7) | 623 / 38.4<br>(627 / 38.2) |
| | All (log-uniform) | 292 / 16.9<br>(291 / 16.9) | 451 / 27.6<br>(451 / 27.6) | 452 / 27.6<br>(451 / 27.6) | 462 / 28.1<br>(461 / 28.1) |
| `mathri_sinhcf_p0` | [-π/2, π/2] | 68.1 / 11.1<br>(68.2 / 11.1) | 150 / 148<br>(148 / 149) | 150 / 148<br>(150 / 148) | 150 / 149<br>(148 / 150) |
| | All (log-uniform) | 22.0 / 17.7<br>(22.0 / 17.6) | 108 / 106<br>(108 / 106) | 108 / 106<br>(108 / 106) | 108 / 106<br>(108 / 106) |
| `mathri_sinhcf_p0_x4` | [-π/2, π/2] | 78.5 / 6.7<br>(78.2 / 6.7) | 162 / 41.3<br>(162 / 41.3) | 162 / 41.3<br>(162 / 41.3) | 162 / 41.6<br>(162 / 41.3) |
| | All (log-uniform) | 47.0 / 5.6<br>(46.9 / 5.7) | 127 / 32.2<br>(127 / 32.2) | 128 / 32.2<br>(128 / 32.2) | 128 / 32.2<br>(128 / 32.2) |
| `mathri_sinhcf_p0_x8` | [-π/2, π/2] | 107 / 6.7<br>(107 / 6.6) | 199 / 23.9<br>(199 / 23.7) | 199 / 24.1<br>(200 / 23.5) | 200 / 23.6<br>(199 / 23.8) |
| | All (log-uniform) | 88.6 / 6.1<br>(88.7 / 6.2) | 182 / 21.4<br>(182 / 21.5) | 182 / 21.4<br>(182 / 21.4) | 182 / 21.4<br>(182 / 21.4) |
| `mathri_sinhcf_p0_x16` | [-π/2, π/2] | 138 / 6.7<br>(138 / 6.7) | 250 / 14.8<br>(249 / 14.8) | 250 / 14.8<br>(250 / 14.8) | 250 / 14.8<br>(250 / 14.8) |
| | All (log-uniform) | 132 / 6.4<br>(132 / 6.4) | 239 / 14.3<br>(239 / 14.2) | 239 / 14.2<br>(240 / 14.2) | 239 / 14.1<br>(239 / 14.1) |

## The binary32 program

`mathri_sinhcf_p0` (`Mathri/Special/Sinhc/F32/Fn.lean`) is within an ulp on every finite input whose result is finite, with
no axiom (`Mathri.Special.Sinhc.F32.shcFn_spec`):

    |x| < 2^-14                 1
    |x| ≥ 0x1.77d5dcp6          +∞
    otherwise                   h = |x|/2, exact
                                round(sinh(h)·cosh(h)/h), in binary64

* Below `2^-14`, `|sinhc x - 1| ≤ x²/5 < 2^-30` (`Mathri.Special.Sinhc.sinhc_small`).
* `sinh h` and `cosh h` are the kernels of the FMA-free `mathri_sinhf_p0` ([sinhf.md](sinhf.md)), within `2^-28` and
  `2^-29` relatively, from one reduction and one evaluation of their polynomials. They are proved up to
  `|x| ≈ 89.4`, where `sinhf` overflows; halving the argument reaches past `93.96`.
* The quotient is within `2^-26` relatively before the one rounding to binary32, which gives one of the two
  neighbours.

It has no FMA, so that both ladders run it.

## `mathri_sinhcf_cr` and `mathri_sinhcf_in`

Both run the binary64 `mathri_sinhc_p0` below on the exact binary64 `x` and round once
(`Mathri/Special/Sinhc/F32/CR/Fn.lean`, `Mathri/Special/Sinhc/F32/IN/Fn.lean`). Its result is within `2^-52` relatively, so that it
rounds as `sinh(x)/x` does unless that lies this close to a rounding boundary. `tools/tmd_sinhcf.c` has decided with
MPFR, for each of the 171,698,926 binary32 `x` from `2^-14` to the overflow threshold, whether it does: the axioms
`Mathri.TMD.sinhcf_tmd` and `sinhcf_in_tmd` (`Mathri/Special/Sinhc/F32/CR/TMD.lean`) state the outcome, with the exceptions
listed.

* `_cr`: one input is listed, `|x| = 0x3d97540a`. There the binary64 value is exactly between two binary32 numbers,
  just above `sinh(x)/x`; the program subtracts `2^-52` from it, on this word alone and without a branch. It has been
  run in the kernel on this input, for both signs. Below `2^-14` it returns `RN(1 + x²) = 1`.
* `_in`: two inputs are listed, which the program keeps as exceptions; `[1, 1⁺]` below `2^-12`, `[largest finite, +∞]` from the overflow
  threshold on. The directed modes of `_cr` take their results from its ends.

## The binary64 program

`mathri_sinhc_p0` (`Mathri/Special/Sinhc/F64/P0/Fn.lean`) is within an ulp on every finite input whose result is finite, with
no axiom and no FMA (`Mathri.Special.Sinhc.F64.P0.Gen.certified`). With `a = |x|`:

    a < 2^-26                       1
    a < 1/8                         1 + a²·(1/6 + a²·(1/120 + a²·(1/5040 + a²/362880)))
    a < 26                          (s + l)/a, rounded once, s + l ≈ sinh a
    a < 0x1.668687662925cp9         2^k·((hi + t)/a), hi + t ≈ sinh(a)/2^k
    otherwise                       +∞, from ≈ 717.05 on

* Below `1/8` Taylor's remainder is under `2^-55`, and the sum that is rounded last is at least 1.
* From there on, `s + l` and `hi + t` are the middle and big paths of the FMA-free `mathri_sinh_p0` before their last
  addition: `(e^a - e^-a)/2` from two runs of the kernel of `exp`, and `(e^(a/2))²/2^(k+1)` with Dekker's square. They
  are within `9·2^-59` relatively (`e^-a` is below `2^-74` of `e^a` on the big path).
* `Mathri.Special.Sinc.dqPair`, which `sinc` runs too, divides the pair by `a`: within `2^-55` relatively before its one rounding
  (`dqPair_wide`), so that the result is one of the two neighbours. The big path then scales through the exponent
  field, exactly.
* The binary64 just below the threshold gives at most `2^1024·(1 - 2^-44)`, the next one `2^1024` or more
  (`Mathri.Special.Sinhc.ovf_lo64`, `ovf_hi64`).

## Tests

`tests/ext_sinhc.c` compares with MPFR in the four rounding modes, scalar and SPMD, on random inputs of every
magnitude, more of them around the overflow threshold (`tools/check_ext.py`).
