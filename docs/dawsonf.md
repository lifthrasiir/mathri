# `mathri_dawsonf_*`: binary32 `dawson`

`dawson x = F(x) = e^(-x²)·∫₀ˣ e^(t²) dt`, Dawson's integral. It is odd, about `x` near `0`, with a maximum of `0.541…` at `x = 0.924…`, and about `1/(2x)` for large `x`.

## Timings

Not measured yet.

## What it promises

`mathri_dawsonf_p0` is within an ulp of `F(x)` for every finite binary32 (`Mathri.Dawson.F32.P0.Gen.p0`). `±0` give `±0`, `±∞` give `±0`, NaN gives NaN. The theorem uses no axiom beyond Lean's three. It is proved in round-to-nearest, which the C sets for the call. Every other name `mathri_dawsonf_pN` runs it.

## The program

On `a = |x|`, in binary64, with the sign of `x` put back before the one rounding to binary32 (`Mathri/Dawson/F32/Fn.lean`):

    0 < a < 2^-13:          y = a·(1 - 2^-40)
    a < 7/16:               y = a·Q(a·a)            13 terms of Σ_k (-2)^k a^(2k)/(2k+1)!!
    7/16 ≤ a < 10.0625:     y = P_i(a - c_i)        i = ⌊16a⌋ - 7, c_i = (2i + 15)/32, degree 8
    a ≥ 10.0625:            y = (1/2)/a·A(32/(a·a)) 13 terms of Σ_k (2k-1)!!/(2a²)^k

The cells are laid out as those of `erfcf` ([erfcf.md](erfcf.md)) and share its table of centres. `P_i` interpolates `F` at 9 Chebyshev nodes ([`tools/gen_dawsonf.py`](../tools/gen_dawsonf.py)). The program has no FMA: the same code serves both ladders.

Every binary64 operation is bounded in every rounding mode: from `a = 2^-13` on, `y` is within `2^-49·F(a)` of `F(a)` (`Mathri.Dawson.val_spec`).

## The proof

`F` is known only through its differential equation `F' = 1 - 2x·F`, `F(0) = 0`, so no enclosure of a transcendental function is needed. A barrier (`Mathri.Dawson.barrier`) turns the residual `p' - 1 + 2x·p` of any approximation `p` into a bound of `p - F`, as the derivative of `e^(x²)·(B ± (p - F))` is `e^(x²)·(B' + 2x·B ± residual)`:

- the series near `0` leaves the single term `2·c_n·x^(2n+2)` (`abs_small_sub_le`);
- on each cell, a Taylor polynomial `T_i` of degree 17 has a residual below `2^-76`, and meets that of the cell before it within `2^-76`: from `7/16` on, `T_i` stays within `2^-67` of `F` (`tay_spec`). `P_i` is compared with `T_i` on 4 pieces of the cell. All of it is a check on rationals (`decide +kernel`, `Mathri/Dawson/F32/Cert/`, 50 to 80 s per module on a shared cloud machine);
- the asymptotic expansion leaves its last term; its bound `2^-55/(2x)`, checked at `10.0625` against the last cell, holds from there on (`abs_asym_sub_le`).

## Tests

`tests/ext_dawson.c` compares the printed C with MPFR on random inputs and at the ends of the program's branches, in RN, RD, RU and RZ, the SPMD versions included:

    tools/leanw.py python3 tools/mini_emit.py build/mini Dawson && tools/check_ext.py --c build/mini dawson
