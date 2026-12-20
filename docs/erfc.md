# `mathri_erfc_*`: binary64 `erfc`

## Timings

On an Apple M4, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element. Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. `erfc` is the system libm's. The program uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `erfc` | 83.4 / 32.5<br>(83.2 / 32.6) | 83.3 / 32.5<br>(83.2 / 32.5) | 83.3 / 32.4<br>(83.3 / 32.5) | 83.3 / 32.5<br>(83.3 / 32.5) |
| `mathri_erfc_p0` | 94.1 / 29.7<br>(94.4 / 29.9) | 104 / 31.0<br>(104 / 31.2) | 104 / 31.0<br>(104 / 31.1) | 103 / 31.0<br>(104 / 31.1) |
| `mathri_erfc_p0_x2` | 138 / 35.8<br>(141 / 36.3) | 149 / 38.0<br>(150 / 38.1) | 149 / 38.7<br>(150 / 38.0) | 148 / 38.3<br>(150 / 38.1) |
| `mathri_erfc_p0_x4` | 234 / 42.9<br>(234 / 42.6) | 253 / 45.4<br>(253 / 45.5) | 255 / 46.0<br>(253 / 45.5) | 253 / 45.6<br>(253 / 45.5) |
| `mathri_erfc_p0_x8` | 380 / 42.4<br>(380 / 42.3) | 402 / 44.3<br>(403 / 44.3) | 402 / 44.2<br>(403 / 44.3) | 401 / 44.1<br>(402 / 44.2) |

`mathri_erfc_cr` does not exist yet (`Mathri.Erfc.erfc64.noCR`): `mathri_erfc_p0` is the only public program.

## Programs

`mathri_erfc_p0` (`Mathri/Erfc/F64/Fn.lean`, `Mathri.Erfc.c64IR`) reads `a = |x|` off the word of `x`:

    a < 2^-30:                    p = c1h·x,  H = 1 - p,  L = (1 - H) - p
    2^-30 ≤ a, x < 7/16,
      x > -95/16:                 s + l = erf x (erf's kernel),  H = 1 - s,  L = ((1 - H) - s) - l
    7/16 ≤ x < 27.25:             erfc x = 2^-K · 2^(-j/256) · e^ζ · erfcx x
    27.25 ≤ x:  +0                x ≤ -95/16:  2

The path from `7/16` works as follows:

    xh = x with 26 bits,  xl = x - xh,  Xh = xh·xh (exact),  Xl = (xh + xh)·xl + xl·xl
    sh = Xh·(1/(2 log 2)) + 1.5·2^43,  kf = sh - 1.5·2^43,  n = low 51 bits of sh's word
    z = ((kf·L1 - Xh) + kf·L2) - Xl              z ≈ ζ = n·log 2/256 - x²,  |z| < 0.003
    w = z + z²·(1/2 + z·(1/6 + z·(1/24 + z/120)))   w ≈ e^z - 1
    j = n mod 256,  K = n >> 8,  th + tl = 2^(-j/256)   (table, th of 26 bits)
    u = th·w + tl·(1 + w)                         th + u ≈ 2^(-j/256)·e^z
    Ph + Pl = erfcx x                             96 cells: 16 per binade from 7/16, degree 9
    A = th·hi(Ph),  B = th·(Ph - hi(Ph))          (exact)
    S = A + B,  L = ((A - S) + B) + (th·Pl + u·(Ph + Pl))
    r = S + L (round-to-nearest) or fixDD(S, L) (the directed modes)
    result = (r·2^(600-K))·2^-600

`Ph + Pl` is a double-double, from the shared head `Mathri.F64.hddM`, as in `erf`. Its cell is `(word(a) >> 48) - 0x3fdc`, centered at `c`, with `z = a - c` exact. Every operation rounds in the caller's mode; the program uses no FMA.

In the directed modes `MATHRI_RM_ALT64` runs `mathri_erfc_p0_any` (`fixDD` last) below `|x| = 26`, and `mathri_erfc_p0` in round-to-nearest from there on. Beyond `26` the result can be subnormal (from about `26.55`). In round-to-nearest, the final `·2^-600` then rounds a second time, but the result stays faithful. In a directed mode it would not.

## Proof

**Small paths** (`Mathri/Erfc/F64/Small.lean`):

- `1 - s` is computed as `H + t` within `2^-100`, in any mode (`one_sub_spec`). `H ≥ 1/2` by monotonicity, since `1/2` is a grid point, so `1 - H` is exact.
- `t - l` rounds with error `2^-52·(2^-49 + |l|)`. `Mathri.Erf.e64Ker_specL` adds `|l| ≤ 2^-11` to erf's kernel bound. That bound is checked on erf's 94 cells (`e.L`) and on its small path.
- Erf's error, `(2^-54 - 2^-60)·|erf x|`, fits within the same relative bound on `erfc x = 1 - erf x`, with `0.07·(2^-54 - 2^-60)` to spare. The reason is that `erf x ≤ erf(7/16) < 0.4648`, which is decided by a FloatLib enclosure.
- Below `2^-30`, `c1h·x` is within `2^-80` of `erf x` (`Mathri.Erf.erf_lin`).

**Big path** (`Mathri/Erfc/F64/{Sq,Red,ExpPoly,Table,Comb,XCell,Cell,Big,Fin}.lean`):

- `Sq`: `|Xh + Xl - x²| ≤ x²/2^72`, with `Xh` a multiple of `2^-54`.
- `Red`: `|z - ζ| ≤ 2^-59`. This reuses `Mathri.Exp2.grid_red` (`n` exact in the word of `sh`, `kf = n/512`) and `Mathri.Exp.lg_bounds`.
- `ExpPoly`: `|w - (e^z - 1)| ≤ 9·2^-62` and `|u - (th·w + tl·(1 + w))| ≤ 2^-59`.
- `Table`: `|th + tl - 2^(-j/256)| ≤ 2^(-j/256)·2^-76`, by 256th powers in the kernel.
- `XCell` and `Cell`: `|Ph + Pl - erfcx x| ≤ 2^-57·erfcx x`, `|Pl| ≤ Ph/512` and `2^-8 ≤ Ph ≤ 1`.
  - Each cell is split into `S` pieces. Each piece is checked with `erfcxCellErr` (`Mathri/Real/Erfcx.lean`): a Taylor model of `erfcx` from its ODE, and FloatLib's enclosure of `erfcx` at the piece's center.
  - There are 458 pieces in total, in `Mathri/Erfc/F64/Cert/Cells<k>.lean`, one theorem per piece.
  - The worst cells, 52 and 68, are at `2^-57.6`.
- `Comb`: `|S + L - (th·Ph + th·Pl + u·(Ph + Pl))| ≤ 6·Ph·2^-60`.
- `Big`: in total, `|S + L - V| ≤ 31·2^-60·V` with `V = 2^K·erfc x`. The terms are `8.1` (table, reduction, `e^z`), `8.5` (cells) and `12.1` (combination).
- `Fin`, the scaling:
  - It is exact when `r·2^-K` is normal. That always holds in the directed modes, where `x < 26` gives `K ≤ 975`.
  - In round-to-nearest, below `2^-1022` the sum `S + L` is below `2^(K-1022)`. So after the scaling its first rounding errs by at most `2^-1076`, and with the `31·2^-60` relative error the total stays under `2^-1075`. The second rounding then keeps the result within an ulp (`c64BigFin_rn`).

**Ends** (`Mathri/Erfc/F64/Range.lean`): from `27.25`, `erfc x ≤ e^(-x²)/(x√π) ≤ e^(-x²)/32 < 2^-1074`, so `+0` is within an ulp. Up to `-95/16`, `erfc x > 2 - 2^-54`, so the result is `2`. Infinities and NaN follow C, and `±0` gives exactly `1` in every mode.

`Mathri/Erfc/F64/P0/Spec.lean` puts it together:

- `c64_rn_spec`: every finite input in round-to-nearest.
- `erfc_alt64_spec`: `ErfcSpec64 … 0` for `runAlt64` with the bound `26`, in every mode of C.

The data (cells, the `2^(-j/256)` table and the piece parameters) come from [`tools/gen_erfc64.py`](../tools/gen_erfc64.py).
