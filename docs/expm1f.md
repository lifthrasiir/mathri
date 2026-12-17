# `mathri_expm1f_*`: binary32 `e^x - 1`

## Timings

On an Apple M4, `|x| ≤ π/2`, latency / throughput in core cycles (as in the [README](../README.md#functions)), measured with a scratch copy of the loop of `tests/bench_table.c` on the guard-free C the printer writes for these programs, in round-to-nearest; the minimum of two alternating runs. `mathri_expm1f_cr` uses no FMA and is the same program in the FMA-free build; `mathri_expm1f_p0` is given with FMA and, in parentheses, its FMA-free variant.

| Function | RN |
|---|---|
| libm `expm1f` | 50.0 / 17.5 |
| libm `expf` (for scale) | 33.0 / 4.5 |
| `mathri_expm1f_cr` | 81.4 / 11.4 |
| `mathri_expm1f_cr_x4` | 112 / 12.4 |
| `mathri_expm1f_cr_x8` | 140 / 11.0 |
| `mathri_expm1f_cr_x16` | 190 / 10.3 |
| `mathri_expm1f_p0` | 43.2 / 7.0<br>(53.9 / 7.5) |
| `mathri_expm1f_p0_x4` | 54.3 / 6.2<br>(65.4 / 6.9) |
| `mathri_expm1f_p0_x8` | 81.5 / 6.1<br>(92.2 / 6.6) |
| `mathri_expm1f_p0_x16` | 120 / 5.8<br>(131 / 6.4) |

These were taken on a heavily loaded machine (load average about 43 on 10 cores); the core cycles count only the process's own, but the table should be retaken with `tests/bench_table.c` once the functions are wired in. Both programs take the same time in every rounding mode (no guard, no mode switch). The SPMD versions of `cr` gain little over the scalar function, probably because the lanes run both the polynomial and the kernel, and the division of the negative finish (not profiled).

## Programs

`mathri_expm1f_p0` and `mathri_expm1f_cr` compute in binary64 and round once to binary32 (`Mathri/Expm1/F32/`).

### `p0`

`mathri_expm1f_p0` (`Mathri/Expm1/F32/P0/Fn.lean`) runs the kernel `K ≈ e^x` of `mathri_expf_p0` ([expf.md](expf.md#directed-rounding-modes); `Mathri.Exp.F32.Inst`, imported) and subtracts 1, with a polynomial near 0:

    |x| < 2^-10                  y = x·(1' + x·(1/2 + x·C3))       C3 = RN(1/6), 1' = 1 + 2^-30
    -18 < x < 0x1.62e43p6        y = K(x) - 1
    x ≤ -18, -∞                  -1
    x ≥ 0x1.62e43p6, +∞          +∞ (overflow raised for a finite x)
    NaN                          NaN

and the last rounding `Mathri.F32.rndBIR`, which is the hardware's conversion in round-to-nearest and the rounding on the words in the other modes ([expf.md](expf.md#directed-rounding-modes)). With FMA the polynomial is `x·fma(x, fma(x, C3, 1/2), 1')` and `K` is `Mathri.Exp.efKerFmaM`; the FMA-free variant is a program of its own, the same with plain products and `Mathri.Exp.efKerM`, proved separately at the same precision.

- `|x| < 2^-10`: Taylor's polynomial of degree 3 is within `|x|^4·5/96` of `e^x - 1`, and its four roundings in any mode within `2^-51·|x|`: `y` is within `2^-29·|e^x - 1|` of `e^x - 1` (`em1SmallM_err`). `1'` in place of `1` keeps `x·1'` off the binary32 grid, so that the last rounding is inexact on a tiny `x` and raises underflow where the result is subnormal; `±0` stay `±0`.
- `2^-10 ≤ |x|`: `K` is within `2^-45·e^x` of `e^x` in every mode (`efKerFmaM_spec`, `efKerM_spec`), the subtraction adds one rounding, and `e^x ≤ 1025·|e^x - 1|` there (`exp_le_expm1`), so `y` is within `2^-34·|e^x - 1|` (`em1Main`).
- `x ≤ -18`: `e^x - 1` lies in `(-1, -1 + 2^-25)`, within half an ulp of `-1`.

The last rounding is at least as close as round-to-nearest in every mode, and a result within `2^-25` relatively rounds to one of the two neighbours (`Mathri.F32.NearLast.faithful`): faithful in every rounding mode with no axiom (`Mathri.Expm1.F32.P0.Gen.any`, `noFma_any`), with no rounding-mode guard. On a sampled sweep (every 61st word) it is within 0.5162 ulp in each of the four modes, with FMA and without.

### Correct rounding

`mathri_expm1f_cr` is one program for every rounding mode, with no guard, in the scheme of [cellpoly.md](cellpoly.md): a binary64 `y` that lies in the cell of the 25-bit grid that holds `e^x - 1`, with its sign, rounds as `e^x - 1` in every mode (`Mathri.F32.isRound_of_cell_signed`). It uses no FMA, so it serves both ladders. It runs the kernel of the CellPoly `sinhf` ([sinhf.md](sinhf.md); `Mathri.Sinh.hcpRedM`, `hcpEmOf`, words `GenSinh.W`, imported) on `|x|`, which returns `em ≈ e^|x| - 1` within `10·2^-52·(e^|x| - 1)` in any mode (`Mathri.Sinh.hcpEmMain`), and a polynomial near 0 (`Mathri/Expm1/F32/CR/Fn.lean`):

    |x| < 2^-25                  rnd(x·(1 + 2^-28)) for x > 0, rnd(x·(1 - 2^-28)) for x < 0;  ±0 stay ±0
    |x| < 2^-10                  rnd(y),  y = x + x²·(1/2 + x·(S3 + x·(S4 + x·S5)))
    0 < x < 0x1.62e43p6          rnd(y),  y = em
    -18 < x < 0                  rnd(y),  y = -em/(em + 1)
    x = 0x1.84a5bap-4            rnd(z),  z = 0x1.97aed6fffffffp-4   the one exception
    x ≤ -18, finite              rnd(-(1 - 2^-27))
    x ≥ 0x1.62e43p6, finite      rnd(2^200)
    +∞: +∞,  -∞: -1,  NaN: NaN

`S3, S4, S5` are `RN(1/6), RN(1/24), RN(1/120)`, and every operation rounds in the caller's mode.

- `|x| < 2^-25`: `x < e^x - 1 < x·(1 + 2^-25)` for `x > 0` (below for `x < 0`), so `x·(1 ± 2^-28)`, exact, lies in the cell next to `|x|` with `e^x - 1` (`crTiny`, with the cells of `Mathri.Sinh.hcp_cell_up`, `hcp_cell_down`). The result is inexact, and underflow is raised on a subnormal one.
- `2^-25 ≤ |x| < 2^-10`: the polynomial is Taylor's of degree 5 with rounded coefficients, within `2^-54·|x|` of `e^x - 1`, and its nine roundings add at most `2^-52·|x|·(1 + 2^-5)` (`small_alg`): `y` within `2·2^-52·|e^x - 1|` (`crSmallM_err`). With degree 4 up to `2^-12`, the kernel's `y` at one listed input above `2^-12` (`0x3a254e7a`) left its cell in round-down and toward zero; degree 5 takes the polynomial up to `2^-10`.
- `2^-10 ≤ |x|`, `-18 < x < 0x1.62e43p6`: for `x > 0`, `y = em`; for `x < 0`, `e^x - 1 = -E/(E + 1)` with `E = e^|x| - 1`, and `-em/(em + 1)` is within `(10 + 2.1)·2^-52·E/(E + 1)` of it (`crNegY_err`, the finish of `tanhf` with `E + 1` for `E + 2`). So `y` is within `13·2^-52·|e^x - 1|` (`crY_err`).
- `x ≤ -18`: `e^x < 2^-25`, so `-(1 - 2^-27)` and `e^x - 1` share the cell `(1 - 2^-25, 1)` of the magnitude (`crBigNeg`). `x ≥ 0x1.62e43p6`: `e^x - 1 ≥ 2^128` (`expm1_ge_top`), and `2^200` rounds as it in every mode (`Mathri.Sinh.hcpBig_pos`), with overflow and inexact.

`13·2^-52 < 2^-48`, so wherever the axiom leaves a margin of `2^-48·|e^x - 1|` around `e^x - 1` inside one cell, `y` lies in that cell. The 109 inputs it lists are evaluated in each of FloatLib's six modes by `float_decide`, and each `y` must lie in the listed cell or round in that mode as a binary64 inside it (`CROK`, `crEvalRun`): 40 of the 654 lie on an end of their cell, a binary32 or a midpoint, and round as the next binary64 inside. At `x = 0x3dc252dd` (`0x1.84a5bap-4`) the kernel's `y` is the midpoint that ends the cell in round-to-nearest and ties-away, and rounds away from `e^x - 1`: the program returns `z`, inside the cell, at that one word (`wEx`, `wEz`), a select after the kernel.

`Mathri.Expm1.F32.CR.Gen.spec (m : Mode) : Expm1Spec32RM m (fn.runM m)` proves the program correctly rounded in each mode, and `Gen.cr : CertifiedExpm1fCR` keeps the family's promise in round-to-nearest from it (`expm1Spec32CR_of_RM`); `#print axioms` gives Lean's three and `Mathri.TMD.expm1f_cell`. The modules, under [`Mathri/Expm1/F32/CR/`](../Mathri/Expm1/F32/CR):

- `Fn`: the program as MathriIR (`crIR`), its model `crF` and `crFn_runM`.
- `Small`: the polynomial (`small_alg`, `crSmallM_err`).
- `Parts`: the negative finish (`crNegY_err`), the tiny inputs (`crTiny`) and `x ≤ -18` (`crBigNeg`).
- `Main`: the checks of an instance (`CROK`) and the middle path (`crMain`).
- `Spec`: the whole program in every mode (`crF_spec`), the special inputs by evaluation.
- `Nearest`: round-to-nearest keeps `.cr` (`expm1Spec32CR_of_RM`).
- `Gen` (written by [`tools/gen_expm1f_cr.py`](../tools/gen_expm1f_cr.py), which replays `y` exactly in each mode): the inputs evaluated and their checks.

### The axiom

`Mathri.TMD.expm1f_cell` ([`Mathri/Expm1/F32/CR/TMD.lean`](../Mathri/Expm1/F32/CR/TMD.lean)): every binary32 `x` with `2^-25 ≤ x < 0x1.62e43p6` or `-18 < x ≤ -2^-25` has `|e^x - 1| ± 2^-48·|e^x - 1|` inside one cell of the 25-bit grid, but the 109 it lists with the cell of `|e^x - 1|`, as [`tools/gen_expm1f_cell.c`](../tools/gen_expm1f_cell.c) `1 48` decided with MPFR (about 14 minutes on 10 threads). It is stated as two `Mathri.TMD.HypCell` of `|e^x - 1|`, one per sign. `e^x - 1` is exact only at `x = 0`, outside the range. It is not proved in `MathriTMD`.

## Directed rounding modes

Neither program has a rounding-mode guard: `mathri_expm1f_cr` is correctly rounded in each mode (`Gen.spec`; an entry of `Mathri.Registry.crModes32`), and `mathri_expm1f_p0` faithful in each (`any`, `noFma_any`; entries of `anyModes32` and `anyModes32NoFma`). Both raise exactly the flags of C23 Annex F in every mode for `_cr`: inexact for every finite `x ≠ 0`, overflow from `0x1.62e43p6` up, underflow on a subnormal result (`|x| < 2^-126`), none for `±0`, `±∞` and a quiet NaN.

## Tests

Against MPFR in round-to-nearest, down, up and toward zero, on the C the printer writes (a scratch harness, with the guard macros off), on every 61st binary32 word, on every input the axiom lists, and on all words around each threshold, ±0, ±∞ and NaN: `cr` 0 wrong results and 0 flag errors in each mode; `p0` (with FMA and without) 0 results outside the two neighbours of `e^x - 1`, at most 0.5162 ulp. On all 2<sup>32</sup> words, against CORE-MATH's `cr_expm1f` in the same mode (MPFR on a disagreement), the same: `cr` 0 wrong results and 0 flag errors in each mode, `p0` (with FMA and without) 0 results outside the two neighbours. The SPMD versions (`_x4`, `_x8`, `_x16`) of both programs, and of the FMA-free `p0`, agree with the scalar function bit for bit in the four modes on every fifth block of 2<sup>16</sup> words (a fifth of all inputs): 0 mismatches.
