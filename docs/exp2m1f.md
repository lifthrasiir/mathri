# `mathri_exp2m1f_*`: binary32 `2^x - 1`

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. The system libm has no `exp2m1f`. The programs use no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_exp2m1f_cr` | 61.2 / 8.3<br>(61.1 / 8.3) | 61.2 / 8.3<br>(61.2 / 8.3) | 61.1 / 8.3<br>(61.2 / 8.3) | 61.2 / 8.3<br>(60.8 / 8.3) |
| `mathri_exp2m1f_cr_x4` | 78.2 / 8.5<br>(78.2 / 8.5) | 78.3 / 8.5<br>(78.3 / 8.5) | 78.3 / 8.5<br>(78.3 / 8.5) | 78.3 / 8.5<br>(78.3 / 8.5) |
| `mathri_exp2m1f_cr_x8` | 115 / 8.3<br>(115 / 8.3) | 115 / 8.3<br>(115 / 8.3) | 115 / 8.3<br>(115 / 8.3) | 115 / 8.3<br>(115 / 8.3) |
| `mathri_exp2m1f_cr_x16` | 158 / 8.3<br>(159 / 8.2) | 158 / 8.3<br>(158 / 8.4) | 158 / 8.3<br>(158 / 8.4) | 158 / 8.3<br>(158 / 8.4) |
| `mathri_exp2m1f_p0` | 73.2 / 8.9<br>(73.4 / 8.9) | 73.2 / 8.9<br>(73.2 / 8.9) | 73.2 / 8.9<br>(73.4 / 8.9) | 73.4 / 8.9<br>(73.4 / 8.9) |
| `mathri_exp2m1f_p0_x4` | 90.4 / 10.2<br>(90.2 / 10.2) | 90.3 / 10.2<br>(90.3 / 10.2) | 90.3 / 10.2<br>(90.2 / 10.2) | 90.2 / 10.2<br>(90.2 / 10.2) |
| `mathri_exp2m1f_p0_x8` | 125 / 9.5<br>(124 / 9.5) | 125 / 9.5<br>(125 / 9.5) | 125 / 9.5<br>(125 / 9.5) | 125 / 9.5<br>(125 / 9.5) |
| `mathri_exp2m1f_p0_x16` | 174 / 9.1<br>(174 / 9.1) | 172 / 9.1<br>(174 / 9.2) | 173 / 9.1<br>(174 / 9.1) | 173 / 9.1<br>(174 / 9.2) |

## Programs

`mathri_exp2m1f_cr` and the `p0` program run one binary64 kernel, with no FMA, every operation in the caller's mode, and differ only in the last rounding and the exceptions (`Mathri/Exp2m1/F32/`). Neither uses FMA: each program is the same in the FMA-free build and serves both ladders. With `d = x` in binary64:

    |x| < 2^-7:   y = d·C1H + d·(C1L + d·P2(d))        C1H + C1L ≈ log 2, d·C1H exact
    otherwise:    s = d + 1.5·2^46,  r = d - (s - 1.5·2^46)   (s - 1.5·2^46 = k/64, r exact)
                  th = TH[k mod 64]·2^⌊k/64⌋,  tl = TL[k mod 64]·2^⌊k/64⌋   (exact)
                  q = r·(C1 + r·P2(r))                  ≈ 2^r - 1
                  y = (th - 1) + (th·q + tl)            ≈ 2^(k/64)·2^r - 1

`P2(z) = C2 + z·(C3 + … + z·C7)` (Horner), `Cᵢ` the binary64 values nearest to `(log 2)^i/i!`, `C1H` the 28-bit head of `log 2` and `C1L = RN(log 2 - C1H)` (positive, so that `±0` give `±0` in every mode), and `TH + TL` the double-double table of `2^(j/64)` of the binary64 `exp2` (`Mathri.Exp2.F64.Data`, imported, checked again here: `tabOK`). The coefficients and `P2` are shared with the binary64 program (`Mathri.Exp2m1.Poly`, `PolyErr`). Around the kernel:

    -25 ≤ x < 128:   the kernel, rounded
    x < -25:         rnd(-1 + 2^-40)     2^x - 1 and it lie in one cell, (-1, -1 + 2^-25)
    x = 128:         rnd(2^128 - 2^102)  the cell of 2^128 - 1, for the flags
    x > 128:         rnd(2^200)          overflow in the mode
    +∞, -∞, NaN:     +∞, -1, NaN

`x = 128` is apart for the flags, not the value. `2^128 - 1` lies in the cell `(2^128 - 2^103, 2^128)`: it rounds to `+∞` (overflow) to nearest and upward, but to the largest finite value downward and toward zero, where Annex F raises no overflow. `rnd(2^200)` gives the same values but raises overflow in every mode, and so would the kernel, whose binary64 `2^128 - 1` rounds to `2^128`. The program returns `rnd(2^128 - 2^102)` there, the midpoint of that cell, which overflows exactly where `2^128 - 1` does (`top_isRound`). The axiom's exceptions (`excOK`) are for inputs below `128` with results at most the largest finite value, so this one sits in the shell.

The kernel's error, in any mode (`Mathri.Exp2m1.kerM_err`):

- `|x| < 2^-7`: `d·C1H` is exact (`C1H` has 28 bits, `d` 24), and the polynomial, checked against Taylor's of degree 7 on `|z| ≤ 1/64` (`Poly7OK`, `poly_tiny`), with its roundings is within `2^-56·|2^x - 1|` (`tiny_core`): `y` within `2^-51·|2^x - 1|` (`tinyM_spec`).
- `2^-7 ≤ |x|`, `-25 ≤ x < 128`: `r` is exact and at most `1/128` (`red_exact`), `q` within `2·2^-52·|r|` of `2^r - 1` (`qM_spec`), the table within `2^-100` relatively, and `th - 1` exact for `x < 0` (Sterbenz) or the larger of the two terms: `y` within `2^-47·|2^x - 1|` (`mainM_spec`, `main_real`). At an integer `x` from `-25` to `53`, `r = 0` and `y = 2^x - 1` exactly (`mainM_int`).

### `p0`

The `p0` program rounds the kernel's `y` on its words (`Mathri.F32.rndWF`, round-to-nearest in every mode), returns `-1` below `-25` and `+∞` from `128` up: a result within `2^-25` relatively rounds to one of the two neighbours (`Mathri.F32.rndWF_faithful`), so it is faithful in every rounding mode with no axiom and no guard (`Mathri.Exp2m1.F32.P0.Gen.any`). It serves no public name: `mathri_exp2m1f_cr` is faster in every mode, so `mathri_exp2m1f_p0` … `_p22` and their SPMD versions run `cr` (`Mathri.Registry.exp2m1f`).

### Correct rounding

`mathri_exp2m1f_cr` is one program for every rounding mode, with no guard, in the scheme of [cellpoly.md](cellpoly.md): it rounds `y` in the caller's mode, behind a perfect hash of the listed exceptions (`Mathri.CellPoly.cpExc`). A binary64 `y` of the sign of `2^x - 1` in the cell of the 25-bit grid that holds `|2^x - 1|` rounds as `2^x - 1` in every mode (`Mathri.F32.isRound_of_cell_signed`).

The axiom `Mathri.TMD.exp2m1f_cell` (`Mathri/Exp2m1/F32/CR/TMD.lean`), decided for every binary32 input by `tools/tmd_exp2m1f_cell.c 51 47` with MPFR: for a finite `x` with `-25 < x < 128`, `x ≠ 0`, that is no integer at or below `53`, either `x` is listed with the cell of `|2^x - 1|`, or that cell holds every real within `b(x)` of `|2^x - 1|`, `b(x) = 2^-51·|2^x - 1|` below `2^-7` and `2^-47·|2^x - 1|` elsewhere (the kernel's bounds). 167 inputs are listed, 74 of them the integers from `54` to `127`, where `2^x - 1` lies within `2^-x` relatively of the grid point `2^x`. The search filters every input in double-double first and sends only those near the grid to MPFR (about 2 minutes on 10 threads). Each listed input is an exception, whose result is the binary64 midpoint of its cell (the exact `2^x - 1` rounds as it in every mode); The hash needs 10 bits for 167 keys (tables of 1024 slots, 12 KB); handling the integers from `54` up in the program instead would halve it. `tools/gen_exp2m1f_cr.py` writes `Mathri/Exp2m1/F32/CR/Gen.lean` (the list, the hash and its checks, with the tables written out and the slots checked in chunks of 128 so that the kernel stays near 3 GB) from the list in `TMD.lean`.

`Mathri.Exp2m1.F32.CR.Gen.spec (m : Mode) : Exp2m1Spec32RM m (fn.runM m)` proves the program correctly rounded in each mode, and `Gen.cr : CertifiedExp2m1fCR` keeps the family's promise from it (`exp2m1Spec32CR_of_RM`); `#print axioms` gives Lean's three and `Mathri.TMD.exp2m1f_cell`.

The modules, under [`Mathri/Exp2m1/F32/`](../Mathri/Exp2m1/F32):

- `Fn`: the programs (`crIR`, `p0IR`), their models (`crF`, `p0F`) and `crFn_runM`, `p0Fn_runM`.
- `Poly`, `ErrReal`, `Main`, `MainInt`: the kernel's paths.
- `Shell`: the word tests around the kernel.
- `P0.Spec`, `P0.Gen`: `p0`.
- `CR.TMD` (the axiom), `CR.Ker`, `CR.Spec`, `CR.Gen` (generated).

## Tests

Every binary32 input (2^32), in round-to-nearest, downward, upward and toward zero, against `2^x - 1` (binary64 `exp2`/`expm1`, and MPFR's `mpfr_exp2m1` wherever that is within `2^-40` of the 25-bit grid): `mathri_exp2m1f_cr` bit-exact everywhere, `mathri_exp2m1f_p0` faithful everywhere; the `x4`, `x8`, `x16` SPMD versions equal to the scalar on every input; the flags of `cr` (overflow, underflow with tininess before rounding as on AArch64, invalid) as Annex F asks, except that a signalling NaN returns the default NaN without invalid, as the other mathri programs do. The programs use no FMA, so the FMA-free build is the same code.
