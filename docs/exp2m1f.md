# `mathri_exp2m1f_*`: binary32 `2^x - 1`

## Timings

On an Apple M4, `|x| ≤ π/2`, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ). `cr` uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| CORE-MATH `exp2m1f` | 49.0 / 10.8 | 48.9 / 10.8 | 48.9 / 10.7 | 48.9 / 10.7 |
| `mathri_exp2m1f_cr` | 35.0 / 5.2<br>(61.1 / 8.3) | 61.1 / 8.3<br>(61.2 / 8.3) | 61.1 / 8.3<br>(61.1 / 8.3) | 61.2 / 8.3<br>(60.8 / 8.3) |
| `mathri_exp2m1f_cr_x4` | 42.8 / 3.3<br>(78.3 / 8.5) | 78.2 / 8.5<br>(78.3 / 8.5) | 78.3 / 8.5<br>(78.3 / 8.5) | 78.3 / 8.5<br>(78.3 / 8.5) |
| `mathri_exp2m1f_cr_x8` | 63.1 / 3.4<br>(115 / 8.3) | 115 / 8.3<br>(115 / 8.3) | 115 / 8.3<br>(115 / 8.3) | 115 / 8.3<br>(115 / 8.3) |
| `mathri_exp2m1f_cr_x16` | 78.8 / 3.4<br>(159 / 8.3) | 158 / 8.4<br>(158 / 8.3) | 158 / 8.4<br>(158 / 8.4) | 158 / 8.4<br>(158 / 8.3) |
| `mathri_exp2m1f_in` | 76.6 / 10.3<br>(76.5 / 10.3) | 76.5 / 10.3<br>(76.5 / 10.2) | 76.5 / 10.3<br>(76.5 / 10.3) | 76.4 / 10.3<br>(76.5 / 10.3) |
| `mathri_exp2m1f_in_x4` | 92.6 / 11.3<br>(92.6 / 11.3) | 92.4 / 11.2<br>(92.4 / 11.2) | 92.5 / 11.2<br>(92.3 / 11.2) | 92.4 / 11.2<br>(92.3 / 11.2) |
| `mathri_exp2m1f_in_x8` | 132 / 10.9<br>(132 / 11.0) | 133 / 10.9<br>(133 / 10.9) | 133 / 10.9<br>(133 / 10.9) | 133 / 10.9<br>(133 / 10.9) |
| `mathri_exp2m1f_in_x16` | 194 / 10.8<br>(195 / 10.7) | 195 / 10.8<br>(194 / 10.8) | 195 / 10.8<br>(195 / 10.8) | 195 / 10.8<br>(195 / 10.7) |
| `mathri_exp2m1f_p3` | 30.9 / 5.0<br>(43.6 / 5.3) | 61.8 / 11.1<br>(61.8 / 10.2) | 61.8 / 11.1<br>(61.8 / 10.2) | 61.8 / 11.1<br>(61.8 / 10.2) |
| `mathri_exp2m1f_p3_x4` | 32.1 / 1.5<br>(43.5 / 1.9) | 78.5 / 9.3<br>(78.7 / 9.3) | 78.7 / 9.3<br>(78.6 / 9.3) | 78.7 / 9.3<br>(78.6 / 9.3) |
| `mathri_exp2m1f_p3_x8` | 54.8 / 1.9<br>(69.2 / 2.3) | 133 / 9.5<br>(133 / 9.5) | 133 / 9.6<br>(133 / 9.4) | 134 / 9.5<br>(134 / 9.5) |
| `mathri_exp2m1f_p3_x16` | 57.5 / 1.8<br>(72.3 / 2.0) | 184 / 9.7<br>(184 / 9.7) | 184 / 9.8<br>(184 / 9.7) | 184 / 9.7<br>(184 / 9.7) |
| `mathri_exp2m1f_p14` | 24.7 / 4.0<br>(27.9 / 5.0) | 61.8 / 11.1<br>(61.8 / 10.2) | 61.8 / 11.1<br>(61.8 / 10.2) | 61.8 / 11.1<br>(61.8 / 10.2) |
| `mathri_exp2m1f_p14_x4` | 24.1 / 1.3<br>(28.9 / 1.4) | 78.6 / 9.3<br>(78.7 / 9.3) | 78.7 / 9.3<br>(78.7 / 9.3) | 78.6 / 9.4<br>(78.6 / 9.3) |
| `mathri_exp2m1f_p14_x8` | 45.1 / 1.8<br>(52.6 / 1.8) | 134 / 9.5<br>(139 / 9.4) | 134 / 9.6<br>(139 / 9.4) | 134 / 9.5<br>(139 / 9.4) |
| `mathri_exp2m1f_p14_x16` | 48.0 / 1.6<br>(57.1 / 1.6) | 184 / 9.7<br>(184 / 9.7) | 184 / 9.7<br>(184 / 9.8) | 184 / 9.7<br>(183 / 9.7) |

The round-to-nearest cells of `p0`, `in` and the scalar `p3`, with FMA and without, those of `cr` without FMA, and the directed cells of `p0`, `p3` and `p14` were measured on the programs before the [binary64 kernel](#p0) below: to be measured again.

On x86-64 (a Xeon at 2.1 GHz, a shared virtual machine; clang 18, `-O3 -march=native`; ns, latency / throughput, in round-to-nearest), before and after the binary64 kernel: `p0` (it ran `cr`) → 10.0 / 1.8, `in` 21.1 / 6.0 → 13.9 / 4.5, with `cr` at 10.1 / 2.2 and `p3` before at 10.4 / 1.8.

Built for plain x86-64 (SSE2, `MATHRI_FMA=0`), in round-to-nearest, before and after (`p3` before at 11.7 / 2.4):

| | scalar | `_x4` |
|---|---|---|
| `cr` | 17.1 / 3.6 → 11.9 / 3.3 | 23.4 / 3.7 → 15.0 / 2.2 |
| `p0` (it ran `cr`) | 17.1 / 3.7 → 10.1 / 2.1 | 23.4 / 3.7 → 13.1 / 1.5 |
| `in` | 20.9 / 5.9 → 12.8 / 4.8 | 30.4 / 5.0 → 17.5 / 2.7 |

In the directed modes `p0` pays for a test of the rounding mode that it did not have: with FMA latency is the same and throughput about 6% worse, `_x4`, `_x8` and `_x16` 36% to 49% better; without FMA latency is within 5% and throughput up to 8% worse.

## Programs

`mathri_exp2m1f_cr` and the `p0` program run one binary64 kernel, with no FMA, every operation in the caller's mode, and differ only in the last rounding and the exceptions (`Mathri/Exp2m1/F32/`). Neither uses FMA. (This is the `p0` program of [below](#the-older-p0), the slow path of the public `p0`; `cr` runs a kernel of its own first, [with FMA and without](#correct-rounding).) `mathri_exp2m1f_p3` and `mathri_exp2m1f_p14` compute in binary32 ([below](#p3-and-p14)). With `d = x` in binary64:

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

`mathri_exp2m1f_p0_tab` (`Mathri.Exp2m1.F32.P0.GenTab`; the public `p0`, and the scalar `p3`) computes in binary64 on the reduction and the table of the binary64 `p9` ([exp2m1.md](exp2m1.md#the-fast-paths)), with a polynomial of degree 3, and rounds once; with FMA (`Mathri/Exp2m1/F32/WideKer.lean`, `Mathri/Expm1/F32/Wide.lean`):

    X = x;  k, r = X - k/512               exact
    t = RN(2^(k/512))
    y = fma(t·r, fma(r, fma(r, C3, C2), C1), t - 1)

On `2^-120 ≤ |x| < 126` `y` is within `2^-36·|2^x - 1|` of `2^x - 1` (`wide_fin`), so its rounding is faithful (`wide_faithful`). Outside that range a few selects give the result in place (`Mathri.Expm1.endsIR`, `offFn_spec`): `RN(x·RN(log 2))` next to 0, `-1` for `x ≤ -126`, `+∞` past the overflow, NaN for NaN. Only the few inputs between `126` and the overflow call the older `p0` (the next section), its slow path. (With that call for every input outside the range, one lane at a time in SPMD code, inputs of all magnitudes, log-uniform, took up to ten times as long.) No axiom. In the other rounding modes it, `p3` and `p14` run `mathri_exp2m1f_p0_tab_dir` (`GenTab.dir`): `mathri_exp2m1f_cr` with the family's `+∞`, for which only its slow path, where the overflow is, needs a test (`Mathri.Expm1.dirFastFn`; `Mathri.Registry.exp2m1f_p0_tab_any` and the like, in `altModes32`), on `cr`'s axiom.

At `±0`, where it runs the older `p0`, it raises underflow and inexact, which are not due.

Without FMA (`GenTab.noFma`, on `Mathri.Exp2m1.wide2N`, [`NoFma/WideKer.lean`](../Mathri/Exp2m1/F32/NoFma/WideKer.lean)) it is the same reduction and products and sums,

    y = (t - 1) + (t·r)·(C1 + r·(C2 + r·C3))

on the same range within the same bound; in the other rounding modes it runs `mathri_exp2m1f_p0_dir` ([below](#p3-and-p14)). On every binary32 word in round-to-nearest its result is one of the ends of the FMA-free interval program before its fast path.

With FMA, on every binary32 word in round-to-nearest it is one of the ends of the interval program of [Interval version](#interval-version) before its fast path; so is `mathri_exp2m1f_p0_tab_dir` in each of the four modes, and it is the end the mode selects but from the overflow up in round-down and toward zero, where it is the family's `+∞`. The `_x4`, `_x8` and `_x16` of both agree with the scalar functions on every 16th block of `2^16` words.

### The older `p0`

The `p0` program rounds the kernel's `y` on its words (`Mathri.F32.rndWF`, round-to-nearest in every mode), returns `-1` below `-25` and `+∞` from `128` up: a result within `2^-25` relatively rounds to one of the two neighbours (`Mathri.F32.rndWF_faithful`), so it is faithful in every rounding mode with no axiom and no guard (`Mathri.Exp2m1.F32.P0.Gen.any`). It is the slow path of `p0`, `p3` and `p14`, and serves no public name. It was what `p3` and `p14` ran outside round-to-nearest, before `mathri_exp2m1f_p0_dir` ([below](#p3-and-p14)).

### `p3` and `p14`

`mathri_exp2m1f_p3` and `mathri_exp2m1f_p14` compute in binary32 on the scheme of `mathri_expm1f_p3` and `p14` ([expm1f.md](expm1f.md#p3-and-p14)), with the reduction of `mathri_exp2f_p6` ([exp2f.md](exp2f.md)) and a kernel for `2^r - 1` (`Mathri/Exp2m1/F32/PnFn.lean`):

    if 0 < |x| < 87                                 (bits(x) & 0x7fffffff) - 1 < 0x42adffff, unsigned
      t = x + 1.5·2^23;  n = t - 1.5·2^23;  r = x - n     n = round(x), r exact, |r| ≤ 1/2
      q = fma(r·r, P(r), r·C1)                      ≈ 2^r - 1,  C1 = RN(log 2), P by Horner's scheme
      s = 2^n                                       from the word of t
      y = fma(q, s, s - 1)
    else
      the p0 program

`P` has degree 4 (`p3`) or 1 (`p14`): the relative minimax of `(2^r - 1 - r·C1)/r²` on `|r| ≤ 1/2`, rounded to binary32. The reduction has no error, and `2^x - 1 = 2^n·e^ρ - 1` with `ρ = r·log 2`, so the finish and its proof are `expm1f`'s (`Mathri.Expm1.em1pF`, `em1FinF`, `em1_growth`, `Kfin`) with the reduction's error set to 0: `Mathri.Exp2m1.e2m1pF_spec` gives `2^N` ulp when `ε·2^24 + 9/2 ≤ 2^N` (`n = 0`, where `y = q`) and `Kfin ε (13η) + 2^-100 ≤ 2^(N-24)` (`n ≠ 0`). `±0`, NaN, `±∞` and `|x| ≥ 87` take the `p0` program.

- `PnKer`: `fma(r·r, P(r), r·C1)` (`e2m1K`) and `r·r·P(r) + r·C1` (`e2m1KN`) within `ε·|2^r - 1| + 9η` of `2^r - 1` (`e2m1K_rel`, `e2m1KN_rel`), for an `ε` checked by `interval` against `log 2·g(r·log 2)`, `g` Taylor's polynomial of degree 9 of `(e^z - 1)/z` (`exp2m1_hT`).
- `PnFn`: the reduction (`e2m1TIR`, `e2m1RIR`, from `Mathri.Exp2.e2pRedL_spec`), the kernels as MathriIR, and `e2m1pF_spec`, `e2m1pFn_spec`.

[`tools/synth_exp2m1f_pn.py`](../tools/synth_exp2m1f_pn.py) fits `P` and writes the certificates (`Mathri/Exp2m1/F32/P3/Cert.lean`, `P14/Cert.lean`, and `NoFma/Cert.lean` under each): `ε·2^24` is 3.1 for degree 4 (2.78 on a grid) and 9185.8 for degree 1 (7654.8), within 2^3 and 2^14 ulp (`Mathri.Exp2m1.F32.P3.Gen.p3`, `Mathri.Exp2m1.F32.P14.Gen.p14`). Without FMA the same coefficients' fits give 3.1 (2.96) and 9186.0 (`Mathri.Exp2m1.F32.P3.NoFma.certified`, `P14.NoFma.certified`), with `r·r·P(r) + r·C1` and `q·s + (s - 1)` (`hornerNF`, `em1FinN`).

They and [`p0`](#p0) are round-to-nearest programs that run `mathri_exp2m1f_p0_dir` in the other modes without FMA, and with FMA `mathri_exp2m1f_p0_tab_dir`, the same around the `cr` with FMA (`MATHRI_RM_ALT`; `Mathri.Registry.exp2m1f_p3_any`, `exp2m1f_p14_any`, `exp2m1f_p3nf_any`, `exp2m1f_p14nf_any` in `altModes32` and `altModes32NoFma`, `Mathri.Exp2m1.F32.P0.GenDir` in `anyModes32NoFma`). `cr` alone cannot be that fallback: it rounds `2^x - 1` downward to the largest finite binary32 from `128` up, where the family promises `+∞`. `mathri_exp2m1f_p0_dir` is `cr` with that end: the same program, whose branch from `128` up returns `+∞` (`Mathri.Exp2m1.dirFn`), so the other inputs pay for no test.

Below `128`, `2^x - 1` lies between `-1` and `2^128·(1 - 2^-21)`, so its rounding in any direction is finite, not `MAX` (`Mathri.Exp2.e2FnGM_main`), and within one ulp (`m1Dir_main`); `cr`'s ends at `-∞`, NaN and `±0` are the family's. So it is faithful in every mode (`Mathri.Exp2m1.e2m1DirTop_spec`, theorem `Mathri.Exp2m1.F32.P0.GenDir.any`), on `cr`'s axiom `Mathri.TMD.exp2m1f_cell`; this `cr` is the program without FMA and without its table or rounding test. On an M4, with an earlier form of the program that tested `x` instead, in round-down, -up and toward zero the scalar functions took about 62 cycles per call (latency) and 10.2–11.1 per element (by build and layout), against 74 / 10.2 with the `p0` program as the fallback; `_x4` 79 / 9.3 against 89 / 10.2, `_x16` 184 / 9.7 against 190 / 9.7.

On all 2<sup>32</sup> words in round-to-nearest they are within 2.5 and 8967 ulp of `2^x - 1` with FMA, 3.0 and 8967 without.

### Correct rounding

With FMA, the scalar `mathri_exp2m1f_cr` runs a kernel on a larger table for `2^-7 ≤ |x| < 24`, in every rounding mode: [exptab.md](exptab.md), `Mathri.Exp2m1.F32.CR.GenTab`. For every other input, and in the SPMD versions, it runs the program of this section, which is also the certified `mathri_exp2m1f_cr_cp`.

Without FMA, in round-to-nearest and on `2^-120 ≤ |x| < 126`, `cr` first rounds the kernel of [`p0`](#p0) twice, `RN(y - y·2^-35)` and `RN(y + y·2^-35)` (`Mathri.Expm1.wideCRFn`, `Mathri.Exp2m1.F32.CR.NoFma`). `y` is within `2^-36` of the function, so where the two agree they are the result (`wide_test`; no axiom). Where they differ it calls the FMA-free program of this section, which also follows in place for every other input and in the other modes. On every binary32 word in round-to-nearest, and in the other modes on every 16th block of `2^16` words (SPMD versions included), the results are the same as before. The [timings](#timings) above are older than the table.

`mathri_exp2m1f_cr` is one program for every rounding mode, with no guard, in the scheme of [cellpoly.md](cellpoly.md): it rounds `y` in the caller's mode, behind a perfect hash of the listed exceptions (`Mathri.CellPoly.cpExc`). A binary64 `y` of the sign of `2^x - 1` in the cell of the 25-bit grid that holds `|2^x - 1|` rounds as `2^x - 1` in every mode (`Mathri.F32.isRound_of_cell_signed`).

The axiom `Mathri.TMD.exp2m1f_cell` (`Mathri/Exp2m1/F32/CR/TMD.lean`), decided for every binary32 input by `tools/tmd_exp2m1f_cell.c 51 47` with MPFR: for a finite `x` with `-25 < x < 128`, `x ≠ 0`, that is no integer at or below `53`, either `x` is listed with the cell of `|2^x - 1|`, or that cell holds every real within `b(x)` of `|2^x - 1|`, `b(x) = 2^-51·|2^x - 1|` below `2^-7` and `2^-47·|2^x - 1|` elsewhere (the kernel's bounds). 167 inputs are listed, 74 of them the integers from `54` to `127`, where `2^x - 1` lies within `2^-x` relatively of the grid point `2^x`. The search filters every input in double-double first and sends only those near the grid to MPFR (about 2 minutes on 10 threads). Each listed input is an exception, whose result is the binary64 midpoint of its cell (the exact `2^x - 1` rounds as it in every mode); The hash needs 10 bits for 167 keys (tables of 1024 slots, 12 KB); handling the integers from `54` up in the program instead would halve it. `tools/gen_exp2m1f_cr.py` writes `Mathri/Exp2m1/F32/CR/Gen.lean` (the list, the hash and its checks, with the tables written out and the slots checked in chunks of 128 so that the kernel stays near 3 GB) from the list in `TMD.lean`.

`Mathri.Exp2m1.F32.CR.Gen.spec (m : Mode) : Exp2m1Spec32RM m (fn.runM m)` proves the program correctly rounded in each mode, and `Gen.cr : CertifiedExp2m1fCR` keeps the family's promise from it (`exp2m1Spec32CR_of_RM`); `#print axioms` gives Lean's three and `Mathri.TMD.exp2m1f_cell`.

The modules, under [`Mathri/Exp2m1/F32/`](../Mathri/Exp2m1/F32):

- `Fn`: the programs (`crIR`, `p0IR`), their models (`crF`, `p0F`) and `crFn_runM`, `p0Fn_runM`.
- `Poly`, `ErrReal`, `Main`, `MainInt`: the kernel's paths.
- `Shell`: the word tests around the kernel.
- `P0.Spec`, `P0.Gen`: `p0`.
- `PnKer`, `PnFn`, `P3/`, `P14/` (`Cert`, `Gen`, `NoFma`, `NoFma/Cert`): `p3` and `p14`.
- `CR.TMD` (the axiom), `CR.Ker`, `CR.Spec`, `CR.Gen` (generated).

## Tests

Every binary32 input (2^32), in round-to-nearest, downward, upward and toward zero, against `2^x - 1` (binary64 `exp2`/`expm1`, and MPFR's `mpfr_exp2m1` wherever that is within `2^-40` of the 25-bit grid): `mathri_exp2m1f_cr` bit-exact everywhere, `mathri_exp2m1f_p0` faithful everywhere; the `x4`, `x8`, `x16` SPMD versions equal to the scalar on every input; the flags of `cr` (overflow, underflow with tininess before rounding as on AArch64, invalid) as Annex F asks, except that a signalling NaN returns the default NaN without invalid, as the other mathri programs do. These are the program of `cr` without its first stages and the [older `p0`](#the-older-p0). Without FMA the test of the rounding mode in `cr` may also raise inexact where the result is exact (`±0`, `±∞`, NaN), as `in` may; the other flags are the same. `mathri_exp2m1f_p3` and `p14`, with FMA and without, within their bounds on every input in each of the four modes (in the directed modes they run `p0`), their SPMD versions equal to the scalar ones.

## Interval version

`mathri_exp2m1f_in` returns a strict enclosure `[lo, hi]` of `2^x - 1` (`Exp2m1Spec32In`, theorem `Mathri.Exp2m1.F32.IN.Gen.spec`, in every rounding mode; `Mathri.F32.EnclX`: `lo = hi` exactly when `2^x - 1` is a binary32, so `lo` and `hi` are its directed roundings). It runs the kernel of `mathri_exp2m1f_cr` ([Correct rounding](#correct-rounding)) inside the interval shell of the binary32 `b^x - 1` functions, `Mathri.F32.m1InFn` ([`Mathri/F32/InM1.lean`](../Mathri/F32/InM1.lean)), which `exp10m1f_in` and `expm1f_in` share:

    x not finite:            [+∞, +∞], [-1, -1] for -∞, [NaN, NaN]
    x ≥ 128:                 [0x1.fffffep127, +∞]
    x ≤ -25:                 [-1, -0x1.fffffep-1]
    |x| < 2^-148:            [x, x] at ±0, [+0, 2^-149] at 2^-149, [-2^-149, -0] at -2^-149
    otherwise:               the ends of (x listed ? its binary64 z : the kernel's binary64 y)

The ends of a binary64 `v` are its rounding `c` to binary32 in the caller's mode and, unless `v = c`, the neighbour of `c` on the side of `v`: two comparisons of `v` with `c` and two selects (`Mathri.F32.tail3FM` in [`Mathri/F32/EndsSelEx.lean`](../Mathri/F32/EndsSelEx.lean), equal to `Mathri.F32.tailFM` by `tail3FM_eq_max`; the shell's `Mathri.F32.cpTailEFM`). They are those of `2^x - 1` in every mode wherever `v` lies inside the cell of `2^x - 1` on the 25-bit grid, which the axiom of `mathri_exp2m1f_cr`, `Mathri.TMD.exp2m1f_cell`, gives with its margin `b(x)` on every input it does not list, and wherever `v = 2^x - 1` exactly. The inputs the axiom lists are the exceptions of `mathri_exp2m1f_cr`, with the midpoint of their cell: `mathri_exp2m1f_in` reads the same 167 entries, hash (1024 slots) and checks (`Mathri.Exp2m1.F32.CR.Gen`), and generates nothing of its own. The axiom leaves out the integers up to `53`, where the kernel is exact (`Mathri.Exp2m1.mainM_int`): from `-24` to `24` but `0`, `2^x - 1` is a binary32 and `tailFM` gives `[2^x - 1, 2^x - 1]` (`Mathri.F32.tailM_exact`); from `25` to `53`, `2^x - 1`, odd and above `2^24`, is no binary32, and `tailFM` gives its two neighbours (`Mathri.F32.tailM_enclX_gap`). The other `_in` programs use `tail2FM`, one comparison, which cannot give `[c, c]`; the second comparison costs nothing in the scalar program and a few percent in the SPMD versions, against `tailFM`'s integer chain (about 6 cycles more) or a list that also holds the 48 integers (a hash of 2048 slots and 2.5 minutes of kernel checks). The program has no rounding-mode guard (`Mathri.Registry.anyModesIn`) and rests on no axiom but `exp2m1f_cell`; it has no FMA, and the FMA-free build runs the same code. It was checked on all 2<sup>32</sup> inputs in the four rounding modes, with and without FMA (`tools/check_c.py`): every enclosure strict and tight where exact, and the SPMD versions equal to the scalar one.

The modules, under [`Mathri/Exp2m1/F32/IN/`](../Mathri/Exp2m1/F32/IN): `Fn` (the program on the shell, its model and `e2m1fInFn_runM`), `Spec` (`e2m1fIn_body`, `e2m1fInFn_spec`), `Gen` (the certified program).

In round-to-nearest and on `2^-120 ≤ |x| < 126`, the kernel of [`p0`](#p0) comes first: its `y` in binary64, within `2^-36` of the function, gives both ends where the neighbour test of `Mathri.F32.Nbr` passes (`Mathri.Expm1.wideInFn`, `Mathri.Exp2m1.wide2In_spec`; no axiom). The program described above is the program of the other rounding modes, of `x ≤ -24`, where the result is next to `-1` and the test would fail, and of the inputs outside the range, in place; where the test fails it is called. The FMA-free version is the same on the FMA-free kernel. On every binary32 word in round-to-nearest, and in the other modes on every 16th block of `2^16` words (SPMD versions included), the ends are the same as before, with FMA and without.
