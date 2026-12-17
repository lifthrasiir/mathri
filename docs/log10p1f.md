# `mathri_log10p1f_*`: binary32 `log10(1 + x)`

## Programs

Two programs, both without FMA (each serves the FMA ladder and the FMA-free ladder as it is), both
with one binary64 kernel `K(x) ≈ |log10(1 + x)|` in which every operation rounds in the caller's
mode (`Mathri/Log10p1/F32/Fn.lean`), `a = |x|`:

    |x| < 2^-13:   K = a·(C1 + x·(C2 + x·(C3 + x·C4)))         Cᵢ = RN((-1)^(i+1)/(i·ln 10))
    otherwise:     u = a/(x < 0 ? 1 - a : 1),  K = L(u)·C1      L(u) ≈ log(1 + u)

`L` is the logarithm of the CellPoly `atanhf` ([asinhf.md](asinhf.md#cellpoly);
`Mathri.Asinh.cpLogM`), with its tables and polynomial (`atanhfW`). For `x < 0`, `1 + u = 1/(1 + x)`,
so `log(1 + u) = -log(1 + x)`; `1 - a` is exact (`a` is a multiple of 2<sup>-37</sup> below 1). The
result is `±K`, the sign of `x` given by the sign word `sw = 0 - (ux >> 31)` (`ux < sw` exactly when
`x < 0`), converted to binary32.

* `mathri_log10p1f_cr` (CellPoly, [cellpoly.md](cellpoly.md)): the conversion in the caller's mode,
  behind the exceptions of the axiom's listed inputs (perfect hash on the word of `x`) and the seven
  exact cases `x = 10^k - 1` (`k = 1 … 7`), read off two 16-entry tables indexed by bits 24 … 27 of
  the word, which return `k` without raising inexact. One program for every mode.
* `mathri_log10p1f_p0`: the conversion `Mathri.F32.rndBIR` (a binary32 at least as close as RN, in
  any mode), no exceptions, no exact cases: faithful in every mode with no mode switch.

The other inputs, on the words: `±0`, `+∞` and NaNs of positive sign give `x + x`; `-1` gives
`x / +0 = -∞` (divide-by-zero); below `-1`, `-∞` and NaNs of negative sign the quiet NaN, which
`_cr` gives with invalid for a non-NaN `x`.

**Error** (`Mathri/Log10p1/F32/KerTinyM.lean`, `KerMain.lean`): below 2<sup>-13</sup> the
polynomial is within 2<sup>-53</sup>·|F| of `F` (`tiny_real`, Taylor with the coefficients' own
errors), and with its seven roundings within 4·2<sup>-52</sup>·|F| (`l1Tiny_spec`). From
2<sup>-13</sup> up `u` is within 2.01·2<sup>-52</sup> of `U = a/D` (`div_step`, `rn_step`), which
costs 2.1·2<sup>-52</sup>·log(1 + U) (`log_step`); `L` adds 6.5·2<sup>-52</sup>·log(1 + u)
(`cpLog_spec`), the product by `C1` one rounding, and `C1` is within 2<sup>-56</sup> of `1/ln 10`
(`l1Main_spec`). Both stay within the axiom's margin 3·2<sup>-50</sup>·|F|
(`Mathri.TMD.asinhfCellB`).

**The axiom** `Mathri.TMD.log10p1f_cell` in
[`Mathri/Log10p1/F32/CR/TMD.lean`](../Mathri/Log10p1/F32/CR/TMD.lean): on every finite `x > -1`,
`x ≠ 0`, but the seven exact cases, `|log10(1 + x)|` lies inside a cell of the 25-bit grid with a
margin of 3·2<sup>-50</sup>·|F|, unless `x` is listed (by its word, either sign) with its cell.
[`tools/tmd_log10p1f_cell.c`](../tools/tmd_log10p1f_cell.c) `3 50` decided it with MPFR (a 64-bit
filter in binary64 from the system's `log1p`, padded by a relative 2<sup>-40</sup>, then 128-bit
directed enclosures; 68 s on 10 threads of an M4); it also checks that `F` is never on the grid
elsewhere. It lists 409 inputs; 27 of them are exceptions, the other 382 are evaluated.

**The generator** [`tools/gen_log10p1f_cr.py`](../tools/gen_log10p1f_cr.py) writes the list into
the axiom's module, and `Mathri/Log10p1/F32/CR/Gen.lean` and `P0/Gen.lean`: a listed input is
evaluated (the kernel's result in the six modes, by `#eval` in Lean, strictly inside the listed
cell) or an exception (the middle of the cell). The kernel checks all of it (`cpExcOKS`, `cpEvalOK`,
`cpEvalRun` by `float_decide`, `cpCover`, `cpHashOK`).

**The proof**: `Mathri.Log10p1.F32.CR.Gen.log10p1f_spec m : Log10p1Spec32RM m (log10p1fFn.runM m)`,
the rounding of `log10(1 + x)` in each mode on every finite nonzero `x > -1` with the ends, under the
axiom alone (`l1CrFn_spec` in `Mathri/Log10p1/F32/CR/Spec.lean`, through `Mathri.Asinh.cp_main`);
`log10p1f_cr` is the family's promise `.cr` from it (`CR/Nearest.lean`).
`Mathri.Log10p1.F32.P0.Gen.log10p1f_p0_any m : Log10p1Spec32 (log10p1fFn.runM m) 0`, no axiom
(`P0/Spec.lean`).

## Tests and timings

Both programs, printed by `Mathri.Emit` (scalar, x4, x8, x16), on all 2<sup>32</sup> words in RN,
RD, RU and RZ, against CORE-MATH's `cr_log10p1f` (MPFR on any disagreement; there was none), in a
build with FMA and one with `-DMATHRI_NO_FMA`: `_cr` bit-exact in every mode, `_p0` one of RD/RU
of `F` in every mode, SPMD lanes equal to the scalar, 0 wrong. The flags of `_cr`, on every NaN and
infinity word, `±0`, `-1`, the exact cases and every 997th word in each mode: exactly those of
Annex F (none on NaN, `±0`, `+∞` and `10^k - 1`; divide-by-zero at `-1`; invalid below `-1`;
inexact, with underflow below 2<sup>-126</sup>, elsewhere).

Rough timings on the M4 (loaded machine, ns, latency / throughput, minimum of two alternating
runs, `x` uniform in `(-0.9, 8)`): libm `log1pf` 16.2 / 3.7; `mathri_log10p1f_cr` 33.2 / 7.0 (RD
33.7 / 7.5); `mathri_log10p1f_p0` 32.8 / 7.1 (RD 36.4 / 8.2). The CellPoly `atanhf` (the same
logarithm) gives 4.0 ns throughput on the same inputs, most of them outside its domain.
