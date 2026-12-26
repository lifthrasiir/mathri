# `mathri_tanf_*`: binary32 tangent

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| Apple `tanf` | [-π/2, π/2] | 57.5 / 18.5 | 57.5 / 18.6 | 57.5 / 18.6 | 57.6 / 18.6 |
| | All (log-uniform) | 45.6 / 27.7 | 45.5 / 27.7 | 45.6 / 27.8 | 45.5 / 27.8 |
| glibc `tanf` | [-π/2, π/2] | 95.6 / 31.2 | 95.4 / 31.1 | 95.5 / 31.1 | 95.8 / 31.2 |
| | All (log-uniform) | 74.8 / 35.4 | 74.8 / 35.5 | 74.9 / 35.6 | 74.8 / 35.5 |
| musl `tanf` | [-π/2, π/2] | 56.0 / 21.3 | 56.1 / 21.3 | 56.0 / 21.3 | 56.1 / 21.3 |
| | All (log-uniform) | 146 / 101 | 149 / 104 | 149 / 105 | 149 / 105 |
| LLVM-libc `tanf` | [-π/2, π/2] | 58.5 / 12.2 | 58.1 / 12.2 | 58.1 / 12.3 | 58.1 / 12.3 |
| | All (log-uniform) | 65.5 / 29.6 | 65.7 / 29.8 | 65.7 / 29.8 | 65.7 / 29.7 |
| CORE-MATH `tanf` | [-π/2, π/2] | 52.0 / 10.0 | 52.2 / 10.0 | 52.2 / 10.0 | 52.2 / 10.0 |
| | All (log-uniform) | 53.0 / 26.9 | 53.4 / 25.7 | 53.4 / 25.7 | 53.4 / 25.7 |
| `mathri_tanf_cr` | [-π/2, π/2] | 43.7 / 7.0<br>(57.4 / 11.1) | 84.9 / 18.1<br>(84.8 / 16.8) | 84.9 / 18.1<br>(84.9 / 16.8) | 84.9 / 18.1<br>(84.8 / 16.8) |
| | All (log-uniform) | 62.5 / 26.1<br>(62.9 / 24.8) | 76.7 / 27.3<br>(74.0 / 24.4) | 76.7 / 27.3<br>(74.2 / 24.3) | 76.6 / 27.2<br>(74.4 / 24.2) |
| `mathri_tanf_cr_x4` | [-π/2, π/2] | 97.4 / 12.6<br>(97.1 / 12.6) | 96.8 / 12.5<br>(97.3 / 12.5) | 97.0 / 12.6<br>(97.3 / 12.5) | 97.0 / 12.6<br>(97.1 / 12.5) |
| | All (log-uniform) | 163 / 25.6<br>(163 / 25.6) | 163 / 25.6<br>(163 / 25.5) | 162 / 25.6<br>(163 / 25.5) | 163 / 25.6<br>(163 / 25.5) |
| `mathri_tanf_cr_x8` | [-π/2, π/2] | 138 / 12.0<br>(138 / 12.0) | 138 / 12.1<br>(137 / 12.1) | 138 / 12.1<br>(137 / 12.1) | 138 / 12.1<br>(138 / 12.1) |
| | All (log-uniform) | 260 / 26.9<br>(260 / 26.8) | 260 / 26.9<br>(261 / 26.9) | 260 / 27.1<br>(260 / 27.0) | 261 / 26.9<br>(261 / 27.0) |
| `mathri_tanf_cr_x16` | [-π/2, π/2] | 210 / 11.2<br>(211 / 11.3) | 210 / 11.2<br>(211 / 11.2) | 212 / 11.3<br>(211 / 11.2) | 211 / 11.2<br>(212 / 11.3) |
| | All (log-uniform) | 430 / 25.0<br>(431 / 24.9) | 431 / 24.9<br>(429 / 25.0) | 432 / 25.0<br>(432 / 25.0) | 432 / 24.9<br>(430 / 25.0) |
| `mathri_tanf_p0` | [-π/2, π/2] | 63.8 / 9.4<br>(84.0 / 11.2) | 76.5 / 10.4<br>(96.5 / 13.3) | 76.5 / 10.4<br>(96.5 / 13.3) | 76.5 / 10.4<br>(96.9 / 13.3) |
| | All (log-uniform) | 63.5 / 24.1<br>(73.9 / 24.4) | 69.6 / 24.5<br>(79.8 / 25.4) | 69.6 / 24.6<br>(79.9 / 25.4) | 69.5 / 24.5<br>(79.8 / 25.2) |
| `mathri_tanf_p0_x4` | [-π/2, π/2] | 80.3 / 8.0<br>(90.2 / 9.4) | 93.5 / 10.8<br>(103 / 12.7) | 93.7 / 10.8<br>(103 / 12.7) | 93.5 / 10.7<br>(103 / 12.7) |
| | All (log-uniform) | 131 / 18.6<br>(138 / 19.5) | 144 / 21.1<br>(151 / 22.4) | 144 / 21.1<br>(151 / 22.4) | 144 / 21.1<br>(150 / 22.4) |
| `mathri_tanf_p0_x8` | [-π/2, π/2] | 134 / 8.3<br>(141 / 9.5) | 146 / 11.2<br>(156 / 12.5) | 146 / 11.1<br>(155 / 12.5) | 146 / 11.3<br>(156 / 12.4) |
| | All (log-uniform) | 206 / 18.8<br>(226 / 20.7) | 225 / 21.9<br>(236 / 22.2) | 225 / 21.7<br>(236 / 22.2) | 225 / 21.8<br>(236 / 22.3) |
| `mathri_tanf_p0_x16` | [-π/2, π/2] | 152 / 7.8<br>(162 / 8.4) | 182 / 9.7<br>(195 / 10.5) | 182 / 9.9<br>(195 / 10.5) | 182 / 9.9<br>(194 / 10.3) |
| | All (log-uniform) | 320 / 18.1<br>(324 / 18.5) | 353 / 20.5<br>(358 / 20.9) | 354 / 20.5<br>(358 / 20.4) | 353 / 20.6<br>(358 / 20.8) |
| `mathri_tanf_p3` | [-π/2, π/2] | 43.0 / 5.7<br>(50.4 / 7.7) | 76.8 / 12.3<br>(96.4 / 15.0) | 76.8 / 12.3<br>(96.5 / 15.0) | 76.6 / 12.3<br>(96.5 / 15.0) |
| | All (log-uniform) | 80.8 / 19.5<br>(90.7 / 24.3) | 69.1 / 25.7<br>(79.7 / 26.3) | 69.1 / 25.9<br>(79.6 / 26.5) | 68.9 / 25.8<br>(79.8 / 26.6) |
| `mathri_tanf_p3_x4` | [-π/2, π/2] | 43.9 / 1.9<br>(50.9 / 2.5) | 95.6 / 10.9<br>(103 / 12.9) | 95.6 / 10.9<br>(104 / 12.9) | 95.6 / 10.9<br>(103 / 12.9) |
| | All (log-uniform) | 138 / 13.7<br>(134 / 19.8) | 145 / 21.3<br>(151 / 22.4) | 145 / 21.3<br>(151 / 22.4) | 145 / 21.3<br>(151 / 22.4) |
| `mathri_tanf_p3_x8` | [-π/2, π/2] | 67.1 / 2.4<br>(75.5 / 2.9) | 161 / 11.5<br>(170 / 13.9) | 159 / 11.5<br>(170 / 13.8) | 160 / 11.4<br>(170 / 13.9) |
| | All (log-uniform) | 167 / 13.2<br>(205 / 20.2) | 240 / 22.4<br>(251 / 23.1) | 240 / 22.3<br>(251 / 23.3) | 240 / 22.4<br>(250 / 23.2) |
| `mathri_tanf_p3_x16` | [-π/2, π/2] | 71.5 / 2.3<br>(81.2 / 2.8) | 202 / 10.1<br>(211 / 10.8) | 202 / 10.3<br>(210 / 11.0) | 202 / 10.3<br>(211 / 11.0) |
| | All (log-uniform) | 220 / 11.3<br>(352 / 20.4) | 368 / 21.0<br>(375 / 21.1) | 368 / 21.0<br>(376 / 20.8) | 368 / 21.0<br>(376 / 20.9) |
| `mathri_tanf_in` | [-π/2, π/2] | 79.5 / 14.1<br>(79.5 / 14.1) | 100 / 18.5<br>(100 / 18.5) | 100 / 18.5<br>(100 / 18.5) | 100 / 18.5<br>(99.7 / 18.5) |
| | All (log-uniform) | 74.5 / 25.4<br>(74.9 / 25.5) | 80.4 / 25.6<br>(80.2 / 25.4) | 80.2 / 25.6<br>(80.4 / 25.4) | 80.2 / 25.6<br>(80.3 / 25.4) |
| `mathri_tanf_in_x4` | [-π/2, π/2] | 93.2 / 11.7<br>(93.2 / 11.7) | 108 / 14.9<br>(109 / 14.9) | 108 / 14.9<br>(108 / 14.9) | 108 / 14.9<br>(108 / 14.9) |
| | All (log-uniform) | 150 / 23.2<br>(151 / 23.1) | 172 / 27.9<br>(172 / 27.9) | 172 / 27.9<br>(172 / 27.9) | 172 / 27.9<br>(172 / 27.9) |
| `mathri_tanf_in_x8` | [-π/2, π/2] | 128 / 11.0<br>(128 / 11.0) | 162 / 14.6<br>(162 / 14.6) | 162 / 14.6<br>(162 / 14.6) | 162 / 14.7<br>(162 / 14.7) |
| | All (log-uniform) | 223 / 21.9<br>(222 / 22.0) | 270 / 28.4<br>(270 / 28.4) | 270 / 28.4<br>(269 / 28.2) | 270 / 28.4<br>(270 / 28.5) |
| `mathri_tanf_in_x16` | [-π/2, π/2] | 189 / 10.8<br>(189 / 10.8) | 233 / 12.8<br>(233 / 12.7) | 233 / 12.6<br>(233 / 12.6) | 234 / 12.7<br>(233 / 12.7) |
| | All (log-uniform) | 362 / 21.2<br>(362 / 21.3) | 452 / 26.9<br>(453 / 26.8) | 453 / 26.8<br>(452 / 26.8) | 453 / 26.7<br>(453 / 26.8) |

The 79 exceptions of `mathri_tanf_cr` are printed as nested selects, which cost its vector versions much more than the scalar one.

## Programs

`mathri_tanf_*` run the reductions and the kernel of [`mathri_sinf_cr`](sinf.md) at the entries `k` and `k + 64`. They divide the two results in binary64, then round to binary32. Below 2<sup>-12</sup> they return `x`.

The quotient is within 2<sup>-48</sup>·|tan x| plus a term of the reduction's error over `|cos x|` (`Mathri/Tan/F32/Err.lean`). That term stays within 2<sup>-26</sup>·|tan x| because `|sin x|·|cos x|` is bounded below at every binary32 input:

* at least 2<sup>-32</sup> from 2<sup>-12</sup> to 2<sup>20</sup>, as no `2x` there is within 2<sup>-30</sup> of a nonzero multiple of π (`Mathri/F32/PiDistHCert.lean`);
* at least 2<sup>-62</sup> beyond.

So the program is faithful with no axiom (0.5000 ulp at most, exhaustively). `mathri_tanf_cr` is that program with the hard cases of its TMD axiom as exceptions; it uses no FMA, so it is its own FMA-free program. `mathri_tanf_p0` is that program with a reduction, a kernel with FMA and a last rounding for every rounding mode ([below](#directed-rounding-modes)).

`mathri_tanf_p3` (run by `mathri_tanf_p3` and the weaker names) works in binary32 arithmetic with FMA. Below 2<sup>15</sup>, found by one test on the word of `|x|`, it reduces `x` modulo π/2 by a three-constant Cody–Waite (`t = fma(x, 2/π, 1.5·2^23)`, `k = t - 1.5·2^23`, `Mathri/Tan/F32/P3/RatRed.lean`) and evaluates a rational function of the reduced `r`, `s = r²` (`Mathri/Tan/F32/P3/RatFn.lean`):

    n = fma(s·r, a1 + s·a2, r)       ≈ r·P(s)
    d = fma(s, b1 + s·b2, 1)          ≈ Q(s)
    k even: n / d   (tan r);   k odd: -d / n   (-cot r)

`r·P(r²)/Q(r²)` is the relative minimax approximation of `tan` on [-π/4, π/4] with `deg P = deg Q = 2`, its coefficients rounded to binary32 (`tools/synth_tanf_rat.py`). The quadrant picks the numerator and the denominator by selects, then one division. Below 2<sup>-12</sup> it returns `x`, also by a select. Above 2<sup>15</sup> and on NaN and infinities it runs the former program: the reductions of [`mathri_sinf_p0`](sinf.md), its `sin` and `cos` kernels on the reduced `hi + lo` and a division (`Mathri/Tan/F32/P3/Fn.lean`, within 6 ulp as `|sin x|`, `|cos x|` ≥ 2<sup>-61</sup>).

The bound below 2<sup>15</sup> (`Mathri/Tan/F32/P3/RatKer.lean`), relative, in units of 2<sup>-24</sup>:

* the reduction: 2.08 against `ρ = x - k·π/2`, as `|ρ| ≥ 2^-31` (`2x` is at least 2<sup>-30</sup> away from every nonzero multiple of π, `Mathri/F32/PiDistHCert.lean`); carried through `tan` or `cot`, 3.35;
* the roundings of `n` and `d`: 1.23 and 1.75;
* the approximation: 0.15, one inequality in `S = r²` against the Taylor polynomials of `sin` and `cos`, checked with `interval`;
* the division: 1.

Composed (`Mathri.Tan.quot_close`), 7.48·2<sup>-24</sup>·|tan x|, within 8 ulp; exhaustively 3.17 ulp at most. The rational path is about twice as fast as the former program in the SPMD versions. It is proved in round-to-nearest only; in the other modes it runs `mathri_tanf_p0` (`MATHRI_RM_ALT`).

## Correct rounding

`mathri_tanf_cr` rests on `Mathri.TMD.tanf_tmd` in [`Mathri/Tan/F32/CR/TMD.lean`](../Mathri/Tan/F32/CR/TMD.lean): its 79 hard inputs and the margin around every other input were decided for all binary32 inputs with MPFR by [`tools/tmd_tanf.c`](../tools/tmd_tanf.c).

The axiom is also proved, in the optional target `MathriTMD`: `Mathri.TMD.tanf_tmd_proved` in [`Mathri/Tan/F32/CR/TMDProof.lean`](../Mathri/Tan/F32/CR/TMDProof.lean) has the axiom's statement and rests on Lean's standard axioms alone, and `MathriTMD.tanf_cr` restates `mathri_tanf_cr` with it. The lanes and the chain of `cos 2^m`, `sin 2^m` are those of `sinf` ([sinf.md](sinf.md#correct-rounding)); [`tools/gen_tanf_cert.py`](../tools/gen_tanf_cert.py) writes a region per binade, `115 ≤ E ≤ 254` ([`Mathri/Tan/F32/CR/Cert/`](../Mathri/Tan/F32/CR/Cert)), of tiles, lanes checked alone and hard cases. A tile at `J_b` is the lanes `J_b + a·m1 + b·m2`, `a < A`, `b < 2^LB`, for two offsets of its shape whose `±m_i·d` lie just above a multiple of π: `δ_i = arctan(tan(±m_i·d))` is bounded from an enclosure of `tan(±m_i·d)`, so no π is needed, and `tan x = ±tan(y + a·δ1 + b·δ2)` with `y = ±x_b` (`Mathri.LaneGeo.tfTile` in [`Mathri/Tan/F32/CR/TMDLanes.lean`](../Mathri/Tan/F32/CR/TMDLanes.lean)). The tile checks the Taylor series of `tan` at `y`, on the rows of the powers of `w = (a·δ1 + b·δ2)/U` built once per shape, against the midpoints of the output binade of `tan y`, with the margin of `b(x)` (`Mathri.F32.tanfB_le`, `Mathri.F32.tf_round`). The enclosures of `cos`, `sin` at the start of a tile, at 200 bits, come from the previous tile's by a rotation by one of a few steps of the shape, or afresh from the chain. A lane of a tile that fails, or that no tile holds, is checked alone from `cos x`, `sin x` (`tfLone`), or is a hard case, whose enclosure lies within half an ulp of the listed word (`tfHard`). A bitmap of the lanes proves the cover: a tile's lanes are the product of two runs of ones, `Σ 2^(a·m1) · Σ 2^(b·m2)`, whose bits are distinct sums as `m1` and `m2` are coprime and one run is shorter than the other's step (`Mathri.F32.tfCover_lane`). The 140 regions hold 371,842 tiles and 679 lanes checked alone. The default build keeps the axiom, because the proof costs about 7½ hours of kernel time.

### The row kernel

With FMA, `mathri_tanf_cr` in scalar code and in round-to-nearest runs another program for 2<sup>-12</sup> ≤ |x| < 2<sup>10</sup> ([`Mathri/Tan/F32/CR/RowFn.lean`](../Mathri/Tan/F32/CR/RowFn.lean)). The reduction is that of the [row kernel of `mathri_sinf_cr`](sinf.md#the-row-kernel), with the step 1/128: `x/π = j/128 + r` modulo 1, `|r| ≤ 2^-8`. As `tan(πr) ≈ r(π + b·r²)/(1 + d·r²)`, the addition formula gives `tan x` as the quotient of two cubics of one form:

    N_j(r) = S_j + π·C_j·r + d·S_j·r² + b·C_j·r³,      S_j = sin(πj/128), C_j = cos(πj/128)
    tan x ≈ N_j(r) / N_(j+64)(r)

The table holds the four coefficients of each row ([`tools/gen_tanrow.py`](../tools/gen_tanrow.py)): 8 KB, of which the 192 rows that are read take 6 KB. `b` and `d` interpolate the quotient at two points of the range of `r²`. One division, no quadrant and no sign.

Each cubic is within `7·2^-53` relative of its multiple of the sine or the cosine ([`RowKernel.lean`](../Mathri/Tan/F32/CR/RowKernel.lean); the approximation is one inequality in `r²`, checked with `interval`), and the quotient within `22.1·2^-53` ([`Row.lean`](../Mathri/Tan/F32/CR/Row.lean)). With the error of the reduction it stays inside the margin of `Mathri.TMD.tanf_tmd`, `2^-48` relative, so the axioms are those of the former program. The program is evaluated at the hard inputs in its range (`tnHardOK`). Everything else, the other rounding modes and the SPMD versions run the programs they ran before.

On an Intel Xeon at 2.1 GHz (a virtual machine, GCC, `|x| ≤ π/2`, time-stamp counter cycles, the best of several runs), latency / throughput, against the former `cr` program: 40.9 / 8.8 against 48.8 / 14.7.

## CellPoly

A second program, `mathri_cellpoly_tanf` in [`tools/cellpoly/generated/tanf.c`](../tools/cellpoly/generated/tanf.c) (the generator in `tools/cellpoly/src/funcs/trig.rs`, see [cellpoly.md](cellpoly.md)), is correctly rounded in all six rounding modes with no rounding-mode guard and no accurate path: one binary64 kernel, then the hardware's conversion to binary32 in the caller's mode.

- **Reduction.** `2|x|/π = N + u`, `|u| ≤ 1/2`: Cody–Waite below 2<sup>20</sup>, the 128-bit Payne–Hanek tables of `mathri_sinf_cr` above.
- **Kernel.** `u·Ps(S)` (an odd polynomial of degree 15, 8 coefficients in `S = u²`) approximates `sin(πu/2)`. The fixed `Pc(S)` (`Mathri.Tan.tcpPC`, degree 14) approximates `cos(πu/2)`. Both are evaluated by Estrin's scheme. One binary64 division gives `tan` for an even `N` and `-cot` for an odd one, and the sign follows from the parity of `N` and the sign of `x`.
- **Tiny inputs.** Below 2<sup>-12</sup> the program returns `x·(1 + 2^-28)`, exact in binary64 and strictly inside the cell of `tan x`, just above `|x|`.

**Margin.** The kernel is within `(2^-47 - 2^-60)·|tan x|` of `tan x` in every mode (`tcpKer_spec` in `Main.lean`). The relative errors of the numerator and the denominator add in the quotient, together with the division's rounding, so the bound is about twice that of `sinf`'s kernel, and the axiom's margin is `2^-47` rather than `2^-48`. Each polynomial is checked by `interval` against a Taylor polynomial, with sum-of-squares certificates, and Estrin's scheme is analysed in exact rationals (`tcpPiecesOK`).

**Axiom and exceptions.**
- The axiom `Mathri.TMD.tanf_cell` ([`Mathri/Tan/F32/CR/CellPoly/TMD.lean`](../Mathri/Tan/F32/CR/CellPoly/TMD.lean), [`tools/tmd_sinf_cell.c`](../tools/tmd_sinf_cell.c) `tanf 1 47`) lists 425 inputs.
- The kernel is evaluated at each listed input, at `x` and `-x`, in all six modes (`tcpNearOK`, modules `CertRN0` … `CertAW4`, 90 inputs each). The result must land strictly inside the listed cell.
- 208 inputs, keyed by the word of `|x|`, are exceptions: those where the result does not land inside the cell in some mode, and those the generator found too close to the grid. They are read from a perfect hash of 2048 slots (24 KB of tables). No multiplier of the hash's form separates them in 1024 slots.
- The kernel builds the tables once (`CertKeys`, `CertVals`) and checks them in one pass (`Mathri.CellPoly.cpHashOK_of_lin` in `Hash.lean`). Indexing them at every slot exceeds the memory cap.
- The axiom is also proved, in the optional target `MathriTMD`: `Mathri.TMD.tanf_cell_proved` in [`Mathri/Tan/F32/CR/CellPoly/TMDProof.lean`](../Mathri/Tan/F32/CR/CellPoly/TMDProof.lean) rests on Lean's standard axioms alone. `tools/gen_tanf_cert.py --cell` writes the tiles of the TMD proof ([above](#correct-rounding)) again, one module per binade ([`Mathri/Tan/F32/CR/CellPoly/TMDCert/`](../Mathri/Tan/F32/CR/CellPoly/TMDCert)), checked against every point of the 25-bit grid (`tfGs`) with the margin `2^-47·|tan x|` and no `h` (`tfKc`, `cell = true` in `Mathri/Tan/F32/CR/TMDLanes.lean`). A flagged lane is checked alone against the same grid (`tfLoneCell`) or is a listed input, whose enclosure at 200 bits lies strictly inside its listed cell (`tfNearOK`, `Near0` … `Near4`). `Mathri.F32.tanf_cell_of_regions` in [`CellPoly/TMDRegions.lean`](../Mathri/Tan/F32/CR/CellPoly/TMDRegions.lean) assembles the statement. The binades cost about as much kernel time as those of the TMD proof, and the largest need more than 8 GB, so the default build keeps the axiom.

The exhaustive test `tests/exhaustive_cellpoly.c` (RN, RD, RU, RZ, all 2<sup>32</sup> words) finds no wrong result. In the four modes, on the special inputs and every 997th word, the exception flags are those of `mathri_tanf_cr`, except one case: at `±2^-126`, `mathri_tanf_cr` raises underflow and CellPoly does not. `tan(±2^-126)` is normal, so CellPoly's flags are the right ones there.

**The dual.** `mathri_tanf_cr` is a dual program (`Mathri.F32.dualFn`): the arithmetic test of [sinf.md](sinf.md#cellpoly) picks the current program in round-to-nearest-even and the CellPoly program otherwise.
- `Mathri.Tan.F32.CR.CellPoly.Inst.tanf_spec` holds in every mode under `tanf_tmd` and `tanf_cell`, and `Inst.tanf_cr` keeps the family's promise.
- The CellPoly program alone is `Gen.fn`, and `Gen.spec` holds in every mode under `tanf_cell` alone; `Gen.cr` keeps the family's promise. `Gen` is written by [`tools/gen_tanf_cr.py`](../tools/gen_tanf_cr.py).
- The SPMD versions run the CellPoly program alone, in every mode (`Gen.cr`). On an AMD Ryzen 7 9700X (Zen 5) in round-to-nearest (ns, `tests/bench_table.c`, the minimum of two alternating runs) it is faster there at 8 and 16 lanes: throughput x4 / x8 / x16 1.93 / 1.72 / 1.41 for the current program, 2.30 / 1.27 / 1.03 for CellPoly. The scalar function keeps the current program in round-to-nearest: 10.5 / 2.7 (latency / throughput) against CellPoly's 16.1 / 10.0.

On the M4 (latency / throughput in cycles, `|x| ≤ π/2`, `-O2 -frounding-math -ffp-contract=off`, the minimum of two alternating runs):

| | RN | RD | RU | RZ |
|---|---|---|---|---|
| CellPoly | 87 / 19 | 87 / 19 | 87 / 19 | 87 / 19 |
| dual | 58 / 13 | 87 / 21 | 87 / 21 | 87 / 21 |
| current `_cr` | 58 / 12 | 188 / 188 | 187 / 187 | 198 / 198 |
| Apple `tanf` | 58 / 20 | 58 / 20 | 58 / 20 | 58 / 20 |

These are the programs as printed from Lean, built without the rounding-mode guard (`-DMATHRI_RM_GUARD=0`), measured before the dual's test of the mode became 1 in that build (`mathri_is_rn()`): it now runs the current program in every mode there, as the caller promises to stay in round-to-nearest. With the guard, every call in a directed mode switches to round-to-nearest, and CellPoly costs about 165 cycles there. The exception lookup costs under one cycle of throughput. Reading the mode by `fegetround` makes the dual's round-to-nearest 58 / 17, and by `mrs fpcr` 58 / 14.

## Interval version

`mathri_tanf_in` returns a strict enclosure `[lo, hi]` of `tan x` (`TanSpec32In`, theorem `Mathri.Tan.tanInFn_spec`, [`Mathri/Tan/F32/IN/Spec.lean`](../Mathri/Tan/F32/IN/Spec.lean)) (`Mathri.F32.EnclX`: `lo = hi` exactly when `tan x` is a binary32, only at `±0`, so `lo` and `hi` are its directed roundings, which `mathri_tanf_cr` returns in the directed rounding modes): the binary64 quotient of `mathri_tanf_cr` without its final rounding (`tfMainQ`), in the interval shell of `mathri_sinf_in` ([sinf.md](sinf.md#interval-version)). Below 2<sup>-12</sup>, `tan x` lies strictly between `x` and its neighbour away from zero, the ends; `±0` gives `[x, x]`. Its strict axiom `Mathri.TMD.tanf_in_tmd` ([`Mathri/Tan/F32/IN/TMD.lean`](../Mathri/Tan/F32/IN/TMD.lean), `tools/tmd_tanf.c in`) has the quotient's bound plus 2<sup>-150</sup> and lists 117 positive hard inputs, taken as exceptions for both signs since `tan` is odd. `tan x ≠ 0` on a nonzero binary32 because π is irrational.

That program runs in round-to-nearest-even. In the other modes `mathri_tanf_in` runs the CellPoly program of `mathri_tanf_cr` ([CellPoly](#cellpoly)) with ends in place of its rounding, so it keeps the interval promise in every mode with no rounding-mode guard (theorem `Mathri.Tan.F32.IN.Inst.spec`, listed in `Mathri.Registry.anyModesIn`; the mode is tested once, `Mathri.F32.dualInFn`; proofs in `Mathri/Tan/F32/IN/Cell*.lean`, under `Mathri.TMD.tanf_cell`). The ends of the kernel's binary64, strictly inside the cell of `tan x`, come from one comparison and two selects (`Mathri.F32.tail2IR`); below 2<sup>-12</sup> they are those above.

A faster scalar program is proved but not registered (`Mathri.Tan.F32.IN.RowInst`), as [for `sinf`](sinf.md#interval-version): 44.2 / 13.1 against 54.2 / 19.4, but slower at x16.

## Directed rounding modes

`mathri_tanf_p0` and its SPMD versions have no rounding-mode guard, with FMA or without: the program and the FMA-free program of its SPMD versions are faithful in every rounding mode (theorems `Mathri.Tan.F32.P0.Gen.any` and `Mathri.Tan.F32.P0.NoFma.any`, listed in `Mathri.Registry.anyModes32` and `anyModes32NoFma`; proofs in `Mathri/Tan/F32/AnyMode/` and `Mathri/Tan/F32/P0/`). In a directed mode, the Cody–Waite reduction of `mathri_sinf_cr` takes the floor or the ceiling of `x·128/π` instead of the nearest integer. So `|t|` can approach 1 and the table index can name the neighbouring entry. Near a multiple of π the kernel then cancels, and the result is no longer faithful. The program therefore rounds the integer on the bits of its word, which is the same in every mode:

    kf = x·128/π + 1.5·2^30                          kf in [2^30, 2^31), the integer part in its low word
    n  = (mantissa(kf) + 2^21) >> 22                 K = n - 2^29, rounded to nearest on the integer bits
    t  = (x·MHI - (double)K) + x·MLO,  index = n mod 256

`|t| ≤ 1/2 + 2^-20` then holds in every mode, and `x·MHI - K` stays exact. The Payne–Hanek path is unchanged and is proved in any mode. With FMA the kernel of `mathri_sinf_cr` runs its two even polynomials and its two Horner steps one FMA each (`Mathri.Sin.KerImpl.fma`, `Mathri/Sin/F32/P0/AnyKerFma.lean`), the FMA-free variant runs it as it is (`KerImpl.plain`):

    t2 = t·t;  cst = cs·t
    r  = fma(sn·t2, fma(D1, t2, D0), sn) + fma(cst·t2, fma(S1, t2, S0), cst)

In any mode the rounding error of either kernel is within that of the FMA-free kernel (`crKFma_roundM`, `Mathri.Sin.KRoundOK`), and one proof covers both. The quotient comes from a division in the caller's mode (`divM_relErr`). The kernel stays within `2^-25` relative, and the last rounding is `Mathri.F32.rndBIR`: the hardware's conversion in round-to-nearest, the rounding on the words in the other modes (see [expf.md](expf.md#directed-rounding-modes)). Round-to-nearest results stay within the faithful bound, but they may differ from those of `mathri_tanf_cr`'s program.

On the M4, without FMA and with the rounding on the words in every mode, this cost more than the other `_p0` programs: 18.2 / 3.1, against 12.6 / 2.6 with the guard, and the x16 version went from 1.85 to 2.55 ns per element. In round-down the scalar function was 18.3 / 3.2, where the guard's mode switch cost 31.2 / 32.2.

In round-down, round-up and round-toward-zero, `mathri_tanf_cr` and its SPMD versions return the end of `mathri_tanf_in` that the mode selects (`Mathri.Dir32.isRound`, see the [README](../README.md#building)); their exception flags come from the ends and the arguments, with no run of the round-to-nearest program (`MATHRI_RM_DIR` in c/internal.h). `tools/check_c.py` tests them on every input in each mode, the scalar function and the widest SPMD version, against MPFR (`tests/exhaustive_dir.c`), and their flags (`tests/flags32.c`).

## Without FMA

`Mathri.Tan.F32.P0.NoFma.certified` is a faithful binary32 `tan` in every rounding mode that uses neither FMA nor tables below 2<sup>20</sup> (theorems `Mathri.Tan.F32.P0.NoFma.certified` and `.any`; proofs in `Mathri/Tan/F32/P0/NoFma/`). Without FMA the x4, x8 and x16 versions of `mathri_tanf_p0` run it, and their scalar function runs `mathri_tanf_cr`, faster in scalar code (see the table below; `rungAt` in `Mathri.Registry.tanf`). It replaces the earlier FMA-free variant of `mathri_tanf_p0`, the plain kernel on the tables. The program and the table kernel of `mathri_tanf_p0` share one shell, the reductions and the last rounding with its proof (`Mathri/Tan/F32/P0/Paths.lean`, `Shell.lean`). It keeps the reduction of `mathri_tanf_p0` (the rounding on the bits of `kf` below 2<sup>20</sup>, the Payne–Hanek path of `mathri_sinf_cr` above) and its last rounding `rndBIR`, and replaces the table and the kernel by two polynomials in binary64:

    i' = i + 32;  j = (i' & 63) - 32                 (K = 64·q + j, -32 ≤ j < 32)
    y  = j + t;  z = y·y;  z2 = z·z                  (|y| ≤ 2081/64)
    s  = y·((S0 + z2·S2) + z·(S1 + z2·S3))           (≈ sin(π·y/128))
    c  = (C0 + z2·(C2 + z2·C4)) + z·(C1 + z2·C3)     (≈ cos(π·y/128))
    q  = (q odd ? -c : s) / (q odd ? s : c)

The choice is made on the words, with a mask from bit 6 of `i'` (`nfNum`, `nfDen`), so that the C has no branch. The coefficients are relative least-squares fits on `[0, (2081/64)²]`, rounded to binary64: `s` is within 2<sup>-28.0</sup> of `sin(π·y/128)` relative, `c` within 2<sup>-33.8</sup>.

The error budget, in any mode, each binary64 operation within twice its round-to-nearest error:

* `s` and `c`, from the rounded `y`: within `14·2^-31` and `2^-30` relative (`nfSin_spec`, `nfCos_spec`, `Mathri/Tan/F32/P0/NoFma/PolyErr.lean`). The instance `Mathri/Tan/F32/P0/NoFma/Cert.lean` (generated by `tools/synth_tanf_nf.py`) checks the coefficients against the Taylor series of `sin` and `cos` with `interval`, with the rounding errors of the polynomials and of `z` and `z2`.
* `y` against the exact `Y = j + T`: within `11u·|Y|` plus twice the reduction's error `δ`, which moves `s` and `c` by `π/128` times that (`nf_sinY_real`, `nf_cosY_real`). Both stay within `15·2^-31` relative plus an absolute `η' ≥ 3·(π/128)·δ + 2^-189`.
* The quotient, with the division: within `2^-26·|tan x|` plus `2η'·(1 + |tan x|)/|cos x|` (`nfQM_spec`, `Mathri/Tan/F32/P0/NoFma/Err.lean`), the second term again bounded by the distances of binary32 inputs to the multiples of π/2 (as above). So the quotient is within `2^-25` relative, and faithful after `rndBIR` (`nfFn_faithful`).

`tools/check_c.py` with `NOFMA=1` found it faithful on every input in each rounding mode (1.0000 ulp at most), the x4, x8 and x16 versions equal to the scalar one, its flags correct, and the round-to-nearest results equal to the Lean evaluator's.

On an AMD Zen 5 (Windows, MinGW gcc 15, `-O3 -march=native`, ns per call, `|x| ≤ π/2`, latency / throughput, the minimum of two alternating runs, which differed by less than 15%):

| Function | scalar | x4 | x8 | x16 |
|---|---|---|---|---|
| this program | 15.8 / 3.56 | 19.7 / 1.67 | 21.4 / 0.87 | 26.1 / 0.81 |
| `mathri_tanf_p0` without FMA, plain kernel | 13.3 / 3.47 | 20.8 / 1.93 | 25.1 / 1.83 | 33.3 / 1.44 |
| `mathri_tanf_cr` (no FMA) | 11.2 / 2.83 | 20.6 / 2.37 | 23.5 / 1.31 | 28.9 / 1.05 |
| `mathri_tanf_p0` with FMA | 12.5 / 2.75 | 20.0 / 1.82 | 24.7 / 1.85 | 32.2 / 1.37 |
| libm `tanf` | 24.4 / 10.4 | | | |

Without the tables, its SPMD versions run 1.4 to 1.8 times as fast as the other programs. The scalar function has the longer dependency chain (the reduction, then the polynomials, the choice and the division), so it is the slowest in latency. A quotient of two polynomials of degree 2 in `z`, fitted to `tan` directly, is within 2<sup>-35</sup> relative. In a C prototype it cut the scalar function to about 14.0 / 2.3, but it would need a new error analysis.

### `p3` without FMA

`mathri_tanf_p3` without FMA (`Mathri.Tan.F32.P3.NoFma.Gen`, generated by `tools/synth_tanf_rat.py --nofma`) is within 2<sup>3</sup> ulp on every input, and is what the scalar and SPMD `p3` names run there. Below `|x| = 16` it is the rational function of the FMA program with a product and a sum for each FMA, the constants of π/2 having few enough bits that their products with the quotient are exact (`Mathri/Tan/F32/P3/NoFma/Fn.lean`). Larger arguments, NaN and infinities run the FMA-free `mathri_tanf_p0`, chosen by a test on the word. Outside round-to-nearest it returns that program's result (theorem `Mathri.Registry.tanf_p3_nf_any`).
