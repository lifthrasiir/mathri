# `mathri_log2p1f_*`: binary32 `log2(1 + x)`

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| CORE-MATH `log2p1f` | (0, π/2] | 40.4 / 8.9 | 40.4 / 8.0 | 40.4 / 8.0 | 40.4 / 8.0 |
| | All (log-uniform) | 48.8 / 17.6 | 48.6 / 17.6 | 48.5 / 17.7 | 48.5 / 17.7 |
| `mathri_log2p1f_cr` | (0, π/2] | 39.8 / 5.4<br>(82.7 / 10.9) | 39.8 / 5.4<br>(82.7 / 11.0) | 39.8 / 5.4<br>(82.7 / 10.9) | 39.8 / 5.4<br>(82.7 / 10.9) |
| | All (log-uniform) | 46.1 / 17.5<br>(63.3 / 17.0) | 46.0 / 17.5<br>(63.1 / 17.0) | 46.1 / 17.6<br>(63.2 / 17.1) | 46.2 / 17.6<br>(63.2 / 17.1) |
| `mathri_log2p1f_cr_x4` | (0, π/2] | 79.4 / 9.2<br>(98.0 / 10.7) | 79.6 / 9.2<br>(98.1 / 10.7) | 79.4 / 9.2<br>(98.1 / 10.7) | 79.5 / 9.2<br>(98.0 / 10.7) |
| | All (log-uniform) | 82.9 / 11.6<br>(98.6 / 12.6) | 83.0 / 11.6<br>(98.6 / 12.6) | 83.0 / 11.6<br>(98.5 / 12.6) | 82.9 / 11.6<br>(98.8 / 12.6) |
| `mathri_log2p1f_cr_x8` | (0, π/2] | 113 / 8.8<br>(131 / 9.8) | 113 / 8.8<br>(132 / 9.8) | 113 / 8.9<br>(131 / 9.8) | 113 / 8.8<br>(131 / 9.8) |
| | All (log-uniform) | 118 / 9.7<br>(140 / 11.2) | 118 / 9.8<br>(141 / 11.2) | 118 / 9.8<br>(140 / 11.2) | 118 / 9.8<br>(141 / 11.3) |
| `mathri_log2p1f_cr_x16` | (0, π/2] | 163 / 8.8<br>(207 / 10.3) | 164 / 8.8<br>(207 / 10.2) | 164 / 8.7<br>(206 / 10.3) | 164 / 8.7<br>(207 / 10.2) |
| | All (log-uniform) | 180 / 9.8<br>(222 / 11.4) | 181 / 9.7<br>(223 / 11.4) | 181 / 9.8<br>(222 / 11.3) | 181 / 9.7<br>(222 / 11.4) |
| `mathri_log2p1f_cr_v_x4` | (0, π/2] | 63.4 / 6.6<br>(70.8 / 7.4) | 63.5 / 6.6<br>(70.9 / 7.4) | 63.5 / 6.6<br>(70.8 / 7.4) | 63.5 / 6.6<br>(70.8 / 7.4) |
| | All (log-uniform) | 71.2 / 10.6<br>(77.3 / 11.6) | 71.4 / 10.4<br>(77.1 / 11.4) | 71.3 / 10.4<br>(77.1 / 11.4) | 71.3 / 10.3<br>(77.1 / 11.4) |
| `mathri_log2p1f_cr_v_x8` | (0, π/2] | 89.5 / 6.6<br>(98.7 / 7.2) | 89.3 / 6.8<br>(98.7 / 7.4) | 89.4 / 6.8<br>(98.9 / 7.4) | 89.4 / 6.8<br>(98.8 / 7.4) |
| | All (log-uniform) | 106 / 9.6<br>(117 / 10.8) | 106 / 9.7<br>(117 / 10.8) | 106 / 9.7<br>(117 / 10.9) | 106 / 9.7<br>(117 / 10.8) |
| `mathri_log2p1f_cr_v_x16` | (0, π/2] | 114 / 6.3<br>(125 / 7.0) | 114 / 6.3<br>(125 / 7.1) | 115 / 6.3<br>(125 / 7.1) | 114 / 6.3<br>(125 / 7.1) |
| | All (log-uniform) | 167 / 9.5<br>(186 / 10.9) | 165 / 9.5<br>(186 / 10.9) | 166 / 9.5<br>(186 / 10.9) | 167 / 9.6<br>(187 / 10.8) |
| `mathri_log2p1f_p0` | (0, π/2] | 61.1 / 9.0<br>(67.5 / 9.1) | 74.3 / 10.1<br>(80.1 / 11.0) | 74.3 / 10.1<br>(80.2 / 11.1) | 74.3 / 10.1<br>(80.2 / 11.0) |
| | All (log-uniform) | 55.3 / 17.1<br>(58.5 / 17.1) | 67.6 / 18.7<br>(70.3 / 18.8) | 67.5 / 18.5<br>(70.6 / 18.6) | 67.5 / 18.6<br>(70.5 / 18.9) |
| `mathri_log2p1f_p0_x4` | (0, π/2] | 76.0 / 8.3<br>(82.1 / 8.9) | 89.3 / 10.9<br>(95.3 / 11.6) | 89.2 / 10.9<br>(95.4 / 11.6) | 89.2 / 10.9<br>(95.3 / 11.6) |
| | All (log-uniform) | 76.7 / 10.1<br>(82.9 / 10.4) | 90.1 / 12.6<br>(96.5 / 13.1) | 90.1 / 12.6<br>(96.6 / 13.1) | 90.1 / 12.6<br>(96.5 / 13.1) |
| `mathri_log2p1f_p0_x8` | (0, π/2] | 105 / 7.9<br>(113 / 8.3) | 130 / 10.4<br>(137 / 11.1) | 129 / 10.4<br>(137 / 11.2) | 129 / 10.5<br>(137 / 11.1) |
| | All (log-uniform) | 108 / 8.9<br>(115 / 9.4) | 134 / 11.8<br>(141 / 12.4) | 134 / 11.8<br>(141 / 12.4) | 134 / 11.8<br>(141 / 12.4) |
| `mathri_log2p1f_p0_x16` | (0, π/2] | 154 / 7.9<br>(168 / 9.3) | 186 / 10.2<br>(189 / 10.2) | 186 / 10.1<br>(190 / 10.2) | 186 / 10.1<br>(190 / 10.2) |
| | All (log-uniform) | 169 / 8.9<br>(187 / 10.2) | 204 / 11.3<br>(211 / 11.5) | 205 / 11.3<br>(211 / 11.6) | 205 / 11.3<br>(211 / 11.6) |
| `mathri_log2p1f_p6` | (0, π/2] | 47.7 / 6.0<br>(62.0 / 7.3) | 39.8 / 7.2<br>(80.1 / 13.0) | 39.8 / 7.2<br>(80.1 / 13.0) | 39.8 / 7.2<br>(80.1 / 13.0) |
| | All (log-uniform) | 55.6 / 18.9<br>(60.4 / 19.1) | 45.7 / 18.8<br>(68.9 / 19.7) | 45.7 / 18.8<br>(69.0 / 19.7) | 45.7 / 18.8<br>(69.1 / 19.7) |
| `mathri_log2p1f_p6_x4` | (0, π/2] | 43.1 / 2.7<br>(57.1 / 3.4) | 80.3 / 9.2<br>(95.8 / 11.7) | 80.3 / 9.2<br>(95.9 / 11.7) | 80.3 / 9.2<br>(95.8 / 11.7) |
| | All (log-uniform) | 101 / 15.7<br>(107 / 16.2) | 83.0 / 11.7<br>(96.1 / 13.2) | 82.9 / 11.6<br>(95.9 / 13.2) | 83.0 / 11.6<br>(96.0 / 13.2) |
| `mathri_log2p1f_p6_x8` | (0, π/2] | 65.8 / 3.0<br>(83.1 / 3.7) | 129 / 9.2<br>(151 / 11.6) | 129 / 9.1<br>(151 / 11.7) | 129 / 9.2<br>(151 / 11.6) |
| | All (log-uniform) | 135 / 12.3<br>(145 / 13.5) | 134 / 10.1<br>(155 / 13.1) | 134 / 10.2<br>(155 / 13.1) | 134 / 10.2<br>(155 / 13.0) |
| `mathri_log2p1f_p6_x16` | (0, π/2] | 74.4 / 2.9<br>(91.4 / 3.4) | 178 / 9.5<br>(205 / 10.7) | 178 / 9.4<br>(205 / 10.7) | 178 / 9.4<br>(205 / 10.7) |
| | All (log-uniform) | 209 / 11.4<br>(224 / 12.4) | 195 / 10.3<br>(228 / 12.1) | 196 / 10.2<br>(228 / 12.0) | 196 / 10.3<br>(228 / 12.0) |
| `mathri_log2p1f_p16` | (0, π/2] | 35.9 / 5.2<br>(40.5 / 6.0) | 39.8 / 7.2<br>(80.1 / 13.0) | 39.8 / 7.2<br>(80.1 / 13.0) | 39.8 / 7.2<br>(80.1 / 13.0) |
| | All (log-uniform) | 53.4 / 18.9<br>(56.4 / 18.8) | 45.8 / 18.9<br>(69.3 / 19.5) | 45.8 / 18.8<br>(69.3 / 19.7) | 45.8 / 18.8<br>(69.2 / 19.4) |
| `mathri_log2p1f_p16_x4` | (0, π/2] | 41.0 / 2.4<br>(40.4 / 2.6) | 80.3 / 9.2<br>(96.0 / 11.7) | 80.2 / 9.2<br>(95.9 / 11.7) | 80.3 / 9.2<br>(95.9 / 11.7) |
| | All (log-uniform) | 101 / 15.6<br>(106 / 16.1) | 83.0 / 11.6<br>(96.0 / 13.2) | 83.0 / 11.7<br>(95.9 / 13.2) | 83.1 / 11.6<br>(95.9 / 13.2) |
| `mathri_log2p1f_p16_x8` | (0, π/2] | 63.6 / 2.6<br>(64.4 / 2.8) | 129 / 9.2<br>(151 / 11.6) | 129 / 9.2<br>(151 / 11.7) | 129 / 9.2<br>(151 / 11.6) |
| | All (log-uniform) | 134 / 12.0<br>(142 / 12.6) | 134 / 10.1<br>(155 / 13.0) | 134 / 10.2<br>(155 / 13.1) | 134 / 10.1<br>(155 / 13.0) |
| `mathri_log2p1f_p16_x16` | (0, π/2] | 68.1 / 2.5<br>(73.7 / 2.7) | 178 / 9.5<br>(205 / 10.7) | 178 / 9.6<br>(205 / 10.7) | 178 / 9.6<br>(205 / 10.7) |
| | All (log-uniform) | 203 / 11.1<br>(229 / 12.8) | 195 / 10.2<br>(228 / 12.1) | 196 / 10.2<br>(228 / 12.0) | 196 / 10.2<br>(228 / 12.0) |
| `mathri_log2p1f_in` | (0, π/2] | 59.1 / 8.9<br>(64.7 / 9.4) | 87.6 / 14.6<br>(104 / 17.1) | 87.6 / 14.7<br>(104 / 17.1) | 87.5 / 14.6<br>(104 / 17.1) |
| | All (log-uniform) | 66.2 / 18.3<br>(72.6 / 18.6) | 79.6 / 21.5<br>(87.5 / 21.9) | 79.6 / 21.5<br>(87.5 / 21.9) | 79.6 / 21.5<br>(87.3 / 22.1) |
| `mathri_log2p1f_in_x4` | (0, π/2] | 68.9 / 7.7<br>(75.4 / 8.3) | 118 / 14.1<br>(136 / 16.7) | 118 / 14.1<br>(136 / 16.7) | 118 / 14.1<br>(136 / 16.8) |
| | All (log-uniform) | 80.0 / 11.6<br>(84.9 / 12.5) | 148 / 20.0<br>(164 / 20.6) | 148 / 20.0<br>(164 / 20.7) | 148 / 20.2<br>(164 / 20.7) |
| `mathri_log2p1f_in_x8` | (0, π/2] | 96.0 / 7.5<br>(103 / 8.1) | 152 / 14.4<br>(174 / 16.9) | 152 / 14.4<br>(174 / 16.9) | 152 / 14.4<br>(174 / 16.9) |
| | All (log-uniform) | 115 / 10.7<br>(125 / 11.8) | 196 / 21.3<br>(208 / 21.2) | 196 / 21.2<br>(208 / 21.2) | 195 / 21.1<br>(208 / 21.2) |
| `mathri_log2p1f_in_x16` | (0, π/2] | 122 / 7.2<br>(131 / 7.5) | 232 / 14.2<br>(270 / 16.6) | 232 / 14.2<br>(271 / 16.6) | 232 / 14.2<br>(270 / 16.6) |
| | All (log-uniform) | 181 / 10.4<br>(199 / 11.4) | 352 / 21.4<br>(352 / 21.4) | 352 / 21.4<br>(353 / 21.3) | 352 / 21.5<br>(354 / 21.5) |

With FMA the scalar `mathri_log2p1f_cr` has a faster program since these timings were taken; [logf.md](logf.md#the-fast-path-with-fma) times it on another machine.

## Programs

### `mathri_log2p1f_p16`, `mathri_log2p1f_p6` (FMA) and their FMA-free variants

The program of `mathri_log1pf_p16` and `mathri_log1pf_p6` ([log1pf.md](log1pf.md),
`Mathri/Log1p/F32/PnFn.lean`) in base 2: `logf_pN`'s table-free kernel on `1 + x`, in binary32
arithmetic, with `C = RN(log2 2) = 1` and the polynomial fitted to `log2(1 + f)/f`:

    2^-24 ≤ |x| < 2^23, x > -1 (one test):
                        u = 1 + x,  kk = (bits(u) + 0xcc8000) >> 23     u ∈ 2^(kk-128)·[0.70, 1.40)
                        s = 2^(128 - kk),  t = s - 1                    s from its word; t exact
                        f = fma(x, s, t)                                (1 + x)·2^-k - 1
                        fma(f, P(f), kk - 128)                          P: Horner, degree 6 (p6) or 2 (p16)
    otherwise:          mathri_log2p1f_p0

* Without FMA, `f = RN(x·s + t)` (`x·s` exact) and `RN(RN(f·P) + k)` ends it.
* Error: `log1pf_pN`'s base-generic fast paths (`Mathri.Log1p.l1p32Fast_spec`, `l1pn32Fast_spec`)
  at `L = log 2`; the shell `Mathri.Log2p1.l2p1_32F_spec` (`Mathri/Log2p1/F32/PnSpec.lean`) leaves
  every special input, `|x| < 2^-24` and `|x| ≥ 2^23` to `p0`. The polynomials and their checks:
  `tools/synth_log1p_pn32.py 2 Mathri.Log2p1.F32` (`P6/Data.lean`, `P16/Data.lean`), `φ = 1/654214`
  (degree 6) and `1/275` (degree 2).
* In scalar code on x86 the names from `p6` to `p15` run `mathri_log2p1f_p6_h2` (`Mathri.Log2p1.F32.P6.GenH2`), with the polynomial by Horner's scheme in `f²` ([log1pf.md](log1pf.md#mathri_log1pf_p16-mathri_log1pf_p6-fma-and-their-fma-free-variants)).
* Outside round-to-nearest both run `mathri_log2p1f_cr`, and without FMA the FMA-free
  `mathri_log2p1f_p0` (`MATHRI_RM_ALT`; `Mathri.Log2p1.F32.CrAlt.log2p1f_p6_any`, `log2p1f_p16_any`,
  on `cr`'s axiom, and `p6NoFma_any`, `p16NoFma_any`, on none).
* Faster than `p0`: no table, no binary64, no kernel call; `p16` is three FMAs of polynomial.

### `mathri_log2p1f_cr`, `mathri_log2p1f_p0`

Three programs, every operation rounding in the caller's mode, one shell
(`Mathri/Log2p1/F32/Fn.lean`). With `X` the binary64 extension of `x`:

    |x| < 2^-13:   ys = X·(s1 + X·(s2 + X·(s3 + X·s4)))       sᵢ = RN((-1)^(i+1)/(i·ln 2))
    otherwise:     v  = 1 + X                                  exact below 2^24
                   vh = rnd32(x ≥ 2^24 ? X : v)                a binary32
                   c  = (v - vh)/vh                            v - vh exact
                   ym = K(vh) + c·(t1 + c·t2)                  log2 vh + log2(1 + c)

`K` is a binary32 `log2` kernel of `mathri_log2f_*` (`Mathri.Log2.l2KerGM`: the reduction and the
tables of `Mathri.Log2.F32.Inst`, with a tail), called as a C function on the word and the value of
`vh`. `t1 = RN(1/ln 2)`, `t2 = RN(-1/(2 ln 2))`. From `2^24` on, `1 + x` is not exact in binary32
but `x` itself is, and `c ≈ 1/x`. The result is `fin(y)`:

* `mathri_log2p1f_cr`: `K` is the kernel of `mathri_log2f_cr` (CellPoly,
  [cellpoly.md](cellpoly.md), [log2f.md](log2f.md#correct-rounding)), `fin` the conversion in the
  caller's mode behind the exceptions (perfect hash on the word of `x`). One program for every mode.
  With FMA the kernel's polynomial is that of `mathri_log2f_cr` with FMA (Estrin's scheme,
  `Mathri.Log2.F32.CR.CellPoly.GenFma.C`); without FMA the plain one.
* `mathri_log2p1f_p0`: `K` is the kernel of `mathri_log2f_p0` (degree-3 tail with FMA); `fin` is
  `Mathri.F32.rndBIR`, a binary32 at least as close as RN in any mode. Faithful in every mode, no
  mode switch.
* the FMA-free `mathri_log2p1f_p0` (`-DMATHRI_NO_FMA`): the same with the FMA-free tail of
  `mathri_log2f_p0` (`Mathri.Log2.l2nTailIR`); the FMA-free `mathri_log2p1f_cr` the FMA-free
  polynomial of `mathri_log2f_cr`, under the same bound.

The other inputs, on the word: `±0` give `x`; `-1` gives `-∞` with divide-by-zero; `+∞` gives `+∞`;
below `-1`, `-∞` and NaNs give the quiet NaN with invalid (none for a quiet NaN `x`:
the flag is raised by `(x - x)·∞`). The domain test `-1 < x < +∞` is one comparison on
the word: `ux < 0x7f800000 + ((ux >> 31) << 30)`.

**Error.** Below `2^-13` the polynomial is within `4·2^-52·|L|` of `L = log2(1 + x)` (`lpSmall_err`,
`Mathri/Log2p1/F32/Small.lean`). Above, `vh` is within `2^-23` of `1 + x`, so `|c| ≤ 2^-22`;
the correction is within `3.5·2^-52·|c| + 1.5·δ + |c|³/2 + 2c⁴` of `log2(1 + γ)`, `γ` the exact
quotient (`corr_err`, `Corr.lean`), and with the kernel's `eK·|log2 vh|` the arm is within
`(eK(1 + 2^-9) + 1.25·2^-52)·|L|` (`lpMain_err`, `Arm.lean`). The p0 kernels have
`eK = 0.6·2^-26`: faithful with no axiom (`lpFnP0_faithful`, `P0/Spec.lean`). The cr kernel has
`eK = 10.7·2^-52` near `vh = 1` and `2.375·2^-52` from `|vh - 1| ≥ 1/32` on, which holds for
`|x| ≥ 1/16`: the arm is within `11.97·2^-52·|L|` below `1/16` and `3.64·2^-52·|L|` above.
At `x = 2^k - 1`, `c = 0` and the arm is exactly `k` (`lpMain_exact`).

**The axiom** `Mathri.TMD.log2p1f_cell` in
[`Mathri/Log2p1/F32/CR/TMD.lean`](../Mathri/Log2p1/F32/CR/TMD.lean): on every finite `x > -1`,
`x ≠ 0`, but `x = 2^k - 1`, `|L|` lies inside a cell of the 25-bit grid with a margin of
`2^-48·|L|` below `|x| = 1/16` and `2^-50·|L|` above, unless `x` is listed with its cell.
[`tools/gen_log2p1f_tmd.c`](../tools/gen_log2p1f_tmd.c) `48 50` decided it: CORE-MATH's
`cr_log2p1` as a filter, then MPFR enclosures at 320 bits (`x` up to `2^128` puts `L` within
`2^-128` of an integer).

**The generator** [`tools/gen_log2p1f_cr.py`](../tools/gen_log2p1f_cr.py) writes the list into the
axiom's module and the modules of `Mathri/Log2p1/F32/CR/`: it evaluates the arm (the binary64 before
the conversion, `lpArmW`) at the 641 listed inputs in the six modes by `#eval` in Lean. At 541 the
result lies strictly inside the listed cell, with the sign of `x`, in every mode: they are
evaluated inputs (`Data.ev`, checked by `lpEvalOK`, and the evaluation itself by `decide +kernel`
per mode and third of the list, `CertRun<mode><part>`). The other 100 (among them `x = 2^k` for
`48 ≤ k ≤ 127`, where `|L|` is just above the integer `k` and the arm gives `k`) are exceptions whose
result is the binary64 in the middle of the cell (`lpExcOK`, a perfect hash of 256 slots checked
on literal tables, `CertKeys`, `CertVals`, `CertHash`); `lpNearExc` checks that every listed input
is one or the other. With `--fma` (input: the axiom's module itself, which it checks and leaves
as it is) it writes the same for the program with FMA into `Mathri/Log2p1/F32/CR/Fma/` and
`GenFma.lean`: 541 evaluated inputs and 100 exceptions again, the same hash, a few evaluated values
other.

**The proofs.** `Mathri.Log2p1.F32.CR.GenFma.spec m : Log2p1Spec32RM m (fn.runM m)` (with FMA)
and `Mathri.Log2p1.F32.CR.Gen.spec m` (without), under the axiom alone (`lpCR_spec` in `Mathri/Log2p1/F32/CR/Spec.lean`); `cr` is the family's promise `.cr` in
round-to-nearest. `Mathri.Log2p1.F32.P0.Gen.any m` and `noFma_any m` give
`Log2p1Spec32 (fn.runM m) 0` in every mode with no axiom.
`Mathri.Log2p1.F32.P6.Gen.p6`, `p6NoFma`, `Mathri.Log2p1.F32.P16.Gen.p16`, `p16NoFma`:
`Log2p1Spec32 fn.run N` with no axiom; `p6NoFma_any m` and the like:
`Log2p1Spec32 (fn.runAlt p0.fn m) N`, the fallback outside round-to-nearest (`cr` with FMA).

### With FMA: `LK` at `1 + x`

With FMA the scalar `mathri_log2p1f_cr` runs the kernel `LK` of [logf.md](logf.md#the-fast-path-with-fma), with the table of `log2f`, at `v = 1 + x` in binary64 for `|x| ≥ 2^-7`, `-1 < x < ∞`: `v` rounds once, which moves the logarithm by at most `2^-51` (`Mathri/Log/F32/CR/LK/OnePlus.lean`). Where its two ends round apart, and for every other input, it runs the program above as a cold function. Inputs below `2^-7` go there because the bracket `2^-38` is absolute and too wide for a small result. `Mathri.Log2p1.F32.CR.LK.Gen.spec` proves it correctly rounded in every mode, under the same axiom.

With FMA the SPMD versions of `mathri_log2p1f_cr` and `mathri_log2p1f_p0`, and on x86 without FMA the scalar and the SPMD ones, run `mathri_log2p1f_cr_v` ([log1pf.md](log1pf.md#both-arms-of-the-kernel-cr_v)), `LK` with a second arm for `|x| < 2^-7`: correctly rounded in every mode, and faster there than the previous programs of both.

### `mathri_log2p1f_in`

With FMA, `mathri_log2p1f_in` runs the two arms of `mathri_log2p1f_cr_v` ([log1pf.md](log1pf.md#both-arms-of-the-kernel-cr_v)) in round-to-nearest, with the neighbour test for their ends: with `w0` just below half a binary32 unit of `k`, `RN32(k - (w0 - 2^-38))` and `RN32(k + w0)` from `|x| = 2^-7` on, `RN32(k ∓ w0)` below, accepted when they are neighbours (`Mathri.Log2p1.F32.IN.Gen.certified`, `armInF_spec` in `Mathri/Log1p/F32/CR/LK/Arms.lean`, with the axiom of `_cr`). Where they are not, for `|x| < 2^-120` and in the other rounding modes, it calls the program below as a cold function (`Mathri.Log2p1.F32.IN.Inst`). Without FMA (`IN.NoFma`) it is the same on the arms without FMA. On x86-64 it was tested on all 2<sup>32</sup> inputs: the scalar and x16 versions, and x4 and x8 on a sample, with no difference from the program below, and the other modes on a sample.

`mathri_log2p1f_in` returns a strict enclosure `[lo, hi]` of `log2(1 + x)` in every rounding mode
(`Log2p1Spec32In`; theorem `Mathri.Log2p1.lpfInFn_spec` in
[`Mathri/Log2p1/F32/IN/Spec.lean`](../Mathri/Log2p1/F32/IN/Spec.lean), instances in
[`IN/Inst.lean`](../Mathri/Log2p1/F32/IN/Inst.lean)), with no axiom beyond that of
`mathri_log2p1f_cr` (`Mathri.TMD.log2p1f_cell`) and no rounding-mode guard
(`Mathri.Registry.anyModesIn`). It is the shell of `_cr` above with the ends of the arm, or of the
binary64 listed for the word of `x`, in place of `fin` (`lpShellIn` in
[`Mathri/Log2p1/F32/IN/Fn.lean`](../Mathri/Log2p1/F32/IN/Fn.lean)); with FMA it runs the kernel of
`_cr` with FMA and its list (`fn`), without FMA the FMA-free ones (`fnNoFma`). The ends are those of
`Mathri.F32.tailFM`, which gives `[y, y]` when the binary64 `y` is a binary32: at `x = 2^k - 1` the
main arm is exactly `k` (`lpMain_exact`; `Mathri.F32.tailM_exact`). At an exception the listed
binary64, and at an evaluated input the arm, lies inside the cell of `|log2(1 + x)|` with its sign
(`lpExcOK`, `lpEvalOK`; `Mathri.F32.tailM_enclX_cell_signed`); elsewhere the arm lies within the
axiom's margin (`Mathri.F32.enclX_of_margin`). Those need `|log2(1 + x)| ≥ 2^-149`, which holds on
every nonzero binary32 `x > -1` (`|log2(1 + x)| ≥ |x|`, `log2p1_ge149`). The special inputs are
those of the shell at both ends.

Against `_cr`, that program costs about 21 cycles of latency (88 against 67; 106 against 84 without FMA) and 3.5
of throughput; the x16 version 200 / 10.9 against 165 / 8.7. It is tested by
`tools/check_c.py` on every input in the four modes, with FMA and without: the ends against the
directed roundings of MPFR (`tests/exhaustive_in.c`).
