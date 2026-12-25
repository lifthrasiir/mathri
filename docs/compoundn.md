# `mathri_compoundnf_*`, `mathri_compoundn_*`: the compound interest

`compoundn(x, n)` of C23 (7.12.7.2, F.10.4.2) computes `(1 + x)^n` for an `int64_t n`. mathri has
it in binary32 (`compoundnf`) and in binary64 (`compoundn`), within an ulp (`_p0`, and so every
`_pN`), correctly rounded (`_cr`) and as a strict enclosure (`_in`). The binary64 `_cr` and `_in`
may fail on some inputs ([binary64 `_cr` and `_in`](#binary64-_cr-and-_in)).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), `0 < x ≤ π/2` and the integers `|n| ≤ 4`, with the latency chained through `x` (none of the libraries has these functions), latency / throughput in core cycles (`tests/bench_table.c compoundn`). Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_compoundn_cr` | 93.5 / 33.5<br>(123 / 51.0) | 235 / 238<br>(262 / 264) | 235 / 238<br>(262 / 263) | 235 / 239<br>(262 / 263) |
| `mathri_compoundn_cr_x2` | 157 / 39.5<br>(178 / 48.1) | 281 / 141<br>(303 / 154) | 279 / 142<br>(303 / 153) | 280 / 142<br>(303 / 154) |
| `mathri_compoundn_cr_x4` | 223 / 37.5<br>(234 / 43.6) | 370 / 88.8<br>(403 / 97.3) | 371 / 89.2<br>(404 / 97.2) | 381 / 91.6<br>(414 / 98.9) |
| `mathri_compoundn_cr_x8` | 302 / 36.6<br>(349 / 42.3) | 486 / 59.9<br>(552 / 68.2) | 486 / 59.9<br>(554 / 68.5) | 498 / 61.2<br>(564 / 69.5) |
| `mathri_compoundn_in` | 103 / 37.0<br>(133 / 54.0) | 210 / 212<br>(239 / 242) | 211 / 212<br>(239 / 241) | 210 / 212<br>(239 / 242) |
| `mathri_compoundn_in_x2` | 188 / 48.7<br>(209 / 58.5) | 276 / 140<br>(300 / 152) | 277 / 141<br>(300 / 152) | 276 / 140<br>(299 / 152) |
| `mathri_compoundn_in_x4` | 258 / 46.8<br>(292 / 55.9) | 340 / 85.0<br>(377 / 94.3) | 342 / 84.9<br>(377 / 93.9) | 341 / 85.0<br>(376 / 93.9) |
| `mathri_compoundn_in_x8` | 359 / 41.7<br>(424 / 49.4) | 455 / 56.5<br>(523 / 64.7) | 455 / 56.5<br>(524 / 64.7) | 456 / 56.8<br>(524 / 64.8) |
| `mathri_compoundn_p0` | 103 / 32.5<br>(136 / 51.0) | 204 / 208<br>(235 / 237) | 204 / 207<br>(236 / 237) | 204 / 208<br>(235 / 237) |
| `mathri_compoundn_p0_x2` | 163 / 37.5<br>(185 / 46.1) | 252 / 128<br>(274 / 138) | 253 / 128<br>(274 / 137) | 252 / 128<br>(274 / 138) |
| `mathri_compoundn_p0_x4` | 199 / 33.3<br>(228 / 40.5) | 296 / 71.0<br>(329 / 79.5) | 296 / 71.3<br>(329 / 79.3) | 296 / 71.2<br>(327 / 78.6) |
| `mathri_compoundn_p0_x8` | 257 / 28.1<br>(315 / 35.3) | 373 / 45.5<br>(424 / 52.0) | 373 / 45.7<br>(425 / 51.9) | 375 / 45.9<br>(424 / 52.0) |
| `mathri_compoundn_p12` | 56.9 / 16.8<br>(—) | 167 / 167<br>(—) | 167 / 167<br>(—) | 167 / 167<br>(—) |
| `mathri_compoundn_p12_x2` | 104 / 20.4<br>(—) | 190 / 97.5<br>(—) | 191 / 97.2<br>(—) | 190 / 97.5<br>(—) |
| `mathri_compoundn_p12_x4` | 131 / 19.1<br>(—) | 232 / 55.1<br>(—) | 232 / 55.4<br>(—) | 230 / 55.1<br>(—) |
| `mathri_compoundn_p12_x8` | 158 / 16.4<br>(—) | 274 / 33.2<br>(—) | 274 / 33.0<br>(—) | 273 / 33.1<br>(—) |
| `mathri_compoundnf_cr` | 84.0 / 27.6<br>(84.2 / 27.5) | 218 / 220<br>(219 / 220) | 219 / 220<br>(220 / 221) | 219 / 222<br>(220 / 222) |
| `mathri_compoundnf_cr_x4` | 160 / 25.6<br>(160 / 25.6) | 307 / 77.3<br>(305 / 77.2) | 305 / 77.3<br>(306 / 77.4) | 307 / 77.4<br>(307 / 77.4) |
| `mathri_compoundnf_cr_x8` | 218 / 22.6<br>(217 / 22.5) | 393 / 47.4<br>(392 / 47.7) | 394 / 47.5<br>(394 / 47.6) | 401 / 48.6<br>(402 / 48.5) |
| `mathri_compoundnf_cr_x16` | 328 / 19.6<br>(328 / 19.6) | 541 / 33.5<br>(540 / 33.5) | 544 / 33.6<br>(542 / 33.6) | 552 / 34.2<br>(550 / 34.1) |
| `mathri_compoundnf_p0` | 69.5 / 16.1<br>(74.3 / 18.1) | 179 / 179<br>(181 / 184) | 179 / 179<br>(181 / 184) | 179 / 179<br>(181 / 184) |
| `mathri_compoundnf_p0_x4` | 139 / 17.0<br>(141 / 18.3) | 227 / 57.7<br>(230 / 58.6) | 227 / 57.8<br>(230 / 58.1) | 226 / 58.3<br>(230 / 58.6) |
| `mathri_compoundnf_p0_x8` | 173 / 15.5<br>(181 / 16.7) | 272 / 32.3<br>(284 / 34.3) | 271 / 32.3<br>(284 / 34.3) | 272 / 32.3<br>(284 / 34.3) |
| `mathri_compoundnf_p0_x16` | 240 / 13.4<br>(250 / 14.7) | 368 / 22.6<br>(378 / 23.2) | 369 / 22.6<br>(377 / 23.2) | 368 / 22.5<br>(377 / 23.1) |
| `mathri_compoundnf_p14` | 45.7 / 11.2<br>(63.6 / 13.9) | 159 / 159<br>(180 / 181) | 159 / 159<br>(180 / 181) | 159 / 159<br>(179 / 181) |
| `mathri_compoundnf_p14_x4` | 77.3 / 7.4<br>(99.4 / 9.1) | 170 / 43.7<br>(193 / 49.3) | 171 / 43.8<br>(193 / 49.2) | 171 / 43.4<br>(192 / 49.3) |
| `mathri_compoundnf_p14_x8` | 105 / 7.2<br>(130 / 8.8) | 206 / 24.9<br>(230 / 27.7) | 206 / 24.9<br>(230 / 27.5) | 206 / 24.8<br>(229 / 27.6) |
| `mathri_compoundnf_p14_x16` | 133 / 6.6<br>(164 / 7.9) | 258 / 16.0<br>(303 / 18.9) | 257 / 16.0<br>(302 / 18.9) | 258 / 16.0<br>(302 / 18.9) |
| `mathri_compoundnf_in` | 114 / 79.2<br>(114 / 79.4) | 196 / 197<br>(200 / 199) | 197 / 197<br>(200 / 197) | 197 / 197<br>(200 / 199) |
| `mathri_compoundnf_in_x4` | 214 / 35.0<br>(214 / 35.2) | 301 / 76.8<br>(301 / 76.7) | 301 / 76.6<br>(301 / 76.7) | 302 / 76.7<br>(302 / 76.6) |
| `mathri_compoundnf_in_x8` | 282 / 28.9<br>(283 / 29.1) | 375 / 46.3<br>(375 / 46.3) | 374 / 46.5<br>(373 / 46.2) | 373 / 46.2<br>(374 / 46.2) |
| `mathri_compoundnf_in_x16` | 398 / 23.6<br>(395 / 23.7) | 522 / 32.7<br>(522 / 32.6) | 524 / 32.7<br>(522 / 32.6) | 523 / 32.6<br>(521 / 32.6) |

On a cloud x86-64 machine (an Intel Xeon virtual machine at 2.1 GHz nominal, no cycle counter), **not the M4 of the table above**, what each public name ran before the programs of [Programs with FMA](#programs-with-fma) and what it runs now: the C of the emitter, clang 18 `-O3 -march=x86-64-v3`, the inputs and loops of `tests/bench_table.c` with `n ≠ 0`, round-to-nearest, latency / throughput in ns, both programs in one binary, the minimum of at least three runs. The clock drifted by up to 25% between runs, so compare within a row. The table above predates them (but for the SPMD versions of `compoundnf_p14`), and is to be measured again.

| Function | before | now | `_x4` before | `_x4` now |
|---|---|---|---|---|
| `mathri_compoundn_p25` | 25.2 / 9.03 | 16.3 / 5.32 | 34.5 / 5.82 | 24.0 / 3.64 |
| `mathri_compoundn_p12` | 25.2 / 9.03 | 19.1 / 6.65 | 34.5 / 5.82 | 26.2 / 4.37 |
| `mathri_compoundn_p0` | 35.1 / 24.7 | 21.8 / 8.89 | 55.0 / 11.0 | 27.6 / 5.45 |
| `mathri_compoundn_cr` | 32.5 / 22.8 | 23.2 / 11.8 | 55.7 / 11.3 | 31.7 / 7.15 |
| `mathri_compoundn_in` | 35.3 / 23.7 | 24.8 / 13.5 | 65.6 / 13.4 | 35.9 / 7.82 |

| Function | before | now | `_x8` before | `_x8` now |
|---|---|---|---|---|
| `mathri_compoundnf_p14` | 20.2 / 4.40 | 16.8 / 4.38 | unchanged | |
| `mathri_compoundnf_p7` | 27.4 / 8.90 | 17.1 / 4.49 | 57.1 / 5.87 | 38.3 / 4.03 |
| `mathri_compoundnf_p0` | 27.4 / 8.90 | 18.0 / 4.76 | 57.1 / 5.87 | 38.1 / 4.12 |
| `mathri_compoundnf_cr` | 31.8 / 14.3 | 20.3 / 7.49 | 68.6 / 7.79 | 52.6 / 6.31 |
| `mathri_compoundnf_in` | 33.4 / 23.9 | 21.7 / 8.47 | 87.7 / 9.60 | 51.1 / 6.13 |

On other inputs, before → now: `x` uniform in (0, 1000) with `|y| ≤ 100`, and `x` log-uniform over the normal numbers with `|y| ≤ 4` (the integers `|n| ≤ 100` and `|n| ≤ 4`), where many results are beyond the range of the format. These are medians, of 2 runs (scalar) or 4 (SPMD), since the clock drifts; with old and new run in alternation, no median was above 1.09 times the old one (`mathri_compoundn_p0_x4`, log-uniform).

| Function | uniform | uniform, `_x4` | log-uniform | log-uniform, `_x4` |
|---|---|---|---|---|
| `mathri_compoundn_p25` | 25 / 9.0 → 16 / 5.3 | 44 / 7.2 → 28 / 4.2 | 24 / 18.2 → 16 / 12.8 | 84 / 21 → 47 / 10.9 |
| `mathri_compoundn_p12` | 25 / 9.0 → 19 / 6.6 | 44 / 7.2 → 32 / 5.1 | 24 / 18.2 → 17 / 13.6 | 84 / 21 → 52 / 11.9 |
| `mathri_compoundn_p0` | 35 / 25 → 22 / 8.8 | 65 / 13.0 → 35 / 6.9 | 28 / 22 → 17 / 13.4 | 72 / 15.5 → 70 / 17.0 |
| `mathri_compoundn_cr` | 61 / 49 → 23 / 10.8 | 201 / 45 → 36 / 8.0 | 37 / 34 → 27 / 24 | 129 / 30 → 111 / 27 |
| `mathri_compoundn_in` | 64 / 53 → 26 / 14.6 | 205 / 45 → 53 / 11.3 | 64 / 61 → 27 / 24 | 321 / 77 → 150 / 37 |

| Function | uniform | uniform, `_x8` | log-uniform | log-uniform, `_x8` |
|---|---|---|---|---|
| `mathri_compoundnf_p14` | 35 / 34 → 15 / 6.5 | unchanged | 27 / 16.8 → 17 / 7.7 | unchanged |
| `mathri_compoundnf_p7` | 33 / 32 → 15 / 6.7 | 58 / 6.1 → 39 / 4.5 | 27 / 16.5 → 18 / 7.9 | 54 / 5.6 → 40 / 4.6 |
| `mathri_compoundnf_p0` | 33 / 32 → 16 / 6.7 | 58 / 6.1 → 39 / 4.6 | 27 / 16.5 → 19 / 8.2 | 54 / 5.6 → 39 / 4.6 |
| `mathri_compoundnf_cr` | 33 / 33 → 28 / 27 | 59 / 6.5 → 47 / 5.8 | 30 / 18.1 → 24 / 13.7 | 65 / 7.2 → 47 / 5.8 |
| `mathri_compoundnf_in` | 24 / 22 → 17 / 8.6 | 69 / 7.6 → 51 / 6.2 | 318 / 316 → 22 / 16.7 | 2875 / 360 → 58 / 7.0 |

## What is proved

The promise is in `Mathri/Compoundn/Spec.lean`.

On the domain, a `_pN` program is within `2^p` ulp of `(1 + x)^n`. Where a value within `2^p` ulp
lies beyond the largest finite value, it returns `+∞` instead (`CompoundnSpec32`,
`CompoundnSpec64`). The domain is a
finite `x > -1` with `x ≠ 0`, and `n ≠ 0`.

Every other input gets the value Annex F gives (`CompoundnEnds`), which is also what MPFR's
`mpfr_compound_si` returns:

- `n = 0` gives `1` for `x ≥ -1` and for a NaN;
- `x = ±0` gives `1`;
- `x = -1` gives `+∞` for `n < 0` (a pole, raising divide-by-zero) and `+0` for `n > 0`;
- `x = +∞` gives `+∞` for `n > 0` and `+0` for `n < 0`;
- `x < -1`, including `-∞`, gives a NaN, even for `n = 0`.

`mathri_compoundnf_cr` is `(1 + x)^n` correctly rounded to nearest-even on the domain
(`CompoundnSpec32CR`), with the same special values. In the directed modes it rounds the strict
enclosure of `mathri_compoundnf_in` (`CompoundnSpec32In`, on the axiom
`Mathri.TMD.compoundnf_in_tmd`; `Mathri.Registry.dirs32N`).

## The axiom of `compoundnf_cr`

`Mathri.TMD.compoundnf_tmd` (`Mathri/Compoundn/F32/CR/TMD.lean`) comes from the search of
`lifthrasiir/mathri-tmd` (release `compoundnf-wc-68`): for `n ≠ 1`, `|n·log(1 + x)| ≥ 2^-26` and
`(1 + x)^n` between `2^-151` and `2^128`, everything within `2^-130` of `v = (1 + x)^n` (relatively)
rounds as `v`, or `v` is a midpoint. The header has the release, the checksums and the audit. The
cases it leaves out are decided without it: `n = 1` (`1 + x` is one binary32 addition), tiny
`|n·log(1 + x)|` (strictly between the midpoints around `1`), and results out of range (closed
form).

No such search exists for the binary64 `compoundn`: its `_cr` uses the axioms of `pow`, and may fail
where they do not apply.

## Programs with FMA

With FMA every tier is the kernel of a power on `1 + x`, in front of a whole certified program (the following sections) that it calls cold, for `0 < |n| ≤ 2^53`:

- **binary32** (`Mathri/Compoundn/F32/FastRed.lean`, `FastFns.lean`, instances in `FastInst.lean`), for every finite `x > -1` but `0`: `X = RN(1 + x)` in binary64, exact for `2^-29 ≤ |x| < 2^29` and close enough above. For `|x| < 2^-20` the reduced argument is `x` itself, whatever `X` lost. `cr`, `in`, `p0`, `p7` and `p14` run the kernel of `powf_cr` on it, with the ends and polynomials of [powf.md](powf.md#scalar-code-with-fma-one-kernel). `p14` runs the program below in its SPMD versions.
- **binary64** (`Mathri/Compoundn/F64/FsRed.lean`, `LiteRed.lean`, instances in `FsInst.lean`, `P12/LiteInst.lean`, `P25/Inst.lean`), for `2^-50 ≤ |x| < 2^898`: the kernels of `pow` ([pow.md](pow.md#programs-with-fma)) on `X = RN(1 + x)`, with `X + t = 1 + x` exactly (2Sum). In the cells around `1` the reduced argument is `x` itself. Elsewhere `log2(1 + t/X)` enters the low part of the logarithm, as `t1·C1·(1 - r + r²)` with `t1 = t·2^-k·R` (`cr`, `in`, `p0`), or `t1` enters `r` (`p12`), or it is left out (`p25`): `|log2(1 + x)| ≥ 1/400` there, so it is below `2^-43` relatively. Outside that range of `|x|` (`Tiny.lean`): for `|n·x| < 2^-57` the result rounds to `1`, and lies between `1` and its neighbour on the side of `n·x`; for `|x| ≥ 2^898` and `|n| ≥ 2` it is `+∞` or `+0`. The rest goes to the program behind.

## Programs: binary32

The programs are in `Mathri/Compoundn/F32`.

The core, on a finite `x > -1`, `x ≠ 0`, and `n ≠ 0`:

    L = log2(1 + x)      the arms of log2p1f_cr around the FMA-free kernel of log2f_cr
    t = RN((double)n · L)
    t < -151             → +0, raising underflow
    t ≥ 128              → +∞, raising overflow
    otherwise            → RN32(E), E ≈ 2^t

How the core is computed:
- `L` is within `2^-48·|log2(1 + x)|` of `log2(1 + x)` (`Mathri.Log2p1.lpCR_arm`).
- `(double)n` is within `2^-53` of `n` relatively, so `|t - n·log2(1 + x)| ≤ 2^-47·|n·log2(1 + x)| + 2^-190` (`cm_t_real`).
- In the middle range this is below `2^-39` (`cm_cases`).
- `E` comes from the FMA core of `powf_p0` (`Mathri.Pow.pqCoreF`, within `2^-35`). Without FMA it comes from the Estrin core of `powf` (`Mathri.Pow.pwE2Core`, within `3·2^-53`).
- `E` is within `2^-25` of `(1 + x)^n` relatively, which faithful rounding needs (`cmMag_p0`).

The arms are one C function (`compoundnf_log2p1`) and the kernel another (`compoundnf_ker`), each
with a `_nofma` twin in the FMA-free program.

Both programs are proved with no axiom:
- `Mathri.Compoundn.F32.P0.Inst.compoundnf_p0`;
- `Mathri.Compoundn.F32.P0.Inst.compoundnf_p0NoFma`.

### `mathri_compoundnf_cr`

`Mathri/Compoundn/F32/CR` (`Gen.lean`; the program in `Fn.lean`, the slow path in `SlowIR.lean`).
It is the FMA-free program, and with FMA the one behind the kernel. The fast path is `p0`'s FMA-free core with Ziv's test:

    t = RN((double)n · L)          as in p0 (`|t - n·log2(1 + x)| ≤ 2^-39` in the middle range)
    t < -151 → +0, t ≥ 128 → +∞    (`cmT_spec`: then the result rounds there)
    E ≈ 2^t                        the Estrin core of powf (within 3·2^-53)
    lo = RN32(E·(1 - 2^-36)), hi = RN32(E·(1 + 2^-36))
    lo = hi                        → hi    (`Mathri.Pow.pw_zivW`)
    otherwise                      → the slow path, a cold call

`E` is within `2^-37` of `(1 + x)^n` relatively (`cmCR_spec`), so `lo = hi` decides the rounding.
The slow path (`cmSlow`, `cmSlow_spec`), on the word of `x`:

    n = 1               RN32(1 + x), one binary32 addition (`cmOne`)
    x ≥ 2^53            only n ∈ {2, -1, -2} reach here: for n ∈ {-1, -2}, or n = 2 and x < 2^64,
                        (1 + x)^n in binary64 on a 25-bit grid point with an exact side test,
                        then rounded (`cmBig`); for n = 2 and x ≥ 2^64, +∞
    |x| < 2^-89         1 (the sign of n·x decides between the midpoints, `cm_tiny`)
    |x| < 2^-29         arm (b): M = ⌊a·H/2^96⌋ with a = |x|·2^128 and H the series of
                        log2(1 + w) (`pow`'s `gHorN`), then pow's T, exp and output (`cmAccB`)
    otherwise           arm (a): pow's accurate log2 of X = 1 + x (exact in binary64), then T,
                        exp and output (`cmAccA`)

Arms (a) and (b) are integer word programs (`Mathri.IR.Lin`) on the steps of the correctly rounded
binary64 `pow` (`gPLog`, `gHorN`, `gPT`, `gPExp`), with a binary32 output step (`gCmOut`). Their
exponent `T` is within `3·2^-256` of `n·log2(1 + x)`, far inside the axiom's `2^-130`, so the axiom
decides every rounding (`cmFromT_spec`). They are the C functions `compoundnf_acc_a` and
`compoundnf_acc_b`; `x ≥ 2^53` is `compoundnf_big`.

The theorem is `Mathri.Compoundn.F32.CR.Gen.compoundnf_cr`.

### `mathri_compoundnf_in`

`Mathri/Compoundn/F32/IN` (`Gen.lean`): the same program, on words of `Mathri.Pow.InN` (the lower
end of the enclosure, and whether the upper is the next binary32). It is the FMA-free program, and with
FMA the one behind the kernel.

    n = 1               1 + x in binary64, exact for |x| < 2^53, then its enclosing pair
                        (`cmOneIn`, `cmTailW`); x ≥ 2^53 gives (x, next above x)
    t < -151 → (+0, 2^-149), t ≥ 128 → (max, +∞)    as in `_cr`
    lo = RN32(E·(1 - 2^-36)), hi = RN32(E·(1 + 2^-36))
    hi < E·(1 - 2^-36)  → (hi, next)      E·(1 + 2^-36) < lo → (prev, lo)
    otherwise           → the slow path (`cmZivIn`)

The slow path (`cmSlowIn`) has the arms of `_cr`'s. Arms (a) and (b) are the same C functions:
`gCmOut` returns the `_cr` word in its low 32 bits and the interval word in its high 32 bits
(`cmOut2`), whose ends are those of `T ± 2^-120`-scaled bounds (`cmOutIn_spec`), decided by the
axiom `compoundnf_in_tmd` (window `2^-130`, `cm_near`). `x ≥ 2^53` encloses `_cr`'s binary64
value on the 25-bit grid (`cmCellW`), and `|x| < 2^-89` gives `(1, 1 + 2^-23)` or `(1 - 2^-24, 1)` by
the sign of `n·x`.

The directed modes of `_cr` raise overflow by `MathriEmit.dirOverflow`, exactly: for `x ≥ 2^53`,
`n ≥ 2`; for an even `n`, `compoundnf_in(x, n/2)` against `2^64`; for an odd `n` with
`|x| ≥ 2^-29`, the binary64 `pown_in(1 + x, n)` (`1 + x` exact) against `2^128` below `2^53` in
magnitude, and always from there (`|n·log2(1 + x)| > 2^24`). For an odd `n` with `|x| < 2^-29`
(`|x| = m·2^-k`), `(1 + x)^n ≥ 2^128` exactly when `|n|·m ≥ Θ = 128 ln 2 · 2^k · x/ln(1 + x)`;
the C computes `⌊Θ⌋` in 64-bit words and binary64, within `2^-48` of `Θ`, from 192 bits of
`128 ln 2` and the series `x/ln(1 + x) = 1 + x/2 - x²/12 + x³/24 - …`. `tests/compoundn_window.c`
computes the distance of `Θ` to the nearest integer for all 5·10^8 binary32 `x` with
`2^-60 ≤ |x| < 2^-29` (below, no `n` reaches `2^128`) and checks the closest against MPFR: the
least is `1.02·2^-30` (at `x = -0x1.0d6a8p-57`), so the rounding of `Θ` is never in doubt.

The theorem is `Mathri.Compoundn.F32.IN.Gen.compoundnf_in`.

### `mathri_compoundnf_p14`

`Mathri/Compoundn/F32/P14` (with FMA; `P14/NoFma.lean` without): within `2^14` ulp, with no axiom,
all in binary32 on the fast path, in the shell of `p0` (`cmfG`):

    L = log2(1 + x)       `log2p1f_p6`'s kernel (`l1p32Fast`; with the guard `l1p32Test` on `x`)
    t = RN((float)n · L)
    |t| < 125         → 2^t by `exp2f_p6`'s polynomial (`Mathri.Exp2.e2pFast`)
    otherwise         → `p0`'s core, as a cold call (also for `n` beyond what the guard admits)

The bound is `pzBoundT14` (`Mathri/Pow/F32/PnBoundT.lean`) on the real-level lemma `pz_fastR`
(`PnSpecR.lean`), shared with `rootnf_p14`. It replaces `p0`'s binary64 chain by binary32
arithmetic. With FMA it runs in the SPMD versions; scalar code runs `compoundnf_p14_f64`.

## Programs: binary64

The programs are in `Mathri/Compoundn/F64`. The core is `pown`'s (`Mathri.Pow.pnMag`, see
`docs/pow.md`) with a double-double `hn + ln ≈ L = log2(1 + x)` in place of `log2|x|`
(`Mathri.Compoundn.cnHL`), from three arms on `|x|`:

    |x| < 2^-450        1                  ((1 + x)^n is within 2^-385 of 1, `tiny_close`)
    |x| < 2^-25         log2p1_cr's small arm: h = RN(x·K), l = RN(e + x·(Kl + x·(K2 + x·K3))),
                        e = x·K - h exactly                                   (`cn_small`)
    otherwise           X + T = 1 + x exactly (log1p's split), (h, l0) pown's renormalized
                        log2_cr kernel on X, l = RN(l0 + RN(RN(T/X)·K))         (`cn_main`)

then `hn = RN(h + l)`, `ln = (h - hn) + l` (exact), and `pown`'s steps on the split `n = nh + nl`:

    th = RN(RN(nh·hn) + RN(nl·hn)),  tl ≈ (nh·hn - th0) + nh·ln + rounding errors
    th ≥ 1024 + 2^-40   → +∞, raising overflow
    th ≤ -1075          → +0, raising underflow
    otherwise           → 2^(th + tl) by pown's power of two (within an ulp, `Mathri.Pow.pd_main`)

Why `log2p1_cr`'s fast path alone is not enough: `pown`'s power of two needs `th + tl` within
`39850·2^-69` of `n·L`, for `|n·L|` up to `1075`, so `hn + ln` must be within about `37.07·2^-69`
of `L` relatively. `log2p1_cr`'s arms are proved within `2^-63` (`64·2^-69`). Two changes close the
gap:
- the main arm starts from `pown`'s renormalized kernel (`|l0| ≤ 2^-53·|h|`, `Mathri.Pow.pd_hn`),
  so the rounding of `l` is below `2^-100` instead of `2^-65`;
- the small arm's error is about `2^-74·|x|`; the `2^-63` there was a loose bound.

Both arms are then within `1185·2^-74 = 37.03·2^-69` of `L` (`CnPair`), and
`1185·2^-74·(1075 + 2^-39) + 2^-80 ≤ 39850·2^-69` (`Mathri.Compoundn.gMag_spec`).

The core is the C function `compoundn_core` (`compoundn_core_nofma` in the FMA-free program). With
FMA, `e` and `nh·hn - th0` are FMAs. Without, they are Dekker's products (`fmsN`, `pdTP`), and the
power of two is `pown`'s FMA-free one.

Both programs are proved with no axiom:
- `Mathri.Compoundn.F64.P0.Inst.compoundn_p0`;
- `Mathri.Compoundn.F64.P0.Inst.compoundn_p0NoFma`.

## binary64 `_cr` and `_in`

`mathri_compoundn_cr` is `(1 + x)^n` correctly rounded to nearest-even on the domain, and
`mathri_compoundn_in` a strict enclosure of it (`CompoundnSpec64CR`, `CompoundnSpec64In` in
`Mathri/Compoundn/Spec.lean`), with the special values of `_p0`. Both may fail. A run that does not
fail is correct, with no axiom, and no run fails on the inputs of `CompoundnNF64`:

| inputs | decided by |
|---|---|
| `\|x\| < 2^-126`, any `n`; `n = 1` | exact rules |
| `n = -1`, `n = 2` | Liouville's bound (`cn_far`) and the side rule |
| `n = -2` with `\|x\| < 2^-58`, `2^-43 ≤ \|x\|` and `x ≤ 2^96`, or `x ≥ 2^165` | the same |
| `1 + x` a binary64 and `-180 ≤ n ≤ 13113` | `Mathri.TMD.pow_tmd` (`_in`: `pow_in_tmd`) |

Elsewhere a run fails only where `(1 + x)^n` is within `2^-248` of a midpoint (`_in`: of a
binary64 that it is not) and the exact checks cannot settle it. No such input is known.

The theorems are `Mathri.Compoundn.F64.CR.Inst.compoundn_cr`,
`Mathri.Compoundn.F64.IN.Inst.compoundn_in`, and `compoundn_crNoFma`, `compoundn_inNoFma`
(`compoundnCR_spec`, `compoundnIN_spec`).

### Programs

The programs are in `Mathri/Compoundn/F64/CR` and `IN`, in the shell of `compoundn_p0`. The core
returns `1` for `|x| < 2^-126` (`_in`: `[1, 1⁺]` or `[1⁻, 1]`, by the sign of `n·x`) and `1 + x` for
`n = 1` (`_in`: from the exact split `X + T = 1 + x`). Otherwise it has three tiers.

**The fast path** takes `hn`, `ln`, `th`, `tl` as `compoundn_p0` does, then `pow_cr`'s steps from
`th`, `tl` on ([pow.md](pow.md#correct-rounding)): the overflow and underflow tests, the power of
two and Ziv's test (`_in`: `pow_in`'s test and cell).

**The mid path** (`Mathri/Compoundn/F64/CR/AccMid.lean`, `compoundn_mid`, cold), for `|n| < 2^13`:
`X + T = 1 + x` exactly (`log1pT`), `L ≈ log2(1 + x)` as a double-double from
`Mathri.Log2.ddLog2(X, T)`, within `|L|·2^-100 + 2^-94`, the product by `n` as a double-double
(by FMA), and `2^(n·L)` rounded with width `(|Xh|·2^-98 + 2^-94·|n|)·ln 2⁺ + 2^-93`
(`Mathri.Exp2.ddRoundW`, `ddRoundInW`). Above `2^13` the error of `n·L` would pass the `2^-80` that
`ddRound_spec` allows. The kernels and their bounds are those of
[`rootn`](rootn.md#binary64-_cr-and-_in).

**The integer path** (`Acc.lean`, `Log.lean`), where the mid path does not decide: `log2(1 + x)` in
fixed point `2^-320` by three arms (`|x| < 2^-76`, the series; `|x| ≤ 2^-8`, `pow`'s series near 1;
above, `pow`'s logarithm of `X` plus the series of `log2(1 + T/X)`), then `pow`'s exponential. The
exponent is within 3 units of `2^-256`. An undecided word names a grid point `G` within `2^-248` of
`(1 + x)^n`, and the exact checks, with integers (`pow_eq`):

    T = 0 and X^n = G     → (1 + x)^n = G: _cr rounds to even, _in gives [G, G]
    x > 0 and x^n = G     → (1 + x)^n is above G for n > 0, below for n < 0 (`cn_side`)
    otherwise             → a failure reporting x and n

**Without FMA** the mid path is a program of its own (`AccMidNF.lean`, `compoundn_mid_nofma`):
Dekker's product for the exact products and a product and a sum for the other FMAs, within the same
bounds. The fast path is that of the FMA-free `pow`, and the integer path is shared.

On a C prototype the fast path leaves about 3.7% of the calls with `x < 0.2`, `n ≤ 360` to the mid
path, and 11% of those with `x` in `(-1, 4)`, `|n| ≤ 100`; the mid path leaves about `2^-39` of all
calls to the integer path.

### Directed modes

In round-down, round-up and round-toward-zero `mathri_compoundn_cr` returns the end of
`mathri_compoundn_in` the mode selects (`Mathri.Dir64N`, `Mathri.Registry.dirs64N`), or aborts
where that fails. When that enclosure is `[max finite, +∞]`, the overflow flag needs the side of
`2^1024` on which `(1 + x)^n` lies, which a certified program of its own decides:
`compoundn_over` (`Mathri.Compoundn.F64.CR.Inst.compoundn_over`, `Over.lean`). It takes, in turn,
the cheap cases, the fast path's estimate of `n·log2(1 + x)`, the integer path's estimate of
`(1 + x)^n` against `2^1024`, and the exact checks, else fails. It is right wherever it does not
fail, with no axiom, and does not fail on `CompoundnNF64`: where `1 + x` is a binary64, by
`pow_in_tmd`, and for an odd `n` above `2046` there by `Mathri.TMD.compoundn_over_tmd`
(`Mathri/Compoundn/F64/CR/TMD.lean`):

> For a finite binary64 `b > 0` and an odd `n` from 1 to 13113, `b^n` is farther than
> `2^-60·2^1024` from `2^1024`.

An even `n` and a small `n` reduce to `pow_in_tmd`; the others do not stay in the range of binary64
there. `tools/tmd_over64.c` decides the axiom: for a fixed `n`, `b ↦ b^n` increases, so the two
53-bit numbers around `2^(1024/n)` suffice. The closest case is at `2^-55.96·2^1024` (`n = 161`,
`b = 0x1.489d15e9a9cdep+6`).

## Tests

- `tests/random_compoundn.c`, and `tests/random_compoundn64.c` for binary64: against MPFR's
  `mpfr_compound_si`. In `random_compoundn.c` the reference is `(1 + x)^n` to 200 bits, then
  rounded to the format: MPFR 4.2.2 misrounds `mpfr_compound_si` at precision 24 (a wrong
  rounding direction in its `log2p1`, fixed on MPFR's master by 7759068dc). `_cr` is checked bit
  for bit in all four modes, with the overflow flag in the directed modes (`-DMATHRI_TEST_DIR`),
  and `_in` end for end against the 200-bit directed results rounded down and up
  (`-DMATHRI_TEST_IN`).
- `tests/compoundn_window.c` (`compoundnf_cr`): the distances of `Θ` above, and the odd `n` around
  `128/log2(1 + x)` for the closest `x` and random ones, in the four modes against MPFR's `pow` on
  `1 + x`: the value and the overflow flag. The pairs are random, plus aimed ones:
  - tiny `x` with large `n`, across the whole result range;
  - exact powers of two (`x = 2^k - 1`);
  - `x` near `-1`.
- `tests/flags_sample.c` with `-DCOMPOUND`, using `POLE=6` for the pole at `(-1, n < 0)`.
- The programs of [Programs with FMA](#programs-with-fma), on the C of the emitter compiled for x86-64
  with FMA: `cr` and `in` equal bit for bit to the programs behind them on 12,000,000 adversarial pairs
  each in binary64 and 4,500,000 in binary32, special values included; against 200-bit references,
  `compoundn_p0` within 0.516 ulp, `compoundn_p12` within `2^10.8` and `compoundn_p25` within `2^23.7`,
  `compoundnf_p0` within 0.513, `compoundnf_p7` within 61.9 and `compoundnf_p14_f64` within 7,625. The SPMD
  versions return the scalar bits; all pass `tests/rmode.c`. `cr` passes
  `tests/flags_sample.c`; `_pN` and `_in` leave out the overflow or underflow flag of a result their kernel
  takes as beyond the range, which only `cr` promises.
