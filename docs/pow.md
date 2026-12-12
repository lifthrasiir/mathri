# `mathri_pow_*`, `mathri_pown_*`, `mathri_powr_*`: binary64 powers

`pow(x, y)`, `pown(x, n)` and `powr(x, y)` of C23 (F.10.4.5–F.10.4.7). `mathri_pow_cr`, `mathri_pown_cr` and `mathri_powr_cr` are correctly rounded; `mathri_pow_p0`, `mathri_pown_p0` and `mathri_powr_p0` are within an ulp. `mathri_pown_cr` may fail for `|n| > 2^53` ([below](#pown)). The programs use FMA; without it each runs its own FMA-free program ([Without FMA](#without-fma)).

## What is proved

`Mathri/Pow/Spec.lean`, as for binary32 ([`powf.md`](powf.md)). The real value is `powR x y`: `|x|^y`, negated for `x < 0` and `y` an odd integer. On its domain, `mathri_pow_cr` and `mathri_powr_cr` return `RN(powR x y)`, or `±∞` from the overflow threshold up (`RN64`, `PowSpec64CR` and `PowrSpec64CR`), and `mathri_pow_p0` and `mathri_powr_p0` are within an ulp of `powR x y` (`Close64` at `p = 0`, `PowSpec64` and `PowrSpec64`), or return `±∞` where a value within an ulp lies beyond the largest finite binary64. The domain is:

* `pow`: finite `x ≠ 0` and `y`, with `x > 0` or `y` an integer (`PowDom64`);
* `powr`: finite `x > 0` and `y` (`PowrDom64`).

Every other input gets the value Annex F gives (`PowEnds64`, `PowrEnds64`), and the flags are checked by `tests/flags_sample.c`.

## Program

`Mathri/Pow/F64/Fn.lean`. The core, `pdMag`, takes the word `ax` of `|x|` (finite, nonzero) and `y`:

    (h, l) = log2 a               the kernel of log2_cr (Mathri.Log2.l64Ker), 37·2^-69 relatively;
                                  subnormal a scaled by 2^52 first
    hn = h + l, ln = (h - hn) + l exact renormalization (pd_renorm)
    th = y·hn
    tl = fma(y, hn, -th) + y·ln   th + tl ≈ y·log2 a (pd_t)
    th ≥ 1024 + 2^-41             → +∞, raising overflow
    th ≤ -1075                    → +0, raising underflow
    (th', fl, sb) = the kernel of exp2 on th (Mathri.Exp2.e64Ker)
    fl' = fma(th' + fl, tl·C1, fl)        first order in tl (pdFl, C1 ≈ ln 2)
    Y = RN(th' + fl') ∈ [1/2, 2); W = word(Y) + ie·2^52 (from sb), the word of Y·2^ie
    th < -1020   → (W + 64·2^52)·2^-64    (raising underflow if subnormal)
    th < 1022    → W
    otherwise    → (W - 2^52)·2           (may overflow)

The errors (`Err.lean`, `Core.lean`: `pd_comp`) add up to less than `7·2^-57` relatively, below half an ulp, so `Y` is within an ulp of `2^(y·log2 a - ie)` and the result within an ulp of `a^y` (`pdMag_spec`, for `|y| ≤ 2^64`). The main path of `exp2` (`Mathri.Exp2.F64`, `p0_normal`, `p0_sub`) takes that error as a parameter. From `|y| = 2^64` on, `a^y` is `1` (`a = 1`) or beyond `2^±2048` (`pd_big` in `Big.lean`: a binary64 `a ≠ 1` has `|log2 a| > 2^-53`), and the core's word (`pdMagW`) returns `1`, `+∞` or `+0` directly. That word is masked with `0x7fff…`: one AND in the C, where a proof that the core's result has no sign bit would need one per branch.

The shells (`Shell.lean`, `ShellR.lean`, `Word.lean`) are those of `powf` and `powrf` on binary64 words: special values, the sign, and whether `y` is an integer and odd, from its word. `pow_p0` and `powr_p0` (`P0/Spec.lean`) prove the promise with no axiom, and `P0/Inst.lean` certifies `mathri_pow_p0` and `mathri_powr_p0` with the tables and coefficients of the binary64 `log2` and `exp2`.

## Correct rounding

`mathri_pow_cr` (`Mathri/Pow/F64/CR/`, axiom `Mathri.TMD.pow_tmd`) runs the shell of `pow_p0` around another core (`Fn.lean`):

    |y| ≥ 2^64                → as p0 (+∞, +0 or 1, exactly)
    |y| < 2^-70               → 1
    th, tl as p0's
    th ≥ 1025                 → +∞
    th ≤ -1076                → +0
    -1021 < th < 1023         → the fast path: its word when Ziv's test passes
    otherwise                 → pow_accurate(W, wy, ax, y)

The fast path (`Fast.lean`, `Ziv.lean`) is `p0`'s core up to `th' + fl'`, rounded twice, as `RN(th' + RN(fl' ∓ RN(th'·E)))`, with a width `E = RN(|th|·2^-63 + 2^-62)` that grows with `|th|`, since the exponent's error is relative to it. When the two agree, they are `RN(2^(y·log2 a - ie))` (`pc_ziv`), and the word plus `ie·2^52` is `RN(a^y)` (`pcFast_spec`).

### The accurate path

`pow_accurate` is cold. It runs the straight-line word program `pow_accurate_word` (`LinAcc.lean`, `LinLog.lean`, `LinT.lean`, `LinExp.lean`, `LinOut.lean`), modelled on naturals in `Acc.lean`:

1. `log2`: the reduction of the binary64 `log2` (`Mathri.Log2.l64AccRed`) on the word `W` of `x` (scaled by `2^52` if subnormal), then a Horner scheme of 34 terms in fixed point `2^320`, give `S1`, `S2` with `(S1 - S2)/2^320 ≈ log2 x` (`paLog_err`).
2. `T = ⌊Y·|S1 - S2|/2^(1139 - e)⌋ ≈ |y·log2 x|·2^256`, with `Y` the significand of `y` and `e` its exponent field; `Toff = 2048·2^256 ± T` is within 3 units of `(2048 + y·log2 x)·2^256` (`paToff_err`).
3. `exp2` in fixed point `2^256`: two tables of `2^(i/64)` and `2^(i/4096)` and a polynomial of degree 17 give `N = 2^256 + R` within 19 units below `2^f·2^256`, `f` the fraction of `Toff/2^256` (`paExp_spec`).
4. The output (`paOut`, `AccOut.lean`): `N` is rounded at bit `203 + a` (`a` the subnormal shift) from both ends of `N ± 64`. When the two agree, or the upper is even, that is `RN(x^y)` (`paOut_spec`); otherwise the word program returns `paUnd`.

`paAcc_spec` (`AccSpec.lean`) puts the steps together, for finite `x > 0` and `y` with `953 ≤ be(y) ≤ 1086` and `|y·log2 x| ≤ 1100`, the inputs that reach it. The data (`AccData.lean`) are checked by `decide` (`PAccOK`, `paLinOK`).

### The exact path

On `paUnd`, `pow_accurate` runs `pow_exact` (`Exact.lean`), which decides `x^y` when it is a midpoint of binary64, by integer arithmetic, and fails (`Mathri.IR.Exp.fail`) otherwise. With `x = mx·2^(ex-1075)` and `|y| = my·2^(ey-1075)` stripped of trailing zeros:

* `mx = 1`: `x^y = 2^((ex-1075)·y)` is a midpoint only at `2^-1075`, which rounds to `+0` (as `0.25^537.5`);
* otherwise `y = n/2^k` with `n ≤ 34`, `k ≤ 5`: `r`, the `2^k`-th root of `mx` (`k` integer square roots, each checked by squaring), and `m = r^n < 2^54`, give `x^y = m·2^(eb-1075)`, a midpoint when `m` is odd and `eb = 0` or `2^53 < m`.

Where it does not fail, its word is `RN(x^y)` with no axiom (`px_sound`, `ExactSound.lean`). It takes every midpoint (`px_mid`, `Mid.lean`): `x^y = M·2^f` with `M` odd gives, by unique factorization, `mx = r^(2^k)`, `M = r^N` and `d·N = f·2^k` for `y > 0`, and `mx = M = 1` for `y < 0` (`MidReal.lean`). Then `r ≥ 3` bounds `k` and `n`, and the checks pass (`MidWord.lean`).

### The axiom

Where `pow_accurate_word` returns `paUnd`, `x^y` lies within `2^-248·x^y` of a midpoint (`paAcc_und`, `Und.lean`). `pow_tmd` (`CR/TMD.lean`) states that on the inputs of the accurate path, no midpoint lies that close to `x^y` unless `x^y` is that midpoint, which the exact path takes. So no run fails (`powCR_noFail`, `NoFail.lean`).

No search covers every pair of binary64. The axiom rests on the published searches for hard cases of `pow` (Lauter and Lefèvre, 2009; the searches behind CORE-MATH's `pow`), listed in CORE-MATH's `pow.wc`: `tools/tmd_pow64.c` checks its 1,003,594 pairs with `|x|` and both signs of `y`. Of the 806,296 inputs in the domain, 10,722 are exact midpoints; the closest of the others is `pow(0x1.234687b59d4f7p-782, 0x1.101a6c819d38dp-60)`, at `2^-171.79·x^y`, 76 bits from the axiom's bound.

The theorems split as for `atan2_cr`: `powCR_exact` (`Spec.lean`): a run that does not fail returns `RN(x^y)`, with no axiom; `powCR_noFail`: no run fails, by the axiom; `CertifiedPowCR` in `Inst.lean` holds both. A run that met an input against the axiom would stop in `mathri_fail`, never return a wrong result.

`mathri_powr_cr` runs the shell of `powr_p0` around the same core, which the C shares (`pow_core_cr`, `pow_accurate`). The shell consults the core only on finite `x > 0`, `x ≠ 1`, and finite `y ≠ 0` (`powrGF`, `SpecR.lean`), so `powrCR_exact` and `powrCR_noFail` follow from the core's theorems, with the same axiom.

## `pown`

`n` is a `long long`, which a binary64 holds exactly only for `|n| ≤ 2^53`.

`mathri_pown_p0` (`FnN.lean`, `CoreN.lean`, `Split.lean`) splits `n = nh + nl` exactly: `nh = RN(n)`, `nl = n - nh` as an integer, then converted, `|nl| ≤ 2^10` (`pn_split`). The core takes `p0`'s `th0`, `tl0` on `nh`, then `c = nl·hn`, `th = th0 + c` and `tl = tl0 + ((th0 - th) + c)` (`pnTh`, `pnTl`), which keep `pow`'s bounds (`pn_crude`, `pn_t`), and goes on as `pow`'s core; the overflow test is `th ≥ 1024 + 2^-40` (`w1024q`), since `|tl|` can now reach `2^-41`. The shell (`ShellN.lean`, the format-free part in `Mathri/Pow/ShellN.lean`) gives `n = 0`, NaN, zeros and infinities their Annex F values, and the sign of odd `n` for `x < 0`.

`mathri_pown_cr` (`CR/FnN.lean`, the C function `pown_core_cr`):

* `|n| ≤ 2^53`: `pow`'s core `pow_core_cr` on `(|x|, (double)n)`, exact, so the theorems of `pow` apply (`pcMagW_cr`), with `pow_tmd`;
* otherwise: `th`, `tl` from the split as in `p0`, then `pow`'s steps from `th`, `tl` on (`pcBody_cr` in `CR/Core.lean`, which takes any `th`, `tl` within `pow`'s bounds), and the cold `pown_accurate(W, n, ax, nh, nl)`, which runs `pow_accurate_word` on `Y = |n|`, `E = 1075` (`+2048` for `n < 0`), so `y = ±Y·2^(E mod 2048 - 1075)` (`paAccYE_spec`).

For `|n| > 2^53` and `x ≠ ±1`, `|log2 |x|| > 2^-53`, so `x^n` is far out of range unless `|x|` is within about `2^11·2^-53` of 1; no search of hard cases covers those pairs, and `pow_tmd` does not reach them (`y` would not be a binary64). Instead of an unbacked axiom, `pown_accurate` fails when the accurate path cannot decide, reporting `(|x|, nh, nl)`, so that `n = nh + nl` exactly. `pownCR_exact` (`CR/SpecN.lean`): a run that does not fail returns `RN(x^n)`, with no axiom; `pownCR_noFail`: no run with `|n| ≤ 2^53` fails, by `pow_tmd`. The family's promise (`PownSpec64CR`, `PownSpec64F` in `Pow/Spec.lean`) states both, and `Family.mayFail` lets the printer accept a program that can fail without a proof that no run fails.

## Without FMA

Without FMA (`-DMATHRI_NO_FMA`, or a target without the instruction), the six functions run the same programs with each FMA replaced (`Mathri/Pow/F64/Ops.lean`; the definitions take `nf`, `true` for these variants, and `P0/Inst.lean`, `CR/Inst.lean` certify both, the cores `pow_core_nofma`, `pow_core_cr_nofma`, `pown_core_nofma` and `pown_core_cr_nofma`):

* the three exact products of log2's kernel (`zl`, `ul`, `tl`) and `y·hn - th` (`pown`: `nh·hn - th0`) by Dekker's product (`Mathri/F64/TwoProd.lean`, `dkP`): the factors split into halves of 26 bits by rounding their words, `((ah·bh - p) + (ah·bl + al·bh)) + al·bl`. It is exact for factors from `2^-484` to `2^500` (`dkP_spec`), so log2's kernel keeps its proof (`Mathri.Log2.l64BodyP_ok`, for any product error that is exact there) and its bound `37·2^-69`; with a factor below `2^-484`, `y·hn - th` is off by less than `2^-300` (`dkP_near`), inside the `2^-94` the proof of `pd_tl` allows for the FMA's rounding;
* exp2's kernel is its FMA-free one ([exp2.md](exp2.md#without-fma), `e64nKer`), which keeps `37·2^-69`;
* `fl' = RN(RN(k·c) + fl)` and Ziv's width `E = RN(RN(|th|·2^-63) + 2^-62)` round twice (`pdMA_spec`: within `u·|ab + c| + 2u·|ab| + 2^-199`). The second rounding adds less than `2^-87` relatively to `fl'`, inside the margin of `pd_real` (`54·2^-69`, against `55·2^-69` taken), and lowers `E` by at most `2u·E`, inside the margin of the test (`pcFast_gen`).

The proofs are the FMA programs', on `nf` (`pdLK_main`, `pdEK_spec`, `pdTP_spec`, `pdMA_spec` state each operation's bound for both). The accurate and exact paths are integer programs, shared.

The FMA-free programs passed the same tests as with FMA (`tests/random_pow64.c` with CORE-MATH's `pow.wc`, 13,466,190 pairs each for `pow` and `powr`, `p0` and `cr`; `tests/random_pown64.c`, 14,000,304 pairs each for `pown`), with 0 bad and no run failing. Apple M4, as below, scalar latency / throughput in ns, without FMA against with FMA on the same run:

| | without FMA | with FMA |
|-|-|-|
| `mathri_pow_cr` | 41.2 / 17.8 | 36.5 / 14.5 |
| `mathri_pow_p0` | 37.2 / 13.3 | 32.3 / 10.0 |
| `mathri_pown_cr` | 33.1 / 15.5 | 28.5 / 12.5 |
| `mathri_pown_p0` | 29.5 / 11.4 | 24.5 / 8.3 |
| `mathri_powr_cr` | 40.8 / 16.6 | 37.3 / 13.2 |
| `mathri_powr_p0` | 36.8 / 12.1 | 32.4 / 8.6 |

## Tests and timings

`tests/random_pow64.c` (`-DPOWR` for `powr`) checks a program against MPFR on random and aimed pairs: `x < 0` with integer `y`, `x` near 1 with huge `y`, exact results, subnormal and overflowing results, and special words. `tests/random_pown64.c` does the same for `pown`, with `n` of 64 random bits, `n` aimed inside the range for `x` near 1 and `|n| > 2^53`, and `n` near `±2^53`.

`mathri_pow_cr` and `mathri_powr_cr` returned `RN(x^y)` bit for bit on each of 10,455,408 pairs (`tools/check_c64.py`), and on the 1,003,594 pairs of CORE-MATH's `pow.wc` with `x`, `-x` and `-y` (`./random_pow64 N pow.wc`), with no run failing; `mathri_pow_p0` and `mathri_powr_p0` stayed within an ulp on the same pairs. `mathri_pown_cr` returned `RN(x^n)` bit for bit on 14,000,304 pairs of `tests/random_pown64.c` (2,000,000 of them with `|n| > 2^53` and `x^n` inside the range), with no run failing, and `mathri_pown_p0` stayed within an ulp on them. All six pass the SPMD, rounding-mode and flag tests.

Apple M4, `0 < x ≤ π/2`, `|y| ≤ 4` (for `pown`, the integers `|n| ≤ 4`), latency / throughput in ns (`tests/bench_table.c pow`):

| | scalar | `_x2` | `_x4` | `_x8` |
|-|-|-|-|-|
| `mathri_pow_cr` | 35.3 / 14.4 | 48.7 / 15.1 | 71.9 / 14.6 | 104.9 / 12.9 |
| `mathri_pow_p0` | 30.5 / 9.9 | 41.0 / 10.6 | 53.0 / 9.9 | 69.9 / 8.4 |
| `mathri_pown_cr` | 27.5 / 12.3 | 44.5 / 13.0 | 70.7 / 13.0 | 91.3 / 10.9 |
| `mathri_pown_p0` | 23.2 / 8.2 | 39.3 / 8.8 | 49.1 / 8.3 | 60.2 / 6.3 |
| `mathri_powr_cr` | 35.5 / 12.7 | 47.2 / 13.6 | 68.4 / 13.1 | 98.6 / 11.9 |
| `mathri_powr_p0` | 30.2 / 8.4 | 39.8 / 9.4 | 55.2 / 9.3 | 63.8 / 7.4 |
| system `pow` | 20.8 / 7.0 | | | |
