# `mathri_atan_*`, `mathri_asin_*`, `mathri_acos_*`: binary64 inverse trigonometric functions

## Programs

The three functions share one core, `K(qh, ql) ≈ arctan(qh + ql)` for a double-double `q` in `[0, 1]`, and reduce to it as `atanf`, `asinf` and `acosf` do ([`atanf.md`](atanf.md)), here in double-double arithmetic. The programs use no FMA: every exact product is split by clearing low bits of the word (`Mathri.NoFma.nf_prod2`), so each program is its own FMA-free variant.

### The core

`K` returns `(H, L)` (`Mathri/Atan/F64/P0/Kernel.lean`):

    qh < 2^-4·(1 + 2^-7):  S = qh·qh,  H = qh,  L = ql + qh·(S·P(S))        P: the Taylor series to q^13
    otherwise:             t = qh rounded to 7 significant bits (word + 2^45, low 46 bits cleared)
                           h = ((qh - t) + ql)/(1 + qh·t),  S = h·h          qh - t exact, |h| ≤ 2^-7·q
                           H = Th[j],  L = Tl[j] + (h + h·(S·(C3 + S·(C5 + S·C7))))

`Th[j] + Tl[j]` is within 2<sup>-100</sup>·arctan t of `arctan t`, `j = (word(t) - word(2^-4)) >> 46`. The points `t` run over `2^-4·(1 + k/64)` up to `1`: 257 of them, but the Taylor branch takes every `qh` that rounds to `t = 2^-4`, so the table has 256 entries and `t = 1` (index 256) reads entry 0. [`tools/synth_atan64.py`](../tools/synth_atan64.py) writes the tables and the coefficients `Ck = RN(±1/k)` to `Mathri/Atan/F64/P0/Data.lean`, and the kernel checks every entry against FloatLib's rational enclosure of the arctangent (degree 54). `a64Ker_spec`: for `2^-56 ≤ qh ≤ 1` and `|ql| ≤ 2^-50·qh`, `H + L` is within 2<sup>-56</sup>·arctan q of `arctan q` (about 11·2<sup>-60</sup> in the proof).

### The reductions

With `a = |x|`:

    atan:  a ≤ 1:            ±(H + L) of K(a, 0)
           1 < a < 2^54:     ±((π/2)h + (π/2)l - (H + L)) of K(1/a)
    asin:  a < 1/√2:         ±(H + L) of K(a/√(1 - a²))
           1/√2 ≤ a < 1:     ±(π/2 - K(√(1 - a²)/a))
    acos:  a < 1/√2:         π/2 ∓ K(a/√(1 - a²))                  (∓: the sign of x)
           1/√2 ≤ a < 1:     K(√(1 - a²)/a) for x > 0, π - K(…) for x < 0

The quotients are double-doubles: `qh = RN(n/d)` and `ql = ((n - p - e) + nl - qh·dl)/d`, with `p + e ≈ qh·d` and `n - p` exact by Sterbenz's lemma. `1 - a²` is `1 - p - e` for `a < 1/√2`, and `(1 - a)·(1 + a)` above, where `1 - a` and the error of `1 + a` are exact; the square root is `sh = sqrt(wh)` and `sl = (wh - sh² + wl)/(2sh)`. Each step is within 2<sup>-65</sup> relatively (`a64DivS_spec`, `a64DivA_spec`, `a64Sqrt_spec`, `a64WLo_spec`, `a64WHi_spec`; about 2<sup>-70</sup> in the proofs). `C ± K` for `C = π/2, π` is a Fast2Sum of `Ch ± H`, exact, then `s + (e + (Cl ± L))` rounded once (`a64CombSub_spec`, `a64CombAdd_spec`). The branches on `a` compare words (`1/√2` against the word of `RN(1/√2)`).

The other inputs: `atan` returns `x` for `|x| < 2^-27` and `±RN(π/2)` for `|x| ≥ 2^54` and `±∞`; `asin` returns `x` for `|x| < 2^-26` and `±RN(π/2)` at `±1`; `acos` returns `RN(π/2)` for `|x| < 2^-55`, `+0` at `1` and `RN(π)` at `-1`. Outside `[-1, 1]`, `asin` and `acos` return a NaN, as on a NaN.

### Faithful

The result before its last rounding is within 2<sup>-54</sup>·|f| of `f`, so every program is faithful with no axiom (`atan64F_faithful`, `asin64F_faithful`, `acos64F_faithful` in `Mathri/Atan/F64/P0/Spec*.lean`; the programs are `Mathri.Atan.F64.P0.Inst`). The largest errors measured by `tests/random_atan64.c` are 0.511 ulp for `atan`, 0.513 for `asin` and 0.511 for `acos`.
