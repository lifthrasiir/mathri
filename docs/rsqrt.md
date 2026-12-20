# `mathri_rsqrt_*`: binary64 `rsqrt`

`rsqrt(x) = 1/√x` (C23 7.12.7.9, F.10.4.9): `±0` give `±∞` (division by zero), `+∞` gives `+0`,
every `x < 0` (`-∞` included) and NaN give NaN (invalid). No input overflows or underflows:
`2^-512 < 1/√x ≤ 2^537` on the finite positive binary64.

## The program

`mathri_rsqrt_cr` (`Mathri/Rsqrt/F64/CR/Fn.lean`) works on the word of `x`, a subnormal `x` scaled
by `2^54` first (exactly). With `x = m·4^k`, `m = M·2^-52 ∈ [1, 4)` (`M` of 53 or 54 bits) and
`f = 1/√m ∈ (1/2, 1]`:

    r0 = (1/m)·√m                        three binary64 operations, within 13·2^-54·f of f
    R0 = r0·2^54                         an integer below 2^55
    (hi, lo) = M·R0·R0 - 2^160 mod 2^128           (mul128_mrr: 64-bit products, no __int128)
    Wk = -⌊(R0 >> 23)·⌊hi/2^16⌋ / 2^28⌋            ≈ (f·2^54 - R0)·2^30: one Newton step
    n = ⌊Wk/2^30⌉,  fr = Wk - n·2^30,  b = R0 + n   B = f·2^54 within 1 of b
    side = sign(fr); when |fr| < 256 (cold path), the sign of 1 - M·b²·2^-160, exactly (mul128_mrr on b)
    result = round(2·⌊b/2⌋·u + ((b mod 2)·2 + side)·u/2)    u = 2^-54·2^-k: one rounded addition

The point `b·2^-54` and the side of `f` (below `b`, at `b`, above `b`) fix the cell of `f` in the
54-bit grid (binary64 values and midpoints, `Mathri.F64.Cell`): the last addition, of the exact
binary64 `2·⌊b/2⌋·u` and the small term, gives `(b + side/2)·u` rounded once, which rounds as
`1/√x = B·u` does in every mode. The Newton step is `B - R0 ≈ R0·(2^160 - M·R0²)/2^161` with `|R0 - B| ≤ 13·2^-54·B`;
its error is below `32·2^-30` (`Mathri.Rsqrt.F64.wK_near`, `CR/Newton.lean`), so `fr` decides the
side wherever `|fr| ≥ 256`. No table, no FMA, no `__int128`.

## Correct rounding in every mode, with no axiom

`Mathri.Rsqrt.F64.fn_spec` (`CR/Spec.lean`) gives `IsRound m (1/√x) (mathri_rsqrt_cr x)` for every
finite `x > 0` in each of the six modes, and the ends; `fn_cr` the family's promise `cr` in
round-to-nearest. The proof uses no table-maker's-dilemma axiom:

- `CR/Ker.lean`: the error of `r0`;
- `CR/Newton.lean`: the Newton step on integers, its error, and the exact side from `M·b² - 2^160`;
- `CR/Word.lean`: the 64-bit words compute those integers (`Mathri.F64.Mul128` for the 128-bit
  product modulo `2^128`, and an arithmetic shift right by an offset);
- `CR/Dec.lean`: the decomposition of `x`'s word; `Mathri.F64.CellRound`: the last addition
  rounds in the cell.

`Mathri.Rsqrt.F64.CR.Gen` is the certified function, listed in `Mathri.Registry.crModes64`, so the C
runs without the rounding-mode guard in every mode. The program has no FMA: the same program serves
the ladder with FMA and the FMA-free one, and every name (`mathri_rsqrt_p0` … run `cr`,
`Mathri.Registry.rsqrt`).

## Timings

On an Apple M4, measured as in the [README](../README.md#functions) on `|x|` for the `|x| ≤ π/2` inputs of the other functions: latency is core cycles per call with each input depending on the previous result, throughput cycles per element (the M4's performance cores run at up to 4.4 GHz, about 4.4 cycles per ns). Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. The system libm has no `rsqrt`. The program uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `mathri_rsqrt_cr` | 87.3 / 19.4<br>(87.3 / 19.4) | 87.2 / 19.6<br>(87.6 / 19.8) | 87.3 / 19.6<br>(87.2 / 19.5) | 87.2 / 19.5<br>(87.2 / 19.5) |
| `mathri_rsqrt_cr_x2` | 129.8 / 22.3<br>(128.9 / 20.4) | 129.1 / 20.3<br>(129.4 / 20.4) | 129.6 / 20.2<br>(129.5 / 20.3) | 128.8 / 20.2<br>(129.7 / 20.3) |
| `mathri_rsqrt_cr_x4` | 161.4 / 20.1<br>(161.3 / 20.1) | 161.4 / 20.1<br>(161.2 / 20.1) | 161.5 / 20.1<br>(161.4 / 20.1) | 161.3 / 20.1<br>(161.4 / 20.1) |
| `mathri_rsqrt_cr_x8` | 186.3 / 17.1<br>(186.9 / 17.2) | 186.1 / 17.2<br>(186.1 / 17.2) | 186.2 / 17.2<br>(186.6 / 17.2) | 185.8 / 17.2<br>(186.6 / 17.2) |
