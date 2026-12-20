# `mathri_erf_*`: binary64 `erf`

## Timings

On an Apple M4, measured as in the [README](../README.md#functions): latency is core cycles per call with each input depending on the previous result, throughput cycles per element. Each cell gives the program with FMA and, in parentheses, its FMA-free variant (`-DMATHRI_NO_FMA`): in round-to-nearest (RN) and, with `tests/bench_table.c` built with `-DMATHRI_BENCH_RM=FE_DOWNWARD` (`FE_UPWARD`, `FE_TOWARDZERO`) and `-frounding-math`, in round-down (RD), round-up (RU) and round-toward-zero (RZ). Each value is the minimum of two alternating runs. `erf` is the system libm's. The program uses no FMA: the FMA-free build runs the same code.

| Function | RN | RD | RU | RZ |
|---|---|---|---|---|
| `erf` | 92.0 / 32.8<br>(91.9 / 32.5) | 91.8 / 32.7<br>(91.8 / 32.1) | 91.4 / 32.3<br>(91.7 / 32.7) | 91.6 / 32.8<br>(91.4 / 32.1) |
| `mathri_erf_p0` | 84.1 / 12.9<br>(86.4 / 13.0) | 92.0 / 14.3<br>(94.3 / 14.3) | 92.0 / 14.3<br>(94.4 / 14.3) | 92.0 / 14.3<br>(94.3 / 14.3) |
| `mathri_erf_p0_x2` | 100 / 15.0<br>(102 / 15.1) | 108 / 16.2<br>(109 / 16.2) | 108 / 16.2<br>(109 / 16.2) | 108 / 16.1<br>(109 / 16.2) |
| `mathri_erf_p0_x4` | 134 / 16.5<br>(134 / 16.6) | 152 / 19.2<br>(151 / 19.3) | 152 / 19.2<br>(151 / 19.2) | 152 / 19.1<br>(151 / 19.2) |
| `mathri_erf_p0_x8` | 166 / 16.0<br>(167 / 16.0) | 184 / 17.1<br>(183 / 17.2) | 184 / 17.1<br>(184 / 17.1) | 184 / 17.2<br>(184 / 17.5) |

`mathri_erf_cr` does not exist yet (`Mathri.Erf.erf64.noCR`): `mathri_erf_p0` is the only public program.

## Programs

`mathri_erf_p0` (`Mathri/Erf/F64/Fn.lean`, `Mathri.Erf.e64IR`) has four paths on `a = |x|`, read off the word of `x`:

    a < 2^-30:          the integer path                       erf x = 2/√π·x (1 + O(x²))
    2^-30 ≤ a < 1/16:   w = x·x,  y = c1·x + x·R(w)            c1 = c1h + c1l, R of degree 6
    1/16 ≤ a < 95/16:   i = ⌊16a⌋                              (mantissa + 2^52) >> (1071 - exponent)
                        z = a - (2i + 1)/32                    exact, |z| ≤ 1/32
                        y = c0 + c1·z + z·Q_i(z)               c0 = c0h + c0l, c1 = c1h + c1l, Q_i of degree 8
    95/16 ≤ a:          ±1

The last two paths give `y` as a double-double `s + l`, by the shared head `Mathri.F64.hddM` (`Mathri/F64/HornerDD.lean`): `z` is split into `zh` (its upper 26 bits) and `z - zh`, so that `zh·c1h` is exact for the 27-bit `c1h`; `s = c0h + zh·c1h` and its error recovered as `(c0h - s) + zh·c1h`; the rest, `c0l + (z - zh)·c1h + z·(c1l + z·Q_i(z))`, goes into `l`. The program uses no FMA, and every operation rounds in the caller's mode. The last step is the only one that depends on the mode:

- in round-to-nearest, `s + l`;
- outside it (`mathri_erf_p0_any`, run by `MATHRI_RM_ALT64` on every finite input with no change of mode, `Mathri.Erf.F64.P0.Gen.alt`), `Mathri.F64.fixDD`: `y = s + l`, `e = (s - y) + l`, `y + (e + e)`, faithful when `s + l` is within `(2^-54 - 2^-60)·|v|` of `v` (`fixDD_faithful`).

The integer path computes `T ≈ m·C/2^53` for the significand `m` of `x` and `C = 2/√π·2^63` rounded to nearest, in four 26 × 32-bit products, and rounds `T/2^(10 + j)` (`j = 1` when `T ≥ 2^63`) to nearest as the significand of the result, with `x`'s sign and exponent: the same in every mode (`Mathri.Erf.e64Tiny_spec`, `Mathri/Erf/F64/Tiny.lean`, from `|erf a - 2/√π·a| ≤ a·2^-61` for `a ≤ 2^-30`). Zero and subnormals take it too, and `±0` gives `±0`.

## Proof

`Mathri.Erf.e64Ker_spec` (`Mathri/Erf/F64/Kernel.lean`) gives, in every mode, for finite `2^-30 ≤ |x| < 95/16`: `s` and `l` finite, `|s + l - erf x| ≤ (2^-54 - 2^-60)·|erf x|`, `|l| ≤ |s|/4` and `2^-1000 ≤ |s| ≤ 2^1000`:

- `hddM_spec` and `hddM_spec0` bound the head's error in any mode in terms of bounds on `|c0h|`, `|c0l|`, `|c1h|`, `|z|`, the tail `r` and its error (`Mathri.F64.rm_add`, `rm_mul`: `2u|v| + 2η` per operation; exact sums and products where the operands are on a common grid);
- the tail `c1l + z·Q_i(z)` (`Mathri.Erf.tail_spec`, `Mathri/Erf/F64/Poly.lean`) by `Mathri.Exp10m1.hornerM_err`;
- the cells (`ECell64.ok_spec`): `c0 + c1·z + z·Q_i(z)` against `erf (c_i + z)` by the certificates of the binary32 `erf` (`Mathri.Erf.abs_sub_erf_le_cellErr`, `Mathri/Real/Erf.lean`), Taylor degree `M = 12` of the integrand, `m = 4` pieces; the worst cell, `i = 1`, at `2^-58.5` relatively, the others down to `2^-80`;
- the small path (`small64_spec`): `erf x/x` against `c1 + w·R(w)` by the alternating series (`abs_sub_erf_div_le`), `2^-58.7` relatively.

All coefficients and centers, and the parameters of the checks, come from [`tools/gen_erf64.py`](../tools/gen_erf64.py) (`Mathri/Erf/F64/Data.lean`); the kernel checks the 94 cells (`decide +kernel`, `Mathri/Erf/F64/Cert/Cells<k>.lean`, 4 cells each) and the small path (`Mathri/Erf/F64/Cert.lean`), and that the tables read at `i` give cell `i`'s words.

From `95/16` on, `1 - 2^-54 < erf |x| < 1` (`Mathri.Erf.erf_big64`, `Mathri/Erf/F64/Range.lean`, from `erfc x ≤ e^(-x²)/(x√π)`), so `±1` is within an ulp. `±∞` give `±1`, NaN gives NaN.

`Mathri/Erf/F64/P0/Spec.lean` puts it together: `e64_rn_spec` (round-to-nearest, `Mathri.F64.faithful`: `|s + l - erf x| ≤ ulp/2`), `e64_dir_spec` (the directed modes, `fixDD_faithful`, with `|erf x| ≥ erf 2^-30 ≥ 2^-1000`), and `erf_alt64_spec` (`ErfSpec64 … 0` for `runAlt64` in every mode of C).
