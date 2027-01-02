# `mathri_asecf_*` and `mathri_asec_*`

`asec(x) = acos(1/x)` for `|x| ≥ 1`, with values in `[0, π]`: `1` gives `+0`, `±∞` give `RN(π/2)`, `|x| < 1` and
NaN give NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_asecf_cr` | correctly rounded | `Mathri.Special.Asec.F32.CR.Gen.certified` |
| `mathri_asecf_in` | strict enclosure | `Mathri.Special.Asec.F32.IN.Gen.certified` |
| `mathri_asecf_p0` (not registered: `_p0` runs `_cr`) | within 1 ulp | `Mathri.Special.Asec.F32.P0.Gen.certified` |
| `mathri_asec_p0` | within 1 ulp | `Mathri.Special.Asec.F64.P0.Gen.certified` |
| `mathri_asec_p3` (work version) | within 8 ulp | `Mathri.Special.Asec.F64.P3.Gen.certified` |

`_cr` and `_in` rest on the axiom `Mathri.TMD.asecf_cell`, the others on none. No FMA: one program serves both
ladders.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#asec"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asec.ryzen-9700x.svg" alt="asec on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#asec"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asec.apple-m4.svg" alt="asec on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#asecf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asecf.ryzen-9700x.svg" alt="asecf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#asecf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asecf.apple-m4.svg" alt="asecf on Apple M4" width="49%"></a>
</p>

## `mathri_asec_p0`

`Mathri/Special/Asec/F64/P0/Fn.lean`, with `a = |x|`: `asec a = arctan S = π/2 - arctan(1/S)`, `S = √(a² - 1)`, and
`asec(-a) = π - asec a`, on the double-double `atan` core of `atan_p0`, below `2^54`; from there up `RN(π/2)`. The
core's argument, `S` below `1` and `1/S` from `1` up, is that of `acsc_p0` ([acsc.md](acsc.md)), a
double-double right to about `2^-90`:

    e  = a - 1 (exact below 2)
    (U, V) = a < 2 ? (2e, e²) : (a², -1)      a² - 1 = U + V + pl, pl the error of the square (Dekker)
    s + sl ≈ S = √(a² - 1)                    one Newton step from s = √(U + V) rounded
    qh + ql ≈ 1/S                             where s ≥ 1

(`Mathri/Special/Acsc/F64/P0/Red.lean`), and the core is within `2^-55`, relative, of `arctan S` or `arctan(1/S)`.
Only the last rounding counts.

## `mathri_asecf_cr` and `mathri_asecf_in`

Both run `asec_p0` on the binary32 argument (`Mathri/Special/Asec/F32/Fn.lean`), or take the binary64 listed for one of the
23 exceptions (a perfect hash of the word), and round it once, or return its two binary32 neighbours. The
binary64 lies in the cell of `asec x` on the grid of the binary32 values and their midpoints (`asec_cell`), so
it rounds like `asec x`:

- for `1 < |x| < 2^26`, both signs, by the axiom `Mathri.TMD.asecf_cell`: `tools/tmd/tmd_asecf_cell.c` evaluates
  `asec x` with MPFR for all 436,207,614 inputs and lists those with a point of the grid within `2^-50·asec x`
  (501 s on 4 threads of a cloud machine), while `asec_p0` is within `2^-51·asec x`;
- at `-1`, in the cell of `π`, and from `2^26` up, where `|asec x - π/2| < 1.5·10^-8`, in that of `π/2`: proved.

In the directed modes `_in`, and `_cr` by its ends, try a shorter program [without a change of mode](../DEVELOPING.md#ends-cut-from-a-kernel-or-nan), with FMA or without
(`Mathri/Special/Asec/F32/IN/AnyMode.lean`): an arctangent of `√(x² - 1)` or of its reciprocal.

## `mathri_asec_p3` and `mathri_asecf_p0`

With `a = |x|`, the binary64 program (`Mathri/Special/Asec/F64/Fn.lean`) is

    1 ≤ a < 2^100:   atan2(√((a - 1)(a + 1)), ±1)
    2^100 ≤ a:       atan2(a, ±1)

with the sign of `x` on the `1`, on the FMA-free `atan2_p0`: `atan2(s, -1) = π - arctan s`. Near `1` the result
is about `√(2(a - 1))`: the factor `a - 1` keeps its relative accuracy, which `1/a` would lose. The root is
within `4·2^-53`, relative (`rad_near`), and `arctan` keeps that (`Mathri.Real.SubHom.err`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.
