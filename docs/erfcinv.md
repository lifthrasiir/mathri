# `mathri_erfcinv_*` and `mathri_erfcinvf_*`: the inverse of `erfc`

`erfcinv(x) = erfc⁻¹(x)` for `0 < x < 2` (`Mathri/Special/Erfcinv/Spec.lean`): `±0` give `+∞` and `2` gives `-∞` (division by zero), `1` gives `+0`, `x < 0`, `x > 2`, `±∞` and NaN give NaN (invalid, but for NaN). No input overflows: the result at the least binary32 is about 10.0, at the least binary64 about 27.2.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_erfcinvf_cr` | correctly rounded, in every rounding mode | `Mathri.Special.Erfcinv.F32.CR.Gen.cr`, `certifiedIn` | `Mathri.TMD.erfcinvf_cell` |
| `mathri_erfcinvf_in` | strict enclosure | `Mathri.Special.Erfcinv.F32.CR.Gen.certifiedIn` | `Mathri.TMD.erfcinvf_cell` |
| `mathri_erfcinvf_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | as `_cr`, whose program they run | as `_cr` |
| the work version `mathri_erfcinvf_p0` | within one ulp | `Mathri.Special.Erfcinv.F32.P0.Gen.p0` | none |
| `mathri_erfcinv_pN`, `N ≥ 2` | within 2<sup>N</sup> ulp | `Mathri.Special.Erfinv.F64.P2.Inst.erfcinv` | none |

The binary64 family has no `_cr` and no `_in`: no search has decided its hard cases. Not timed yet.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#erfcinv"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfcinv.ryzen-9700x.svg" alt="erfcinv on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#erfcinv"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfcinv.apple-m4.svg" alt="erfcinv on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#erfcinvf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfcinvf.ryzen-9700x.svg" alt="erfcinvf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#erfcinvf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/erfcinvf.apple-m4.svg" alt="erfcinvf on Apple M4" width="49%"></a>
</p>

## The program

The program is the kernel of `erfinv` on rows of a table ([erfinv.md](erfinv.md#the-program)), with FMA or without, for `z = 1 - x` and the tail `min(x, 2 - x)`, from the least normal `x` on. The smaller `x` and the ends take, out of line, the older program, on the kernels `center(t) = erf⁻¹ t` for `|t| ≤ 1/2` and `tail(u) = erfc⁻¹ u` for `0 < u ≤ 1/2`:

    0 < x < 1/2:         tail(x)
    1/2 ≤ x ≤ 3/2:       center(1 - x)
    3/2 < x < 2:         -tail(2 - x)

The differences are exact, so that the error is the kernels': within 4 ulp. The result near `x = 1`, where it vanishes, is as accurate as elsewhere.

`mathri_erfcinvf_cr` and `_in` run the [binary32 kernel](erfinv.md#the-binary32-kernel) with this second program and the exceptions of the axiom behind it; the work version is that program between two conversions.

The second program is proved in every rounding mode: outside round-to-nearest `_p2` runs it on every input in the caller's mode, with no mode set ([`Mathri/Special/Erfinv/F64/AnyMode/Prog.lean`](../Mathri/Special/Erfinv/F64/AnyMode/Prog.lean)).

## Tests

`tests/ext_erfcinv.c`, as for `erfinv`.
