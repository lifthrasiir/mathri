# `mathri_csc_*`: binary64 `csc`

`csc` shares its program and proof with `cot`: see [cot.md](cot.md). Outside round-to-nearest, `mathri_csc_p0` runs a program of the caller's mode, within an ulp with no axiom: `1/(h + l)` for the double-double of `sin`, `1/x` for tiny `x` ([`Mathri/Special/Csc/F64/AnyMode/`](../Mathri/Special/Csc/F64/AnyMode/)). With FMA that is the double-double that [`sin`](sin.md#directed-rounding-modes) has there, and a reciprocal with FMA ([`TrigInvF.lean`](../Mathri/Special/F64/TrigInvF.lean)).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#csc"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/csc.ryzen-9700x.svg" alt="csc on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#csc"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/csc.apple-m4.svg" alt="csc on Apple M4" width="49%"></a>
</p>
