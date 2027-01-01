# `mathri_sec_*`: binary64 `sec`

`sec` shares its program and proof with `cot`: see [cot.md](cot.md). Outside round-to-nearest, `mathri_sec_p0` runs a program of the caller's mode, within an ulp with no axiom: `1/(h + l)` for the double-double of `cos` ([`Mathri/Special/Sec/F64/AnyMode/`](../Mathri/Special/Sec/F64/AnyMode/)). With FMA that is the double-double that [`cos`](sin.md#directed-rounding-modes) has there, and a reciprocal with FMA ([`TrigInvF.lean`](../Mathri/Special/F64/TrigInvF.lean)).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#sec"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sec.ryzen-9700x.svg" alt="sec on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#sec"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/sec.apple-m4.svg" alt="sec on Apple M4" width="49%"></a>
</p>
